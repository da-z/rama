#include "rama.h"
#include <dirent.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

// =============================================================================
// Rama Canonical Formatter (`rama fmt`)
// One idiomatic formatting style enforced by the compiler:
//   - LF line endings, no tabs, no trailing spaces, single trailing newline
//   - 4-space indentation per brace nesting level
//   - At most 1 consecutive blank line, no leading blank lines
//   - Verbatim preservation of shebangs (`#!`), `///`/`//!` literate Markdown,
//     and raw internal DSL bodies (`clj! { ... }`, `ml! { ... }`, `json! { ... }`)
//   - Deterministic and strictly idempotent: fmt(fmt(src)) == fmt(src)
// =============================================================================

typedef struct {
    char *data;
    uint32_t len;
    uint32_t cap;
} FmtBuf;

static void fb_init(FmtBuf *b, uint32_t cap) {
    b->cap = cap ? cap : 4096;
    b->len = 0;
    b->data = (char *)malloc(b->cap);
    b->data[0] = '\0';
}

static void fb_grow(FmtBuf *b, uint32_t add) {
    if (b->len + add + 1 > b->cap) {
        while (b->len + add + 1 > b->cap) b->cap *= 2;
        b->data = (char *)realloc(b->data, b->cap);
    }
}

static void fb_putc(FmtBuf *b, char c) {
    fb_grow(b, 1);
    b->data[b->len++] = c;
    b->data[b->len] = '\0';
}

static void fb_puts(FmtBuf *b, const char *s, uint32_t n) {
    fb_grow(b, n);
    if (n > 0) memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
}

static void fb_indent(FmtBuf *b, int level) {
    if (level < 0) level = 0;
    int spaces = level * 4;
    fb_grow(b, (uint32_t)spaces);
    for (int i = 0; i < spaces; i++) b->data[b->len++] = ' ';
    b->data[b->len] = '\0';
}

static bool is_id_ch(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_';
}

// Skip over a string literal starting at s[i] (standard, f-string, raw r#*"..."#*, or multiline """...""").
// Returns new index past the string (or len if it stays open onto subsequent lines, setting *out_open_ml).
static uint32_t fmt_scan_str_on_line(const char *s, uint32_t len, uint32_t i,
                                     bool *out_open_ml, uint32_t *out_ml_hashes,
                                     uint32_t *out_ml_qcount, bool *out_ml_raw) {
    bool is_raw = false;
    uint32_t hashes = 0;
    if (s[i] == 'r' || s[i] == 'f') {
        bool r = (s[i] == 'r');
        uint32_t pl = 1;
        if (r && i + 1 < len && s[i + 1] == 'f') { pl = 2; }
        uint32_t h = 0;
        while (i + pl + h < len && s[i + pl + h] == '#') h++;
        if (i + pl + h < len && s[i + pl + h] == '"') {
            is_raw = r;
            hashes = h;
            i += pl + h;
        }
    }
    bool is_multi = (i + 2 < len && s[i] == '"' && s[i + 1] == '"' && s[i + 2] == '"');
    uint32_t qcount = is_multi ? 3 : 1;
    i += qcount;
    while (i < len) {
        if (i + qcount + hashes <= len) {
            bool match = true;
            for (uint32_t q = 0; q < qcount; q++) if (s[i + q] != '"') { match = false; break; }
            if (match) {
                for (uint32_t h = 0; h < hashes; h++) if (s[i + qcount + h] != '#') { match = false; break; }
            }
            if (match) return i + qcount + hashes;
        }
        if (!is_raw && s[i] == '\\' && i + 1 < len) i += 2;
        else i++;
    }
    if (out_open_ml) {
        *out_open_ml = true;
        if (out_ml_hashes) *out_ml_hashes = hashes;
        if (out_ml_qcount) *out_ml_qcount = qcount;
        if (out_ml_raw) *out_ml_raw = is_raw;
    }
    return len;
}

static bool fmt_is_str_start(const char *s, uint32_t len, uint32_t i) {
    char c = s[i];
    if (c == '"') return true;
    if ((c == 'r' || c == 'f') && (i == 0 || !is_id_ch(s[i - 1]))) {
        uint32_t pl = 1;
        if (c == 'r' && i + 1 < len && s[i + 1] == 'f') pl = 2;
        uint32_t h = 0;
        while (i + pl + h < len && s[i + pl + h] == '#') h++;
        if (i + pl + h < len && s[i + pl + h] == '"') return true;
    }
    return false;
}

// Count net brace delta on a code line (ignoring strings, chars, and `//` comments)
// and detect if the line opens an unclosed raw DSL block (`<ident>! {`) or multiline string (`"""`).
static void analyze_code_line(const char *s, uint32_t len, int *out_delta,
                              bool *out_opens_dsl, int *out_dsl_depth,
                              bool *out_opens_ml, uint32_t *out_ml_hashes,
                              uint32_t *out_ml_qcount, bool *out_ml_raw) {
    int delta = 0;
    bool opens_dsl = false;
    int dsl_depth = 0;
    bool opens_ml = false;
    uint32_t ml_hashes = 0;
    uint32_t ml_qcount = 3;
    bool ml_raw = false;
    for (uint32_t i = 0; i < len; i++) {
        char c = s[i];
        if (c == '/' && i + 1 < len && s[i + 1] == '/') break;
        if (fmt_is_str_start(s, len, i)) {
            uint32_t end = fmt_scan_str_on_line(s, len, i, &opens_ml, &ml_hashes, &ml_qcount, &ml_raw);
            i = (end > 0) ? (end - 1) : i;
            continue;
        }
        if (c == '\'' && i + 2 < len && s[i + 1] != '\\' && s[i + 2] == '\'') { i += 2; continue; }
        if (c == '\'' && i + 3 < len && s[i + 1] == '\\' && s[i + 3] == '\'') { i += 3; continue; }
        if (c == '!' && i > 0 && is_id_ch(s[i - 1])) {
            uint32_t j = dsl_brace_pos(s, len, i + 1);
            if (j != UINT32_MAX) {
                opens_dsl = true;
                dsl_depth = 0;
                i = j;
                c = '{';
            }
        }
        if (c == '{') {
            delta++;
            if (opens_dsl) dsl_depth++;
        } else if (c == '}') {
            delta--;
            if (opens_dsl) {
                dsl_depth--;
                if (dsl_depth <= 0) opens_dsl = false;
            }
        }
    }
    *out_delta = delta;
    *out_opens_dsl = opens_dsl;
    *out_dsl_depth = dsl_depth;
    if (out_opens_ml) *out_opens_ml = opens_ml;
    if (out_ml_hashes) *out_ml_hashes = ml_hashes;
    if (out_ml_qcount) *out_ml_qcount = ml_qcount;
    if (out_ml_raw) *out_ml_raw = ml_raw;
}

// Normalize horizontal whitespace within a single code line (outside strings and comments):
// - Replace tabs with spaces
// - Collapse runs of 2+ spaces to a single space
// - Remove space before `,`, `)`, `]`, `;`
// - Ensure single space after `,` when followed by non-space
static void format_code_line_body(FmtBuf *out, const char *s, uint32_t len) {
    uint32_t body_start = out->len;
    // Strip trailing whitespace
    while (len > 0 && (s[len - 1] == ' ' || s[len - 1] == '\t' || s[len - 1] == '\r')) len--;

    // Check if this is a `use <spec>` or `pub use <spec>` line (preserve URL/spec verbatim!)
    bool is_use_line = (len >= 4 && memcmp(s, "use", 3) == 0 && (s[3] == ' ' || s[3] == '\t')) ||
                       (len >= 8 && memcmp(s, "pub use", 7) == 0 && (s[7] == ' ' || s[7] == '\t'));
    if (is_use_line) {
        bool prev_sp = false;
        for (uint32_t i = 0; i < len; i++) {
            char c = s[i];
            if (c == '\t') c = ' ';
            if (c == ' ') {
                if (!prev_sp) fb_putc(out, ' ');
                prev_sp = true;
            } else {
                fb_putc(out, c);
                prev_sp = false;
            }
        }
        return;
    }

    uint32_t i = 0;
    while (i < len) {
        char c = s[i];
        // Line comment: preserve verbatim after a single space if preceded by code
        if (c == '/' && i + 1 < len && s[i + 1] == '/') {
            if (out->len > 0 && out->data[out->len - 1] != '\n' && out->data[out->len - 1] != ' ') {
                fb_putc(out, ' ');
            }
            // Strip trailing whitespace on comment
            uint32_t clen = len - i;
            while (clen > 0 && (s[i + clen - 1] == ' ' || s[i + clen - 1] == '\t' || s[i + clen - 1] == '\r')) clen--;
            fb_puts(out, s + i, clen);
            return;
        }
        // String literal (standard, f-string, raw r#*"..."#*, or multiline """..."""): preserve verbatim
        if (fmt_is_str_start(s, len, i)) {
            uint32_t end = fmt_scan_str_on_line(s, len, i, NULL, NULL, NULL, NULL);
            fb_puts(out, s + i, end - i);
            i = end;
            continue;
        }
        // Char literal `'x'` or `'\n'`: preserve verbatim
        if (c == '\'' && i + 2 < len && s[i + 1] != '\\' && s[i + 2] == '\'') {
            fb_puts(out, s + i, 3);
            i += 3;
            continue;
        }
        if (c == '\'' && i + 3 < len && s[i + 1] == '\\' && s[i + 3] == '\'') {
            fb_puts(out, s + i, 4);
            i += 4;
            continue;
        }
        // Whitespace: collapse to at most 1 space, omitting space before `, ) ] ;`
        if (c == ' ' || c == '\t') {
            while (i < len && (s[i] == ' ' || s[i] == '\t')) i++;
            if (i >= len) break;
            char nxt = s[i];
            if (nxt == ',' || nxt == ')' || nxt == ']' || nxt == ';') continue;
            if (out->len > 0 && out->data[out->len - 1] != ' ' &&
                out->data[out->len - 1] != '(' && out->data[out->len - 1] != '[' &&
                out->data[out->len - 1] != '\n') {
                fb_putc(out, ' ');
            }
            continue;
        }
        // Remove stray space before `, ) ] ;` (never strip line indentation!)
        if ((c == ',' || c == ')' || c == ']' || c == ';') &&
            out->len > body_start && out->data[out->len - 1] == ' ') {
            out->len--;
            out->data[out->len] = '\0';
        }
        fb_putc(out, c);
        i++;
        // Ensure single space after `,` if followed immediately by non-space
        if (c == ',' && i < len && s[i] != ' ' && s[i] != '\t' && s[i] != ')' && s[i] != ']') {
            fb_putc(out, ' ');
        }
    }
}

static bool fmt_is_ident_ch(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}

static bool fmt_is_rhs_end(const char *s, uint32_t pos, uint32_t len) {
    while (pos < len && (s[pos] == ' ' || s[pos] == '\t')) pos++;
    if (pos >= len) return true;
    if (s[pos] == ';' || s[pos] == '}') return true;
    if (s[pos] == '/' && pos + 1 < len && s[pos + 1] == '/') return true;
    return false;
}

static bool fmt_extract_impl_type(const char *s, uint32_t len, char *out, uint32_t cap, uint32_t *out_len) {
    if (len < 7 || memcmp(s, "impl ", 5) != 0) return false;
    uint32_t brace = len;
    for (uint32_t i = 5; i < len; i++) {
        if (s[i] == '/' && i + 1 < len && s[i + 1] == '/') break;
        if (s[i] == '{') { brace = i; break; }
    }
    if (brace == len) return false;
    uint32_t e = brace;
    while (e > 5 && (s[e - 1] == ' ' || s[e - 1] == '\t')) e--;
    uint32_t st = e;
    while (st > 5 && fmt_is_ident_ch(s[st - 1])) st--;
    if (e <= st || e - st >= cap) return false;
    memcpy(out, s + st, e - st);
    out[e - st] = '\0';
    *out_len = e - st;
    return true;
}

static bool fmt_strip_inferred_type(const char *s, uint32_t len, const char *impl_ty, uint32_t impl_ty_len,
                                    bool in_impl_body, char *out, uint32_t out_cap, uint32_t *out_len) {
    // 1. Inside `impl Type { ... }`: strip redundant `self: Type` -> `self`
    if (in_impl_body && impl_ty_len > 0) {
        uint32_t fn_pos = len;
        for (uint32_t i = 0; i + 3 <= len; i++) {
            if (s[i] == '/' && i + 1 < len && s[i + 1] == '/') break;
            if (s[i] == '"' || s[i] == '\'') break;
            if (memcmp(s + i, "fn ", 3) == 0 && (i == 0 || !fmt_is_ident_ch(s[i - 1]))) { fn_pos = i; break; }
        }
        if (fn_pos < len) {
            uint32_t lp = fn_pos + 3;
            while (lp < len && s[lp] != '(' && s[lp] != '{' && s[lp] != '=') lp++;
            if (lp < len && s[lp] == '(') {
                uint32_t p = lp + 1;
                while (p < len && s[p] == ' ') p++;
                if (p + 5 <= len && memcmp(s + p, "self:", 5) == 0) {
                    uint32_t ts = p + 5;
                    while (ts < len && s[ts] == ' ') ts++;
                    uint32_t te = ts;
                    while (te < len && fmt_is_ident_ch(s[te])) te++;
                    if (te - ts == impl_ty_len && memcmp(s + ts, impl_ty, impl_ty_len) == 0 &&
                        te < len && (s[te] == ',' || s[te] == ')')) {
                        uint32_t pre = p + 4; // up through `self`
                        uint32_t suf = len - te;
                        if (pre + suf < out_cap) {
                            memcpy(out, s, pre);
                            memcpy(out + pre, s + te, suf);
                            *out_len = pre + suf;
                            return true;
                        }
                    }
                }
            }
        }
    }

    // 2. Redundant `(let|mut) [own ]x: Type = <literal/ctor>` -> `(let|mut) [own ]x = ...`
    if (len > 8 && (memcmp(s, "let ", 4) == 0 || memcmp(s, "mut ", 4) == 0)) {
        uint32_t p = 4;
        if (p + 4 < len && memcmp(s + p, "own ", 4) == 0) p += 4;
        uint32_t id_st = p;
        while (p < len && fmt_is_ident_ch(s[p])) p++;
        uint32_t id_end = p;
        if (id_end > id_st && p < len && s[p] == ':') {
            p++;
            while (p < len && s[p] == ' ') p++;
            uint32_t ty_st = p;
            while (p < len && fmt_is_ident_ch(s[p])) p++;
            uint32_t ty_end = p;
            uint32_t ty_len = ty_end - ty_st;
            while (p < len && s[p] == ' ') p++;
            if (ty_len > 0 && p < len && s[p] == '=' && (p + 1 >= len || s[p + 1] != '=')) {
                uint32_t eq_pos = p;
                p++;
                while (p < len && s[p] == ' ') p++;
                bool strip = false;
                if (ty_len == 3 && memcmp(s + ty_st, "str", 3) == 0) {
                    uint32_t q = p;
                    if (q < len && (s[q] == 'r' || s[q] == 'f')) {
                        if (q + 1 < len && s[q] == 'r' && s[q + 1] == 'f') q += 2;
                        else q++;
                        while (q < len && s[q] == '#') q++;
                    }
                    if (q < len && s[q] == '"') strip = true;
                } else if (ty_len == 4 && memcmp(s + ty_st, "bool", 4) == 0) {
                    if (p + 4 <= len && memcmp(s + p, "true", 4) == 0 && fmt_is_rhs_end(s, p + 4, len)) strip = true;
                    else if (p + 5 <= len && memcmp(s + p, "false", 5) == 0 && fmt_is_rhs_end(s, p + 5, len)) strip = true;
                } else if (ty_len == 3 && memcmp(s + ty_st, "i64", 3) == 0) {
                    uint32_t q = p;
                    if (q < len && s[q] == '-') q++;
                    if (q + 2 < len && s[q] == '0' && (s[q + 1] == 'x' || s[q + 1] == 'X')) {
                        q += 2;
                        uint32_t ds = q;
                        while (q < len && ((s[q] >= '0' && s[q] <= '9') || (s[q] >= 'a' && s[q] <= 'f') || (s[q] >= 'A' && s[q] <= 'F') || s[q] == '_')) q++;
                        if (q > ds && fmt_is_rhs_end(s, q, len)) strip = true;
                    } else if (q < len && s[q] >= '0' && s[q] <= '9') {
                        while (q < len && ((s[q] >= '0' && s[q] <= '9') || s[q] == '_')) q++;
                        if (fmt_is_rhs_end(s, q, len)) strip = true;
                    }
                } else if (s[ty_st] >= 'A' && s[ty_st] <= 'Z') {
                    if (p + ty_len < len && memcmp(s + p, s + ty_st, ty_len) == 0) {
                        uint32_t after = p + ty_len;
                        if (after + 2 <= len && s[after] == ' ' && s[after + 1] == '{') strip = true;
                        else if (after + 5 <= len && memcmp(s + after, ".new(", 5) == 0) strip = true;
                        else if (after + 7 <= len && memcmp(s + after, ".zeros(", 7) == 0) strip = true;
                        else if (after + 6 <= len && memcmp(s + after, ".fill(", 6) == 0) strip = true;
                        else if (after + 10 <= len && memcmp(s + after, ".from_str(", 10) == 0) strip = true;
                    }
                }
                if (strip && id_end + 1 + (len - eq_pos) < out_cap) {
                    memcpy(out, s, id_end);
                    out[id_end] = ' ';
                    memcpy(out + id_end + 1, s + eq_pos, len - eq_pos);
                    *out_len = id_end + 1 + (len - eq_pos);
                    return true;
                }
            }
        }
    }
    return false;
}

// Does the brace at `at` follow the name of a type, as in `Point {` but not in `struct Point {`?
static bool fmt_opens_literal(const char *s, uint32_t at) {
    uint32_t end = at;
    while (end > 0 && s[end - 1] == ' ') end--;
    uint32_t start = end;
    while (start > 0 && is_id_ch(s[start - 1])) start--;
    if (start == end || s[start] < 'A' || s[start] > 'Z') return false;
    while (start > 0 && (s[start - 1] == ' ' || s[start - 1] == '\t')) start--;
    return !(start >= 6 && memcmp(s + start - 6, "struct", 6) == 0);
}

#define FMT_MAX_DEPTH 256

static uint32_t fmt_skip_blank(const char *s, uint32_t i, uint32_t len) {
    while (i < len && (s[i] == ' ' || s[i] == '\t')) i++;
    return i;
}

// Shortens `Point { x: x }` to `Point { x }` in one line of code and returns the new length. `literals` says for every
// open brace whether it belongs to a struct literal, which can span several lines.
static uint32_t fmt_short_fields(char *s, uint32_t len, bool *literals, int depth) {
    bool at_field = true; // at the start of a line, or after `{` or `,`
    uint32_t i = 0;
    while (i < len) {
        char c = s[i];
        if (c == ' ' || c == '\t') { i++; continue; }
        if (c == '/' && i + 1 < len && s[i + 1] == '/') break;
        if (c == '!' && i > 0 && is_id_ch(s[i - 1]) && dsl_brace_pos(s, len, i + 1) != UINT32_MAX) break;
        bool starts_field = at_field;
        at_field = c == '{' || c == ',';
        if (fmt_is_str_start(s, len, i)) { i = fmt_scan_str_on_line(s, len, i, NULL, NULL, NULL, NULL); continue; }
        if (c == '\'' && i + 2 < len && s[i + 1] != '\\' && s[i + 2] == '\'') { i += 3; continue; }
        if (c == '\'' && i + 3 < len && s[i + 1] == '\\' && s[i + 3] == '\'') { i += 4; continue; }
        if (c == '{') {
            if (depth < FMT_MAX_DEPTH) literals[depth] = fmt_opens_literal(s, i);
            depth++;
        }
        if (c == '}' && depth > 0) depth--;
        if (!is_id_ch(c)) { i++; continue; }
        uint32_t start = i;
        while (i < len && is_id_ch(s[i])) i++;
        bool in_literal = depth > 0 && depth <= FMT_MAX_DEPTH && literals[depth - 1];
        if (!starts_field || !in_literal || i >= len || s[i] != ':') continue;
        uint32_t size = i - start;
        uint32_t value = fmt_skip_blank(s, i + 1, len);
        if (value + size > len || memcmp(s + value, s + start, size) != 0) continue;
        uint32_t next = fmt_skip_blank(s, value + size, len);
        if (next < len && s[next] != ',' && s[next] != '}') continue;
        memmove(s + i, s + value + size, len - value - size);
        len -= value + size - i;
    }
    return len;
}

char *rama_format_source(const char *src, uint32_t len, uint32_t *out_len) {
    FmtBuf out;
    fb_init(&out, len + 256);

    int indent = 0;
    int impl_depth = 0;
    char impl_ty[128];
    uint32_t impl_ty_len = 0;
    int blank_run = 0;
    bool in_block_comment = false;
    bool in_dsl = false;
    int dsl_depth = 0;
    bool in_mlstr = false;
    uint32_t ml_hashes = 0;
    uint32_t ml_qcount = 3;
    bool ml_is_raw = false;
    bool started = false;
    bool literals[FMT_MAX_DEPTH] = {false};
    int literal_depth = 0; // entries of `literals` that the last line of code left

    uint32_t pos = 0;
    uint32_t line_no = 0;
    while (pos < len) {
        line_no++;
        uint32_t lstart = pos;
        while (pos < len && src[pos] != '\n') pos++;
        uint32_t lend = pos;
        if (pos < len && src[pos] == '\n') pos++;
        if (lend > lstart && src[lend - 1] == '\r') lend--;

        // Preserve shebang on line 1 verbatim
        if (line_no == 1 && lend - lstart >= 2 && src[lstart] == '#' && src[lstart + 1] == '!') {
            fb_puts(&out, src + lstart, lend - lstart);
            fb_putc(&out, '\n');
            started = true;
            continue;
        }

        // Preserve multiline string interior verbatim until matching closing delimiter
        if (in_mlstr) {
            fb_puts(&out, src + lstart, lend - lstart);
            fb_putc(&out, '\n');
            for (uint32_t k = lstart; k < lend; ) {
                if (k + ml_qcount + ml_hashes <= lend) {
                    bool ok = true;
                    for (uint32_t q = 0; q < ml_qcount; q++) if (src[k + q] != '"') { ok = false; break; }
                    if (ok) {
                        for (uint32_t h = 0; h < ml_hashes; h++) {
                            if (src[k + ml_qcount + h] != '#') { ok = false; break; }
                        }
                    }
                    if (ok) {
                        in_mlstr = false;
                        uint32_t after = k + ml_qcount + ml_hashes;
                        if (after < lend) {
                            int d2 = 0; bool od2 = false; int dd2 = 0;
                            bool oml2 = false; uint32_t omh2 = 0, omq2 = 3; bool omr2 = false;
                            analyze_code_line(src + after, lend - after, &d2, &od2, &dd2, &oml2, &omh2, &omq2, &omr2);
                            indent += d2;
                            if (indent < 0) indent = 0;
                            if (oml2) { in_mlstr = true; ml_hashes = omh2; ml_qcount = omq2; ml_is_raw = omr2; }
                        }
                        break;
                    }
                }
                if (!ml_is_raw && src[k] == '\\' && k + 1 < lend) k += 2;
                else k++;
            }
            blank_run = 0;
            continue;
        }

        // Raw DSL block interior: preserve inner syntax verbatim (strip only trailing whitespace & CR)
        if (in_dsl) {
            uint32_t t_end = lend;
            while (t_end > lstart && (src[t_end - 1] == ' ' || src[t_end - 1] == '\t')) t_end--;
            // Track brace balance inside DSL line (ignoring strings, chars, & // comments)
            int d = 0;
            for (uint32_t k = lstart; k < t_end; k++) {
                char ch = src[k];
                if (ch == '/' && k + 1 < t_end && src[k + 1] == '/') break;
                if (ch == '\'' && k + 2 < t_end && src[k + 1] != '\\' && src[k + 1] != '\'' && src[k + 2] == '\'') {
                    k += 2;
                    continue;
                }
                if (ch == '\'' && k + 3 < t_end && src[k + 1] == '\\' && src[k + 3] == '\'') {
                    k += 3;
                    continue;
                }
                if (ch == 'r' && (k == lstart || !is_id_ch(src[k - 1]))) {
                    uint32_t rp = k + 1;
                    if (rp < t_end && src[rp] == 'f') rp++;
                    uint32_t hc = 0;
                    while (rp + hc < t_end && src[rp + hc] == '#') hc++;
                    if (rp + hc < t_end && src[rp + hc] == '"') {
                        rp += hc + 1;
                        while (rp < t_end) {
                            if (rp + 1 + hc <= t_end && src[rp] == '"') {
                                bool ok = true;
                                for (uint32_t h = 0; h < hc; h++) if (src[rp + 1 + h] != '#') ok = false;
                                if (ok) { rp += 1 + hc; break; }
                            }
                            rp++;
                        }
                        k = rp - 1;
                        continue;
                    }
                }
                if (ch == '"') {
                    k++;
                    while (k < t_end && src[k] != '"') {
                        if (src[k] == '\\' && k + 1 < t_end) k++;
                        k++;
                    }
                    continue;
                }
                if (ch == '{') d++;
                else if (ch == '}') d--;
            }
            dsl_depth += d;
            if (dsl_depth <= 0) {
                in_dsl = false;
                // Closing line of DSL block: indent at enclosing code level
                uint32_t ts = lstart;
                while (ts < t_end && (src[ts] == ' ' || src[ts] == '\t')) ts++;
                indent--;
                if (indent < 0) indent = 0;
                fb_indent(&out, indent);
                format_code_line_body(&out, src + ts, t_end - ts);
                fb_putc(&out, '\n');
                blank_run = 0;
            } else {
                fb_puts(&out, src + lstart, t_end - lstart);
                fb_putc(&out, '\n');
            }
            continue;
        }

        // Skip leading whitespace on normal lines
        uint32_t ts = lstart;
        while (ts < lend && (src[ts] == ' ' || src[ts] == '\t')) ts++;
        uint32_t te = lend;
        while (te > ts && (src[te - 1] == ' ' || src[te - 1] == '\t')) te--;
        uint32_t tlen = te - ts;

        if (tlen == 0) {
            if (!started) continue; // no leading blank lines
            if (blank_run == 0) {
                fb_putc(&out, '\n');
                blank_run = 1;
            }
            continue;
        }
        started = true;
        blank_run = 0;

        // Multi-line block comment continuation
        if (in_block_comment) {
            fb_indent(&out, indent);
            fb_puts(&out, src + ts, tlen);
            fb_putc(&out, '\n');
            for (uint32_t k = ts; k + 1 < te; k++) {
                if (src[k] == '*' && src[k + 1] == '/') { in_block_comment = false; break; }
            }
            continue;
        }

        // Standalone comment line (`///`, `//!`, `//`, `/*`)
        if (tlen >= 2 && src[ts] == '/' && src[ts + 1] == '/') {
            fb_indent(&out, indent);
            fb_puts(&out, src + ts, tlen);
            fb_putc(&out, '\n');
            continue;
        }
        if (tlen >= 2 && src[ts] == '/' && src[ts + 1] == '*') {
            fb_indent(&out, indent);
            fb_puts(&out, src + ts, tlen);
            fb_putc(&out, '\n');
            bool closed = false;
            for (uint32_t k = ts + 2; k + 1 < te; k++) {
                if (src[k] == '*' && src[k + 1] == '/') { closed = true; break; }
            }
            if (!closed) in_block_comment = true;
            continue;
        }

        // Leading closing braces dedent this line first
        int leading_close = 0;
        for (uint32_t k = ts; k < te && src[k] == '}'; k++) leading_close++;
        int line_indent = indent - leading_close;
        if (line_indent < 0) line_indent = 0;

        fb_indent(&out, line_indent);
        char *line = malloc(tlen + 1);
        uint32_t line_len = 0;
        if (!fmt_strip_inferred_type(src + ts, tlen, impl_ty, impl_ty_len,
                                     impl_depth > 0 && line_indent == impl_depth,
                                     line, tlen + 1, &line_len)) {
            memcpy(line, src + ts, tlen);
            line_len = tlen;
        }
        for (int d = literal_depth; d < indent && d < FMT_MAX_DEPTH; d++) literals[d] = false;
        line_len = fmt_short_fields(line, line_len, literals, indent);
        format_code_line_body(&out, line, line_len);
        free(line);
        fb_putc(&out, '\n');

        int delta = 0;
        bool opens_dsl = false;
        int od = 0;
        bool opens_ml = false;
        uint32_t omh = 0;
        uint32_t omq = 3;
        bool omr = false;
        analyze_code_line(src + ts, tlen, &delta, &opens_dsl, &od, &opens_ml, &omh, &omq, &omr);
        if (line_indent == 0 && delta > 0 && fmt_extract_impl_type(src + ts, tlen, impl_ty, sizeof(impl_ty), &impl_ty_len)) {
            impl_depth = line_indent + 1;
        }
        indent += delta;
        if (indent < 0) indent = 0;
        literal_depth = indent;
        if (impl_depth > 0 && indent < impl_depth) { impl_depth = 0; impl_ty_len = 0; }
        if (opens_ml) {
            in_mlstr = true;
            ml_hashes = omh;
            ml_qcount = omq;
            ml_is_raw = omr;
        } else if (opens_dsl && od > 0) {
            in_dsl = true;
            dsl_depth = od;
        }
    }

    // Strip extra trailing blank lines, leaving exactly one trailing '\n'
    while (out.len > 1 && out.data[out.len - 1] == '\n' && out.data[out.len - 2] == '\n') {
        out.len--;
        out.data[out.len] = '\0';
    }
    if (out_len) *out_len = out.len;
    return out.data;
}

bool rama_check_formatted(const char *src, uint32_t len, const char *filename, Diag *diag) {
    uint32_t flen = 0;
    char *formatted = rama_format_source(src, len, &flen);
    bool same = (flen == len && (len == 0 || memcmp(src, formatted, len) == 0));
    if (!same) {
        // Locate first differing line for actionable error
        uint32_t line = 1;
        uint32_t lim = flen < len ? flen : len;
        for (uint32_t i = 0; i < lim; i++) {
            if (src[i] != formatted[i]) break;
            if (src[i] == '\n') line++;
        }
        char msg[256];
        snprintf(msg, sizeof(msg),
                 "file is not in canonical Rama format (first diff at line %u); run 'rama fmt %s'",
                 line, filename);
        diag_error(diag, filename, line, "unformatted", msg);
    }
    free(formatted);
    return same;
}

static char *fmt_slurp(const char *path, uint32_t *out_len) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0) { close(fd); return NULL; }
    size_t sz = (size_t)st.st_size;
    char *buf = (char *)malloc(sz + 1);
    size_t done = 0;
    while (done < sz) {
        ssize_t r = read(fd, buf + done, sz - done);
        if (r <= 0) break;
        done += (size_t)r;
    }
    close(fd);
    buf[done] = '\0';
    *out_len = (uint32_t)done;
    return buf;
}

static bool fmt_process_file(const char *path, bool check_only, int *n_changed, int *n_checked) {
    uint32_t len = 0;
    char *src = fmt_slurp(path, &len);
    if (!src) {
        fprintf(stderr, "rama fmt: cannot read '%s'\n", path);
        return false;
    }
    (*n_checked)++;
    uint32_t flen = 0;
    char *fmt = rama_format_source(src, len, &flen);
    bool same = (flen == len && (len == 0 || memcmp(src, fmt, len) == 0));
    if (!same) {
        (*n_changed)++;
        if (check_only) {
            fprintf(stderr, "rama fmt: unformatted: %s\n", path);
        } else {
            int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
            if (fd < 0) {
                fprintf(stderr, "rama fmt: cannot write '%s'\n", path);
                free(fmt);
                free(src);
                return false;
            }
            ssize_t w = write(fd, fmt, flen);
            close(fd);
            if (w != (ssize_t)flen) {
                free(fmt);
                free(src);
                return false;
            }
            printf("formatted: %s\n", path);
        }
    }
    free(fmt);
    free(src);
    return true;
}

static bool fmt_walk(const char *path, bool check_only, int *n_changed, int *n_checked) {
    struct stat st;
    if (stat(path, &st) != 0) {
        fprintf(stderr, "rama fmt: cannot stat '%s'\n", path);
        return false;
    }
    if (S_ISREG(st.st_mode)) {
        return fmt_process_file(path, check_only, n_changed, n_checked);
    }
    if (S_ISDIR(st.st_mode)) {
        DIR *d = opendir(path);
        if (!d) return false;
        struct dirent *de;
        bool ok = true;
        while ((de = readdir(d)) != NULL) {
            if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0 ||
                strcmp(de->d_name, ".git") == 0) {
                continue;
            }
            char child[1024];
            snprintf(child, sizeof(child), "%s/%s", path, de->d_name);
            struct stat cst;
            if (stat(child, &cst) != 0) continue;
            if (S_ISDIR(cst.st_mode)) {
                if (!fmt_walk(child, check_only, n_changed, n_checked)) ok = false;
            } else if (S_ISREG(cst.st_mode)) {
                size_t nl = strlen(de->d_name);
                if (nl > 5 && strcmp(de->d_name + nl - 5, ".rama") == 0) {
                    if (!fmt_process_file(child, check_only, n_changed, n_checked)) ok = false;
                }
            }
        }
        closedir(d);
        return ok;
    }
    return true;
}

int rama_cmd_fmt(int argc, char **argv) {
    bool check_only = false;
    const char *targets[64];
    int nt = 0;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--check") == 0 || strcmp(argv[i], "-c") == 0) {
            check_only = true;
        } else if (argv[i][0] != '-' && nt < 64) {
            targets[nt++] = argv[i];
        }
    }
    if (nt == 0) targets[nt++] = ".";

    int changed = 0, checked = 0;
    bool ok = true;
    for (int i = 0; i < nt; i++) {
        if (!fmt_walk(targets[i], check_only, &changed, &checked)) ok = false;
    }
    if (!ok) return 1;
    if (check_only) {
        if (changed > 0) {
            fprintf(stderr, "rama fmt --check: %d of %d file(s) need formatting\n", changed, checked);
            return 1;
        }
        printf("rama fmt --check: %d file(s) in canonical Rama format\n", checked);
        return 0;
    }
    printf("rama fmt: checked %d file(s), formatted %d\n", checked, changed);
    return 0;
}
