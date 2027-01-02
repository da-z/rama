#include "rama.h"
#include <sys/mman.h>
#include <time.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

// =============================================================================
// Timing, Fast 64-bit Hashing, Diagnostics & Interned String Pool
// =============================================================================

uint64_t rama_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

uint64_t rama_hash64(const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = 14695981039346656037ULL;
    size_t i = 0;
    for (; i + 8 <= len; i += 8) {
        uint64_t w;
        memcpy(&w, p + i, 8);
        h ^= w;
        h *= 1099511628211ULL;
    }
    for (; i < len; i++) {
        h ^= p[i];
        h *= 1099511628211ULL;
    }
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    return h;
}

uint64_t rama_hash_mix(uint64_t h, uint64_t v) {
    h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    return h;
}

void diag_error(Diag *d, const char *file, uint32_t line, const char *code, const char *msg) {
    if (!d) return;
    d->had_error = true;
    d->count++;
    if (d->max_errors == 0 || d->count <= d->max_errors) {
        fprintf(stderr, "%s:%u: error[%s]: %s\n", file ? file : "<input>", line,
                code ? code : "error", msg ? msg : "");
    }
}

// The compiler keeps pointers to nodes, names, and functions while it adds more of them, so these arrays never move.
void *reserve_memory(size_t bytes) {
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) { perror("rama: cannot reserve memory"); exit(1); }
    return p;
}

static void strpool_rehash(StrPool *sp, uint32_t new_buckets) {
    uint32_t *nb = (uint32_t *)calloc(new_buckets, sizeof(uint32_t));
    uint32_t mask = new_buckets - 1;
    for (uint32_t i = 0; i < sp->count; i++) {
        uint32_t idx = (uint32_t)sp->hashes[i] & mask;
        while (nb[idx] != 0) idx = (idx + 1) & mask;
        nb[idx] = i + 1;
    }
    free(sp->buckets);
    sp->buckets = nb;
    sp->bucket_mask = mask;
}

void strpool_init(StrPool *sp) {
    memset(sp, 0, sizeof(*sp));
    sp->data_cap = 1u << 30;
    sp->data = (char *)reserve_memory(sp->data_cap);
    sp->cap = 4096;
    sp->offsets = (uint32_t *)malloc(sp->cap * sizeof(uint32_t));
    sp->lengths = (uint32_t *)malloc(sp->cap * sizeof(uint32_t));
    sp->hashes = (uint64_t *)malloc(sp->cap * sizeof(uint64_t));
    strpool_rehash(sp, 8192);
    // Sym 0 is always the empty string ""
    strpool_intern(sp, "", 0);
}

void strpool_free(StrPool *sp) {
    munmap(sp->data, sp->data_cap);
    free(sp->offsets);
    free(sp->lengths);
    free(sp->hashes);
    free(sp->buckets);
    memset(sp, 0, sizeof(*sp));
}

uint32_t strpool_intern(StrPool *sp, const char *s, uint32_t len) {
    uint64_t h = rama_hash64(s, len);
    uint32_t mask = sp->bucket_mask;
    uint32_t idx = (uint32_t)h & mask;
    while (sp->buckets[idx] != 0) {
        uint32_t id = sp->buckets[idx] - 1;
        if (sp->hashes[id] == h && sp->lengths[id] == len &&
            (len == 0 || memcmp(sp->data + sp->offsets[id], s, len) == 0)) {
            return id;
        }
        idx = (idx + 1) & mask;
    }
    if ((sp->count + 1) * 2 >= mask + 1) {
        strpool_rehash(sp, (mask + 1) * 2);
        mask = sp->bucket_mask;
        idx = (uint32_t)h & mask;
        while (sp->buckets[idx] != 0) idx = (idx + 1) & mask;
    }
    if (sp->count >= sp->cap) {
        sp->cap *= 2;
        sp->offsets = (uint32_t *)realloc(sp->offsets, sp->cap * sizeof(uint32_t));
        sp->lengths = (uint32_t *)realloc(sp->lengths, sp->cap * sizeof(uint32_t));
        sp->hashes = (uint64_t *)realloc(sp->hashes, sp->cap * sizeof(uint64_t));
    }
    if (len >= sp->data_cap - sp->data_len) { fprintf(stderr, "error: the program has more than 1 GiB of names and texts\n"); exit(1); }
    uint32_t id = sp->count++;
    sp->offsets[id] = sp->data_len;
    sp->lengths[id] = len;
    sp->hashes[id] = h;
    if (len > 0) memcpy(sp->data + sp->data_len, s, len);
    sp->data[sp->data_len + len] = '\0';
    sp->data_len += len + 1;
    sp->buckets[idx] = id + 1;
    return id;
}

uint32_t strpool_intern_cstr(StrPool *sp, const char *s) {
    return strpool_intern(sp, s, (uint32_t)strlen(s));
}

const char *strpool_get(const StrPool *sp, uint32_t id) {
    if (id >= sp->count) return "";
    return sp->data + sp->offsets[id];
}

uint32_t strpool_len(const StrPool *sp, uint32_t id) {
    if (id >= sp->count) return 0;
    return sp->lengths[id];
}

// =============================================================================
// SIMD Flat-Buffer Lexer (AVX2 fast-path + O(1) keyword classifier)
// =============================================================================

static inline bool is_ident_start(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static inline bool is_ident_cont(uint8_t c) {
    return is_ident_start(c) || (c >= '0' && c <= '9');
}

static inline TokKind classify_keyword(const char *s, uint32_t len) {
    switch (len) {
    case 2:
        if (s[0] == 'f' && s[1] == 'n') return TOK_FN;
        if (s[0] == 'i' && s[1] == 'f') return TOK_IF;
        if (s[0] == 'i' && s[1] == 'n') return TOK_IN;
        if (s[0] == 'a' && s[1] == 's') return TOK_AS;
        if (s[0] == 'r' && s[1] == 'w') return TOK_RW;
        if (s[0] == 'E' && s[1] == 'q') return TOK_EQ_KW;
        if (s[0] == 'O' && s[1] == 'r') return TOK_OR_KW;
        break;
    case 3:
        if (memcmp(s, "let", 3) == 0) return TOK_LET;
        if (memcmp(s, "mut", 3) == 0) return TOK_MUT;
        if (memcmp(s, "own", 3) == 0) return TOK_OWN;
        if (memcmp(s, "for", 3) == 0) return TOK_FOR;
        if (memcmp(s, "use", 3) == 0) return TOK_USE;
        if (memcmp(s, "mod", 3) == 0) return TOK_MOD;
        if (memcmp(s, "pub", 3) == 0) return TOK_PUB;
        if (memcmp(s, "sym", 3) == 0) return TOK_SYM;
        if (memcmp(s, "And", 3) == 0) return TOK_AND_KW;
        if (memcmp(s, "Not", 3) == 0) return TOK_NOT_KW;
        break;
    case 4:
        if (memcmp(s, "is_a", 4) == 0) return TOK_IS_A;
        if (memcmp(s, "else", 4) == 0) return TOK_ELSE;
        if (memcmp(s, "loop", 4) == 0) return TOK_LOOP;
        if (memcmp(s, "enum", 4) == 0) return TOK_ENUM;
        if (memcmp(s, "impl", 4) == 0) return TOK_IMPL;
        if (memcmp(s, "move", 4) == 0) return TOK_MOVE;
        if (memcmp(s, "true", 4) == 0) return TOK_TRUE;
        if (memcmp(s, "fact", 4) == 0) return TOK_FACT;
        if (memcmp(s, "rule", 4) == 0) return TOK_RULE;
        if (memcmp(s, "refl", 4) == 0) return TOK_REFL;
        if (memcmp(s, "cong", 4) == 0) return TOK_CONG;
        break;
    case 5:
        if (memcmp(s, "while", 5) == 0) return TOK_WHILE;
        if (memcmp(s, "break", 5) == 0) return TOK_BREAK;
        if (memcmp(s, "match", 5) == 0) return TOK_MATCH;
        if (memcmp(s, "defer", 5) == 0) return TOK_DEFER;
        if (memcmp(s, "proof", 5) == 0) return TOK_PROOF;
        if (memcmp(s, "total", 5) == 0) return TOK_TOTAL;
        if (memcmp(s, "proto", 5) == 0) return TOK_PROTO;
        if (memcmp(s, "needs", 5) == 0) return TOK_NEEDS;
        if (memcmp(s, "ghost", 5) == 0) return TOK_GHOST;
        if (memcmp(s, "false", 5) == 0) return TOK_FALSE;
        if (memcmp(s, "query", 5) == 0) return TOK_QUERY;
        if (memcmp(s, "trans", 5) == 0) return TOK_TRANS;
        if (memcmp(s, "omega", 5) == 0) return TOK_OMEGA;
        if (memcmp(s, "sorry", 5) == 0) return TOK_SORRY;
        if (memcmp(s, "axiom", 5) == 0) return TOK_AXIOM;
        break;
    case 6:
        if (memcmp(s, "return", 6) == 0) return TOK_RETURN;
        if (memcmp(s, "struct", 6) == 0) return TOK_STRUCT;
        if (memcmp(s, "region", 6) == 0) return TOK_REGION;
        if (memcmp(s, "decide", 6) == 0) return TOK_DECIDE;
        if (memcmp(s, "absurd", 6) == 0) return TOK_ABSURD;
        if (memcmp(s, "rw_rev", 6) == 0) return TOK_RW_REV;
        break;
    case 7:
        if (memcmp(s, "ensures", 7) == 0) return TOK_ENSURES;
        if (memcmp(s, "provide", 7) == 0) return TOK_PROVIDE;
        break;
    case 8:
        if (memcmp(s, "is_not_a", 8) == 0) return TOK_IS_NOT_A;
        if (memcmp(s, "continue", 8) == 0) return TOK_CONTINUE;
        if (memcmp(s, "requires", 8) == 0) return TOK_REQUIRES;
        if (memcmp(s, "comptime", 8) == 0) return TOK_COMPTIME;
        break;
    case 9:
        if (memcmp(s, "checkfree", 9) == 0) return TOK_CHECKFREE;
        if (memcmp(s, "inductive", 9) == 0) return TOK_INDUCTIVE;
        break;
    default:
        break;
    }
    return TOK_IDENT;
}

void lex_init(TokenBuf *tb, const char *src, uint32_t src_len, const char *filename) {
    memset(tb, 0, sizeof(*tb));
    tb->src = src;
    tb->src_len = src_len;
    tb->filename = filename;
    uint32_t cap = src_len / 3 + 256;
    tb->cap = cap;
    tb->kind = (uint8_t *)malloc(cap * sizeof(uint8_t));
    tb->pos = (uint32_t *)malloc(cap * sizeof(uint32_t));
    tb->len = (uint32_t *)malloc(cap * sizeof(uint32_t));
    tb->line = (uint32_t *)malloc(cap * sizeof(uint32_t));
    tb->ival = (int64_t *)malloc(cap * sizeof(int64_t));
    tb->sym = (uint32_t *)malloc(cap * sizeof(uint32_t));
}

void lex_free(TokenBuf *tb) {
    free(tb->kind);
    free(tb->pos);
    free(tb->len);
    free(tb->line);
    free(tb->ival);
    free(tb->sym);
    memset(tb, 0, sizeof(*tb));
}

static inline void lex_grow(TokenBuf *tb) {
    tb->cap *= 2;
    tb->kind = (uint8_t *)realloc(tb->kind, tb->cap * sizeof(uint8_t));
    tb->pos = (uint32_t *)realloc(tb->pos, tb->cap * sizeof(uint32_t));
    tb->len = (uint32_t *)realloc(tb->len, tb->cap * sizeof(uint32_t));
    tb->line = (uint32_t *)realloc(tb->line, tb->cap * sizeof(uint32_t));
    tb->ival = (int64_t *)realloc(tb->ival, tb->cap * sizeof(int64_t));
    tb->sym = (uint32_t *)realloc(tb->sym, tb->cap * sizeof(uint32_t));
}

static inline void lex_push(TokenBuf *tb, TokKind k, uint32_t pos, uint32_t len, uint32_t line,
                            int64_t ival, uint32_t sym) {
    if (__builtin_expect(tb->count >= tb->cap, 0)) lex_grow(tb);
    uint32_t i = tb->count++;
    tb->kind[i] = (uint8_t)k;
    tb->pos[i] = pos;
    tb->len[i] = len;
    tb->line[i] = line;
    tb->ival[i] = ival;
    tb->sym[i] = sym;
}

// Unified DRY scanner for all Rama string literal forms:
//   "...", """...""", f"...", f"""...""", r"...", r#"..."#, r"""...""", r#"""..."""#
static uint32_t lex_dedent_multiline(char *buf, uint32_t blen, const uint32_t *lstarts,
                                     uint32_t lcount, bool had_leading_nl, Diag *diag,
                                     const char *filename, uint32_t start_line) {
    if (lcount == 0 || !had_leading_nl) return blen;
    uint32_t last_st = lstarts[lcount - 1];
    for (uint32_t k = last_st; k < blen; k++) {
        if (buf[k] != ' ' && buf[k] != '\t') return blen;
    }
    uint32_t indent = blen - last_st;
    if (lcount == 1) return 0; // empty multiline block: """\n    """
    uint32_t out_len = 0;
    uint32_t nlines = lcount - 1;
    for (uint32_t li = 0; li < nlines; li++) {
        uint32_t ls = lstarts[li];
        uint32_t le = lstarts[li + 1];
        if (le > ls && buf[le - 1] == '\n') le--;
        bool blank = true;
        for (uint32_t k = ls; k < le; k++) {
            if (buf[k] != ' ' && buf[k] != '\t') { blank = false; break; }
        }
        if (!blank) {
            bool ok = (le - ls >= indent);
            for (uint32_t k = 0; ok && k < indent; k++) {
                if (buf[ls + k] != buf[last_st + k]) ok = false;
            }
            if (!ok) {
                diag_error(diag, filename, start_line + li + 1, "multiline_indent",
                           "multiline string line is indented less than closing delimiter");
                return blen;
            }
            uint32_t cpy = (le - ls) - indent;
            if (cpy > 0) memmove(buf + out_len, buf + ls + indent, cpy);
            out_len += cpy;
        }
        if (li + 1 < nlines) buf[out_len++] = '\n';
    }
    return out_len;
}

// Given `s[j]` just past `name!`, return the index of the block's `{`, skipping an optional
// same-line `(args)` list, or UINT32_MAX when this is not a DSL block.
uint32_t dsl_brace_pos(const char *s, uint32_t n, uint32_t j) {
    while (j < n && (s[j] == ' ' || s[j] == '\t')) j++;
    if (j < n && s[j] == '(') {
        int depth = 0;
        for (; j < n && s[j] != '\n'; j++) {
            if (s[j] == '"') {
                for (j++; j < n && s[j] != '"' && s[j] != '\n'; j++) if (s[j] == '\\') j++;
                if (j >= n || s[j] != '"') return UINT32_MAX;
            } else if (s[j] == '\'' && j + 2 < n && s[j + 1] != '\\' && s[j + 2] == '\'') {
                j += 2;
            } else if (s[j] == '(') {
                depth++;
            } else if (s[j] == ')' && --depth == 0) {
                j++;
                break;
            }
        }
        if (depth != 0) return UINT32_MAX;
        while (j < n && (s[j] == ' ' || s[j] == '\t')) j++;
    }
    return (j < n && s[j] == '{') ? j : UINT32_MAX;
}

static bool lex_scan_string(TokenBuf *tb, StrPool *sp, Diag *diag,
                            const char *s, uint32_t n, uint32_t *io_i, uint32_t *io_line,
                            bool is_raw, bool is_fstr, uint32_t hashes) {
    uint32_t i = *io_i;
    uint32_t line = *io_line;
    uint32_t start = i;
    if (is_raw) i++;            // skip 'r'
    if (is_fstr) i++;           // skip 'f'
    i += hashes;                // skip '#' delimiters
    bool is_multi = (i + 2 < n && s[i] == '"' && s[i + 1] == '"' && s[i + 2] == '"');
    i += is_multi ? 3 : 1;
    // Strip a single optional leading newline immediately after opening `"""`
    bool had_leading_nl = false;
    if (is_multi) {
        if (i < n && s[i] == '\r' && i + 1 < n && s[i + 1] == '\n') { i += 2; line++; had_leading_nl = true; }
        else if (i < n && s[i] == '\n') { i++; line++; had_leading_nl = true; }
    }

    char stack_buf[512];
    char *buf = stack_buf;
    uint32_t blen = 0, bcap = sizeof(stack_buf);
    uint32_t stack_ls[64];
    uint32_t *lstarts = stack_ls;
    uint32_t lcount = 0, lcap = 64;
    if (is_multi) lstarts[lcount++] = 0;
    bool closed = false;

    while (i < n) {
        // Check closing delimiter
        uint32_t qcount = is_multi ? 3 : 1;
        if (i + qcount + hashes <= n) {
            bool match = true;
            for (uint32_t q = 0; q < qcount; q++) {
                if (s[i + q] != '"') { match = false; break; }
            }
            if (match) {
                for (uint32_t h = 0; h < hashes; h++) {
                    if (s[i + qcount + h] != '#') { match = false; break; }
                }
            }
            if (match) {
                i += qcount + hashes;
                closed = true;
                break;
            }
        }
        char ch = s[i++];
        bool raw_nl = false;
        if (is_multi && ch == '\r' && i < n && s[i] == '\n') {
            i++;
            ch = '\n';
            line++;
            raw_nl = true;
        } else if (ch == '\n') {
            line++;
            raw_nl = true;
        } else if (!is_raw && ch == '\\' && i < n) {
            char esc = s[i++];
            switch (esc) {
            case 'n': ch = '\n'; break;
            case 'r': ch = '\r'; break;
            case 't': ch = '\t'; break;
            case '0': ch = '\0'; break;
            case '\\': ch = '\\'; break;
            case '"': ch = '"'; break;
            default: ch = esc; break;
            }
        }
        if (blen + 1 >= bcap) {
            bcap *= 2;
            if (buf == stack_buf) {
                buf = (char *)malloc(bcap);
                memcpy(buf, stack_buf, blen);
            } else {
                buf = (char *)realloc(buf, bcap);
            }
        }
        buf[blen++] = ch;
        if (is_multi && raw_nl) {
            if (lcount >= lcap) {
                lcap *= 2;
                if (lstarts == stack_ls) {
                    lstarts = (uint32_t *)malloc(lcap * sizeof(uint32_t));
                    memcpy(lstarts, stack_ls, lcount * sizeof(uint32_t));
                } else {
                    lstarts = (uint32_t *)realloc(lstarts, lcap * sizeof(uint32_t));
                }
            }
            lstarts[lcount++] = blen;
        }
    }

    if (!closed) {
        diag_error(diag, tb->filename, *io_line, "unterminated_string", "unterminated string literal");
    } else if (is_multi) {
        blen = lex_dedent_multiline(buf, blen, lstarts, lcount, had_leading_nl, diag, tb->filename, *io_line);
    }
    uint32_t sym = strpool_intern(sp, buf, blen);
    if (buf != stack_buf) free(buf);
    if (lstarts != stack_ls) free(lstarts);
    lex_push(tb, is_fstr ? TOK_FSTR : TOK_STR, start, i - start, *io_line, (int64_t)blen, sym);
    *io_i = i;
    *io_line = line;
    return true;
}

// Words that are keywords only in one place, and ordinary names everywhere else
static bool is_soft_keyword(TokKind k) {
    switch (k) {
    case TOK_TOTAL: case TOK_COMPTIME: case TOK_CHECKFREE: case TOK_OWN: case TOK_GHOST: case TOK_MOVE: case TOK_REGION:
    case TOK_QUERY: case TOK_FACT: case TOK_RULE: case TOK_MOD: case TOK_PROOF: case TOK_AXIOM: case TOK_INDUCTIVE:
    case TOK_PROTO: case TOK_PROVIDE: case TOK_REFL: case TOK_SYM: case TOK_TRANS: case TOK_CONG: case TOK_RW: case TOK_RW_REV:
    case TOK_OMEGA: case TOK_DECIDE: case TOK_ABSURD: case TOK_SORRY: case TOK_DEFER: return true;
    default: return false;
    }
}

// Is the word at `i` used as a keyword? `in_proof` says whether it stands between `proof` and the end of its block.
static bool is_keyword_here(const TokenBuf *tb, uint32_t i, bool in_proof) {
    TokKind k = tb->kind[i], prev = i ? tb->kind[i - 1] : TOK_SEMI, next = i + 1 < tb->count ? tb->kind[i + 1] : TOK_EOF;
    if (prev == TOK_DOT || prev == TOK_FN) return false;
    bool goes_on = prev >= TOK_EQEQ && prev <= TOK_OROR && prev != TOK_GT && prev != TOK_SHR; // `a +` at the end of the line before
    bool starts = prev == TOK_SEMI || prev == TOK_LBRACE || prev == TOK_RBRACE || prev == TOK_PUB || (tb->line[i - 1] < tb->line[i] && !goes_on);
    bool name = (next == TOK_IDENT || is_soft_keyword(next)) && tb->line[i + 1] == tb->line[i];
    switch (k) {
    case TOK_CHECKFREE:
        if (prev == TOK_AT) return true;
        [[fallthrough]];
    case TOK_TOTAL: case TOK_COMPTIME: // `total fn`, `comptime pub fn`, `total trusted fn`
        if (!starts && prev != TOK_IDENT && prev != TOK_RPAREN && prev != TOK_TOTAL && prev != TOK_COMPTIME && prev != TOK_CHECKFREE) return false;
        return next == TOK_FN || next == TOK_PUB || next == TOK_AT || (name && i + 2 < tb->count && tb->kind[i + 2] == TOK_FN);
    case TOK_OWN: case TOK_GHOST: // `(own x: T)`, `let own x`
        return name && (prev == TOK_LPAREN || prev == TOK_COMMA || prev == TOK_LET || prev == TOK_MUT || prev == TOK_OWN);
    case TOK_MOVE: case TOK_QUERY: return name; // `move x`
    case TOK_REGION: // `region { .. }`, `region r { .. }`
        return (starts || prev == TOK_FATARROW) && (next == TOK_LBRACE || (name && i + 2 < tb->count && tb->kind[i + 2] == TOK_LBRACE));
    case TOK_FACT: case TOK_RULE: case TOK_MOD: case TOK_PROOF: case TOK_AXIOM: case TOK_INDUCTIVE: case TOK_PROTO:
        return starts && name; // `proto Show { .. }`
    case TOK_PROVIDE: return (starts && name) || ((starts || prev == TOK_STR) && next == TOK_LBRACE); // also `test ".." provide { .. }`
    case TOK_DEFER: return starts && (name || next == TOK_LBRACE); // not in the language; the parser names the replacement
    default: return in_proof;
    }
}

// The end of the proof that starts at `i`: behind its block, or at the next declaration
static uint32_t proof_end(const TokenBuf *tb, uint32_t i) {
    uint32_t depth = 0;
    for (i++; i < tb->count; i++) {
        TokKind k = tb->kind[i];
        if (k == TOK_LBRACE || k == TOK_LPAREN) depth++;
        else if (k == TOK_RPAREN) depth -= depth > 0;
        else if (k == TOK_RBRACE && (!depth || !--depth)) break;
        else if (k == TOK_FN || k == TOK_STRUCT || k == TOK_ENUM) break;
    }
    return i;
}

static void find_soft_names(TokenBuf *tb, StrPool *sp) {
    uint32_t end = 0;
    for (uint32_t i = 0; i < tb->count; i++) {
        TokKind k = tb->kind[i];
        if (!is_soft_keyword(k)) continue;
        if (!is_keyword_here(tb, i, i < end)) {
            tb->kind[i] = TOK_IDENT;
            tb->sym[i] = strpool_intern(sp, tb->src + tb->pos[i], tb->len[i]);
        } else if (k == TOK_PROOF || k == TOK_AXIOM) end = proof_end(tb, i);
    }
}

bool lex_all(TokenBuf *tb, StrPool *sp, Diag *diag) {
    const char *s = tb->src;
    uint32_t n = tb->src_len;
    uint32_t i = 0;
    uint32_t line = 1;

    // Skip Unix shebang line (`#!/usr/bin/env rama`) on line 1 for direct scripting
    if (n >= 2 && s[0] == '#' && s[1] == '!') {
        while (i < n && s[i] != '\n') i++;
    }

    while (i < n) {
        // SIMD whitespace fast-skip (32 bytes per step on AVX2)
#if defined(__AVX2__)
        while (i + 32 <= n) {
            __m256i v = _mm256_loadu_si256((const __m256i *)(s + i));
            __m256i is_sp = _mm256_cmpeq_epi8(v, _mm256_set1_epi8(' '));
            __m256i is_tb = _mm256_cmpeq_epi8(v, _mm256_set1_epi8('\t'));
            __m256i is_cr = _mm256_cmpeq_epi8(v, _mm256_set1_epi8('\r'));
            __m256i ws = _mm256_or_si256(_mm256_or_si256(is_sp, is_tb), is_cr);
            uint32_t mask = (uint32_t)_mm256_movemask_epi8(ws);
            if (mask == 0xFFFFFFFFU) {
                i += 32;
                continue;
            }
            uint32_t skip = (uint32_t)__builtin_ctz(~mask);
            i += skip;
            break;
        }
#endif
        if (i >= n) break;
        uint8_t c = (uint8_t)s[i];
        if (c == ' ' || c == '\t' || c == '\r') {
            i++;
            continue;
        }
        if (c == '\n') {
            line++;
            i++;
            continue;
        }
        // Comments: // ... or -- ... (not decrement) or /* ... */
        if (c == '/' && i + 1 < n && s[i + 1] == '/') {
            i += 2;
#if defined(__AVX2__)
            __m256i nl = _mm256_set1_epi8('\n');
            while (i + 32 <= n) {
                __m256i v = _mm256_loadu_si256((const __m256i *)(s + i));
                uint32_t m = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, nl));
                if (m != 0) {
                    i += (uint32_t)__builtin_ctz(m);
                    break;
                }
                i += 32;
            }
#endif
            while (i < n && s[i] != '\n') i++;
            continue;
        }
        if (c == '/' && i + 1 < n && s[i + 1] == '*') {
            uint32_t start_line = line;
            i += 2;
            bool closed = false;
            while (i + 1 < n) {
                if (s[i] == '*' && s[i + 1] == '/') {
                    i += 2;
                    closed = true;
                    break;
                }
                if (s[i] == '\n') line++;
                i++;
            }
            if (!closed) {
                i = n;
                diag_error(diag, tb->filename, start_line, "unterminated_comment",
                           "unterminated block comment '/*'");
            }
            continue;
        }
        // Reject non-canonical `fr#*"..."` with a clear diagnostic pointing to `rf`
        if (c == 'f' && i + 1 < n && s[i + 1] == 'r') {
            uint32_t h = 0;
            while (i + 2 + h < n && s[i + 2 + h] == '#') h++;
            if (i + 2 + h < n && s[i + 2 + h] == '"') {
                diag_error(diag, tb->filename, line, "invalid_str_prefix",
                           "use canonical 'rf' prefix instead of 'fr' for raw interpolated strings");
                lex_scan_string(tb, sp, diag, s, n, &i, &line, true, true, h);
                continue;
            }
        }
        // Prefixed string literals: f#*"..."#*, r#*"..."#*, rf#*"..."#* (single or multiline)
        if ((c == 'r' || c == 'f') && i + 1 < n) {
            bool is_r = (c == 'r');
            bool is_f = (c == 'f');
            uint32_t pref_len = 1;
            if (is_r && s[i + 1] == 'f') { is_f = true; pref_len = 2; }
            uint32_t h = 0;
            while (i + pref_len + h < n && s[i + pref_len + h] == '#') h++;
            if (i + pref_len + h < n && s[i + pref_len + h] == '"') {
                lex_scan_string(tb, sp, diag, s, n, &i, &line, is_r, is_f, h);
                continue;
            }
        }
        // Identifiers, Keywords, Raw DSL Blocks (`name! { ... }`), and unquoted `use <spec>`
        if (is_ident_start(c)) {
            uint32_t start = i++;
            while (i < n && is_ident_cont((uint8_t)s[i])) i++;
            uint32_t len = i - start;
            TokKind k = classify_keyword(s + start, len);
            // Check for internal DSL block `<name>! { ... }` or `<name>!(args) { ... }`
            if (k == TOK_IDENT && i < n && s[i] == '!') {
                uint32_t args = i + 1;
                uint32_t j = dsl_brace_pos(s, n, args);
                if (j != UINT32_MAX) {
                    uint32_t dsl_line = line;
                    uint32_t dsl_sym = strpool_intern(sp, s + start, len);
                    lex_push(tb, TOK_DSL_BLOCK, start, len + 1, dsl_line, 0, dsl_sym);
                    i = j + 1; // past '{'
                    uint32_t bstart = i;
                    int depth = 1;
                    while (i < n && depth > 0) {
                        char ch = s[i];
                        if (ch == '\n') { line++; i++; continue; }
                        if (ch == '\'' && i + 2 < n && s[i + 1] != '\\' && s[i + 1] != '\n' &&
                            s[i + 1] != '\'' && s[i + 2] == '\'') {
                            i += 3;
                            continue;
                        }
                        if (ch == '\'' && i + 3 < n && s[i + 1] == '\\' && s[i + 2] != '\n' &&
                            s[i + 3] == '\'') {
                            i += 4;
                            continue;
                        }
                        if (ch == 'r' && (i == bstart || !is_ident_cont((uint8_t)s[i - 1]))) {
                            uint32_t rp = i + 1;
                            if (rp < n && s[rp] == 'f') rp++;
                            uint32_t hc = 0;
                            while (rp + hc < n && s[rp + hc] == '#') hc++;
                            if (rp + hc < n && s[rp + hc] == '"') {
                                rp += hc;
                                uint32_t qc = (rp + 2 < n && s[rp + 1] == '"' && s[rp + 2] == '"') ? 3 : 1;
                                rp += qc;
                                while (rp < n) {
                                    if (s[rp] == '\n') { line++; rp++; continue; }
                                    if (rp + qc + hc <= n && s[rp] == '"') {
                                        bool ok = true;
                                        for (uint32_t q = 0; q < qc; q++) if (s[rp + q] != '"') ok = false;
                                        for (uint32_t h = 0; ok && h < hc; h++) if (s[rp + qc + h] != '#') ok = false;
                                        if (ok) { rp += qc + hc; break; }
                                    }
                                    rp++;
                                }
                                i = rp;
                                continue;
                            }
                        }
                        if (ch == '"') {
                            i++;
                            while (i < n && s[i] != '"') {
                                if (s[i] == '\n') line++;
                                if (s[i] == '\\' && i + 1 < n) i++;
                                i++;
                            }
                            if (i < n) i++;
                            continue;
                        }
                        if (ch == '/' && i + 1 < n && s[i + 1] == '/') {
                            i += 2;
                            while (i < n && s[i] != '\n') i++;
                            continue;
                        }
                        if (ch == '{') depth++;
                        else if (ch == '}') {
                            depth--;
                            if (depth == 0) {
                                uint32_t blen = i - bstart;
                                while (s[args] == ' ' || s[args] == '\t') args++;
                                uint32_t bsym;
                                if (s[args] == '(') { // `name!(args) { body }` reaches the extension as `(args) | body`
                                    uint32_t alen = bstart - 1 - args;
                                    char *joined = malloc(alen + 2 + blen);
                                    memcpy(joined, s + args, alen);
                                    memcpy(joined + alen, "| ", 2);
                                    memcpy(joined + alen + 2, s + bstart, blen);
                                    blen += alen + 2;
                                    bsym = strpool_intern(sp, joined, blen);
                                    free(joined);
                                } else {
                                    bsym = strpool_intern(sp, s + bstart, blen);
                                }
                                lex_push(tb, TOK_STR, bstart, blen, dsl_line, (int64_t)blen, bsym);
                                i++; // consume closing '}'
                                break;
                            }
                        }
                        i++;
                    }
                    if (depth != 0) {
                        diag_error(diag, tb->filename, dsl_line, "unterminated_dsl",
                                   "unterminated DSL block '{ ... }'");
                    }
                    continue;
                }
            }
            uint32_t sym = (k == TOK_IDENT) ? strpool_intern(sp, s + start, len) : 0;
            lex_push(tb, k, start, len, line, 0, sym);
            // `use apps/web/web as web`: the path is one token
            if (k == TOK_USE) {
                while (i < n && (s[i] == ' ' || s[i] == '\t')) i++;
                if (i < n && s[i] != '\n' && s[i] != '\r' && s[i] != ';') {
                    uint32_t ustart = i;
                    while (i < n && s[i] != ' ' && s[i] != '\t' && s[i] != '\r' &&
                           s[i] != '\n' && s[i] != ';') {
                        i++;
                    }
                    uint32_t ulen = i - ustart;
                    uint32_t usym = strpool_intern(sp, s + ustart, ulen);
                    lex_push(tb, TOK_STR, ustart, ulen, line, (int64_t)ulen, usym);
                }
            }
            continue;
        }
        // Integer literals (decimal and 0x hex)
        if (c >= '0' && c <= '9') {
            uint32_t start = i;
            uint64_t val = 0;
            bool overflow = false;
            if (c == '0' && i + 1 < n && (s[i + 1] == 'x' || s[i + 1] == 'X')) {
                i += 2;
                int hdigits = 0;
                while (i < n) {
                    uint8_t h = (uint8_t)s[i];
                    uint64_t d = 0;
                    if (h >= '0' && h <= '9') d = (uint64_t)(h - '0');
                    else if (h >= 'a' && h <= 'f') d = (uint64_t)(h - 'a' + 10);
                    else if (h >= 'A' && h <= 'F') d = (uint64_t)(h - 'A' + 10);
                    else if (h == '_') { i++; continue; }
                    else break;
                    if (val != 0 || d != 0) hdigits++;
                    if (hdigits > 16) overflow = true;
                    val = (val << 4) | d;
                    i++;
                }
            } else {
                while (i < n && ((s[i] >= '0' && s[i] <= '9') || s[i] == '_')) {
                    if (s[i] != '_') {
                        uint64_t d = (uint64_t)(s[i] - '0');
                        if (val > (9223372036854775807ULL - d) / 10ULL) overflow = true;
                        else val = val * 10ULL + d;
                    }
                    i++;
                }
                bool is_float = false;
                if (i + 1 < n && s[i] == '.' && s[i + 1] >= '0' && s[i + 1] <= '9') {
                    is_float = true;
                    i++;
                    while (i < n && ((s[i] >= '0' && s[i] <= '9') || s[i] == '_')) i++;
                }
                if (i < n && (s[i] == 'e' || s[i] == 'E') &&
                    ((i + 1 < n && s[i + 1] >= '0' && s[i + 1] <= '9') ||
                     (i + 2 < n && (s[i + 1] == '+' || s[i + 1] == '-') && s[i + 2] >= '0' && s[i + 2] <= '9'))) {
                    is_float = true;
                    i++;
                    if (i < n && (s[i] == '+' || s[i] == '-')) i++;
                    while (i < n && ((s[i] >= '0' && s[i] <= '9') || s[i] == '_')) i++;
                }
                if (is_float) {
                    char fbuf[128];
                    uint32_t fl = 0;
                    for (uint32_t k = start; k < i && fl + 1 < sizeof(fbuf); k++) {
                        if (s[k] != '_') fbuf[fl++] = s[k];
                    }
                    fbuf[fl] = '\0';
                    double dv = strtod(fbuf, NULL);
                    int64_t bits = 0;
                    memcpy(&bits, &dv, 8);
                    lex_push(tb, TOK_FLOAT, start, i - start, line, bits, 0);
                    continue;
                }
            }
            if (overflow) {
                diag_error(diag, tb->filename, line, "int_overflow",
                           "integer literal overflows 64-bit signed range");
            }
            lex_push(tb, TOK_INT, start, i - start, line, (int64_t)val, 0);
            continue;
        }
        // Standard or multiline string literal: "..." or """..."""
        if (c == '"') {
            lex_scan_string(tb, sp, diag, s, n, &i, &line, false, false, 0);
            continue;
        }
        // Quote vs character literal:
        // `'(` or `'ident` is homoiconic quote; `'x'` or `'\n'` is char literal!
        if (c == '\'') {
            if (i + 2 < n && s[i + 1] != '\\' && s[i + 2] == '\'') {
                lex_push(tb, TOK_INT, i, 3, line, (int64_t)(uint8_t)s[i + 1], 0);
                i += 3;
                continue;
            }
            if (i + 3 < n && s[i + 1] == '\\' && s[i + 3] == '\'') {
                char esc = s[i + 2];
                int64_t ch = (uint8_t)esc;
                if (esc == 'n') ch = '\n';
                else if (esc == 'r') ch = '\r';
                else if (esc == 't') ch = '\t';
                else if (esc == '0') ch = 0;
                else if (esc == '\\') ch = '\\';
                else if (esc == '\'') ch = '\'';
                lex_push(tb, TOK_INT, i, 4, line, ch, 0);
                i += 4;
                continue;
            }
            lex_push(tb, TOK_QUOTE, i, 1, line, 0, 0);
            i++;
            continue;
        }

        // Two-character and single-character punctuation/operators
        uint32_t start = i;
        uint8_t next = (i + 1 < n) ? (uint8_t)s[i + 1] : 0;
        switch (c) {
        case '(': lex_push(tb, TOK_LPAREN, start, 1, line, 0, 0); i++; break;
        case ')': lex_push(tb, TOK_RPAREN, start, 1, line, 0, 0); i++; break;
        case '{': lex_push(tb, TOK_LBRACE, start, 1, line, 0, 0); i++; break;
        case '}': lex_push(tb, TOK_RBRACE, start, 1, line, 0, 0); i++; break;
        case '[': lex_push(tb, TOK_LBRACKET, start, 1, line, 0, 0); i++; break;
        case ']': lex_push(tb, TOK_RBRACKET, start, 1, line, 0, 0); i++; break;
        case ',': lex_push(tb, TOK_COMMA, start, 1, line, 0, 0); i++; break;
        case ';': lex_push(tb, TOK_SEMI, start, 1, line, 0, 0); i++; break;
        case '~': lex_push(tb, TOK_TILDE, start, 1, line, 0, 0); i++; break;
        case '@': lex_push(tb, TOK_AT, start, 1, line, 0, 0); i++; break;
        case '?': lex_push(tb, TOK_QUESTION, start, 1, line, 0, 0); i++; break;
        case '^': lex_push(tb, TOK_CARET, start, 1, line, 0, 0); i++; break;
        case '*': lex_push(tb, TOK_STAR, start, 1, line, 0, 0); i++; break;
        case '/': lex_push(tb, TOK_SLASH, start, 1, line, 0, 0); i++; break;
        case '%': lex_push(tb, TOK_PERCENT, start, 1, line, 0, 0); i++; break;
        case '.':
            if (next == '.') { lex_push(tb, TOK_DOTDOT, start, 2, line, 0, 0); i += 2; }
            else if (next == '+') { lex_push(tb, TOK_DOT_PLUS, start, 2, line, 0, 0); i += 2; }
            else if (next == '-') { lex_push(tb, TOK_DOT_MINUS, start, 2, line, 0, 0); i += 2; }
            else if (next == '*') { lex_push(tb, TOK_DOT_STAR, start, 2, line, 0, 0); i += 2; }
            else if (next == '/') { lex_push(tb, TOK_DOT_SLASH, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_DOT, start, 1, line, 0, 0); i++; }
            break;
        case ':':
            if (next == '-') { lex_push(tb, TOK_HORN, start, 2, line, 0, 0); i += 2; }
            else if (next == ':') { lex_push(tb, TOK_COLONCOLON, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_COLON, start, 1, line, 0, 0); i++; }
            break;
        case '-':
            if (next == '>') { lex_push(tb, TOK_ARROW, start, 2, line, 0, 0); i += 2; }
            else if (next == '=') { lex_push(tb, TOK_MINUS_EQ, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_MINUS, start, 1, line, 0, 0); i++; }
            break;
        case '+':
            if (next == '=') { lex_push(tb, TOK_PLUS_EQ, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_PLUS, start, 1, line, 0, 0); i++; }
            break;
        case '=':
            if (next == '=') { lex_push(tb, TOK_EQEQ, start, 2, line, 0, 0); i += 2; }
            else if (next == '>') { lex_push(tb, TOK_FATARROW, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_ASSIGN, start, 1, line, 0, 0); i++; }
            break;
        case '!':
            if (next == '=') { lex_push(tb, TOK_NEQ, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_BANG, start, 1, line, 0, 0); i++; }
            break;
        case '<':
            if (next == '-' && i + 2 < n && s[i + 2] == '>') { lex_push(tb, TOK_SWAP, start, 3, line, 0, 0); i += 3; }
            else if (next == '=') { lex_push(tb, TOK_LE, start, 2, line, 0, 0); i += 2; }
            else if (next == '<') { lex_push(tb, TOK_SHL, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_LT, start, 1, line, 0, 0); i++; }
            break;
        case '>':
            if (next == '=') { lex_push(tb, TOK_GE, start, 2, line, 0, 0); i += 2; }
            else if (next == '>') { lex_push(tb, TOK_SHR, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_GT, start, 1, line, 0, 0); i++; }
            break;
        case '&':
            if (next == '&') { lex_push(tb, TOK_ANDAND, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_AMP, start, 1, line, 0, 0); i++; }
            break;
        case '|':
            if (next == '>') { lex_push(tb, TOK_PIPE_GT, start, 2, line, 0, 0); i += 2; }
            else if (next == '|') { lex_push(tb, TOK_OROR, start, 2, line, 0, 0); i += 2; }
            else { lex_push(tb, TOK_PIPE, start, 1, line, 0, 0); i++; }
            break;
        case '#':
            if (is_ident_start(next)) { lex_push(tb, TOK_HASH, start, 1, line, 0, 0); i++; break; }
            [[fallthrough]];
        default: {
            char msg[64];
            snprintf(msg, sizeof(msg), "unexpected character 0x%02x", c);
            diag_error(diag, tb->filename, line, "lex_char", msg);
            i++;
            break;
        }
        }
    }
    lex_push(tb, TOK_EOF, n, 0, line, 0, 0);
    find_soft_names(tb, sp);
    return !diag->had_error;
}
