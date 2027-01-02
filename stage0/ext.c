#include "rama.h"
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <libgen.h>
#include <stdarg.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

// =============================================================================
// Lean Pure-Rama Versioned, File-Scoped Compile-Time Extension & DSL Engine
// Zero C plugins, zero .so files, zero dlopen ABI!
//
// Features:
//   - Versioned extensions: `use ext/json@0.1.0` resolves `ext/json/0.1.0/ext.rama`
//     and strictly verifies `ext_version() == "0.1.0"` (fail-closed on mismatch).
//   - File-scoped isolation: each `.rama` file expands its own DSL blocks and runs
//     its own `ext_check` hooks in an isolated ExtRegistry before AST merging, so
//     file A can use `ext/foo@0.1.0` while file B uses `ext/foo@0.2.0` in the
//     very same binary with different syntax and semantics.
//   - Mandatory formal verification: every extension's embedded proofs must check
//     with 0 axioms and 0 holes before its `comptime fn` hooks can execute.
//   - Content-addressed native cache in `$RAMA_CACHE/ext/<sha256>.bin`.
// =============================================================================

static uint32_t g_tmp_seq = 0;

// --- Clean-room FIPS 180-4 SHA-256 (for content-addressed extension caching) ---

static const uint32_t SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U,
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32U - n)); }

bool rama_sha256_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    uint32_t h[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    uint64_t bit_len = (uint64_t)len * 8ULL;
    size_t padded = ((len + 9 + 63) / 64) * 64;
    uint8_t *buf = (uint8_t *)calloc(1, padded);
    if (len > 0) memcpy(buf, data, len);
    buf[len] = 0x80;
    for (int i = 0; i < 8; i++) buf[padded - 1 - i] = (uint8_t)((bit_len >> (i * 8)) & 0xFFU);

    for (size_t off = 0; off < padded; off += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++) {
            w[i] = ((uint32_t)buf[off + i * 4] << 24) | ((uint32_t)buf[off + i * 4 + 1] << 16) |
                   ((uint32_t)buf[off + i * 4 + 2] << 8) | ((uint32_t)buf[off + i * 4 + 3]);
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + SHA256_K[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    free(buf);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) out_hex[i * 8 + j] = HEX[(h[i] >> ((7 - j) * 4)) & 0xFU];
    }
    out_hex[64] = '\0';
    return true;
}

// --- Where a `use` line leads ---
//
// `use apps/web/web as web` is a path from the root of the project: the nearest folder above the importing file that
// contains `project.rama`, or the folder of the main file when there is none. `std` and `ext` come from the project when
// it has them, and otherwise from the installation of the compiler. `use ext/json@0.1.0` is `ext/json/0.1.0/ext.rama`.

static int semver_cmp(const char *a, const char *b) {
    int a1 = 0, a2 = 0, a3 = 0, b1 = 0, b2 = 0, b3 = 0;
    sscanf(a, "%d.%d.%d", &a1, &a2, &a3);
    sscanf(b, "%d.%d.%d", &b1, &b2, &b3);
    if (a1 != b1) return a1 - b1;
    if (a2 != b2) return a2 - b2;
    if (a3 != b3) return a3 - b3;
    return strcmp(a, b);
}

static bool is_file(const char *path) {
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

static bool find_latest_version_ext(const char *dir_path, char *out_path, size_t out_sz) {
    DIR *d = opendir(dir_path);
    if (!d) return false;
    char best[128] = "";
    struct dirent *de;
    while ((de = readdir(d)) != NULL) {
        if (de->d_name[0] == '.' || !isdigit((unsigned char)de->d_name[0])) continue;
        char cand[1024];
        snprintf(cand, sizeof(cand), "%s/%s/ext.rama", dir_path, de->d_name);
        if (is_file(cand)) {
            if (!best[0] || semver_cmp(de->d_name, best) > 0) {
                snprintf(best, sizeof(best), "%s", de->d_name);
            }
        }
    }
    closedir(d);
    if (!best[0]) return false;
    snprintf(out_path, out_sz, "%s/%s/ext.rama", dir_path, best);
    return true;
}

static void join_path(char *out, size_t sz, const char *dir, const char *rel) {
    if (strcmp(dir, ".") == 0) snprintf(out, sz, "%s", rel);
    else snprintf(out, sz, "%s/%s", strcmp(dir, "/") == 0 ? "" : dir, rel);
}

// The folder of a file
void rama_dirname(const char *path, char *out, size_t out_sz) {
    const char *slash = strrchr(path, '/');
    if (!slash) snprintf(out, out_sz, ".");
    else snprintf(out, out_sz, "%.*s", slash == path ? 1 : (int)(slash - path), path);
}

// The path of a folder from `/`, without `.`, `..`, and symbolic links
static void absolute_path(const char *dir, char *out, size_t sz) {
    char *full = realpath(dir, NULL);
    snprintf(out, sz, "%s", full ? full : "/");
    free(full);
}

// The nearest folder from `dir` upwards that contains `project.rama`
static bool project_root(const char *dir, char *out, size_t sz) {
    char d[1024], marker[1100];
    if (strstr(dir, "..")) absolute_path(dir, d, sizeof(d));
    else snprintf(d, sizeof(d), "%s", dir[0] ? dir : ".");
    for (;;) {
        join_path(marker, sizeof(marker), d, "project.rama");
        if (is_file(marker)) { snprintf(out, sz, "%s", d); return true; }
        if (strcmp(d, "/") == 0) return false;
        if (strcmp(d, ".") == 0) { absolute_path(".", d, sizeof(d)); continue; }
        char *sl = strrchr(d, '/');
        if (!sl) snprintf(d, sizeof(d), ".");
        else if (sl == d) d[1] = '\0';
        else *sl = '\0';
    }
}

// The folder with the `std` and `ext` of this compiler
static bool compiler_home(char *out, size_t sz) {
    const char *env = getenv("RAMA_HOME");
    if (env && env[0]) { snprintf(out, sz, "%s", env); return true; }
    char exe[1024];
    ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe) - 1);
    if (n <= 0) return false;
    exe[n] = '\0';
    for (int up = 0; up < 2; up++) { char *sl = strrchr(exe, '/'); if (sl && sl != exe) *sl = '\0'; }
    snprintf(out, sz, "%s", exe);
    return true;
}

// The places where `rel` can be: the project, then the compiler for `std` and `ext`. Returns how many there are.
static int use_roots(const char *rel, const char *dir, const char *main_dir, char roots[2][1024], bool *has_project) {
    int n = 1;
    *has_project = project_root(dir, roots[0], sizeof(roots[0]));
    if (!*has_project) snprintf(roots[0], sizeof(roots[0]), "%s", main_dir[0] ? main_dir : ".");
    if (strncmp(rel, "std/", 4) == 0 || strncmp(rel, "ext/", 4) == 0) n += compiler_home(roots[1], sizeof(roots[1]));
    return n;
}

// Finds a file of the compiler, such as `std/prelude.rama`, for a file in `dir`
bool rama_find_std(const char *rel, const char *dir, const char *main_dir, char *out_path, size_t out_sz) {
    char roots[2][1024];
    bool has_project;
    int n = use_roots(rel, dir, main_dir, roots, &has_project);
    for (int r = 0; r < n; r++) {
        join_path(out_path, out_sz, roots[r], rel);
        if (is_file(out_path)) return true;
    }
    return false;
}

static bool is_use_path(const char *path) {
    size_t n = strlen(path);
    if (!n || path[n - 1] == '/' || (n > 5 && strcmp(path + n - 5, ".rama") == 0)) return false;
    for (size_t i = 0; i < n; i++) {
        char c = path[i];
        bool starts = i == 0 || path[i - 1] == '/';
        if (starts && (c == '/' || c == '.')) return false;
        if (!isalnum((unsigned char)c) && c != '_' && c != '-' && c != '.' && c != '/') return false;
    }
    return true;
}

// Numbers with dots between them, such as `0.1.0`
static bool is_version(const char *ver) {
    size_t n = strlen(ver);
    return n && ver[0] != '.' && ver[n - 1] != '.' && !strstr(ver, "..") && strspn(ver, "0123456789.") == n;
}

typedef enum { USE_FOUND, USE_BAD_PATH, USE_BAD_VERSION, USE_MISSING } UseResult;

static UseResult find_use(const char *spec, const char *dir, const char *main_dir, char *out_path, size_t out_sz, char *out_ver, size_t ver_sz) {
    char rel[512];
    snprintf(rel, sizeof(rel), "%s", spec);
    char *at = strchr(rel, '@');
    if (at) *at++ = '\0';
    snprintf(out_ver, ver_sz, "%s", at ? at : "");
    if (!is_use_path(rel)) return USE_BAD_PATH;
    if (at && !is_version(at)) return USE_BAD_VERSION;
    char roots[2][1024], base[1600];
    bool has_project;
    int n = use_roots(rel, dir, main_dir, roots, &has_project);
    for (int r = 0; r < n; r++) {
        join_path(base, sizeof(base), roots[r], rel);
        if (at) {
            snprintf(out_path, out_sz, "%s/%s/ext.rama", base, at);
            if (is_file(out_path)) return USE_FOUND;
            continue;
        }
        snprintf(out_path, out_sz, "%s.rama", base);
        if (is_file(out_path)) return USE_FOUND;
        snprintf(out_path, out_sz, "%s/ext.rama", base);
        if (is_file(out_path)) return USE_FOUND;
        if (find_latest_version_ext(base, out_path, out_sz)) return USE_FOUND;
    }
    return USE_MISSING;
}

bool rama_resolve_use(const char *spec, const char *dir, const char *main_dir, char *out_path, size_t out_sz,
                      char *out_ver, size_t ver_sz, Diag *diag, const char *file, uint32_t line) {
    char msg[2400], roots[2][1024], root[1200];
    bool has_project;
    if (!spec[0]) return false; // the parser has reported it
    switch (find_use(spec, dir, main_dir, out_path, out_sz, out_ver, ver_sz)) {
    case USE_FOUND: return true;
    case USE_BAD_PATH:
        snprintf(msg, sizeof(msg), "`use %s`: an import is a path from the root of the project, as in `use apps/web/web`, without quotes, `::`, `..`, and `.rama`", spec);
        diag_error(diag, file, line, "invalid_use_spec", msg);
        return false;
    case USE_BAD_VERSION:
        snprintf(msg, sizeof(msg), "`use %s`: the version after `@` must be one like `0.1.0`", spec);
        diag_error(diag, file, line, "invalid_use_spec", msg);
        return false;
    case USE_MISSING: break;
    }
    int n = use_roots(spec, dir, main_dir, roots, &has_project);
    absolute_path(roots[0], root, sizeof(root));
    if (n > 1) snprintf(msg, sizeof(msg), "cannot find `%s` in the project folder `%s` or in the folder of the compiler, `%s`", spec, root, roots[1]);
    else snprintf(msg, sizeof(msg), "cannot find `%s` in the project folder `%s`%s", spec, root,
                  has_project ? "" : ": a file `project.rama` marks the folder where imports start");
    diag_error(diag, file, line, "unresolved_use", msg);
    return false;
}

// --- Extension Compilation, Proof Gating & Execution ---

static void ext_mkdir_p(const char *path) {
    char tmp[1024];
    snprintf(tmp, sizeof(tmp), "%s", path);
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') { *p = '\0'; mkdir(tmp, 0755); *p = '/'; }
    }
    mkdir(tmp, 0755);
}

static void ext_cache_dir(char *out, size_t sz) {
    const char *env = getenv("RAMA_CACHE");
    if (env && env[0]) snprintf(out, sz, "%s/ext", env);
    else {
        const char *home = getenv("HOME");
        if (home && home[0]) snprintf(out, sz, "%s/.cache/rama/ext", home);
        else snprintf(out, sz, "/tmp/rama-cache/ext");
    }
    ext_mkdir_p(out);
}

static void ext_tmp_path(char *out, size_t sz, const char *tag) {
    snprintf(out, sz, "/tmp/rama_%s_%d_%u.tmp", tag, (int)getpid(), ++g_tmp_seq);
}

static char *ext_slurp_file(const char *path, uint32_t *out_len) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0) { close(fd); return NULL; }
    size_t sz = (size_t)st.st_size;
    char *buf = (char *)malloc(sz + 64);
    size_t done = 0;
    while (done < sz) {
        ssize_t r = read(fd, buf + done, sz - done);
        if (r <= 0) break;
        done += (size_t)r;
    }
    close(fd);
    memset(buf + done, 0, 64);
    if (out_len) *out_len = (uint32_t)done;
    return buf;
}

static bool ext_write_file(const char *path, const char *data, size_t len) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return false;
    size_t done = 0;
    while (done < len) {
        ssize_t w = write(fd, data + done, len - done);
        if (w <= 0) { close(fd); return false; }
        done += (size_t)w;
    }
    close(fd);
    return true;
}

static char *ext_exec_capture(const char *bin, char *const argv[], int *out_rc) {
    int pfd[2];
    if (pipe(pfd) != 0) return NULL;
    pid_t pid = fork();
    if (pid < 0) { close(pfd[0]); close(pfd[1]); return NULL; }
    if (pid == 0) {
        int dn = open("/dev/null", O_RDONLY);
        if (dn >= 0) { dup2(dn, STDIN_FILENO); close(dn); }
        dup2(pfd[1], STDOUT_FILENO);
        close(pfd[0]);
        close(pfd[1]);
        execv(bin, argv);
        _exit(127);
    }
    close(pfd[1]);
    size_t cap = 4096, len = 0;
    char *buf = (char *)malloc(cap);
    for (;;) {
        if (len + 1024 >= cap) { cap *= 2; buf = (char *)realloc(buf, cap); }
        ssize_t r = read(pfd[0], buf + len, cap - len - 1);
        if (r < 0) { if (errno == EINTR) continue; break; }
        if (r == 0) break;
        len += (size_t)r;
    }
    close(pfd[0]);
    buf[len] = '\0';
    int status = 0;
    waitpid(pid, &status, 0);
    if (out_rc) *out_rc = WIFEXITED(status) ? WEXITSTATUS(status) : 1;
    return buf;
}

void ext_derive_name(const char *src_path, const char *dsl_hint, char *out, size_t sz) {
    if (dsl_hint && dsl_hint[0]) { snprintf(out, sz, "%s", dsl_hint); return; }
    char copy[1024];
    snprintf(copy, sizeof(copy), "%s", src_path);
    char *base = strrchr(copy, '/');
    const char *fname = base ? base + 1 : copy;
    if (strcmp(fname, "ext.rama") == 0 && base && base > copy) {
        *base = '\0';
        char *parent = strrchr(copy, '/');
        const char *pnm = parent ? parent + 1 : copy;
        // If parent is a semver directory (e.g. `ext/json/0.1.0/ext.rama`), walk one level up!
        if (isdigit((unsigned char)pnm[0]) && parent && parent > copy) {
            *parent = '\0';
            char *gp = strrchr(copy, '/');
            snprintf(out, sz, "%s", gp ? gp + 1 : copy);
            return;
        }
        snprintf(out, sz, "%s", pnm);
        return;
    }
    snprintf(out, sz, "%s", fname);
    char *dot = strrchr(out, '.');
    if (dot) *dot = '\0';
}

void ext_init(ExtRegistry *reg) { memset(reg, 0, sizeof(*reg)); }
void ext_free(ExtRegistry *reg) { memset(reg, 0, sizeof(*reg)); }

static bool dsl_name_list_contains(const char *csv, const char *needle) {
    if (!csv || !csv[0] || !needle || !needle[0]) return false;
    size_t nl = strlen(needle);
    const char *p = csv;
    while (*p) {
        while (*p == ' ' || *p == ',') p++;
        const char *st = p;
        while (*p && *p != ',' && *p != ' ') p++;
        if ((size_t)(p - st) == nl && memcmp(st, needle, nl) == 0) return true;
    }
    return false;
}

// The text of an extension and of all files it imports, which decides whether a compiled extension is still current
typedef struct {
    const char *main_dir;
    char *text;
    size_t len, cap;
    char **seen;
    uint32_t n_seen;
} ExtSources;

static void sources_add(ExtSources *x, const char *s, size_t n) {
    if (x->len + n + 1 > x->cap) {
        x->cap = (x->len + n + 1) * 2;
        x->text = (char *)realloc(x->text, x->cap);
    }
    memcpy(x->text + x->len, s, n);
    x->text[x->len + n] = '\n';
    x->len += n + 1;
}

// Every word `use` counts, also one in a comment: a file too many does no harm, a missing one leaves old code in use
static void sources_add_file(ExtSources *x, const char *path) {
    for (uint32_t i = 0; i < x->n_seen; i++) if (strcmp(x->seen[i], path) == 0) return;
    x->seen = (char **)realloc(x->seen, (x->n_seen + 1) * sizeof(char *));
    x->seen[x->n_seen++] = strdup(path);
    uint32_t n = 0;
    char *src = ext_slurp_file(path, &n);
    if (!src) return;
    sources_add(x, path, strlen(path));
    sources_add(x, src, n);

    char dir[1024], dep[1024], ver[64];
    rama_dirname(path, dir, sizeof(dir));
    char spec[512];
    for (const char *p = src; (p = strstr(p, "use")) != NULL; p += 3) {
        bool is_word = (p == src || !(isalnum((unsigned char)p[-1]) || p[-1] == '_')) && (p[3] == ' ' || p[3] == '\t');
        if (!is_word) continue;
        const char *q = p + 3 + strspn(p + 3, " \t");
        size_t len = strcspn(q, " \t\r\n;");
        if (len >= sizeof(spec)) continue;
        snprintf(spec, sizeof(spec), "%.*s", (int)len, q);
        if (find_use(spec, dir, x->main_dir, dep, sizeof(dep), ver, sizeof(ver)) == USE_FOUND) sources_add_file(x, dep);
    }
    free(src);
}

bool ext_register_from_file(ExtRegistry *reg, const char *src_path, const char *main_dir, const char *dsl_hint,
                            const char *req_version, Diag *diag, const char *file, uint32_t line) {
    if (!src_path || !src_path[0]) return false;
    for (uint32_t i = 0; i < reg->count; i++) {
        if (strcmp(reg->exts[i].src_path, src_path) == 0) {
            if (req_version && req_version[0] && strcmp(reg->exts[i].version, req_version) != 0) {
                char msg[512];
                snprintf(msg, sizeof(msg), "extension '%s' has version '%s', requested '%s'",
                         src_path, reg->exts[i].version, req_version);
                diag_error(diag, file, line, "ext_version_mismatch", msg);
                return false;
            }
            return true;
        }
    }
    if (reg->count >= 32) {
        diag_error(diag, file, line, "ext_limit", "too many pure-Rama extensions loaded (max 32)");
        return false;
    }

    uint32_t slen = 0;
    char *esrc = ext_slurp_file(src_path, &slen);
    if (!esrc) {
        char msg[512];
        snprintf(msg, sizeof(msg), "cannot read extension source '%s'", src_path);
        diag_error(diag, file, line, "ext_load", msg);
        return false;
    }

    char edir[1024], prelude[1024], hex[65];
    rama_dirname(src_path, edir, sizeof(edir));
    ExtSources all = { .main_dir = main_dir };
    sources_add(&all, "rama-pure-ext-v3.2", 18);
    if (rama_find_std("std/prelude.rama", edir, main_dir, prelude, sizeof(prelude))) sources_add_file(&all, prelude);
    sources_add_file(&all, src_path);
    rama_sha256_hex((const uint8_t *)all.text, all.len, hex);
    for (uint32_t i = 0; i < all.n_seen; i++) free(all.seen[i]);
    free(all.seen);
    free(all.text);

    char cdir[1024];
    ext_cache_dir(cdir, sizeof(cdir));
    char bin_path[1100], meta_path[1100];
    snprintf(bin_path, sizeof(bin_path), "%s/%s.bin", cdir, hex);
    snprintf(meta_path, sizeof(meta_path), "%s/%s.meta", cdir, hex);

    PureExtEntry entry;
    memset(&entry, 0, sizeof(entry));
    snprintf(entry.src_path, sizeof(entry.src_path), "%s", src_path);
    snprintf(entry.bin_path, sizeof(entry.bin_path), "%s", bin_path);
    ext_derive_name(src_path, dsl_hint, entry.name, sizeof(entry.name));

    bool nocache = (getenv("RAMA_EXT_NOCACHE") != NULL);
    if (!nocache && access(bin_path, X_OK) == 0 && access(meta_path, R_OK) == 0) {
        uint32_t mlen = 0;
        char *meta = ext_slurp_file(meta_path, &mlen);
        if (meta) {
            char *p = meta;
            while (*p) {
                char *nl = strchr(p, '\n');
                if (nl) *nl = '\0';
                if (strncmp(p, "CHECK=", 6) == 0) entry.has_check = (p[6] == '1');
                else if (strncmp(p, "HAS_DSL=", 8) == 0) entry.has_dsl = (p[8] == '1');
                else if (strncmp(p, "DSL=", 4) == 0) snprintf(entry.dsl_name, sizeof(entry.dsl_name), "%s", p + 4);
                else if (strncmp(p, "VER=", 4) == 0) snprintf(entry.version, sizeof(entry.version), "%s", p + 4);
                if (!nl) break;
                p = nl + 1;
            }
            free(meta);
            free(esrc);
            if (req_version && req_version[0] && strcmp(entry.version, req_version) != 0) {
                char msg[512];
                snprintf(msg, sizeof(msg), "extension '%s' declares version '%s', requested '%s'",
                         src_path, entry.version[0] ? entry.version : "(none)", req_version);
                diag_error(diag, file, line, "ext_version_mismatch", msg);
                return false;
            }
            reg->exts[reg->count++] = entry;
            return true;
        }
    }

    // Cache miss: parse, verify proofs strictly (0 axioms, 0 holes), inspect comptime hooks, compile AOT!
    StrPool esp;
    strpool_init(&esp);
    Diag ediag = { 0, 16, false };
    TokenBuf etb;
    lex_init(&etb, esrc, slen, src_path);
    lex_all(&etb, &esp, &ediag);
    Ast east;
    ast_init(&east, &esp, src_path);
    uint32_t eroot = parse_program(&east, &etb, &ediag);

    if (!ediag.had_error) {
        resolve_imports(&east, eroot, esrc, main_dir, false, &ediag, NULL, NULL);
    }
    if (!ediag.had_error) modules_resolve(&east, eroot, &ediag);

    bool has_check = false, has_dsl = false, has_dsl_name = false, has_ver = false, has_main = false;
    uint32_t sym_check = strpool_intern_cstr(&esp, "ext_check");
    uint32_t sym_dsl = strpool_intern_cstr(&esp, "ext_dsl");
    uint32_t sym_dsl_name = strpool_intern_cstr(&esp, "ext_dsl_name");
    uint32_t sym_ver = strpool_intern_cstr(&esp, "ext_version");
    uint32_t sym_main = strpool_intern_cstr(&esp, "main");
    if (!ediag.had_error) {
        uint32_t n = east.nodes[eroot].kids_len;
        uint32_t off = east.nodes[eroot].kids_off;
        for (uint32_t i = 0; i < n; i++) {
            uint32_t nd = east.kids[off + i];
            if (east.nodes[nd].kind == ND_FN) {
                uint32_t nm = east.nodes[nd].sym;
                bool is_ct = (east.nodes[nd].flags & FN_FLAG_COMPTIME) != 0;
                if (nm == sym_check && is_ct) has_check = true;
                else if (nm == sym_dsl && is_ct) has_dsl = true;
                else if (nm == sym_dsl_name && is_ct) has_dsl_name = true;
                else if (nm == sym_ver && is_ct) has_ver = true;
                else if (nm == sym_main) has_main = true;
            }
        }
    }

    if (!ediag.had_error) sema_check_and_elaborate(&east, eroot, &ediag);
    ProofStats pstats;
    memset(&pstats, 0, sizeof(pstats));
    pstats.strict = true;
    if (!ediag.had_error) proof_check_program(&east, eroot, &pstats, &ediag);
    bool ext_ok = !ediag.had_error && pstats.axioms_count == 0 && pstats.holes_count == 0;
    ast_free(&east);
    lex_free(&etb);
    strpool_free(&esp);

    if (!ext_ok) {
        char msg[512];
        snprintf(msg, sizeof(msg),
                 "pure-Rama extension '%s' failed strict verification (axioms=%u, holes=%u)",
                 src_path, pstats.axioms_count, pstats.holes_count);
        diag_error(diag, file, line, "ext_proof_failed", msg);
        free(esrc);
        return false;
    }
    if (has_main) {
        char msg[512];
        snprintf(msg, sizeof(msg), "extension '%s' must not define 'fn main'", src_path);
        diag_error(diag, file, line, "ext_invalid", msg);
        free(esrc);
        return false;
    }

    size_t hcap = slen + 2048;
    char *harness = (char *)malloc(hcap);
    size_t hlen = 0;
    memcpy(harness, esrc, slen);
    hlen += slen;
    free(esrc);

    hlen += (size_t)snprintf(harness + hlen, hcap - hlen,
        "\nfn main(args: Vec<str>) -> i64 {\n"
        "    if args.len() < 1 { return 2 }\n"
        "    let cmd = args[0]\n");
    if (has_dsl_name) {
        hlen += (size_t)snprintf(harness + hlen, hcap - hlen,
            "    if str_eq(cmd, \"--dsl-name\") { print(ext_dsl_name()); return 0 }\n");
    }
    if (has_ver) {
        hlen += (size_t)snprintf(harness + hlen, hcap - hlen,
            "    if str_eq(cmd, \"--version\") { print(ext_version()); return 0 }\n");
    }
    if (has_check) {
        hlen += (size_t)snprintf(harness + hlen, hcap - hlen,
            "    if str_eq(cmd, \"--check\") && args.len() >= 2 {\n"
            "        let b = read_file(args[1])\n"
            "        if b == 0 { return 1 }\n"
            "        print(ext_check(bytes_to_str(b)))\n"
            "        return 0\n"
            "    }\n");
    }
    if (has_dsl) {
        hlen += (size_t)snprintf(harness + hlen, hcap - hlen,
            "    if str_eq(cmd, \"--dsl\") && args.len() >= 3 {\n"
            "        let b = read_file(args[2])\n"
            "        if b == 0 { return 1 }\n"
            "        print(ext_dsl(args[1], bytes_to_str(b)))\n"
            "        return 0\n"
            "    }\n");
    }
    hlen += (size_t)snprintf(harness + hlen, hcap - hlen, "    return 2\n}\n");

    char tmp_bin[1150];
    snprintf(tmp_bin, sizeof(tmp_bin), "%s.tmp.%d", bin_path, (int)getpid());
    CompileOpts copts;
    memset(&copts, 0, sizeof(copts));
    copts.input_path = src_path;
    copts.main_dir = main_dir;
    copts.output_path = tmp_bin;
    copts.opt_level = 2;
    copts.strict_proofs = true;
    copts.allow_unformatted = true;

    int dummy_rc = 0;
    bool built = rama_compile_source_buffer(harness, (uint32_t)hlen, src_path, &copts, &dummy_rc);
    free(harness);
    if (!built) {
        unlink(tmp_bin);
        char msg[512];
        snprintf(msg, sizeof(msg), "failed to compile pure-Rama extension '%s'", src_path);
        diag_error(diag, file, line, "ext_compile", msg);
        return false;
    }
    chmod(tmp_bin, 0755);
    if (rename(tmp_bin, bin_path) != 0) {
        unlink(tmp_bin);
        diag_error(diag, file, line, "ext_cache", "failed to install compiled extension binary");
        return false;
    }

    entry.has_check = has_check;
    entry.has_dsl = has_dsl;
    if (has_ver) {
        char *av[3] = { bin_path, (char *)"--version", NULL };
        int rc = 0;
        char *vs = ext_exec_capture(bin_path, av, &rc);
        if (!vs || rc != 0) {
            free(vs);
            diag_error(diag, file, line, "ext_hook_failed", "extension ext_version() hook failed");
            return false;
        }
        size_t vl = strlen(vs);
        while (vl > 0 && (vs[vl - 1] == '\n' || vs[vl - 1] == '\r')) vs[--vl] = '\0';
        for (size_t k = 0; k < vl; k++) {
            if (vs[k] == '\n' || vs[k] == '\r') { vs[k] = '\0'; break; }
        }
        snprintf(entry.version, sizeof(entry.version), "%s", vs);
        free(vs);
    }
    if (has_dsl) {
        if (has_dsl_name) {
            char *av[3] = { bin_path, (char *)"--dsl-name", NULL };
            int rc = 0;
            char *nm = ext_exec_capture(bin_path, av, &rc);
            if (!nm || rc != 0) {
                free(nm);
                diag_error(diag, file, line, "ext_hook_failed", "extension ext_dsl_name() hook failed");
                return false;
            }
            size_t nl = strlen(nm);
            while (nl > 0 && (nm[nl - 1] == '\n' || nm[nl - 1] == '\r')) nm[--nl] = '\0';
            for (size_t k = 0; k < nl; k++) {
                if (nm[k] == '\n' || nm[k] == '\r') { nm[k] = '\0'; break; }
            }
            snprintf(entry.dsl_name, sizeof(entry.dsl_name), "%s", nm);
            free(nm);
        }
        if (!entry.dsl_name[0]) snprintf(entry.dsl_name, sizeof(entry.dsl_name), "%s", entry.name);
    }

    char meta_buf[512];
    int mlen = snprintf(meta_buf, sizeof(meta_buf), "CHECK=%d\nHAS_DSL=%d\nDSL=%s\nVER=%s\nPROOFS=%u\n",
                        entry.has_check ? 1 : 0, entry.has_dsl ? 1 : 0,
                        entry.dsl_name, entry.version, pstats.theorems_checked);
    size_t mwrite = 0;
    if (mlen > 0) {
        mwrite = (size_t)mlen < sizeof(meta_buf) ? (size_t)mlen : (sizeof(meta_buf) - 1);
    }
    char tmp_meta[1150];
    snprintf(tmp_meta, sizeof(tmp_meta), "%s.tmp.%d", meta_path, (int)getpid());
    if (mwrite > 0 && ext_write_file(tmp_meta, meta_buf, mwrite)) rename(tmp_meta, meta_path);

    if (req_version && req_version[0] && strcmp(entry.version, req_version) != 0) {
        char msg[512];
        snprintf(msg, sizeof(msg), "extension '%s' declares version '%s', requested '%s'",
                 src_path, entry.version[0] ? entry.version : "(none)", req_version);
        diag_error(diag, file, line, "ext_version_mismatch", msg);
        return false;
    }

    reg->exts[reg->count++] = entry;
    return true;
}

static const PureExtEntry *ext_find_dsl(const ExtRegistry *reg, const char *dsl_name) {
    for (uint32_t i = 0; i < reg->count; i++) {
        if (reg->exts[i].has_dsl && dsl_name_list_contains(reg->exts[i].dsl_name, dsl_name)) {
            return &reg->exts[i];
        }
    }
    for (uint32_t i = 0; i < reg->count; i++) {
        if (reg->exts[i].has_dsl && strcmp(reg->exts[i].name, dsl_name) == 0) {
            return &reg->exts[i];
        }
    }
    return NULL;
}

static bool ext_handles(const PureExtEntry *ext, const char *dsl_name) {
    return ext->has_dsl && (dsl_name_list_contains(ext->dsl_name, dsl_name) || strcmp(ext->name, dsl_name) == 0);
}

// The extension for a block: the one behind the prefix of `m.name! { ... }`, or the only one that handles `name`.
// Reports an error and returns NULL when there is none.
static const PureExtEntry *ext_pick_dsl(const ExtRegistry *reg, Ast *ast, uint32_t nd, const char *fpath, Diag *diag) {
    const char *dsl_name = strpool_get(ast->sp, ast->nodes[nd].sym);
    uint32_t prefix = (uint32_t)ast->nodes[nd].ival, line = ast->nodes[nd].line;
    char msg[2400];
    if (prefix != 0) {
        const char *m = strpool_get(ast->sp, prefix);
        for (uint32_t i = 0; i < reg->n_prefixes; i++) {
            if (reg->prefixes[i].sym != prefix) continue;
            const PureExtEntry *ext = &reg->exts[reg->prefixes[i].ext];
            if (ext_handles(ext, dsl_name)) return ext;
            snprintf(msg, sizeof(msg), "extension `%s` has no block %s!", m, dsl_name);
            diag_error(diag, fpath, line, "unknown_dsl", msg);
            return NULL;
        }
        snprintf(msg, sizeof(msg), "no `use ext/... as %s` in this file", m);
        diag_error(diag, fpath, line, "unknown_prefix", msg);
        return NULL;
    }
    const PureExtEntry *ext = ext_find_dsl(reg, dsl_name);
    if (!ext) {
        snprintf(msg, sizeof(msg), "no loaded extension in '%s' handles DSL '%s!'", fpath, dsl_name);
        diag_error(diag, fpath, line, "unknown_dsl", msg);
        return NULL;
    }
    for (const PureExtEntry *e = ext + 1; e < reg->exts + reg->count; e++) {
        if (!ext_handles(e, dsl_name)) continue;
        snprintf(msg, sizeof(msg), "%s! is handled by %s and by %s; import them with `as` and write the prefix",
                 dsl_name, ext->src_path, e->src_path);
        diag_error(diag, fpath, line, "ambiguous", msg);
        return NULL;
    }
    return ext;
}

static char *ext_invoke_dsl(const PureExtEntry *ext, const char *dsl_name, const char *body,
                            Diag *diag, const char *file, uint32_t line) {
    char body_tmp[1024];
    ext_tmp_path(body_tmp, sizeof(body_tmp), "dsl");
    if (!ext_write_file(body_tmp, body, strlen(body))) {
        diag_error(diag, file, line, "dsl_io", "cannot write temporary DSL body");
        return NULL;
    }
    char *av[5] = { (char *)ext->bin_path, (char *)"--dsl", (char *)dsl_name, body_tmp, NULL };
    int rc = 0;
    char *out = ext_exec_capture(ext->bin_path, av, &rc);
    unlink(body_tmp);
    if (!out || rc != 0) {
        char msg[512];
        snprintf(msg, sizeof(msg), "DSL '%s' elaboration failed (exit=%d)", dsl_name, rc);
        diag_error(diag, file, line, "dsl_error", msg);
        free(out);
        return NULL;
    }
    if (strncmp(out, "ERR:", 4) == 0) {
        char *nl = strchr(out, '\n');
        if (nl) *nl = '\0';
        diag_error(diag, file, line, "dsl_error", out + 4);
        free(out);
        return NULL;
    }
    return out;
}

// Replaces a block such as `json! { .. }` in an expression by the code that its extension generates.
static void expand_block(ExtRegistry *reg, Ast *ast, uint32_t nd, const char *fpath, Diag *diag) {
    while (!diag->had_error && ast->nodes[nd].kind == ND_DSL_BLOCK && ast->nodes[nd].op == 1) {
        const char *dsl_name = strpool_get(ast->sp, ast->nodes[nd].sym);
        const char *body = strpool_get(ast->sp, ast->nodes[nd].sym2);
        uint32_t line = ast->nodes[nd].line;
        const PureExtEntry *ext = ext_pick_dsl(reg, ast, nd, fpath, diag);
        if (!ext) return;
        char *gen = ext_invoke_dsl(ext, dsl_name, body, diag, fpath, line);
        if (!gen) return;

        size_t glen = strlen(gen);
        char *wrapped = (char *)malloc(glen + 128);
        int wlen = snprintf(wrapped, glen + 128, "fn __rama_dsl_expr_wrap() {\n%s\n}\n", gen);
        free(gen);

        TokenBuf dtb;
        lex_init(&dtb, wrapped, (uint32_t)wlen, fpath);
        lex_all(&dtb, ast->sp, diag);
        if (!diag->had_error) {
            uint32_t first = ast->count;
            uint32_t droot = parse_program(ast, &dtb, diag);
            modules_mark_generated(ast->mods, ext->src_path, wrapped, first, ast->count);
            modules_mark_generated(ast->mods, ext->src_path, wrapped, nd, nd + 1);
            if (!diag->had_error && ast->nodes[droot].kids_len >= 1) {
                uint32_t fn_nd = ast->kids[ast->nodes[droot].kids_off];
                uint32_t blk = ast->nodes[fn_nd].a;
                if (ast->nodes[blk].kind == ND_BLOCK && ast->nodes[blk].kids_len == 1) {
                    uint32_t only = ast->kids[ast->nodes[blk].kids_off];
                    if (ast->nodes[only].kind == ND_EXPR_STMT) only = ast->nodes[only].a;
                    ast->nodes[nd] = ast->nodes[only];
                    ast->nodes[only].kind = ND_INT; // it has moved
                    ast->nodes[nd].line = line;
                } else {
                    ast->nodes[nd] = ast->nodes[blk];
                    ast->nodes[nd].line = line;
                }
            }
        }
        lex_free(&dtb);
        free(wrapped);
    }
}

static bool ext_run_checks_local(ExtRegistry *reg, const char *user_src, const char *filename, Diag *diag) {
    if (reg->count == 0 || !user_src) return true;
    bool any_check = false;
    for (uint32_t i = 0; i < reg->count; i++) if (reg->exts[i].has_check) { any_check = true; break; }
    if (!any_check) return true;

    char src_tmp[1024];
    ext_tmp_path(src_tmp, sizeof(src_tmp), "chk");
    if (!ext_write_file(src_tmp, user_src, strlen(user_src))) {
        diag_error(diag, filename, 1, "ext_io", "cannot write temp file for extension check");
        return false;
    }
    for (uint32_t i = 0; i < reg->count; i++) {
        if (!reg->exts[i].has_check) continue;
        char *av[4] = { reg->exts[i].bin_path, (char *)"--check", src_tmp, NULL };
        int rc = 0;
        char *out = ext_exec_capture(reg->exts[i].bin_path, av, &rc);
        if (!out || rc != 0) {
            char msg[256];
            snprintf(msg, sizeof(msg), "extension '%s' checker exited with status %d", reg->exts[i].name, rc);
            diag_error(diag, filename, 1, "ext_check_fail", msg);
            free(out);
            continue;
        }
        char *p = out;
        while (*p) {
            char *nl = strchr(p, '\n');
            if (nl) *nl = '\0';
            if (strncmp(p, "ERR:", 4) == 0) {
                char *c1 = strchr(p + 4, ':');
                char *c2 = c1 ? strchr(c1 + 1, ':') : NULL;
                if (c1 && c2) {
                    *c1 = '\0'; *c2 = '\0';
                    uint32_t ln = (uint32_t)atoi(p + 4);
                    if (ln == 0) ln = 1;
                    diag_error(diag, filename, ln, c1 + 1, c2 + 1);
                } else {
                    diag_error(diag, filename, 1, reg->exts[i].name, p + 4);
                }
            }
            if (!nl) break;
            p = nl + 1;
        }
        free(out);
    }
    unlink(src_tmp);
    return !diag->had_error;
}

// File-scoped extension processing: isolates versioned extensions to `froot` ONLY!
bool ext_process_file_ast(Ast *ast, uint32_t mod, uint32_t froot, const char *user_src, const char *filename, Diag *diag) {
    ExtRegistry reg;
    ext_init(&reg);

    uint32_t orig_n = ast->nodes[froot].kids_len;
    uint32_t orig_off = ast->nodes[froot].kids_off;
    uint32_t *orig = (uint32_t *)malloc((orig_n + 1) * sizeof(uint32_t));
    if (orig_n > 0) memcpy(orig, ast->kids + orig_off, orig_n * sizeof(uint32_t));

    // 1. Register this file's versioned extensions
    for (uint32_t i = 0; i < orig_n; i++) {
        uint32_t nd = orig[i];
        if (ast->nodes[nd].kind == ND_USE && ast->nodes[nd].op == 1) {
            const char *src_path = strpool_get(ast->sp, ast->nodes[nd].sym);
            const char *req_ver = ast->nodes[nd].d ? strpool_get(ast->sp, ast->nodes[nd].d) : NULL;
            if (!ext_register_from_file(&reg, src_path, ast->mods->main_dir, NULL, req_ver, diag, filename, ast->nodes[nd].line)) {
                free(orig);
                ext_free(&reg);
                return false;
            }
            for (uint32_t e = 0; ast->nodes[nd].sym2 != 0 && e < reg.count && reg.n_prefixes < 64; e++) {
                if (strcmp(reg.exts[e].src_path, src_path) != 0) continue;
                reg.prefixes[reg.n_prefixes].sym = ast->nodes[nd].sym2;
                reg.prefixes[reg.n_prefixes++].ext = e;
            }
        }
    }

    uint32_t generated = ast->count;
    // 2. Expand top-level `ND_DSL_BLOCK` (`op == 0`) and drop handled `ND_USE` nodes
    uint32_t cap = orig_n + 64, n_out = 0;
    uint32_t *out = (uint32_t *)malloc(cap * sizeof(uint32_t));
    for (uint32_t i = 0; i < orig_n; i++) {
        uint32_t nd = orig[i];
        if (ast->nodes[nd].kind == ND_USE) continue;
        if (ast->nodes[nd].kind == ND_DSL_BLOCK && ast->nodes[nd].op == 0) {
            const char *dsl_name = strpool_get(ast->sp, ast->nodes[nd].sym);
            const char *body = strpool_get(ast->sp, ast->nodes[nd].sym2);
            uint32_t line = ast->nodes[nd].line;
            const PureExtEntry *ext = ext_pick_dsl(&reg, ast, nd, filename, diag);
            if (!ext) { free(orig); free(out); ext_free(&reg); return false; }
            char *gen = ext_invoke_dsl(ext, dsl_name, body, diag, filename, line);
            if (!gen) { free(orig); free(out); ext_free(&reg); return false; }
            TokenBuf dtb;
            lex_init(&dtb, gen, (uint32_t)strlen(gen), filename);
            lex_all(&dtb, ast->sp, diag);
            if (!diag->had_error) {
                uint32_t first = ast->count;
                uint32_t droot = parse_program(ast, &dtb, diag);
                modules_mark_generated(ast->mods, ext->src_path, gen, first, ast->count);
                uint32_t dn = ast->nodes[droot].kids_len;
                uint32_t doff = ast->nodes[droot].kids_off;
                while (n_out + dn > cap) { cap *= 2; out = (uint32_t *)realloc(out, cap * sizeof(uint32_t)); }
                for (uint32_t j = 0; j < dn; j++) out[n_out++] = ast->kids[doff + j];
            }
            lex_free(&dtb);
            free(gen);
            if (diag->had_error) { free(orig); free(out); ext_free(&reg); return false; }
        } else {
            if (n_out >= cap) { cap *= 2; out = (uint32_t *)realloc(out, cap * sizeof(uint32_t)); }
            out[n_out++] = nd;
        }
    }
    ast_set_kids(ast, froot, out, n_out);
    free(orig);

    // 3. Expand the blocks in expressions, wherever they are, and then those in the code generated for them
    for (uint32_t i = ast->mods->list[mod].from; i < ast->mods->list[mod].to; i++) expand_block(&reg, ast, i, filename, diag);
    for (uint32_t i = generated; i < ast->count; i++) expand_block(&reg, ast, i, filename, diag);
    free(out);

    // 4. Run THIS file's `ext_check` hooks on THIS file's source
    if (!diag->had_error) {
        ext_run_checks_local(&reg, user_src, filename, diag);
    }
    ext_free(&reg);
    return !diag->had_error;
}

// =============================================================================
// First-Class Test & Fuzz Elaborator (`rama test`)
// =============================================================================

typedef struct {
    char *buf;
    size_t len;
    size_t cap;
} TestStrBuf;

static void tsb_append_n(TestStrBuf *b, const char *s, size_t n) {
    if (b->len + n + 1 > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 4096;
        while (nc < b->len + n + 1) nc *= 2;
        b->buf = (char *)realloc(b->buf, nc);
        b->cap = nc;
    }
    memcpy(b->buf + b->len, s, n);
    b->len += n;
    b->buf[b->len] = '\0';
}

static void tsb_append(TestStrBuf *b, const char *s) {
    tsb_append_n(b, s, strlen(s));
}

static void tsb_append_escaped(TestStrBuf *b, const char *s) {
    for (const char *p = s; p && *p; p++) {
        if (*p == '\\') tsb_append(b, "\\\\");
        else if (*p == '"') tsb_append(b, "\\\"");
        else if (*p == '\n') tsb_append(b, "\\n");
        else if (*p == '\r') tsb_append(b, "\\r");
        else if (*p == '\t') tsb_append(b, "\\t");
        else tsb_append_n(b, p, 1);
    }
}

static void tsb_fmt(TestStrBuf *b, const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n <= 0) { va_end(ap2); return; }
    char *tmp = (char *)malloc((size_t)n + 1);
    vsnprintf(tmp, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    tsb_append_n(b, tmp, (size_t)n);
    free(tmp);
}

static void append_parsed_buffer_to_root(Ast *ast, uint32_t root, const char *src, uint32_t src_len,
                                         const char *label, Diag *diag) {
    TokenBuf tb;
    lex_init(&tb, src, src_len, label);
    lex_all(&tb, ast->sp, diag);
    if (diag->had_error) { lex_free(&tb); return; }
    uint32_t sub_root = parse_program(ast, &tb, diag);
    lex_free(&tb);
    if (diag->had_error) return;
    uint32_t old_off = ast->nodes[root].kids_off;
    uint32_t old_len = ast->nodes[root].kids_len;
    uint32_t add_off = ast->nodes[sub_root].kids_off;
    uint32_t add_len = ast->nodes[sub_root].kids_len;
    uint32_t *comb = (uint32_t *)malloc((old_len + add_len) * sizeof(uint32_t));
    memcpy(comb, ast->kids + old_off, old_len * sizeof(uint32_t));
    memcpy(comb + old_len, ast->kids + add_off, add_len * sizeof(uint32_t));
    ast_set_kids(ast, root, comb, old_len + add_len);
    free(comb);
}

typedef struct {
    bool is_fuzz;
    char *name;
    char fn_name[128];
    uint32_t param_count;
    uint32_t *param_tys; // 0=i64, 1=bool, 2=str
} ElabTestItem;

static void free_elab_test_items(ElabTestItem *items, uint32_t count) {
    for (uint32_t i = 0; i < count; i++) {
        free(items[i].name);
        free(items[i].param_tys);
    }
    free(items);
}

static void emit_fuzz_probe_fn(TestStrBuf *sb, uint32_t idx, const ElabTestItem *it) {
    tsb_fmt(sb, "trusted fn __rama_fprobe_%u(", idx);
    for (uint32_t p = 0; p < it->param_count; p++) {
        const char *ts = (it->param_tys[p] == 1) ? "bool" : (it->param_tys[p] == 2) ? "str" : "i64";
        tsb_fmt(sb, "p%u: %s, ", p, ts);
    }
    tsb_append(sb, "quiet: i64) -> i64 {\n    let pid = syscall0(57)\n    if pid == 0 {\n"
                   "        __rama_test_reset_mocks()\n        if quiet != 0 { __rama_test_silence_stderr() }\n        ");
    tsb_fmt(sb, "%s(", it->fn_name);
    for (uint32_t p = 0; p < it->param_count; p++) tsb_fmt(sb, "%sp%u", p ? ", " : "", p);
    tsb_append(sb, ")\n        syscall1(231, 0)\n    }\n    return __rama_test_wait_status(pid)\n}\n");
}

static void emit_unit_test_block(TestStrBuf *sb, const ElabTestItem *it) {
    tsb_append(sb, "            let pid = syscall0(57)\n            if pid == 0 {\n"
                   "                __rama_test_reset_mocks()\n                ");
    tsb_fmt(sb, "%s()\n                syscall1(231, 0)\n            }\n"
                "            let ws = __rama_test_wait_status(pid)\n"
                "            if ws == 0 {\n                passed += 1\n"
                "                if is_json == 0 { println(f\"  [PASS] {tname}\") }\n"
                "                else { if jcnt > 0 { bytes_push_str(jbuf, \",\") }; bytes_push_str(jbuf, \"{\\\"name\\\":\\\"\"); bytes_push_str(jbuf, __rama_json_escape(tname)); bytes_push_str(jbuf, \"\\\",\\\"status\\\":\\\"pass\\\"}\"); jcnt += 1 }\n"
                "            } else {\n                failed += 1\n"
                "                let lbl = __rama_test_status_label(ws)\n"
                "                if is_json == 0 { println(f\"  [FAIL] {tname} ({lbl})\") }\n"
                "                else { if jcnt > 0 { bytes_push_str(jbuf, \",\") }; bytes_push_str(jbuf, \"{\\\"name\\\":\\\"\"); bytes_push_str(jbuf, __rama_json_escape(tname)); bytes_push_str(jbuf, \"\\\",\\\"status\\\":\\\"fail\\\",\\\"reason\\\":\\\"\"); bytes_push_str(jbuf, __rama_json_escape(lbl)); bytes_push_str(jbuf, \"\\\"}\"); jcnt += 1 }\n"
                "            }\n", it->fn_name);
}

static void emit_fuzz_shrink_param(TestStrBuf *sb, uint32_t idx, const ElabTestItem *it, uint32_t p) {
    if (it->param_tys[p] == 0) {
        tsb_fmt(sb, "                if s%u != 0 && __rama_fprobe_%u(", p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "0, "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 {\n                    s%u = 0\n                } else if s%u != 0 {\n"
                    "                    mut lo = 0\n                    mut hi = s%u\n                    mut sh%u = 0\n"
                    "                    while sh%u < 64 {\n                        let mid = lo + (hi - lo) / 2\n"
                    "                        if mid == lo || mid == hi { break }\n                        if __rama_fprobe_%u(",
                p, p, p, p, p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "mid, "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 { hi = mid } else { lo = mid }\n                        sh%u += 1\n                    }\n"
                    "                    s%u = hi\n                }\n", p, p);
    } else if (it->param_tys[p] == 1) {
        tsb_fmt(sb, "                if s%u && __rama_fprobe_%u(", p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "false, "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 { s%u = false }\n", p);
    } else {
        tsb_fmt(sb, "                if str_len(s%u) > 0 && __rama_fprobe_%u(", p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "\"\", "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 { s%u = \"\" }\n                mut sh%u = 0\n                while sh%u < 24 && str_len(s%u) > 1 {\n"
                    "                    let slen = str_len(s%u)\n                    let c1 = __rama_utf8_safe_prefix(s%u, slen / 2)\n"
                    "                    let c1n = str_len(c1)\n                    let c2 = str_slice(s%u, c1n, slen - c1n)\n"
                    "                    let c3 = __rama_utf8_safe_prefix(s%u, slen - 1)\n                    if str_len(c1) < slen && __rama_fprobe_%u(",
                p, p, p, p, p, p, p, p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "c1, "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 { s%u = c1 } else if str_len(c2) < slen && __rama_fprobe_%u(", p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "c2, "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 { s%u = c2 } else if str_len(c3) < slen && __rama_fprobe_%u(", p, idx);
        for (uint32_t q = 0; q < it->param_count; q++) {
            if (q == p) tsb_append(sb, "c3, "); else tsb_fmt(sb, "s%u, ", q);
        }
        tsb_fmt(sb, "1) != 0 { s%u = c3 } else { break }\n                    sh%u += 1\n                }\n", p, p);
    }
}

static void emit_fuzz_test_block(TestStrBuf *sb, uint32_t idx, const ElabTestItem *it, const char *filename) {
    tsb_append(sb, "            store64(shm, 0, 0)\n            let pid = syscall0(57)\n            if pid == 0 {\n"
                   "                __rama_test_silence_stderr()\n"
                   "                mut fk = 0\n                while fk < fruns {\n"
                   "                    store64(shm, 0, fk)\n                    __rama_test_reset_mocks()\n"
                   "                    store64(st, 0, __rama_fuzz_seed_state(seed, fk))\n");
    for (uint32_t p = 0; p < it->param_count; p++) {
        const char *gfn = (it->param_tys[p] == 1) ? "__rama_fuzz_bool" : (it->param_tys[p] == 2) ? "__rama_fuzz_str" : "__rama_fuzz_i64";
        tsb_fmt(sb, "                    let a%u = %s(st, fk, %u)\n", p, gfn, p);
    }
    tsb_fmt(sb, "                    %s(", it->fn_name);
    for (uint32_t p = 0; p < it->param_count; p++) tsb_fmt(sb, "%sa%u", p ? ", " : "", p);
    tsb_append(sb, ")\n                    fk += 1\n                }\n                syscall1(231, 0)\n            }\n"
                   "            let ws = __rama_test_wait_status(pid)\n"
                   "            if ws == 0 {\n                passed += 1\n"
                   "                if is_json == 0 { println(f\"  [PASS] fuzz \\\"{tname}\\\" ({fruns} runs, seed={seed})\") }\n"
                   "                else { if jcnt > 0 { bytes_push_str(jbuf, \",\") }; bytes_push_str(jbuf, \"{\\\"name\\\":\\\"\"); bytes_push_str(jbuf, __rama_json_escape(tname)); bytes_push_str(jbuf, \"\\\",\\\"kind\\\":\\\"fuzz\\\",\\\"status\\\":\\\"pass\\\",\\\"runs\\\":\"); bytes_push_str(jbuf, int_to_str(fruns)); bytes_push_str(jbuf, \",\\\"seed\\\":\"); bytes_push_str(jbuf, int_to_str(seed)); bytes_push_str(jbuf, \"}\"); jcnt += 1 }\n"
                   "            } else {\n                failed += 1\n"
                   "                let fail_k = load64(shm, 0)\n"
                   "                store64(st, 0, __rama_fuzz_seed_state(seed, fail_k))\n");
    for (uint32_t p = 0; p < it->param_count; p++) {
        const char *gfn = (it->param_tys[p] == 1) ? "__rama_fuzz_bool" : (it->param_tys[p] == 2) ? "__rama_fuzz_str" : "__rama_fuzz_i64";
        tsb_fmt(sb, "                mut s%u = %s(st, fail_k, %u)\n", p, gfn, p);
    }
    for (uint32_t p = 0; p < it->param_count; p++) emit_fuzz_shrink_param(sb, idx, it, p);
    tsb_append(sb, "                let abuf = bytes_new(128)\n");
    for (uint32_t p = 0; p < it->param_count; p++) {
        if (p > 0) tsb_append(sb, "                bytes_push_str(abuf, \", \")\n");
        if (it->param_tys[p] == 1) tsb_fmt(sb, "                bytes_push_str(abuf, if s%u { \"true\" } else { \"false\" })\n", p);
        else if (it->param_tys[p] == 2) tsb_fmt(sb, "                bytes_push_str(abuf, \"\\\"\"); bytes_push_str(abuf, str_escape_rama(s%u)); bytes_push_str(abuf, \"\\\"\")\n", p);
        else tsb_fmt(sb, "                bytes_push_str(abuf, int_to_str(s%u))\n", p);
    }
    tsb_append(sb, "                let astr = bytes_to_str(abuf)\n");
    tsb_fmt(sb, "                if is_json == 0 {\n                    __rama_fprobe_%u(", idx);
    for (uint32_t p = 0; p < it->param_count; p++) tsb_fmt(sb, "s%u, ", p);
    tsb_append(sb, "0)\n                    println(f\"  [FAIL] fuzz \\\"{tname}\\\" (seed={seed}, iter={fail_k}, shrunk=({astr}))\")\n"
                   "                    let rbuf = bytes_new(128)\n"
                   "                    bytes_push_str(rbuf, \"    replay: rama test \\\"\")\n"
                   "                    bytes_push_str(rbuf, \"");
    tsb_append_escaped(sb, filename ? filename : "");
    tsb_append(sb, "\")\n                    bytes_push_str(rbuf, \"\\\" --seed \")\n"
                   "                    bytes_push_str(rbuf, int_to_str(seed))\n"
                   "                    bytes_push_str(rbuf, \" --filter \\\"\")\n"
                   "                    bytes_push_str(rbuf, str_escape_rama(tname))\n"
                   "                    bytes_push_str(rbuf, \"\\\"\")\n"
                   "                    println(bytes_to_str(rbuf))\n"
                   "                } else {\n                    if jcnt > 0 { bytes_push_str(jbuf, \",\") }\n"
                   "                    bytes_push_str(jbuf, \"{\\\"name\\\":\\\"\"); bytes_push_str(jbuf, __rama_json_escape(tname))\n"
                   "                    bytes_push_str(jbuf, \"\\\",\\\"kind\\\":\\\"fuzz\\\",\\\"status\\\":\\\"fail\\\",\\\"seed\\\":\"); bytes_push_str(jbuf, int_to_str(seed))\n"
                   "                    bytes_push_str(jbuf, \",\\\"iter\\\":\"); bytes_push_str(jbuf, int_to_str(fail_k))\n"
                   "                    bytes_push_str(jbuf, \",\\\"shrunk\\\":\\\"\"); bytes_push_str(jbuf, __rama_json_escape(astr)); bytes_push_str(jbuf, \"\\\"}\")\n"
                   "                    jcnt += 1\n                }\n            }\n");
}

// Does `nd` come from a file that the tested one imports? Its tests run when that file is tested.
static bool is_imported(const Ast *ast, uint32_t nd) {
    for (uint32_t i = 0; i < ast->mods->count; i++) {
        const Module *m = &ast->mods->list[i];
        if (i != ast->mods->main && nd >= m->from && nd < m->to) return true;
    }
    return false;
}

static bool rama_elaborate_tests(Ast *ast, uint32_t root, const char *base_dir,
                                 const CompileOpts *opts, Diag *diag) {
    char rt_path[1024];
    if (!rama_find_std("std/test_rt.rama", base_dir, base_dir, rt_path, sizeof(rt_path))) {
        diag_error(diag, ast->filename, 1, "missing_test_rt", "cannot find std/test_rt.rama");
        return false;
    }
    FILE *rf = fopen(rt_path, "rb");
    if (!rf) {
        diag_error(diag, ast->filename, 1, "missing_test_rt", "cannot open std/test_rt.rama");
        return false;
    }
    fseek(rf, 0, SEEK_END);
    long rlen = ftell(rf);
    fseek(rf, 0, SEEK_SET);
    char *rsrc = (char *)malloc((size_t)rlen + 1);
    size_t rrd = fread(rsrc, 1, (size_t)rlen, rf);
    rsrc[rrd] = '\0';
    fclose(rf);
    append_parsed_buffer_to_root(ast, root, rsrc, (uint32_t)rrd, rt_path, diag);
    free(rsrc);
    if (diag->had_error) return false;

    uint32_t sym_main = strpool_intern_cstr(ast->sp, "main");
    uint32_t sym_umain = strpool_intern_cstr(ast->sp, "__rama_user_main");
    uint32_t sym_i64 = strpool_intern_cstr(ast->sp, "i64");
    uint32_t sym_bool = strpool_intern_cstr(ast->sp, "bool");
    uint32_t sym_str = strpool_intern_cstr(ast->sp, "str");

    uint32_t off = ast->nodes[root].kids_off;
    uint32_t len = ast->nodes[root].kids_len;
    uint32_t *orig_kids = (uint32_t *)malloc((len ? len : 1) * sizeof(uint32_t));
    if (len) memcpy(orig_kids, ast->kids + off, len * sizeof(uint32_t));

    uint32_t *kept = (uint32_t *)malloc((len ? len : 1) * sizeof(uint32_t));
    uint32_t n_kept = 0;
    uint32_t *extra = NULL;
    uint32_t n_extra = 0, extra_cap = 0;
    ElabTestItem *titems = NULL;
    uint32_t n_titems = 0, titems_cap = 0;

    uint32_t t_idx = 0, f_idx = 0;
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = orig_kids[i];
        Node n = ast->nodes[nd];
        if (n.kind == ND_FN && n.sym == sym_main) {
            ast->nodes[nd].sym = sym_umain;
            kept[n_kept++] = nd;
            continue;
        }
        if (n.kind != ND_TEST && n.kind != ND_FUZZ) {
            kept[n_kept++] = nd;
            continue;
        }
        if (is_imported(ast, nd)) continue;
        if (n.kind == ND_TEST) {
            const char *tname = strpool_get(ast->sp, n.sym);
            if (n.b == 0) {
                char fnm[128];
                snprintf(fnm, sizeof(fnm), "__rama_t_%u", t_idx);
                uint32_t fnd = ast_new(ast, ND_FN, n.line);
                ast->nodes[fnd].sym = strpool_intern_cstr(ast->sp, fnm);
                ast->nodes[fnd].sym2 = sym_i64;
                ast->nodes[fnd].a = n.a;
                if (n_extra >= extra_cap) { extra_cap = extra_cap ? extra_cap * 2 : 32; extra = (uint32_t *)realloc(extra, extra_cap * sizeof(uint32_t)); }
                extra[n_extra++] = fnd;

                if (n_titems >= titems_cap) { titems_cap = titems_cap ? titems_cap * 2 : 32; titems = (ElabTestItem *)realloc(titems, titems_cap * sizeof(ElabTestItem)); }
                ElabTestItem *it = &titems[n_titems++];
                memset(it, 0, sizeof(*it));
                it->name = strdup(tname);
                snprintf(it->fn_name, sizeof(it->fn_name), "%s", fnm);
            } else {
                char pfnm[128];
                snprintf(pfnm, sizeof(pfnm), "__rama_tp_%u", t_idx);
                uint32_t pfsym = strpool_intern_cstr(ast->sp, pfnm);
                Node pl = ast->nodes[n.b];
                uint32_t *pkids = (uint32_t *)malloc((pl.kids_len ? pl.kids_len : 1) * sizeof(uint32_t));
                if (pl.kids_len) memcpy(pkids, ast->kids + pl.kids_off, pl.kids_len * sizeof(uint32_t));
                uint32_t pfnd = ast_new(ast, ND_FN, n.line);
                ast->nodes[pfnd].sym = pfsym;
                ast->nodes[pfnd].sym2 = sym_i64;
                ast->nodes[pfnd].a = n.a;
                if (pl.kids_len) ast_set_kids(ast, pfnd, pkids, pl.kids_len);
                free(pkids);
                if (n_extra >= extra_cap) { extra_cap = extra_cap ? extra_cap * 2 : 32; extra = (uint32_t *)realloc(extra, extra_cap * sizeof(uint32_t)); }
                extra[n_extra++] = pfnd;

                for (uint32_t r = 0; r < n.kids_len; r++) {
                    uint32_t rnd = ast->kids[n.kids_off + r];
                    Node rn = ast->nodes[rnd];
                    if (rn.kids_len != pl.kids_len) {
                        diag_error(diag, ast->filename, rn.line, "test_row_arity",
                                   "parameterized test row has wrong number of arguments");
                    }
                    uint32_t *rkids = (uint32_t *)malloc((rn.kids_len ? rn.kids_len : 1) * sizeof(uint32_t));
                    if (rn.kids_len) memcpy(rkids, ast->kids + rn.kids_off, rn.kids_len * sizeof(uint32_t));
                    uint32_t call_nd = ast_new(ast, ND_CALL, rn.line);
                    ast->nodes[call_nd].sym = pfsym;
                    if (rn.kids_len) ast_set_kids(ast, call_nd, rkids, rn.kids_len);
                    free(rkids);
                    uint32_t st_nd = ast_new(ast, ND_EXPR_STMT, rn.line);
                    ast->nodes[st_nd].a = call_nd;
                    uint32_t blk_nd = ast_new(ast, ND_BLOCK, rn.line);
                    ast_set_kids(ast, blk_nd, &st_nd, 1);
                    char rfnm[128];
                    snprintf(rfnm, sizeof(rfnm), "__rama_t_%u_r%u", t_idx, r);
                    uint32_t rfnd = ast_new(ast, ND_FN, rn.line);
                    ast->nodes[rfnd].sym = strpool_intern_cstr(ast->sp, rfnm);
                    ast->nodes[rfnd].sym2 = sym_i64;
                    ast->nodes[rfnd].a = blk_nd;
                    if (n_extra >= extra_cap) { extra_cap = extra_cap ? extra_cap * 2 : 32; extra = (uint32_t *)realloc(extra, extra_cap * sizeof(uint32_t)); }
                    extra[n_extra++] = rfnd;

                    if (n_titems >= titems_cap) { titems_cap = titems_cap ? titems_cap * 2 : 32; titems = (ElabTestItem *)realloc(titems, titems_cap * sizeof(ElabTestItem)); }
                    ElabTestItem *it = &titems[n_titems++];
                    memset(it, 0, sizeof(*it));
                    size_t nlen = strlen(tname) + 32;
                    it->name = (char *)malloc(nlen);
                    snprintf(it->name, nlen, "%s[%u]", tname, r);
                    snprintf(it->fn_name, sizeof(it->fn_name), "%s", rfnm);
                }
            }
            t_idx++;
        } else {
            const char *fname = strpool_get(ast->sp, n.sym);
            char fnm[128];
            snprintf(fnm, sizeof(fnm), "__rama_f_%u", f_idx);
            Node pl = ast->nodes[n.b];
            uint32_t np = pl.kids_len;
            uint32_t *pkids = (uint32_t *)malloc((np ? np : 1) * sizeof(uint32_t));
            uint32_t *ptys = (uint32_t *)malloc((np ? np : 1) * sizeof(uint32_t));
            for (uint32_t p = 0; p < np; p++) {
                pkids[p] = ast->kids[pl.kids_off + p];
                uint32_t ts = ast->nodes[pkids[p]].sym2;
                if (ts == sym_bool) ptys[p] = 1;
                else if (ts == sym_str) ptys[p] = 2;
                else if (ts == 0 || ts == sym_i64) ptys[p] = 0;
                else {
                    diag_error(diag, ast->filename, n.line, "unsupported_fuzz_type",
                               "fuzz parameters support i64, bool, and str");
                    free(pkids); free(ptys); free(orig_kids); free(kept); free(extra);
                    free_elab_test_items(titems, n_titems);
                    return false;
                }
            }
            uint32_t fnd = ast_new(ast, ND_FN, n.line);
            ast->nodes[fnd].sym = strpool_intern_cstr(ast->sp, fnm);
            ast->nodes[fnd].sym2 = sym_i64;
            ast->nodes[fnd].a = n.a;
            if (np) ast_set_kids(ast, fnd, pkids, np);
            free(pkids);
            if (n_extra >= extra_cap) { extra_cap = extra_cap ? extra_cap * 2 : 32; extra = (uint32_t *)realloc(extra, extra_cap * sizeof(uint32_t)); }
            extra[n_extra++] = fnd;

            if (n_titems >= titems_cap) { titems_cap = titems_cap ? titems_cap * 2 : 32; titems = (ElabTestItem *)realloc(titems, titems_cap * sizeof(ElabTestItem)); }
            ElabTestItem *it = &titems[n_titems++];
            memset(it, 0, sizeof(*it));
            it->is_fuzz = true;
            it->name = strdup(fname);
            snprintf(it->fn_name, sizeof(it->fn_name), "%s", fnm);
            it->param_count = np;
            it->param_tys = ptys;
            f_idx++;
        }
    }
    free(orig_kids);
    if (diag->had_error) {
        free(kept); free(extra); free_elab_test_items(titems, n_titems);
        return false;
    }

    uint32_t *comb = (uint32_t *)malloc(((n_kept + n_extra) ? (n_kept + n_extra) : 1) * sizeof(uint32_t));
    if (n_kept) memcpy(comb, kept, n_kept * sizeof(uint32_t));
    if (n_extra) memcpy(comb + n_kept, extra, n_extra * sizeof(uint32_t));
    ast_set_kids(ast, root, comb, n_kept + n_extra);
    free(comb);
    free(kept);
    free(extra);

    TestStrBuf sb = {0};
    int64_t seed = opts->has_test_seed ? opts->test_seed : 1337;
    int64_t fruns = opts->has_fuzz_runs ? opts->fuzz_runs : 1000;
    const char *flt = opts->test_filter ? opts->test_filter : "";

    for (uint32_t i = 0; i < n_titems; i++) {
        if (titems[i].is_fuzz) emit_fuzz_probe_fn(&sb, i, &titems[i]);
    }

    tsb_append(&sb, "trusted fn main() -> i64 {\n");
    tsb_append(&sb, "    let flt = \""); tsb_append_escaped(&sb, flt); tsb_append(&sb, "\"\n");
    if (seed == INT64_MIN) tsb_append(&sb, "    let seed = (0 - 9223372036854775807) - 1\n");
    else tsb_fmt(&sb, "    let seed = %lld\n", (long long)seed);
    tsb_fmt(&sb, "    let fruns = %lld\n    let is_json = %d\n    let is_list = %d\n",
            (long long)fruns, opts->test_json ? 1 : 0, opts->test_list ? 1 : 0);
    tsb_append(&sb, "    let shm = __rama_test_shm_new()\n"
                    "    if shm == 0 { eprintln(\"error: test runner mmap failed\"); return 1 }\n"
                    "    let st = alloc(8)\n"
                    "    let jbuf = bytes_new(512)\n    mut jcnt = 0\n"
                    "    mut passed = 0\n    mut failed = 0\n    mut skipped = 0\n");

    for (uint32_t i = 0; i < n_titems; i++) {
        ElabTestItem *it = &titems[i];
        tsb_append(&sb, "    {\n        let tname = \"");
        tsb_append_escaped(&sb, it->name);
        tsb_append(&sb, "\"\n        if str_len(flt) > 0 && !str_contains(tname, flt) {\n            skipped += 1\n"
                        "        } else if is_list != 0 {\n            println(tname)\n        } else {\n");
        if (!it->is_fuzz) emit_unit_test_block(&sb, it);
        else emit_fuzz_test_block(&sb, i, it, ast->filename);
        tsb_append(&sb, "        }\n    }\n");
    }

    tsb_append(&sb, "    __rama_test_shm_free(shm)\n"
                    "    if is_list == 0 {\n        if is_json != 0 {\n"
                    "            let out = bytes_new(512)\n"
                    "            bytes_push_str(out, \"{\\\"passed\\\":\"); bytes_push_str(out, int_to_str(passed))\n"
                    "            bytes_push_str(out, \",\\\"failed\\\":\"); bytes_push_str(out, int_to_str(failed))\n"
                    "            bytes_push_str(out, \",\\\"skipped\\\":\"); bytes_push_str(out, int_to_str(skipped))\n"
                    "            bytes_push_str(out, \",\\\"tests\\\":[\"); bytes_push_bytes(out, jbuf); bytes_push_str(out, \"]}\")\n"
                    "            println(bytes_to_str(out))\n"
                    "        } else {\n"
                    "            println(f\"rama test: {passed} passed, {failed} failed, {skipped} skipped\")\n"
                    "        }\n    }\n"
                    "    return if failed == 0 { 0 } else { 1 }\n}\n");

    free_elab_test_items(titems, n_titems);
    append_parsed_buffer_to_root(ast, root, sb.buf, (uint32_t)sb.len, "<test-harness>", diag);
    free(sb.buf);
    return !diag->had_error;
}

// =============================================================================
// Shared Compile Pipeline (used by main.c and ext.c)
// =============================================================================

bool rama_compile_source_buffer(const char *src, uint32_t src_len, const char *filename,
                                const CompileOpts *opts, int *out_exit) {
    if (out_exit) *out_exit = 0;
    uint64_t t_total = rama_now_ns();
    CompileStats cs;
    memset(&cs, 0, sizeof(cs));

    StrPool sp;
    strpool_init(&sp);
    Diag diag = { 0, 32, false };

    if (!opts->allow_unformatted && !opts->jit_run && !opts->prove_only) {
        rama_check_formatted(src, src_len, filename, &diag);
        if (diag.had_error) {
            strpool_free(&sp);
            if (out_exit) *out_exit = 1;
            return false;
        }
    }

    uint64_t t0 = rama_now_ns();
    TokenBuf tb;
    lex_init(&tb, src, src_len, filename);
    lex_all(&tb, &sp, &diag);
    cs.lex_ns = rama_now_ns() - t0;
    cs.tokens = tb.count;
    cs.lines = tb.count ? tb.line[tb.count - 1] : 0;

    t0 = rama_now_ns();
    Ast ast;
    ast_init(&ast, &sp, filename);
    uint32_t root = parse_program(&ast, &tb, &diag);

    char path_copy[1024];
    snprintf(path_copy, sizeof(path_copy), "%s", filename ? filename : ".");
    const char *base_dir = opts->main_dir ? opts->main_dir : dirname(path_copy);
    if (!diag.had_error) {
        resolve_imports(&ast, root, src, base_dir, opts->no_prelude, &diag, &cs.lines, &cs.tokens);
    }
    if (!diag.had_error) modules_resolve(&ast, root, &diag);
    if (!diag.had_error && opts->test_mode) {
        rama_elaborate_tests(&ast, root, base_dir, opts, &diag);
    }
    cs.parse_ns = rama_now_ns() - t0;

    t0 = rama_now_ns();
    if (!diag.had_error) sema_check_and_elaborate(&ast, root, &diag);
    cs.sema_ns = rama_now_ns() - t0;

    ProofStats pstats;
    memset(&pstats, 0, sizeof(pstats));
    pstats.strict = opts->strict_proofs;
    pstats.emit_cert_path = opts->emit_cert_path;
    t0 = rama_now_ns();
    if (!diag.had_error) proof_check_program(&ast, root, &pstats, &diag);
    cs.proof_ns = rama_now_ns() - t0;

    bool ok = !diag.had_error;
    int exit_code = ok ? 0 : 1;
    if (ok && opts->prove_only) {
        printf("rama prove: %u theorem(s) proved, %u axiom(s), %u hole(s)\n",
               pstats.theorems_checked, pstats.axioms_count, pstats.holes_count);
    } else if (ok && !opts->check_only) {
        if (opts->target && strcmp(opts->target, "x86_64-linux") != 0) {
            if (!codegen_emit_target(&ast, root, opts, &diag)) { ok = false; exit_code = 1; }
        } else {
            IncCache cache;
            if (opts->incremental && !opts->jit_run && opts->cache_path) cache_load(&cache, opts->cache_path);
            else memset(&cache, 0, sizeof(cache));
            int jit_rc = 0;
            if (!codegen_compile_and_emit(&ast, root, opts, &cache, &cs, &diag, &jit_rc)) {
                ok = false; exit_code = 1;
            } else if (opts->jit_run) {
                exit_code = jit_rc;
            }
            cache_free(&cache);
        }
    }

    cs.total_ns = rama_now_ns() - t_total;
    if (opts->stats) {
        double ms = (double)cs.total_ns / 1e6;
        double loc_s = (cs.total_ns > 0) ? ((double)cs.lines * 1e9 / (double)cs.total_ns) : 0.0;
        fprintf(stderr,
                "[rama stats] lines=%u tokens=%u fns=%u (cached=%u recompiled=%u patched=%d) "
                "proofs=%u | lex=%.2fms parse+ext=%.2fms sema=%.2fms proof=%.2fms codegen=%.2fms emit=%.2fms "
                "total=%.2fms (%.0f LOC/s)\n",
                cs.lines, cs.tokens, cs.fns_total, cs.fns_cached, cs.fns_recompiled,
                cs.patched_in_place ? 1 : 0, pstats.theorems_checked,
                (double)cs.lex_ns / 1e6, (double)cs.parse_ns / 1e6,
                (double)cs.sema_ns / 1e6, (double)cs.proof_ns / 1e6,
                (double)cs.codegen_ns / 1e6, (double)cs.emit_ns / 1e6, ms, loc_s);
    }

    ast_free(&ast);
    lex_free(&tb);
    strpool_free(&sp);
    if (out_exit) *out_exit = exit_code;
    return ok;
}
