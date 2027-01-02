// Modules: decides which definition every name in a program means. This is the same pass as `stage1/modules.rama`,
// which explains it; keep the two in step.

#include "rama.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

enum { DEF_FN = 1, DEF_CONST = 2, DEF_TYPE = 4, DEF_VARIANT = 8, DEF_ANY = 15 };
enum { DEF_NONE = -1, DEF_TWICE = -2, DEF_HIDDEN = -3 };

typedef struct {
    uint32_t sym;
    uint32_t kind;
    uint32_t mod;
    uint32_t nd;
    bool is_pub;
    bool is_fixed; // the name is used outside of the program, so it cannot change
    bool is_captured; // a local variable or function has the same name where a prefix shows this definition
    int32_t next;  // next definition of the same symbol, or -1
    uint32_t name; // the name in the program
} Def;

typedef struct {
    uint32_t *v;
    uint32_t n, cap;
} SymList;

typedef struct {
    Ast *ast;
    Modules *mods;
    Diag *diag;
    Def *defs;
    uint32_t n_defs, cap_defs;
    int32_t *first;   // by symbol: first definition, or -1
    uint8_t *builtin; // by symbol: 1 for names that the compiler itself understands
    uint32_t n_syms;
    uint8_t *reach;   // [a * count + b]: 1 when a plain `use` of module a shows the names of module b
    int32_t *ext_of;  // by node: 1 + the extension that wrote it, negative when it writes `__ext`
    uint32_t n_nodes;
    uint8_t *done;
    uint32_t cur;
    uint8_t *near, *far;
    SymList vars, inner_fns, type_params;
    uint32_t vars_from;
    bool dropped_main; // imported functions called `main` are not in the program
    int32_t hit, hit2;
    uint64_t renames; // hash of the names resolved in the current function, for the incremental cache
} Names;

// --- Table of modules, filled by the loader in parse.c ---

Modules *modules_new(void) {
    Modules *m = (Modules *)calloc(1, sizeof(Modules));
    m->prelude = -1;
    return m;
}

void modules_free(Modules *m) {
    if (!m) return;
    for (uint32_t i = 0; i < m->count; i++) {
        free(m->list[i].path);
        free(m->list[i].items);
        free(m->list[i].uses);
    }
    for (uint32_t i = 0; i < m->n_late; i++) { free(m->late[i].code); free(m->late[i].msg); }
    free(m->list);
    free(m->main_dir);
    free(m->prefixes);
    free(m->generated);
    free(m->derived);
    free(m->type_params);
    free(m->bounds);
    free(m->late);
    free(m);
}

// The number of the module in this file. The same file has one number, however its path is written.
uint32_t modules_find(Modules *m, const char *path) {
    struct stat st;
    bool found = stat(path, &st) == 0;
    for (uint32_t i = 0; i < m->count; i++) {
        Module *e = &m->list[i];
        if (found ? (e->has_id && e->dev == (uint64_t)st.st_dev && e->ino == (uint64_t)st.st_ino)
                  : strcmp(e->path, path) == 0) return i;
    }
    if (m->count >= m->cap) {
        m->cap = m->cap ? m->cap * 2 : 32;
        m->list = (Module *)realloc(m->list, m->cap * sizeof(Module));
    }
    Module *e = &m->list[m->count];
    memset(e, 0, sizeof(*e));
    e->path = strdup(path);
    e->has_id = found;
    if (found) { e->dev = (uint64_t)st.st_dev; e->ino = (uint64_t)st.st_ino; }
    return m->count++;
}

void modules_add_use(Modules *m, uint32_t from, uint32_t target, uint32_t prefix, uint32_t line) {
    Module *e = &m->list[from];
    e->uses = (ModuleUse *)realloc(e->uses, (e->n_uses + 1) * sizeof(ModuleUse));
    e->uses[e->n_uses++] = (ModuleUse){ target, prefix, line };
}

void modules_set_items(Modules *m, uint32_t mod, const uint32_t *items, uint32_t n) {
    Module *e = &m->list[mod];
    free(e->items);
    e->items = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    if (n) memcpy(e->items, items, n * sizeof(uint32_t));
    e->n_items = n;
}

void modules_add_prefix(Modules *m, uint32_t sym) {
    m->prefixes = (uint32_t *)realloc(m->prefixes, (m->n_prefixes + 1) * sizeof(uint32_t));
    m->prefixes[m->n_prefixes++] = sym;
    m->prefixed = true;
}

bool modules_is_prefix(const Modules *m, uint32_t sym) {
    for (uint32_t i = 0; i < m->n_prefixes; i++) if (m->prefixes[i] == sym) return true;
    return false;
}

// Remembers which extension wrote the nodes, so that its names keep their meaning in the file that uses it.
void modules_mark_generated(Modules *m, const char *ext_path, const char *text, uint32_t from, uint32_t to) {
    bool has_prefix = strstr(text, "__ext.") != NULL;
    if (has_prefix) m->prefixed = true;
    m->generated = (ModuleGenerated *)realloc(m->generated, (m->n_generated + 1) * sizeof(ModuleGenerated));
    m->generated[m->n_generated++] = (ModuleGenerated){ from, to, modules_find(m, ext_path), has_prefix };
}

// --- Helpers ---

static void list_push(SymList *l, uint32_t v) {
    if (l->n >= l->cap) {
        l->cap = l->cap ? l->cap * 2 : 64;
        l->v = (uint32_t *)realloc(l->v, l->cap * sizeof(uint32_t));
    }
    l->v[l->n++] = v;
}

static bool list_has(const SymList *l, uint32_t v) {
    for (uint32_t i = 0; i < l->n; i++) if (l->v[i] == v) return true;
    return false;
}

static Node *node(Names *r, uint32_t nd) { return &r->ast->nodes[nd]; }
static uint32_t kid(Names *r, uint32_t nd, uint32_t i) { return r->ast->kids[r->ast->nodes[nd].kids_off + i]; }
static const char *str_of(Names *r, uint32_t sym) { return strpool_get(r->ast->sp, sym); }
static uint32_t sym_of(Names *r, const char *s) { return strpool_intern_cstr(r->ast->sp, s); }
static const char *path_of(Names *r, uint32_t mod) { return r->mods->list[mod].path; }

static void err_at(Names *r, uint32_t line, const char *code, const char *msg) {
    diag_error(r->diag, path_of(r, r->cur), line, code, msg);
}

[[gnu::format(printf, 4, 5)]]
static void err(Names *r, uint32_t nd, const char *code, const char *fmt, ...) {
    char msg[2048];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(msg, sizeof(msg), fmt, ap);
    va_end(ap);
    err_at(r, node(r, nd)->line, code, msg);
}

// Gives a node its name in the program.
static uint32_t renamed(Names *r, uint32_t from, uint32_t to) {
    if (from != to) {
        const char *s = str_of(r, to);
        r->renames = rama_hash_mix(r->renames + 1, rama_hash64(s, strlen(s)));
    }
    return to;
}

// --- Definitions ---

static int32_t first_def(const Names *r, uint32_t sym) { return sym < r->n_syms ? r->first[sym] : -1; }

static void add_def(Names *r, uint32_t mod, uint32_t sym, uint32_t kind, uint32_t nd, bool is_pub, bool is_fixed) {
    if (r->n_defs >= r->cap_defs) {
        r->cap_defs = r->cap_defs ? r->cap_defs * 2 : 1024;
        r->defs = (Def *)realloc(r->defs, r->cap_defs * sizeof(Def));
    }
    int32_t id = (int32_t)r->n_defs++;
    r->defs[id] = (Def){ sym, kind, mod, nd, is_pub, is_fixed, false, -1, sym };
    if (r->first[sym] < 0) { r->first[sym] = id; return; }
    int32_t last = r->first[sym];
    while (r->defs[last].next >= 0) last = r->defs[last].next;
    r->defs[last].next = id;
}

static void add_fn(Names *r, uint32_t mod, uint32_t nd, bool extern_pub) {
    Node n = *node(r, nd);
    if (n.flags & FN_FLAG_METHOD) return; // methods belong to their type
    bool is_kernel = (n.flags & FN_FLAG_GPU) && (n.sym2 == 0 || strcmp(str_of(r, n.sym2), "unit") == 0);
    bool is_fixed = (n.flags & (FN_FLAG_EXTERN | FN_FLAG_COMPTIME)) || is_kernel || strcmp(str_of(r, n.sym), "main") == 0;
    add_def(r, mod, n.sym, DEF_FN, nd, extern_pub || (n.flags & FN_FLAG_PUB), is_fixed);
}

static void add_item(Names *r, uint32_t mod, uint32_t nd) {
    Node n = *node(r, nd);
    switch (n.kind) {
    case ND_FN: add_fn(r, mod, nd, false); break;
    case ND_PROOF: add_def(r, mod, n.sym, DEF_FN, nd, true, false); break;
    case ND_CONST: add_def(r, mod, n.sym, DEF_CONST, nd, n.flags & FN_FLAG_PUB, false); break;
    case ND_EXTERN:
        for (uint32_t i = 0; i < n.kids_len; i++) add_fn(r, mod, kid(r, nd, i), n.flags & FN_FLAG_PUB);
        break;
    case ND_STRUCT: case ND_PROTO: case ND_ENUM: case ND_INDUCTIVE:
        add_def(r, mod, n.sym, n.kind == ND_STRUCT && !n.kids_len ? DEF_TYPE | DEF_VARIANT : DEF_TYPE, nd, true, false);
        if (n.kind != ND_ENUM && n.kind != ND_INDUCTIVE) break;
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t v = kid(r, nd, i);
            add_def(r, mod, node(r, v)->sym, DEF_VARIANT, v, true, false);
        }
        break;
    default: break;
    }
}

// Names that mean something to the compiler without a definition
static const char *const builtin_names[] = {
    "len", "assert", "assert_eq", "alloc", "argc", "argv", "atomic_add", "atomic_cas", "atomic_load", "atomic_store",
    "#same", "bits_to_f64", "bss_get", "bss_set", "clz64", "cpu_dispatch", "ctz64", "ds_alloc", "ds_mark", "ds_reset", "f64_bits",
    "fma_f64", "fn_call1", "gpu_code", "gpu_device_name", "gpu_dispatch", "load16", "load32", "load64", "load8",
    "load_f32", "popcnt64", "rt_spawn", "simd_f32_axpy", "simd_f32_dot", "simd_f32_sum", "simd_f64_axpy",
    "simd_f64_bcast_vs", "simd_f64_bcast_vv", "simd_f64_dot", "simd_f64_sum", "simd_i32_sum", "simd_i64_sum", "sqrt",
    "store16", "store32", "store64", "store8", "store_f32", "syscall0", "syscall1", "syscall2", "syscall3", "syscall4",
    "syscall5", "syscall6", "to_f64", "to_i64", "vec_add4", "vec_view", "absurd", "app", "bv_decide", "elim_exists",
    "exists", "fst", "grind", "inj", "inl", "inr", "match_or", "pair", "simp", "snd", "subst", "subst_rev", "unfolding",
};

// Types and values do not disturb each other. The name of a struct without fields is both.
static bool same_space(const Def *x, const Def *y) { return (x->kind & y->kind & DEF_TYPE) || ((x->kind & ~DEF_TYPE) && (y->kind & ~DEF_TYPE)); }

// Would this definition replace something that the compiler itself understands? Proofs and total functions have
// always been free to use these names, and a new name would change their certificates.
static bool hides_builtin(Names *r, const Def *d) {
    return r->builtin[d->sym] && (d->kind == DEF_CONST ||
           (d->kind == DEF_FN && node(r, d->nd)->kind == ND_FN && !(node(r, d->nd)->flags & FN_FLAG_TOTAL)));
}

// Does another module define the same name?
static bool clashes(Names *r, const Def *d) {
    for (int32_t i = r->first[d->sym]; i >= 0; i = r->defs[i].next) {
        const Def *e = &r->defs[i];
        if (e->mod != d->mod && same_space(d, e) && !(d->is_fixed && e->is_fixed)) return true;
    }
    return (int32_t)d->mod != r->mods->prelude && !d->is_fixed && hides_builtin(r, d);
}

// Must the definition in the main file give up its name to the prelude, the compiler, or a fixed name?
static bool is_taken(Names *r, const Def *d) {
    for (int32_t i = r->first[d->sym]; i >= 0; i = r->defs[i].next) {
        const Def *e = &r->defs[i];
        if (e->mod != d->mod && same_space(d, e) && (e->is_fixed || (int32_t)e->mod == r->mods->prelude)) return true;
    }
    return hides_builtin(r, d);
}

static const char *last_parts(const char *path, int parts) {
    const char *at = path + strlen(path);
    while (at > path) {
        if (at[-1] == '/' && --parts == 0) break;
        at--;
    }
    return at;
}

// The name of a module in error messages and in the symbol table: `json`, or `json@0.1.0` and `web/util` when
// two modules would have the same name.
static void module_label(Names *r, uint32_t mod, char *out, size_t sz) {
    const char *path = path_of(r, mod);
    char name[128], other[128], dir[256];
    ext_derive_name(path, NULL, name, sizeof(name));
    snprintf(out, sz, "%s", name);
    for (uint32_t i = 0; i < r->mods->count; i++) {
        ext_derive_name(path_of(r, i), NULL, other, sizeof(other));
        if (i == mod || strcmp(name, other) != 0) continue;
        const char *tail = last_parts(path, 2);
        const char *slash = strchr(tail, '/');
        if (slash) snprintf(dir, sizeof(dir), "%.*s", (int)(slash - tail), tail);
        else snprintf(dir, sizeof(dir), ".");
        if (r->mods->list[mod].is_ext) snprintf(out, sz, "%s@%s", name, dir);
        else snprintf(out, sz, "%s/%s", dir, name);
        if (slash && strcmp(last_parts(path_of(r, i), 2), tail) == 0) { snprintf(out, sz, "%s", path); return; }
    }
}

static void check_kernel(Names *r, const Def *d) {
    if (!(node(r, d->nd)->flags & FN_FLAG_GPU)) return;
    for (int32_t i = d->next; i >= 0; i = r->defs[i].next) {
        const Def *e = &r->defs[i];
        if (e->mod == d->mod || !e->is_fixed) continue;
        r->cur = e->mod;
        err(r, e->nd, "ambiguous", "the kernel %s is also in %s; programs start kernels by name, so rename one of them",
            str_of(r, d->sym), path_of(r, d->mod));
    }
}

// Chooses the names in the program. Returns false when all of them stay the same.
static bool choose_names(Names *r) {
    bool changed = false;
    for (uint32_t i = 0; i < r->n_defs; i++) {
        Def *d = &r->defs[i];
        if (d->is_fixed && d->kind == DEF_FN) check_kernel(r, d);
        if ((int32_t)d->mod == r->mods->prelude || !(d->is_captured || clashes(r, d))) continue;
        changed = true;
        if (d->is_fixed || (d->mod == r->mods->main && !d->is_captured && !is_taken(r, d))) continue;
        char label[1024], name[1400];
        module_label(r, d->mod, label, sizeof(label));
        snprintf(name, sizeof(name), "%s.%s", label, str_of(r, d->sym));
        d->name = sym_of(r, name);
    }
    return changed;
}

// --- Visibility ---

static void mark_reach(Names *r, uint32_t mod, const uint8_t *skip, uint8_t *out) {
    if ((int32_t)mod == r->mods->prelude || (skip && skip[mod]) || out[mod]) return;
    out[mod] = 1;
    const Module *m = &r->mods->list[mod];
    for (uint32_t i = 0; i < m->n_uses; i++) {
        if (m->uses[i].prefix == 0) mark_reach(r, m->uses[i].target, skip, out);
    }
}

static bool shows(const Names *r, uint32_t user, uint32_t mod) { return r->reach[user * r->mods->count + mod]; }

static void bind(Names *r, const uint8_t *shown, uint32_t sym) {
    for (int32_t i = first_def(r, sym); i >= 0; i = r->defs[i].next) {
        if (shown[r->defs[i].mod] && !r->defs[i].is_fixed) r->defs[i].is_captured = true;
    }
}

// The type parameters of a generic function or method. The caller frees the list.
static SymList type_params_of(Names *r, uint32_t nd) {
    SymList out = { 0 };
    for (uint32_t k = 0; k < r->mods->n_type_params; k += 2) {
        if (r->mods->type_params[k] != nd) continue;
        for (size_t i = 0;; i++) {
            const char *s = str_of(r, r->mods->type_params[k + 1]) + i; // the string pool can move
            size_t len = strcspn(s, ",");
            bool last = s[len] == '\0';
            list_push(&out, strpool_intern(r->ast->sp, s, (uint32_t)len));
            if (last) break;
            i += len;
        }
    }
    return out;
}

// The local names that a node declares
static void bind_locals(Names *r, const uint8_t *shown, uint32_t nd) {
    Node n = *node(r, nd);
    switch (n.kind) {
    case ND_PARAM: case ND_LET: case ND_FOR: case ND_P_FORALL: case ND_REGION: bind(r, shown, n.sym); break;
    case ND_ARM: case ND_BLOCK:
        for (uint32_t i = 0; i < n.kids_len; i++) {
            const Node *x = node(r, kid(r, nd, i));
            if (n.kind == ND_ARM || x->kind == ND_FN) bind(r, shown, x->sym);
        }
        break;
    case ND_FN:
        if (n.c != 0) bind(r, shown, sym_of(r, "result"));
        if (n.flags & FN_FLAG_GPU) bind(r, shown, sym_of(r, "gpu"));
        if (n.flags & FN_FLAG_GENERIC) {
            SymList params = type_params_of(r, nd);
            for (uint32_t i = 0; i < params.n; i++) bind(r, shown, params.v[i]);
            free(params.v);
        }
        break;
    default: break;
    }
}

static void add_marks(uint8_t *marks, const uint8_t *more, uint32_t n) { for (uint32_t i = 0; i < n; i++) marks[i] |= more[i]; }

// `m.name` becomes the name of its definition, which must not mean a local variable or function there. Marks the
// definitions that need a name of their own for this reason.
static void find_captured(Names *r) {
    const Modules *ms = r->mods;
    uint32_t n = ms->count;
    uint8_t *by_ext = (uint8_t *)calloc(n, 1); // `__ext` can be in any file
    uint8_t *any = (uint8_t *)calloc(n, 1), *shown = (uint8_t *)malloc(n);
    for (uint32_t i = 0; i < ms->n_generated; i++) {
        if (ms->generated[i].has_prefix) add_marks(by_ext, r->reach + (size_t)ms->generated[i].ext * n, n);
    }
    for (uint32_t i = 0; i < n; i++) {
        const Module *m = &ms->list[i];
        memcpy(shown, by_ext, n);
        for (uint32_t k = 0; k < m->n_uses; k++) {
            if (m->uses[k].prefix != 0) add_marks(shown, r->reach + (size_t)m->uses[k].target * n, n);
        }
        add_marks(any, shown, n);
        if (memchr(shown, 1, n)) for (uint32_t nd = m->from; nd < m->to; nd++) bind_locals(r, shown, nd);
    }
    for (uint32_t i = 0; i < ms->n_generated; i++) {
        for (uint32_t nd = ms->generated[i].from; nd < ms->generated[i].to; nd++) bind_locals(r, any, nd);
    }
    free(by_ext);
    free(any);
    free(shown);
}

static void enter_file(Names *r, uint32_t mod) {
    uint32_t n = r->mods->count;
    const Module *m = &r->mods->list[mod];
    r->cur = mod;
    memset(r->near, 0, n);
    memset(r->far, 0, n);
    uint8_t *skip = (uint8_t *)calloc(n, 1); // modules that this file uses only with a prefix
    for (uint32_t i = 0; i < m->n_uses; i++) if (m->uses[i].prefix != 0) skip[m->uses[i].target] = 1;
    for (uint32_t i = 0; i < m->n_uses; i++) if (m->uses[i].prefix == 0) skip[m->uses[i].target] = 0;
    mark_reach(r, mod, skip, r->near);
    for (uint32_t g = 0; g < n; g++) {
        if (!shows(r, g, mod)) continue;
        for (uint32_t k = 0; k < n; k++) if (shows(r, g, k) && !skip[k]) r->far[k] = 1;
    }
    free(skip);
    for (uint32_t i = 0; i < m->n_uses; i++) {
        for (uint32_t j = 0; j < i; j++) {
            if (m->uses[i].prefix == 0 || m->uses[i].prefix != m->uses[j].prefix || m->uses[i].target == m->uses[j].target) continue;
            char msg[1400];
            snprintf(msg, sizeof(msg), "`%s` is already the prefix of %s", str_of(r, m->uses[i].prefix), path_of(r, m->uses[j].target));
            err_at(r, m->uses[i].line, "duplicate_prefix", msg);
        }
    }
}

// --- Lookup ---

static int32_t in_module(Names *r, uint32_t mod, uint32_t sym, uint32_t kinds) {
    for (int32_t i = first_def(r, sym); i >= 0; i = r->defs[i].next) {
        if (r->defs[i].mod == mod && (r->defs[i].kind & kinds)) return i;
    }
    return DEF_NONE;
}

// The definition of `sym` in the modules marked in `seen`. Public definitions come before private ones, and two
// modules can declare the same C function.
static int32_t in_marked(Names *r, const uint8_t *seen, uint32_t sym, uint32_t kinds) {
    int32_t found = DEF_NONE;
    r->hit2 = -1;
    for (int32_t i = first_def(r, sym); i >= 0; i = r->defs[i].next) {
        const Def *d = &r->defs[i];
        if (!seen[d->mod] || !(d->kind & kinds)) continue;
        const Def *f = found >= 0 ? &r->defs[found] : NULL;
        if (!f || (d->is_pub && !f->is_pub)) { found = i; r->hit2 = -1; }
        else if (f->is_pub == d->is_pub && f->mod != d->mod && !(d->is_fixed && f->is_fixed)) r->hit2 = i;
    }
    r->hit = found;
    return r->hit2 >= 0 ? DEF_TWICE : found;
}

// An imported definition `d`, unless the prelude or the compiler also has the name: a plain `use` must not change
// what such a name means. A private definition gives way to them.
static int32_t imported(Names *r, int32_t d, uint32_t kinds) {
    const Def *e = &r->defs[d];
    int32_t p = r->mods->prelude >= 0 ? in_module(r, (uint32_t)r->mods->prelude, e->sym, kinds) : DEF_NONE;
    if (p < 0 && !hides_builtin(r, e)) return d;
    if (!e->is_pub) return p;
    r->hit = d;
    r->hit2 = p;
    return DEF_TWICE;
}

// What a name without a prefix means in the current file. `ext` is the extension that wrote it, or -1.
static int32_t lookup(Names *r, uint32_t sym, uint32_t kinds, int32_t ext) {
    if (first_def(r, sym) < 0) return DEF_NONE;
    int32_t own = in_module(r, r->cur, sym, kinds);
    if (ext >= 0) {
        int32_t d = in_marked(r, r->reach + (size_t)ext * r->mods->count, sym, kinds);
        if (d >= 0 && own >= 0 && (int32_t)r->cur != ext) { r->hit = d; r->hit2 = own; return DEF_TWICE; }
        if (d != DEF_NONE) return d >= 0 && d != own ? imported(r, d, kinds) : d;
    }
    if (own >= 0) return own;
    int32_t near = in_marked(r, r->near, sym, kinds);
    if (near != DEF_NONE) return near >= 0 ? imported(r, near, kinds) : near;
    if (r->mods->prelude >= 0) {
        int32_t p = in_module(r, (uint32_t)r->mods->prelude, sym, kinds);
        if (p >= 0) return p;
    }
    if (r->builtin[sym]) return DEF_NONE;
    int32_t far = in_marked(r, r->far, sym, kinds);
    if (far != DEF_NONE) return far;
    for (int32_t i = first_def(r, sym); i >= 0; i = r->defs[i].next) {
        if (r->defs[i].kind & kinds) { r->hit = i; return DEF_HIDDEN; }
    }
    return DEF_NONE;
}

static const char *lookup_error(Names *r, uint32_t sym, int32_t found, char *msg, size_t sz) {
    const char *name = str_of(r, sym);
    uint32_t m = r->defs[r->hit].mod;
    if (found == DEF_TWICE) {
        bool by_module = r->hit2 >= 0;
        snprintf(msg, sz, "`%s` is defined in %s and %s%s; import modules with `as` and write the prefix",
                 name, path_of(r, m), by_module ? "in " : "by the compiler", by_module ? path_of(r, r->defs[r->hit2].mod) : "");
        return "ambiguous";
    }
    const Module *cur = &r->mods->list[r->cur];
    for (uint32_t i = 0; i < cur->n_uses; i++) {
        const ModuleUse *u = &cur->uses[i];
        if (u->prefix != 0 && (u->target == m || shows(r, u->target, m))) {
            snprintf(msg, sz, "`%s` needs its prefix here: write `%s.%s`", name, str_of(r, u->prefix), name);
            return "not_visible";
        }
    }
    snprintf(msg, sz, "`%s` is defined in %s, which this file does not use", name, path_of(r, m));
    return "not_visible";
}

static void report(Names *r, uint32_t nd, uint32_t sym, int32_t found) {
    char msg[2400];
    const char *code = lookup_error(r, sym, found, msg, sizeof(msg));
    err_at(r, node(r, nd)->line, code, msg);
}

// The extension whose functions a name without a prefix means here, or -1
static int32_t ext_of(const Names *r, uint32_t nd) { return r->ext_of[nd] > 0 ? r->ext_of[nd] - 1 : -1; }

// A call of the `main` of an imported file must not become a call of the `main` of the program.
static void check_main(Names *r, uint32_t nd, int32_t d) {
    const Def *e = &r->defs[d];
    if (!r->dropped_main || e->mod == r->mods->main || e->kind != DEF_FN || strcmp(str_of(r, e->sym), "main") != 0) return;
    err(r, nd, "not_visible", "`main` of %s is not in this program, because the main file has its own; give it another name",
        path_of(r, e->mod));
}

// The name in the program for a name without a prefix
static uint32_t plain_name(Names *r, uint32_t nd, uint32_t sym, uint32_t kinds) {
    int32_t d = lookup(r, sym, kinds, ext_of(r, nd));
    if (d >= 0) { check_main(r, nd, d); return renamed(r, sym, r->defs[d].name); }
    if (d != DEF_NONE) report(r, nd, sym, d);
    return sym;
}

static bool is_var(const Names *r, uint32_t sym) {
    for (uint32_t i = r->vars.n; i > r->vars_from; i--) if (r->vars.v[i - 1] == sym) return true;
    return false;
}

// The module behind a prefix, or -1. Code written by an extension can use `__ext` for the extension itself.
static int32_t prefix_module(Names *r, uint32_t nd, uint32_t sym) {
    if (r->ext_of[nd] < 0 && strcmp(str_of(r, sym), "__ext") == 0) return -r->ext_of[nd] - 1;
    const Module *m = &r->mods->list[r->cur];
    for (uint32_t i = 0; i < m->n_uses; i++) if (sym != 0 && m->uses[i].prefix == sym) return (int32_t)m->uses[i].target;
    return -1;
}

static const char *kind_word(uint32_t kinds) {
    return kinds == DEF_TYPE ? "type" : (kinds & DEF_FN) ? "function" : "variant or constant";
}

// The definition of `prefix.sym`: an item of the module itself, or of the modules it uses without a prefix.
// Reports an error and returns -1 when there is none. `kinds` is what the code expects.
static int32_t member(Names *r, uint32_t nd, uint32_t prefix, uint32_t sym, uint32_t kinds) {
    uint32_t mod = (uint32_t)prefix_module(r, nd, prefix);
    int32_t d = in_module(r, mod, sym, kinds);
    if (d < 0) d = in_module(r, mod, sym, DEF_ANY);
    if (d < 0) {
        const uint8_t *seen = r->reach + (size_t)mod * r->mods->count;
        d = in_marked(r, seen, sym, kinds);
        if (d == DEF_NONE) d = in_marked(r, seen, sym, DEF_ANY);
    }
    if (d == DEF_TWICE) { report(r, nd, sym, d); return -1; }
    const char *m = str_of(r, prefix), *name = str_of(r, sym);
    if (d < 0) {
        err(r, nd, "unknown_name", "module `%s` has no %s `%s`", m, kind_word(kinds), name);
        return -1;
    }
    if (!r->defs[d].is_pub && r->defs[d].mod != r->cur) {
        err(r, nd, "private_name", "`%s` is private in module `%s`; declare it with `pub` in %s", name, m, path_of(r, r->defs[d].mod));
        return -1;
    }
    check_main(r, nd, d);
    if (r->defs[d].name == sym && (is_var(r, sym) || list_has(&r->inner_fns, sym) || list_has(&r->type_params, sym))) {
        err(r, nd, "ambiguous", "`%s` is also a local name here, and `%s.%s` keeps the name `%s` in the program; rename the local one",
            name, m, name, name);
        return -1;
    }
    return d;
}

// --- Types, which are text such as `Vec<web.Page>` ---

static uint32_t type_part(Names *r, uint32_t nd, const char *part, uint32_t n) {
    uint32_t sym = strpool_intern(r->ast->sp, part, n);
    const char *dot = memchr(part, '.', n);
    if (!dot) return list_has(&r->type_params, sym) ? sym : plain_name(r, nd, sym, DEF_TYPE);
    uint32_t prefix = strpool_intern(r->ast->sp, part, (uint32_t)(dot - part));
    if (prefix_module(r, nd, prefix) < 0) {
        err(r, nd, "unknown_prefix", "no `use ... as %s` in this file", str_of(r, prefix));
        return sym;
    }
    uint32_t name = strpool_intern(r->ast->sp, dot + 1, n - (uint32_t)(dot - part) - 1);
    int32_t d = member(r, nd, prefix, name, DEF_TYPE);
    return d >= 0 ? renamed(r, sym, r->defs[d].name) : sym;
}

static bool is_type_char(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '.' || (c & 0x80);
}

static uint32_t type_name(Names *r, uint32_t nd, uint32_t sym) {
    if (sym == 0) return 0;
    char *s = strdup(str_of(r, sym)); // the string pool can move
    size_t cap = strlen(s) + 64, len = 0;
    char *out = (char *)malloc(cap);
    for (size_t i = 0; s[i];) {
        size_t e = i;
        while (is_type_char(s[e])) e++;
        const char *add = s + i;
        size_t n = 1;
        if (e > i) {
            add = str_of(r, type_part(r, nd, s + i, (uint32_t)(e - i)));
            n = strlen(add);
        } else e = i + 1;
        if (len + n + 1 > cap) { cap = (len + n + 1) * 2; out = (char *)realloc(out, cap); }
        memcpy(out + len, add, n);
        len += n;
        i = e;
    }
    uint32_t res = strpool_intern(r->ast->sp, out, (uint32_t)len);
    free(out);
    free(s);
    return res;
}

static void set_type2(Names *r, uint32_t nd) {
    uint32_t t = type_name(r, nd, node(r, nd)->sym2);
    node(r, nd)->sym2 = t;
}

static void set_type(Names *r, uint32_t nd) {
    uint32_t t = type_name(r, nd, node(r, nd)->sym);
    node(r, nd)->sym = t;
}

// --- Expressions ---

static void walk(Names *r, uint32_t nd);
static void walk_field(Names *r, uint32_t nd, uint32_t kinds);

static void walk_kids(Names *r, uint32_t nd) {
    for (uint32_t i = 0; i < node(r, nd)->kids_len; i++) walk(r, kid(r, nd, i));
}

// Is this node the prefix of a module? A value or a type of the file itself with the same name comes first.
static bool is_prefix(Names *r, uint32_t nd) {
    return nd != 0 && node(r, nd)->kind == ND_IDENT && !is_var(r, node(r, nd)->sym) &&
           prefix_module(r, nd, node(r, nd)->sym) >= 0 && in_module(r, r->cur, node(r, nd)->sym, DEF_CONST | DEF_TYPE) < 0;
}

// Reports a name before a dot that nothing defines, such as the mistyped prefix in `jsn.parse(s)`.
static void check_receiver(Names *r, uint32_t nd) {
    uint32_t sym = node(r, nd)->sym;
    const char *name = str_of(r, sym);
    if (name[0] < 'a' || name[0] > 'z' || is_var(r, sym) || list_has(&r->inner_fns, sym)) return;
    if (first_def(r, sym) >= 0 || r->builtin[sym] || strcmp(name, "str") == 0 || strcmp(name, "bool") == 0 || is_prefix(r, nd)) return;
    if (strchr("iuf", name[0]) && name[1] >= '0' && name[1] <= '9') return;
    err(r, nd, "unknown_prefix", "`%s` is neither a variable nor a prefix: this file has no `use ... as %s`", name, name);
}

// Resolves `m.name`, or `m.Name<T>`, and returns the name in the program.
static uint32_t member_name(Names *r, uint32_t nd, uint32_t prefix_nd, uint32_t sym, uint32_t kinds) {
    r->done[prefix_nd] = 1;
    char *s = strdup(str_of(r, sym));
    char *lt = strchr(s, '<');
    uint32_t base = lt ? strpool_intern(r->ast->sp, s, (uint32_t)(lt - s)) : sym;
    uint32_t res = sym;
    int32_t d = member(r, nd, node(r, prefix_nd)->sym, base, kinds);
    if (d >= 0) {
        res = r->defs[d].name;
        r->renames = rama_hash_mix(r->renames + 1, rama_hash64(str_of(r, res), strlen(str_of(r, res))));
        if (lt) {
            const char *args = str_of(r, type_name(r, nd, sym_of(r, lt)));
            size_t n = strlen(args) + strlen(str_of(r, res)) + 1;
            char *full = (char *)malloc(n);
            snprintf(full, n, "%s%s", str_of(r, res), args);
            res = sym_of(r, full);
            free(full);
        }
    }
    free(s);
    return res;
}

// The name in the program of the variant `sym` of the enum called `ty` in the program, or 0
static uint32_t variant_of(Names *r, uint32_t ty, uint32_t sym) {
    for (int32_t i = first_def(r, sym); i >= 0; i = r->defs[i].next) {
        const Def *d = &r->defs[i];
        if (d->kind != DEF_VARIANT) continue;
        for (uint32_t k = 0; k < r->n_defs; k++) {
            const Def *t = &r->defs[k];
            if (t->mod == d->mod && t->kind == DEF_TYPE && t->name == ty) return renamed(r, sym, d->name);
        }
    }
    return 0;
}

// The same for a value `Enum.Variant`. Two enums in one file can have variants with the same name, which stand for one
// of them only, so the name of the enum would not choose the variant.
static uint32_t enum_value(Names *r, uint32_t nd, uint32_t ty, uint32_t sym) {
    uint32_t v = variant_of(r, ty, sym), n = 0;
    for (int32_t i = v != 0 ? first_def(r, sym) : -1; i >= 0; i = r->defs[i].next) {
        const Def *d = &r->defs[i];
        if (d->kind != DEF_VARIANT || d->name != v) continue;
        for (uint32_t k = 0; k < r->n_defs; k++) {
            if (r->defs[k].mod == d->mod && r->defs[k].kind == DEF_TYPE && r->defs[k].name == ty) { n++; break; }
        }
    }
    if (n > 1) {
        err(r, nd, "ambiguous", "two enums in the file of `%s` have a variant `%s`; rename one of them", str_of(r, ty), str_of(r, sym));
    }
    return v;
}

static void walk_ident(Names *r, uint32_t nd, uint32_t kinds) {
    uint32_t sym = node(r, nd)->sym;
    if (sym == 0 || is_var(r, sym) || list_has(&r->inner_fns, sym)) return;
    if (strchr(str_of(r, sym), '<')) { set_type(r, nd); return; }
    if (lookup(r, sym, kinds, ext_of(r, nd)) == DEF_NONE) {
        if (kinds != DEF_ANY) { walk_ident(r, nd, DEF_ANY); return; }
        if (is_prefix(r, nd)) {
            err(r, nd, "prefix_value", "`%s` is the prefix of a module, not a value; write `%s.name`", str_of(r, sym), str_of(r, sym));
        }
        return;
    }
    uint32_t name = plain_name(r, nd, sym, kinds);
    node(r, nd)->sym = name;
}

// The value before a dot: a type or a constant before a function
static void walk_receiver(Names *r, uint32_t nd) {
    if (node(r, nd)->kind == ND_IDENT && !r->done[nd]) {
        r->done[nd] = 1;
        check_receiver(r, nd);
        walk_ident(r, nd, DEF_TYPE | DEF_CONST);
    } else if (node(r, nd)->kind == ND_FIELD_GET) {
        walk_field(r, nd, DEF_TYPE | DEF_CONST);
    } else {
        walk(r, nd);
    }
}

static void walk_field(Names *r, uint32_t nd, uint32_t kinds) {
    if (r->done[nd]) return;
    r->done[nd] = 1;
    uint32_t recv = node(r, nd)->a;
    uint32_t name = 0;
    if (is_prefix(r, recv)) {
        name = member_name(r, nd, recv, node(r, nd)->sym, kinds);
    } else {
        walk_receiver(r, recv);
        if (node(r, recv)->kind != ND_IDENT || is_var(r, node(r, recv)->sym)) return;
        name = enum_value(r, nd, node(r, recv)->sym, node(r, nd)->sym); // `m.Color.Red`
        if (name == 0) return;
    }
    node(r, nd)->sym = name;
    node(r, nd)->kind = ND_IDENT;
    node(r, nd)->a = 0;
}

// Makes a call of a plain name: `m.f(x)` becomes `f(x)`.
static void set_callee(Names *r, uint32_t nd, uint32_t callee, uint32_t sym) {
    uint32_t n = node(r, nd)->kids_len, m = 0;
    uint32_t *args = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i < n; i++) if (kid(r, nd, i) != callee) args[m++] = kid(r, nd, i);
    ast_set_kids(r->ast, nd, args, m);
    free(args);
    node(r, callee)->kind = ND_IDENT;
    node(r, callee)->sym = sym;
    node(r, nd)->sym = sym;
    node(r, nd)->op = 0;
}

static void add_late(Names *r, uint32_t nd, uint32_t sym, int32_t found) {
    char msg[2400];
    const char *code = lookup_error(r, sym, found, msg, sizeof(msg));
    Modules *m = r->mods;
    m->late = (ModuleLate *)realloc(m->late, (m->n_late + 1) * sizeof(ModuleLate));
    m->late[m->n_late++] = (ModuleLate){ r->cur, strdup(code), strdup(msg) };
    node(r, nd)->ival = -(int64_t)m->n_late;
}

// A call `recv.name(...)`: a function of a module, or a method, or a function with `recv` as its first argument.
// Only the semantic checks know the type of `recv`, so the function goes into the value of the node for them.
static void walk_method_call(Names *r, uint32_t nd) {
    uint32_t recv = node(r, nd)->a, sym = node(r, nd)->sym;
    if (is_prefix(r, recv)) {
        set_callee(r, nd, recv, member_name(r, nd, recv, sym, DEF_FN | DEF_VARIANT));
        walk_kids(r, nd);
        return;
    }
    walk_receiver(r, recv);
    walk_kids(r, nd);
    if (node(r, recv)->kind == ND_IDENT && !is_var(r, node(r, recv)->sym)) {
        uint32_t v = enum_value(r, nd, node(r, recv)->sym, sym);
        if (v != 0) { set_callee(r, nd, recv, v); return; } // `m.Color.Mix(1, 2)`
    }
    int32_t d = lookup(r, sym, DEF_FN, ext_of(r, nd));
    if (d >= 0) {
        if (r->defs[d].name != sym) node(r, nd)->ival = renamed(r, sym, r->defs[d].name);
    } else if (d != DEF_NONE) {
        add_late(r, nd, sym, d);
    }
}

static void walk_call(Names *r, uint32_t nd) {
    set_type2(r, nd);
    if (node(r, nd)->op == 1) { walk_method_call(r, nd); return; }
    uint32_t callee = node(r, nd)->a, sym = node(r, nd)->sym;
    if (callee != 0 && node(r, callee)->kind == ND_FIELD_GET && is_prefix(r, node(r, callee)->a)) { // `m.f<T>(x)`, `x |> m.f`
        r->done[callee] = 1;
        set_callee(r, nd, callee, member_name(r, nd, node(r, callee)->a, node(r, callee)->sym, DEF_FN | DEF_VARIANT));
    } else if (sym == 0) {
        walk(r, callee);
    } else if (!(node(r, nd)->flags & CALL_FLAG_INTRINSIC) && !list_has(&r->inner_fns, sym)) {
        uint32_t called = plain_name(r, nd, sym, DEF_ANY);
        node(r, nd)->sym = called;
        if (callee != 0 && node(r, callee)->kind == ND_IDENT) { node(r, callee)->sym = called; r->done[callee] = 1; }
    }
    walk_kids(r, nd);
}

static void walk_pattern(Names *r, uint32_t pat) {
    uint32_t sym = node(r, pat)->sym, ty = node(r, pat)->sym2;
    if (node(r, pat)->op == ARM_TYPE) { uint32_t name = type_name(r, pat, sym); node(r, pat)->sym = name; return; }
    if (node(r, pat)->op != 0 || sym == 0) return;
    if (ty == 0) {
        // `IoError =>` in a `match` on `str | IoError`
        if (lookup(r, sym, DEF_VARIANT | DEF_CONST, ext_of(r, pat)) == DEF_NONE) {
            uint32_t name = type_name(r, pat, sym);
            node(r, pat)->sym = name;
            return;
        }
        if (strcmp(str_of(r, sym), "_") != 0) {
            uint32_t name = plain_name(r, pat, sym, DEF_VARIANT | DEF_CONST);
            node(r, pat)->sym = name;
        }
        return;
    }
    if (!strchr(str_of(r, ty), '.') && prefix_module(r, pat, ty) >= 0) { // `m.Variant`
        int32_t d = member(r, pat, ty, sym, DEF_VARIANT | DEF_CONST | DEF_TYPE);
        node(r, pat)->sym2 = 0;
        if (d >= 0) node(r, pat)->sym = renamed(r, sym, r->defs[d].name);
        return;
    }
    uint32_t name = type_name(r, pat, ty);
    node(r, pat)->sym2 = name;
    uint32_t v = variant_of(r, name, sym);
    if (v != 0) node(r, pat)->sym = v;
}

static void leave(Names *r, uint32_t vars, uint32_t fns) {
    r->vars.n = vars;
    r->inner_fns.n = fns;
}

static void walk_arm(Names *r, uint32_t arm) {
    for (uint32_t pat = arm; pat != 0; pat = node(r, pat)->c) walk_pattern(r, pat);
    uint32_t vars = r->vars.n;
    for (uint32_t i = 0; i < node(r, arm)->kids_len; i++) list_push(&r->vars, node(r, kid(r, arm, i))->sym);
    walk(r, node(r, arm)->b);
    walk(r, node(r, arm)->a);
    leave(r, vars, r->inner_fns.n);
}

// Parameters, fields, and bindings. The names of parameters are visible from here on.
static void walk_params(Names *r, uint32_t nd) {
    for (uint32_t i = 0; i < node(r, nd)->kids_len; i++) {
        uint32_t p = kid(r, nd, i);
        set_type2(r, p);
        walk(r, node(r, p)->a);
        if (node(r, p)->sym != 0) list_push(&r->vars, node(r, p)->sym);
    }
}

static void set_bounds(Names *r, uint32_t nd) {
    for (uint32_t i = 0; i < r->mods->n_bounds; i++) {
        if (r->mods->bounds[i].fn != nd) continue;
        uint32_t t = type_name(r, nd, r->mods->bounds[i].proto);
        r->mods->bounds[i].proto = t;
    }
}

static void walk_fn(Names *r, uint32_t nd) {
    Node fn = *node(r, nd);
    uint32_t vars = r->vars.n, fns = r->inner_fns.n, from = r->vars_from;
    SymList params = r->type_params;
    uint64_t renames = r->renames;
    r->vars_from = vars;
    r->renames = 0;
    // A method has the type that it belongs to in `d`, and a generic function its type parameters
    bool is_generic = fn.flags & FN_FLAG_GENERIC;
    if (fn.d != 0 && !is_generic && !(fn.flags & FN_FLAG_EXTERN)) {
        uint32_t t = type_name(r, nd, fn.d);
        node(r, nd)->d = t;
    }
    SymList own_params = { 0 };
    if (fn.flags & FN_FLAG_GENERIC) own_params = type_params_of(r, nd);
    if (own_params.n > 0) r->type_params = own_params;
    set_bounds(r, nd);
    if (fn.flags & FN_FLAG_GPU) list_push(&r->vars, sym_of(r, "gpu"));
    walk_params(r, nd);
    set_type2(r, nd);
    uint32_t needs = (uint32_t)fn.ival;
    for (uint32_t i = 0; needs != 0 && i < node(r, needs)->kids_len; i++) {
        uint32_t n = kid(r, needs, i);
        set_type(r, n);
        if (i == 0) node(r, needs)->sym = node(r, n)->sym;
    }
    walk(r, fn.b);
    if (fn.c != 0) {
        list_push(&r->vars, sym_of(r, "result"));
        walk(r, fn.c);
        r->vars.n--;
    }
    walk(r, fn.a);
    leave(r, vars, fns);
    if (r->renames != 0) {
        node(r, nd)->sig_hash = rama_hash_mix(fn.sig_hash, r->renames);
        node(r, nd)->body_hash = rama_hash_mix(fn.body_hash, r->renames);
    }
    free(own_params.v);
    r->renames = rama_hash_mix(renames, r->renames);
    r->vars_from = from;
    r->type_params = params;
}

// Nodes that bring names into scope. Returns false for every other node.
static bool walk_scope(Names *r, uint32_t nd) {
    Node n = *node(r, nd);
    uint32_t vars = r->vars.n, fns = r->inner_fns.n;
    switch (n.kind) {
    case ND_BLOCK:
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t s = kid(r, nd, i);
            if (node(r, s)->kind == ND_FN) list_push(&r->inner_fns, node(r, s)->sym);
        }
        walk_kids(r, nd);
        break;
    case ND_FN: walk_fn(r, nd); return true;
    case ND_LET: // visible until the end of the block
        walk(r, n.a);
        set_type2(r, nd);
        list_push(&r->vars, n.sym);
        return true;
    case ND_LET_TUPLE:
        walk(r, n.a);
        walk_params(r, nd);
        return true;
    case ND_FOR:
        walk(r, n.a);
        walk(r, n.b);
        list_push(&r->vars, n.sym);
        walk(r, n.c);
        break;
    case ND_LAMBDA:
        walk_params(r, nd);
        walk(r, n.a);
        break;
    case ND_P_FORALL:
    case ND_REGION:
        set_type2(r, nd);
        list_push(&r->vars, n.sym);
        walk(r, n.a);
        break;
    case ND_PROOF:
        walk_params(r, nd);
        walk(r, n.a);
        walk(r, n.b);
        break;
    case ND_TEST:
    case ND_FUZZ:
        for (uint32_t i = 0; i < n.kids_len; i++) walk_kids(r, kid(r, nd, i));
        if (n.b != 0) walk_params(r, n.b);
        walk(r, n.a);
        break;
    case ND_ENUM:
    case ND_INDUCTIVE:
        if (n.a != 0) walk_params(r, n.a);
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t from = r->vars.n, v = kid(r, nd, i);
            walk_params(r, v);
            walk(r, node(r, v)->a);
            leave(r, from, fns);
        }
        break;
    default: return false;
    }
    leave(r, vars, fns);
    return true;
}

static void walk(Names *r, uint32_t nd) {
    if (nd == 0 || nd >= r->n_nodes || r->done[nd]) return;
    Node n = *node(r, nd);
    if (n.kind == ND_FIELD_GET) { walk_field(r, nd, DEF_FN | DEF_CONST | DEF_VARIANT); return; }
    r->done[nd] = 1;
    if (walk_scope(r, nd)) return;
    switch (n.kind) {
    case ND_IDENT: walk_ident(r, nd, DEF_FN | DEF_CONST | DEF_VARIANT); return;
    case ND_CALL: walk_call(r, nd); return;
    case ND_MATCH:
        walk(r, n.a);
        for (uint32_t i = 0; i < n.kids_len; i++) walk_arm(r, kid(r, nd, i));
        return;
    case ND_STRUCT_LIT:
        set_type(r, nd);
        for (uint32_t i = 0; i < n.kids_len; i++) walk(r, node(r, kid(r, nd, i))->a);
        return;
    case ND_PROVIDE:
    case ND_STRUCT:
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t f = kid(r, nd, i);
            if (n.kind == ND_PROVIDE) set_type(r, f);
            else walk(r, node(r, f)->a); // the default value
            set_type2(r, f);
        }
        walk(r, n.a);
        return;
    case ND_IMPL:
        set_type(r, nd);
        set_bounds(r, nd);
        if (!(n.flags & FN_FLAG_GENERIC)) set_type2(r, nd); // otherwise it is `Vec<T>`
        walk_kids(r, nd);
        return;
    case ND_RULE: return; // the fields of a rule are symbols
    case ND_CONST:
    case ND_IS_A: set_type2(r, nd); [[fallthrough]];
    default:
        walk(r, n.a);
        walk(r, n.b);
        walk(r, n.c);
        walk_kids(r, nd);
    }
}

// --- The pass ---

// An imported `main` would replace the `main` of the program.
static void drop_imported_main(Names *r, uint32_t root) {
    uint32_t main_sym = sym_of(r, "main");
    int32_t own = in_module(r, r->mods->main, main_sym, DEF_FN);
    if (own < 0) return;
    uint32_t n = node(r, root)->kids_len, kept = 0;
    uint32_t *items = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    for (uint32_t i = 0; i < n; i++) {
        uint32_t nd = kid(r, root, i);
        if (node(r, nd)->kind == ND_FN && node(r, nd)->sym == main_sym && nd != r->defs[own].nd) continue;
        items[kept++] = nd;
    }
    r->dropped_main = kept != n;
    if (kept != n) ast_set_kids(r->ast, root, items, kept);
    free(items);
}

static void resolve_all(Names *r, const uint8_t *live) {
    uint32_t n = r->mods->count;
    for (uint32_t i = 0; i < r->mods->n_generated; i++) {
        ModuleGenerated g = r->mods->generated[i];
        for (uint32_t k = g.from; k < g.to; k++) r->ext_of[k] = g.has_prefix ? -(int32_t)g.ext - 1 : (int32_t)g.ext + 1;
    }
    for (uint32_t i = 0; i < r->mods->n_derived; i += 2) {
        enter_file(r, r->mods->derived[i + 1]);
        walk_kids(r, r->mods->derived[i]);
    }
    for (uint32_t m = 0; m < n; m++) {
        if ((int32_t)m == r->mods->prelude) continue;
        enter_file(r, m);
        const Module *mod = &r->mods->list[m];
        for (uint32_t i = 0; i < mod->n_items; i++) if (live[mod->items[i]]) walk(r, mod->items[i]);
    }
    for (uint32_t i = 0; i < r->n_defs; i++) node(r, r->defs[i].nd)->sym = r->defs[i].name;
}

// Runs once, after all files are loaded and before tests are expanded.
bool modules_resolve(Ast *ast, uint32_t root, Diag *diag) {
    if (!derive_impls(ast, root, diag)) return false;
    Names names = { .ast = ast, .mods = ast->mods, .diag = diag, .hit = -1, .hit2 = -1 };
    Names *r = &names;
    for (size_t i = 0; i < sizeof(builtin_names) / sizeof(builtin_names[0]); i++) sym_of(r, builtin_names[i]);
    sym_of(r, "main");
    uint32_t n = ast->mods->count;
    r->n_nodes = ast->count;
    r->n_syms = ast->sp->count;
    r->first = (int32_t *)malloc(r->n_syms * sizeof(int32_t));
    for (uint32_t i = 0; i < r->n_syms; i++) r->first[i] = -1;
    r->builtin = (uint8_t *)calloc(r->n_syms, 1);
    for (size_t i = 0; i < sizeof(builtin_names) / sizeof(builtin_names[0]); i++) r->builtin[sym_of(r, builtin_names[i])] = 1;
    r->ext_of = (int32_t *)calloc(r->n_nodes, sizeof(int32_t));
    r->done = (uint8_t *)calloc(r->n_nodes, 1);
    r->reach = (uint8_t *)calloc((size_t)n * n + 1, 1);
    r->near = (uint8_t *)calloc(n + 1, 1);
    r->far = (uint8_t *)calloc(n + 1, 1);
    uint8_t *live = (uint8_t *)calloc(r->n_nodes, 1);
    for (uint32_t i = 0; i < node(r, root)->kids_len; i++) live[kid(r, root, i)] = 1;
    for (uint32_t m = 0; m < n; m++) {
        const Module *mod = &ast->mods->list[m];
        for (uint32_t i = 0; i < mod->n_items; i++) if (live[mod->items[i]]) add_item(r, m, mod->items[i]);
    }
    drop_imported_main(r, root);
    for (uint32_t m = 0; m < n; m++) mark_reach(r, m, NULL, r->reach + (size_t)m * n);
    if (ast->mods->prefixed) find_captured(r);
    if (choose_names(r) || ast->mods->prefixed || r->dropped_main) resolve_all(r, live);
    free(live);
    free(r->defs);
    free(r->first);
    free(r->builtin);
    free(r->ext_of);
    free(r->done);
    free(r->reach);
    free(r->near);
    free(r->far);
    free(r->vars.v);
    free(r->inner_fns.v);
    return !diag->had_error;
}
