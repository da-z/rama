#include "rama.h"
#include <sys/mman.h>
#include <stdarg.h>

// =============================================================================
// Semantic Analysis, QTT Ownership/Linearity/Borrow/Region Safety,
// Static Capability (`needs`/`provide`) & Trait Resolution, Match Exhaustiveness
// =============================================================================

typedef struct {
    uint32_t name;
    uint32_t ret_ty;
    uint32_t recv_ty;
    uint32_t needs_syms[32];
    uint32_t needs_count;
    bool explicit_needs;
    bool root_needs; // entry point without `needs`: only `Ffi` is inferred, every `proto` must be provided
    uint16_t flags;
    uint32_t node;
    uint32_t param_count;
    uint16_t param_flags[256];
} FnSig;

typedef struct {
    uint32_t name;
    uint32_t node;
    uint32_t field_count;
    uint32_t fields[128];
    uint32_t field_tys[128];
} StructInfo;

typedef struct {
    uint32_t name;
    uint32_t node;
    uint32_t var_count;
    uint32_t vars[64];
    uint32_t var_arity[64];
    uint32_t var_pay_ty[64];
    bool is_inductive;
} EnumInfo;

typedef struct {
    uint32_t id;
    uint32_t name;
    uint32_t ty;
    bool is_int;    // a whole number, when `ty` is 0
    uint16_t flags; // VAR_FLAG_MUT, VAR_FLAG_OWN, VAR_FLAG_GHOST
    bool moved;
    int region_depth;
    bool region_owned;
    bool bounded_nonneg;
    uint32_t bounded_by_id; // for checkfree BCE: known var < len(container LocalVar.id)
    bool fresh_unique;      // freshly allocated local container not yet aliased/escaped
    uint32_t slice_owner_sym; // if bound to a[lo..hi], symbol of owning container
} LocalVar;

typedef struct {
    Ast *ast;
    Diag *diag;
    FnSig *fns;
    uint32_t fn_count, fn_cap;
    uint32_t *fn_ht;
    uint32_t fn_ht_mask;
    uint32_t root;
    StructInfo *structs;
    uint32_t struct_count, struct_cap;
    EnumInfo *enums;
    uint32_t enum_count, enum_cap;
    uint32_t *protos;
    uint32_t proto_count, proto_cap;
    uint32_t *const_syms;
    uint8_t *const_kinds;
    int64_t *const_vals;
    uint32_t const_count, const_cap;
    uint32_t *mono_fns;
    uint32_t mono_count, mono_cap;
    // Active scopes inside current function
    LocalVar locals[256];
    uint32_t local_count;
    uint32_t next_local_id;
    int region_depth;
    uint32_t active_providers[64];
    uint32_t active_provider_impls[64];
    uint32_t active_provider_count;
    uint32_t cur_fn_needs[32];
    uint32_t cur_fn_ret_ty;
    uint32_t cur_fn_needs_count;
    bool cur_fn_gpu;
    bool in_quote; // names in quoted code get their meaning where it is used
    bool cur_fn_checkfree;
    bool cur_fn_abortfree;
    bool cur_fn_safe;
    bool cur_fn_trusted;
    uint32_t cur_fn_req;
    uint32_t sym_str;
    uint32_t sym_bytes;
    uint32_t sym_bool;
    uint32_t sym_f64;
    uint32_t sym_vec_u8;
    uint32_t sym_vec_i32;
    uint32_t sym_str_concat;
    uint32_t sym_int_to_str;
    uint32_t sym_f64_to_str;
    uint32_t sym_str_eq;
    uint32_t sym_str_cmp;
    uint32_t sym_assert;
    uint32_t sym_assert_eq;
    uint32_t *lists; // list literals that have not yet got the type their place asks for
    uint32_t n_lists;
} Sema;

static void sema_fn_ht_rebuild(Sema *s, uint32_t nb) {
    free(s->fn_ht);
    s->fn_ht = (uint32_t *)calloc(nb, sizeof(uint32_t));
    s->fn_ht_mask = nb - 1;
    for (uint32_t i = 0; i < s->fn_count; i++) {
        uint32_t idx = (s->fns[i].name * 2654435761U) & s->fn_ht_mask;
        while (s->fn_ht[idx]) idx = (idx + 1) & s->fn_ht_mask;
        s->fn_ht[idx] = i + 1;
    }
}

static FnSig *find_fn(Sema *s, uint32_t name) {
    if (!s->fn_ht) return NULL;
    uint32_t idx = (name * 2654435761U) & s->fn_ht_mask;
    while (s->fn_ht[idx]) {
        uint32_t id = s->fn_ht[idx] - 1;
        if (s->fns[id].name == name) return &s->fns[id];
        idx = (idx + 1) & s->fn_ht_mask;
    }
    return NULL;
}

static void mark_moved(Sema *s, LocalVar *lv) {
    lv->moved = true;
    uint32_t i = (uint32_t)(lv - s->locals);
    while ((s->locals[i].flags & VAR_FLAG_NARROWED) && i > 0) { // also the variable with all its types
        uint32_t name = s->locals[i].name;
        do i--; while (i > 0 && s->locals[i].name != name);
        if (s->locals[i].name == name) s->locals[i].moved = true;
    }
}

static StructInfo *find_struct(Sema *s, uint32_t name) {
    if (!name) return NULL;
    for (uint32_t i = 0; i < s->struct_count; i++) {
        if (s->structs[i].name == name) return &s->structs[i];
    }
    return NULL;
}

// Is `name` a struct without fields, whose name is also its value, as in `return NotFound`?
static bool is_plain_struct(Sema *s, uint32_t name) {
    StructInfo *st = find_struct(s, name);
    return st && st->field_count == 0;
}

static bool struct_has_field(Sema *s, const StructInfo *st, uint32_t fsym) {
    Node *sn = &s->ast->nodes[st->node];
    for (uint32_t f = 0; f < sn->kids_len; f++) {
        uint32_t fnd = s->ast->kids[sn->kids_off + f];
        if (s->ast->nodes[fnd].sym == fsym) return true;
    }
    return false;
}

static void check_struct_field(Sema *s, const StructInfo *st, uint32_t fsym, uint32_t line) {
    if (st && fsym && !struct_has_field(s, st, fsym)) {
        char msg[192];
        snprintf(msg, sizeof(msg), "struct '%s' has no field '%s'",
                 strpool_get(s->ast->sp, st->name),
                 strpool_get(s->ast->sp, fsym));
        diag_error(s->diag, s->ast->filename, line, "unknown_field", msg);
    }
}

static EnumInfo *find_enum_by_name(Sema *s, uint32_t ename) {
    if (!ename) return NULL;
    for (uint32_t i = 0; i < s->enum_count; i++) {
        if (s->enums[i].name == ename) return &s->enums[i];
    }
    return NULL;
}

static EnumInfo *find_enum_by_variant(Sema *s, uint32_t vname) {
    for (uint32_t i = 0; i < s->enum_count; i++) {
        Node *en = &s->ast->nodes[s->enums[i].node];
        for (uint32_t v = 0; v < en->kids_len; v++) {
            uint32_t vnd = s->ast->kids[en->kids_off + v];
            if (s->ast->nodes[vnd].sym == vname) return &s->enums[i];
        }
    }
    return NULL;
}

// A pattern that names a `const` becomes its value; any other name must be a variant.
static void resolve_const_pat(Sema *s, uint32_t nd) {
    Node *pn = &s->ast->nodes[nd];
    if (pn->op != 0 || !pn->sym || pn->sym2) return;
    const char *name = strpool_get(s->ast->sp, pn->sym);
    if (strcmp(name, "_") == 0 || find_enum_by_variant(s, pn->sym)) return;
    for (uint32_t i = 0; i < s->const_count; i++) {
        if (s->const_syms[i] != pn->sym) continue;
        uint8_t kind = s->const_kinds[i];
        pn->op = kind == 3 ? 2 : 1;
        pn->sym = kind == 3 ? (uint32_t)s->const_vals[i] : 0;
        pn->ival = kind == 3 ? 0 : s->const_vals[i];
        if (kind == 2) pn->flags |= ARM_FLAG_BOOL;
        return;
    }
    char msg[256];
    snprintf(msg, sizeof(msg), "'%s' is not a variant or a constant; `_` matches every other value", name);
    diag_error(s->diag, s->ast->filename, pn->line, "unknown_variant", msg);
}

static void check_match_pat(Sema *s, Node pn, bool has_guard,
                            EnumInfo **matched_enum, bool *has_wildcard, bool *covered) {
    if (pn.op == 2 && !find_fn(s, s->sym_str_eq)) {
        diag_error(s->diag, s->ast->filename, pn.line, "undefined_fn",
                   "string match pattern requires 'str_eq' from std/prelude.rama");
    }
    if (pn.op != 0 || !pn.sym) return;
    const char *pname = strpool_get(s->ast->sp, pn.sym);
    if (!pn.sym2 && strcmp(pname, "_") == 0) {
        if (!has_guard) *has_wildcard = true;
        return;
    }
    EnumInfo *ei = NULL;
    uint32_t vidx = 0;
    bool found_v = false;
    if (pn.sym2) {
        ei = find_enum_by_name(s, pn.sym2);
        if (!ei) {
            char msg[192];
            snprintf(msg, sizeof(msg), "unknown enum '%s' in match pattern",
                     strpool_get(s->ast->sp, pn.sym2));
            diag_error(s->diag, s->ast->filename, pn.line, "unknown_variant", msg);
            return;
        }
        Node *en = &s->ast->nodes[ei->node];
        for (uint32_t v = 0; v < en->kids_len; v++) {
            uint32_t vnd = s->ast->kids[en->kids_off + v];
            if (s->ast->nodes[vnd].sym == pn.sym) {
                found_v = true;
                vidx = v;
                break;
            }
        }
        if (!found_v) {
            char msg[192];
            snprintf(msg, sizeof(msg), "enum '%s' has no variant '%s'",
                     strpool_get(s->ast->sp, ei->name), pname);
            diag_error(s->diag, s->ast->filename, pn.line, "unknown_variant", msg);
            return;
        }
    } else {
        ei = find_enum_by_variant(s, pn.sym);
        if (!ei) return;
        Node *en = &s->ast->nodes[ei->node];
        for (uint32_t v = 0; v < en->kids_len; v++) {
            uint32_t vnd = s->ast->kids[en->kids_off + v];
            if (s->ast->nodes[vnd].sym == pn.sym) {
                found_v = true;
                vidx = v;
                break;
            }
        }
    }
    if (!*matched_enum) {
        *matched_enum = ei;
    } else if (*matched_enum != ei) {
        char msg[192];
        snprintf(msg, sizeof(msg), "match arm references enum '%s' in match on '%s'",
                 strpool_get(s->ast->sp, ei->name),
                 strpool_get(s->ast->sp, (*matched_enum)->name));
        diag_error(s->diag, s->ast->filename, pn.line, "unknown_variant", msg);
        return;
    }
    if (found_v && !has_guard && vidx < 64) covered[vidx] = true;
}

static LocalVar *find_local(Sema *s, uint32_t name) {
    for (int i = (int)s->local_count - 1; i >= 0; i--) {
        if (s->locals[i].name == name) return &s->locals[i];
    }
    return NULL;
}

static LocalVar *sema_push_local(Sema *s, uint32_t name) {
    if (s->local_count >= 256) return NULL;
    LocalVar *lv = &s->locals[s->local_count++];
    memset(lv, 0, sizeof(*lv));
    lv->id = ++s->next_local_id;
    lv->name = name;
    return lv;
}

static bool has_provider(Sema *s, uint32_t srv) {
    if (srv == 0) return true;
    for (uint32_t i = 0; i < s->cur_fn_needs_count; i++) {
        if (s->cur_fn_needs[i] == srv) return true;
    }
    for (uint32_t i = 0; i < s->active_provider_count; i++) {
        if (s->active_providers[i] == srv) return true;
    }
    return false;
}

static bool cur_fn_declares_need(Sema *s, uint32_t srv) {
    for (uint32_t i = 0; i < s->cur_fn_needs_count; i++) {
        if (s->cur_fn_needs[i] == srv) return true;
    }
    return false;
}

static uint32_t extract_needs_list(Ast *ast, uint32_t needs_node, uint32_t *out, uint32_t max_n) {
    if (needs_node == 0) return 0;
    Node *nn = &ast->nodes[needs_node];
    if (nn->kind != ND_NEEDS) {
        if (max_n > 0) { out[0] = needs_node; return 1; }
        return 0;
    }
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < nn->kids_len && cnt < max_n; i++) {
        out[cnt++] = ast->nodes[ast->kids[nn->kids_off + i]].sym;
    }
    return cnt;
}

static uint32_t lookup_provider_impl(Sema *s, uint32_t srv) {
    for (int i = (int)s->active_provider_count - 1; i >= 0; i--) {
        if (s->active_providers[i] == srv) return s->active_provider_impls[i];
    }
    return 0;
}

static bool is_proto_sym(const Sema *s, uint32_t sym) {
    if (!sym) return false;
    for (uint32_t i = 0; i < s->proto_count; i++) {
        if (s->protos[i] == sym) return true;
    }
    return false;
}

static bool is_root_fn_name(const char *nm) {
    return strcmp(nm, "main") == 0 || strcmp(nm, "__rama_user_main") == 0 ||
           strncmp(nm, "__rama_t_", 9) == 0 || strncmp(nm, "__rama_tp_", 10) == 0 ||
           strncmp(nm, "__rama_f_", 9) == 0;
}

static bool fn_add_need(FnSig *fs, uint32_t srv) {
    if (!srv) return false;
    for (uint32_t i = 0; i < fs->needs_count; i++) {
        if (fs->needs_syms[i] == srv) return false;
    }
    if (fs->needs_count < 32) {
        fs->needs_syms[fs->needs_count++] = srv;
        return true;
    }
    return false;
}

static void register_fn(Sema *s, uint32_t nd) {
    if (s->fn_count >= s->fn_cap) {
        if (s->fn_cap) { fprintf(stderr, "error: the program has too many functions\n"); exit(1); }
        s->fn_cap = 1u << 20;
        s->fns = (FnSig *)reserve_memory(s->fn_cap * sizeof(FnSig));
    }
    Node *n = &s->ast->nodes[nd];
    FnSig *fs = &s->fns[s->fn_count++];
    memset(fs, 0, sizeof(*fs));
    fs->name = n->sym;
    fs->ret_ty = n->sym2;
    fs->recv_ty = n->d;
    fs->needs_count = extract_needs_list(s->ast, (uint32_t)n->ival, fs->needs_syms, 32);
    fs->explicit_needs = (n->ival != 0) || ((n->flags & FN_FLAG_PURE) != 0);
    fs->root_needs = !fs->explicit_needs && is_root_fn_name(strpool_get(s->ast->sp, n->sym));
    fs->flags = n->flags;
    fs->node = nd;
    fs->param_count = n->kids_len < 256 ? n->kids_len : 256;
    for (uint32_t i = 0; i < fs->param_count; i++) {
        uint32_t pn = s->ast->kids[n->kids_off + i];
        fs->param_flags[i] = s->ast->nodes[pn].flags;
    }
    if (!s->fn_ht || s->fn_count * 2 >= s->fn_ht_mask + 1) {
        sema_fn_ht_rebuild(s, s->fn_ht ? (s->fn_ht_mask + 1) * 2 : 512);
    } else {
        uint32_t idx = (fs->name * 2654435761U) & s->fn_ht_mask;
        while (s->fn_ht[idx]) idx = (idx + 1) & s->fn_ht_mask;
        s->fn_ht[idx] = s->fn_count;
    }
}

static void sema_expr(Sema *s, uint32_t nd, bool is_return_pos);
static void sema_stmt(Sema *s, uint32_t nd);
static bool is_alts(Sema *s, uint32_t ty);
static void try_alts(Sema *s, uint32_t nd, uint32_t ty);
static void ask_alts(Sema *s, uint32_t nd);
static void to_alts(Sema *s, uint32_t want, uint32_t value, const char *what);
static void check_type(Sema *s, uint32_t want, uint32_t value, const char *what);
static void settle_lists(Sema *s, uint32_t want, uint32_t nd);
static void to_alts(Sema *s, uint32_t want, uint32_t nd, const char *what);
static uint32_t alt_for(Sema *s, uint32_t want, uint32_t have);
static bool check_one_type(Sema *s, uint32_t nd, uint32_t ty);
typedef enum { VALUE_UNKNOWN, VALUE_INT, VALUE_STR, VALUE_BOOL, VALUE_FLOAT, VALUE_VEC, VALUE_NAMED, VALUE_ALTS } ValueKind;
static ValueKind value_kind(Sema *s, uint32_t ty);
static uint32_t list_ty(Sema *s, uint32_t nd);
static uint32_t value_ty(Sema *s, uint32_t nd);
static void type_error(Sema *s, uint32_t line, const char *code, const char *fmt, ...);
static const char *ty_str(Sema *s, uint32_t ty);

static bool check_operands(Sema *s, uint32_t op, uint32_t x, uint32_t y);
static uint32_t proto_node(const Ast *ast, uint32_t root, uint32_t name);
static uint32_t call_target(Sema *s, uint32_t nd);
static uint32_t variant_ty(Sema *s, uint32_t name);
static uint32_t tuple_ty(Sema *s, const uint32_t *values, uint32_t count);
static void check_same_type(Sema *s, uint32_t nd);
static bool check_branches(Sema *s, uint32_t want, uint32_t value, const char *what);
static bool is_open_list(Sema *s, uint32_t ty);
static uint32_t method_sym(Sema *s, uint32_t ty, uint32_t m);

static bool expr_is_region_alloc(Sema *s, uint32_t nd) {
    if (!nd) return false;
    Node *n = &s->ast->nodes[nd];
    if (n->kind == ND_MOVE) return expr_is_region_alloc(s, n->a);
    if (n->kind == ND_CALL && n->sym) {
        const char *fn = strpool_get(s->ast->sp, n->sym);
        if (strcmp(fn, "ds_alloc") == 0 || strcmp(fn, "stack_vec_new") == 0 ||
            strcmp(fn, "region_alloc") == 0) {
            return true;
        }
    }
    if (n->kind == ND_IDENT) {
        LocalVar *lv = find_local(s, n->sym);
        if (lv && lv->region_owned) return true;
    }
    return false;
}

static uint32_t sema_vec_elem_ty(StrPool *sp, uint32_t ty) {
    if (!ty) return 0;
    const char *ts = strpool_get(sp, ty);
    size_t tl = strlen(ts);
    if (tl > 5 && memcmp(ts, "Vec<", 4) == 0 && ts[tl - 1] == '>') {
        char buf[256];
        size_t inner = tl - 5;
        if (inner >= sizeof(buf)) inner = sizeof(buf) - 1;
        memcpy(buf, ts + 4, inner);
        buf[inner] = '\0';
        // Packed elements widen to `i64` when read
        if (strcmp(buf, "u8") == 0 || strcmp(buf, "i32") == 0) return strpool_intern_cstr(sp, "i64");
        return strpool_intern_cstr(sp, buf);
    }
    return 0;
}

static uint32_t sema_base_ty(StrPool *sp, uint32_t ty) {
    if (!ty) return 0;
    const char *ts = strpool_get(sp, ty);
    if (strcmp(ts, "Vec<u8>") == 0) return strpool_intern_cstr(sp, "Bytes");
    if (strcmp(ts, "Vec<i32>") == 0) return strpool_intern_cstr(sp, "Vec32");
    const char *lt = strchr(ts, '<');
    if (!lt) return ty;
    char buf[256];
    size_t bl = (size_t)(lt - ts);
    if (bl >= sizeof(buf)) bl = sizeof(buf) - 1;
    memcpy(buf, ts, bl);
    buf[bl] = '\0';
    return strpool_intern_cstr(sp, buf);
}

static uint32_t sema_subst_ty(StrPool *sp, uint32_t ty, const uint32_t *tp, const uint32_t *ta, uint32_t nt) {
    if (!ty || nt == 0) return ty;
    for (uint32_t i = 0; i < nt; i++) {
        if (ty == tp[i]) return ta[i];
    }
    const char *ts = strpool_get(sp, ty);
    int depth = 0;
    for (const char *q = ts; *q; q++) { // `T | NotFound`
        if (*q == '<') depth++;
        else if (*q == '>') depth--;
        if (depth || strncmp(q, " | ", 3) != 0) continue;
        char part[1024];
        snprintf(part, sizeof(part), "%.*s", (int)(q - ts), ts);
        uint32_t first = sema_subst_ty(sp, strpool_intern_cstr(sp, part), tp, ta, nt);
        uint32_t rest = sema_subst_ty(sp, strpool_intern_cstr(sp, q + 3), tp, ta, nt);
        snprintf(part, sizeof(part), "%s | %s", strpool_get(sp, first), strpool_get(sp, rest));
        return strpool_intern_cstr(sp, part);
    }
    const char *lt = strchr(ts, '<');
    if (!lt) return ty;
    size_t tl = strlen(ts);
    if (ts[tl - 1] != '>') return ty;
    char out[256];
    size_t bl = (size_t)(lt - ts);
    if (bl + 2 >= sizeof(out)) return ty;
    memcpy(out, ts, bl);
    size_t pos = bl;
    out[pos++] = '<';
    const char *p = lt + 1;
    const char *end = ts + tl - 1;
    int cnt = 0;
    while (p < end) {
        const char *st = p;
        int d = 0;
        while (p < end && !(d == 0 && *p == ',')) {
            if (*p == '<') d++;
            else if (*p == '>') d--;
            p++;
        }
        char sub[128];
        size_t sl = (size_t)(p - st);
        if (sl >= sizeof(sub)) sl = sizeof(sub) - 1;
        memcpy(sub, st, sl);
        sub[sl] = '\0';
        uint32_t ssym = strpool_intern_cstr(sp, sub);
        uint32_t rsym = sema_subst_ty(sp, ssym, tp, ta, nt);
        const char *rs = strpool_get(sp, rsym);
        if (cnt > 0 && pos + 1 < sizeof(out)) out[pos++] = ',';
        size_t rl = strlen(rs);
        if (pos + rl + 2 < sizeof(out)) { memcpy(out + pos, rs, rl); pos += rl; }
        cnt++;
        if (p < end && *p == ',') p++;
    }
    if (pos + 2 < sizeof(out)) { out[pos++] = '>'; out[pos] = '\0'; }
    else out[sizeof(out) - 1] = '\0';
    return strpool_intern_cstr(sp, out);
}

// The function that `x.foo(y)` calls when the type of `x` has no method `foo` (see `walk_method_call`)
static uint32_t free_fn_sym(const Node *call) { return call->ival > 0 ? (uint32_t)call->ival : call->sym; }

// Makes `x.foo(y)` the call `foo(x, y)`.
// `json! { "hut": hut }` calls `hut.to_data()`, so a type without `impl Data` gets a message about that.
static void check_data_call(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    if (strcmp(strpool_get(s->ast->sp, n.sym), "to_data") != 0 || !proto_node(s->ast, s->root, strpool_intern_cstr(s->ast->sp, "Data"))) return;
    uint32_t ty = value_ty(s, n.a);
    if (!ty) type_error(s, n.line, "unknown_type", "the type of a value that becomes data is not known here: store it with `let x: T = ..` first%s", "", "");
    else type_error(s, n.line, "missing_impl", "a value becomes data here, and `%s` has no `impl Data`", strpool_get(s->ast->sp, ty), "");
}

// Is `name` in `name.method(..)` a value, such as a variant or a struct without fields, and not a type?
static bool is_value_name(Sema *s, uint32_t name, uint32_t method, uint32_t given) {
    if (find_local(s, name)) return false;
    uint32_t ty = is_plain_struct(s, name) ? name : find_struct(s, name) || proto_node(s->ast, s->root, name) ? 0 : variant_ty(s, name);
    uint32_t ms = ty ? method_sym(s, ty, method) : 0;
    const FnSig *f = ms ? find_fn(s, ms) : NULL;
    return f && ast_takes_self(s->ast, f->node) && s->ast->nodes[f->node].kids_len == given; // `given` counts the value in front of the dot
}

static bool call_free_fn(Sema *s, uint32_t nd) {
    Node *n = &s->ast->nodes[nd];
    uint32_t sym = free_fn_sym(n);
    if (n->ival < 0) {
        const ModuleLate *l = &s->ast->mods->late[-n->ival - 1];
        diag_error(s->diag, s->ast->mods->list[l->mod].path, n->line, l->code, l->msg);
    } else if (!find_fn(s, sym)) {
        check_data_call(s, nd);
        return false;
    }
    n->ival = 0;
    n->sym = sym;
    n->op = 0;
    return true;
}

uint32_t sema_clone_ast_subst(Ast *ast, uint32_t nd, const uint32_t *tp, const uint32_t *ta, uint32_t nt) {
    if (!nd) return 0;
    Node orig = ast->nodes[nd];
    uint32_t cp = ast_new(ast, orig.kind, orig.line);
    ast->nodes[cp].op = orig.op;
    ast->nodes[cp].flags = orig.flags;
    ast->nodes[cp].sym = orig.sym;
    ast->nodes[cp].sym2 = orig.sym2;
    ast->nodes[cp].ival = orig.ival;
    ast->nodes[cp].d = orig.d;
    if (orig.kind == ND_FN || orig.kind == ND_PARAM || orig.kind == ND_LET || orig.kind == ND_CALL || orig.kind == ND_IS_A) {
        if (orig.sym2) ast->nodes[cp].sym2 = sema_subst_ty(ast->sp, orig.sym2, tp, ta, nt);
    }
    if (orig.kind == ND_IDENT && orig.sym) {
        ast->nodes[cp].sym = sema_subst_ty(ast->sp, orig.sym, tp, ta, nt);
    }
    uint32_t ca = orig.a ? sema_clone_ast_subst(ast, orig.a, tp, ta, nt) : 0;
    uint32_t cb = orig.b ? sema_clone_ast_subst(ast, orig.b, tp, ta, nt) : 0;
    uint32_t cc = orig.c ? sema_clone_ast_subst(ast, orig.c, tp, ta, nt) : 0;
    ast->nodes[cp].a = ca;
    ast->nodes[cp].b = cb;
    ast->nodes[cp].c = cc;
    if (orig.kids_len > 0) {
        uint32_t *nk = (uint32_t *)malloc(orig.kids_len * sizeof(uint32_t));
        for (uint32_t i = 0; i < orig.kids_len; i++) {
            uint32_t kid = ast->kids[orig.kids_off + i];
            if (i == 0 && orig.a && kid == orig.a) nk[i] = ca;
            else nk[i] = sema_clone_ast_subst(ast, kid, tp, ta, nt);
        }
        ast_set_kids(ast, cp, nk, orig.kids_len);
        free(nk);
    }
    return cp;
}

static uint32_t sema_split_csv_syms(StrPool *sp, uint32_t csv_sym, uint32_t *out, uint32_t cap) {
    if (!csv_sym) return 0;
    const char *s = strpool_get(sp, csv_sym);
    uint32_t cnt = 0;
    const char *p = s;
    while (*p && cnt < cap) {
        const char *st = p;
        int d = 0;
        while (*p && !(d == 0 && *p == ',')) {
            if (*p == '<') d++;
            else if (*p == '>') d--;
            p++;
        }
        char buf[128];
        size_t l = (size_t)(p - st);
        if (l >= sizeof(buf)) l = sizeof(buf) - 1;
        memcpy(buf, st, l);
        buf[l] = '\0';
        out[cnt++] = strpool_intern_cstr(sp, buf);
        if (*p == ',') p++;
    }
    return cnt;
}

// Adds a function that the compiler wrote itself; it is checked after the others.
static void add_generated_fn(Sema *s, uint32_t nd) {
    register_fn(s, nd);
    if (s->mono_count >= s->mono_cap) {
        s->mono_cap = s->mono_cap ? s->mono_cap * 2 : 32;
        s->mono_fns = (uint32_t *)realloc(s->mono_fns, s->mono_cap * sizeof(uint32_t));
    }
    s->mono_fns[s->mono_count++] = nd;
}

static uint32_t sema_instantiate_generic(Sema *s, uint32_t gen_nd, const uint32_t *tp, const uint32_t *ta, uint32_t nt) {
    StrPool *sp = s->ast->sp;
    char mbuf[256];
    size_t pos = (size_t)snprintf(mbuf, sizeof(mbuf), "%s", strpool_get(sp, s->ast->nodes[gen_nd].sym));
    for (uint32_t i = 0; i < nt; i++) {
        const char *ts = strpool_get(sp, ta[i]);
        size_t tl = strlen(ts);
        if (pos + tl + 3 < sizeof(mbuf)) {
            mbuf[pos++] = '_'; mbuf[pos++] = '_';
            memcpy(mbuf + pos, ts, tl);
            pos += tl;
        }
    }
    mbuf[pos] = '\0';
    uint32_t msym = strpool_intern_cstr(sp, mbuf);
    if (find_fn(s, msym)) return msym;
    uint32_t clone = sema_clone_ast_subst(s->ast, gen_nd, tp, ta, nt);
    s->ast->nodes[clone].sym = msym;
    s->ast->nodes[clone].flags &= (uint16_t)(~FN_FLAG_GENERIC);
    s->ast->nodes[clone].d = 0;
    add_generated_fn(s, clone);
    FnSig *made = find_fn(s, msym);
    const FnSig *gen = find_fn(s, s->ast->nodes[gen_nd].sym);
    for (uint32_t k = 0; made && gen && k < gen->needs_count; k++) fn_add_need(made, gen->needs_syms[k]);
    return msym;
}

// The enum of the variant `name`, or 0
static uint32_t variant_ty(Sema *s, uint32_t name) {
    const EnumInfo *e = find_enum_by_variant(s, name);
    return e ? e->name : 0;
}

static uint32_t sema_infer_ty(Sema *s, uint32_t nd) {
    if (!nd) return 0;
    Node *n = &s->ast->nodes[nd];
    if (n->kind == ND_STR || n->kind == ND_FSTR) return s->sym_str;
    if (n->kind == ND_BOOL || n->kind == ND_IS_A) return s->sym_bool;
    if (n->kind == ND_FLOAT) return s->sym_f64;
    if (n->kind == ND_UNOP && n->op == TOK_MINUS && sema_infer_ty(s, n->a) == s->sym_f64) return s->sym_f64;
    if (n->kind == ND_BINOP) {
        if (n->op == TOK_EQEQ || n->op == TOK_NEQ || n->op == TOK_LT ||
            n->op == TOK_LE || n->op == TOK_GT || n->op == TOK_GE ||
            n->op == TOK_ANDAND || n->op == TOK_OROR) return s->sym_bool;
        if (sema_infer_ty(s, n->a) == s->sym_f64 || sema_infer_ty(s, n->b) == s->sym_f64) return s->sym_f64;
        if (n->op == TOK_STAR && sema_infer_ty(s, n->a) == s->sym_str) return s->sym_str;
    }
    if (n->kind == ND_STRUCT_LIT) return n->sym;
    if (n->kind == ND_BLOCK && n->sym2) return n->sym2;
    if (n->kind == ND_MAP_LIT) return strpool_intern_cstr(s->ast->sp, "Map");
    if (n->kind == ND_VEC_LIT) {
        if (n->sym2) return n->sym2;
        return list_ty(s, nd);
    }
    if (n->kind == ND_SLICE) return sema_infer_ty(s, n->a);
    if (n->kind == ND_INDEX) {
        uint32_t ety = sema_vec_elem_ty(s->ast->sp, sema_infer_ty(s, n->a));
        if (ety) return ety;
        return 0;
    }
    if (n->kind == ND_IDENT) {
        LocalVar *lv = find_local(s, n->sym);
        if (n->ival > (lv ? (int64_t)lv->id : 0)) return n->sym2; // its variable is gone, and `lv` is another one
        if (lv) return lv->ty;
        for (uint32_t i = 0; i < s->const_count; i++) {
            if (s->const_syms[i] == n->sym) {
                if (s->const_kinds[i] == 3) return s->sym_str;
                if (s->const_kinds[i] == 2) return s->sym_bool;
                return 0;
            }
        }
        if (is_plain_struct(s, n->sym)) return n->sym;
        return variant_ty(s, n->sym);
    }
    if (n->kind == ND_CALL && n->op == 3) { // `Clock.now_ns()`, with a `Clock` that the caller provides
        uint32_t target = call_target(s, nd);
        return target ? s->ast->nodes[target].sym2 : 0;
    }
    if (n->kind == ND_CALL && n->sym) {
        if (n->sym2) {
            const char *cs = strpool_get(s->ast->sp, n->sym);
            if (strcmp(cs, "Vec__with_cap") == 0 ||
                strcmp(cs, "Vec__zeros") == 0 || strcmp(cs, "Vec__fill") == 0 ||
                strcmp(cs, "vec_view") == 0 || strcmp(cs, "Vec__split_at") == 0 ||
                strcmp(cs, "Bytes__new") == 0 || strcmp(cs, "Bytes__with_cap") == 0 ||
                strcmp(cs, "bytes_view") == 0 ||
                strcmp(cs, "Vec32__new") == 0 || strcmp(cs, "Vec32__with_cap") == 0 ||
                strcmp(cs, "vec32_view") == 0) {
                return n->sym2;
            }
        }
        const char *cn = strpool_get(s->ast->sp, n->sym);
        if (strcmp(cn, "argv") == 0) return s->sym_str;
        if (strcmp(cn, "#same") == 0) return s->sym_bool;
        if (strcmp(cn, "to_f64") == 0 || strcmp(cn, "sqrt") == 0 || strcmp(cn, "bits_to_f64") == 0 ||
            strcmp(cn, "simd_f64_dot") == 0 || strcmp(cn, "load_f32") == 0 || strcmp(cn, "store_f32") == 0 ||
            strcmp(cn, "fma_f64") == 0 || strcmp(cn, "simd_f64_sum") == 0 ||
            strcmp(cn, "simd_f32_dot") == 0 || strcmp(cn, "simd_f32_sum") == 0) return s->sym_f64;
        // These say `i64`, but give back whatever the `Vec` holds
        if (strcmp(cn, "vec_get") == 0 || strcmp(cn, "vec_pop") == 0 || strcmp(cn, "Vec__pop") == 0)
            return n->kids_len ? sema_vec_elem_ty(s->ast->sp, sema_infer_ty(s, s->ast->kids[n->kids_off])) : 0;
        FnSig *f = find_fn(s, n->sym);
        return f ? f->ret_ty : variant_ty(s, n->sym);
    }
    if (n->kind == ND_IF) {
        uint32_t tb = sema_infer_ty(s, n->b);
        if (tb && !is_open_list(s, tb)) return tb;
        uint32_t other = sema_infer_ty(s, n->c);
        return other ? other : tb;
    }
    if (n->kind == ND_MATCH) {
        uint32_t open = 0;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t arm = s->ast->kids[n->kids_off + i];
            uint32_t at = sema_infer_ty(s, s->ast->nodes[arm].a);
            if (at && !is_open_list(s, at)) return at;
            if (at) open = at;
        }
        return open;
    }
    if (n->kind == ND_BLOCK && n->kids_len > 0) {
        uint32_t last = s->ast->kids[n->kids_off + n->kids_len - 1];
        if (s->ast->nodes[last].kind == ND_EXPR_STMT) {
            return sema_infer_ty(s, s->ast->nodes[last].a);
        }
        return sema_infer_ty(s, last);
    }
    if (n->kind == ND_EXPR_STMT) return sema_infer_ty(s, n->a);
    if (n->kind == ND_BINOP) {
        if (n->op == TOK_EQEQ || n->op == TOK_NEQ || n->op == TOK_LT || n->op == TOK_LE ||
            n->op == TOK_GT || n->op == TOK_GE || n->op == TOK_ANDAND || n->op == TOK_OROR) {
            return s->sym_bool;
        }
    }
    if (n->kind == ND_UNOP && n->op == TOK_BANG) return s->sym_bool;
    if (n->kind == ND_FIELD_GET) {
        uint32_t bty = sema_infer_ty(s, n->a);
        if (bty != 0) {
            for (uint32_t i = 0; i < s->struct_count; i++) {
                if (s->structs[i].name == bty) {
                    for (uint32_t f = 0; f < s->structs[i].field_count; f++) {
                        if (s->structs[i].fields[f] == n->sym) return s->structs[i].field_tys[f];
                    }
                }
            }
        }
    }
    return 0;
}

static bool sema_eval_const(const Ast *ast, uint32_t nd, int depth, int64_t *out) {
    if (!nd || depth > 24) return false;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_BOOL) { *out = n->ival; return true; }
    if (n->kind == ND_UNOP) {
        int64_t a;
        if (!sema_eval_const(ast, n->a, depth + 1, &a)) return false;
        if (n->op == TOK_MINUS) { *out = (int64_t)(-(uint64_t)a); return true; }
        if (n->op == TOK_BANG) { *out = !a; return true; }
        return false;
    }
    if (n->kind == ND_BINOP) {
        int64_t a, b;
        if (!sema_eval_const(ast, n->a, depth + 1, &a) || !sema_eval_const(ast, n->b, depth + 1, &b)) return false;
        switch (n->op) {
        case TOK_PLUS:   *out = (int64_t)((uint64_t)a + (uint64_t)b); return true;
        case TOK_MINUS:  *out = (int64_t)((uint64_t)a - (uint64_t)b); return true;
        case TOK_STAR:   *out = (int64_t)((uint64_t)a * (uint64_t)b); return true;
        case TOK_EQEQ:   *out = (a == b); return true;
        case TOK_NEQ:    *out = (a != b); return true;
        case TOK_LT:     *out = (a < b); return true;
        case TOK_LE:     *out = (a <= b); return true;
        case TOK_GT:     *out = (a > b); return true;
        case TOK_GE:     *out = (a >= b); return true;
        case TOK_ANDAND: *out = (a && b); return true;
        case TOK_OROR:   *out = (a || b); return true;
        default: return false;
        }
    }
    return false;
}

static uint32_t sema_len_target(const Ast *ast, uint32_t nd) {
    if (!nd || ast->nodes[nd].kind != ND_CALL || ast->nodes[nd].kids_len != 1) return 0;
    const char *fn = strpool_get(ast->sp, ast->nodes[nd].sym);
    if (strcmp(fn, "vec_len") != 0 && strcmp(fn, "bytes_len") != 0 &&
        strcmp(fn, "stack_vec_len") != 0 && strcmp(fn, "str_len") != 0 &&
        strcmp(fn, "str__len") != 0 && strcmp(fn, "Bytes__len") != 0 &&
        strcmp(fn, "Vec__len") != 0 && strcmp(fn, "Vec32__len") != 0 &&
        strcmp(fn, "VecF64__len") != 0 && strcmp(fn, "len") != 0) return 0;
    uint32_t targ = ast->kids[ast->nodes[nd].kids_off];
    return (ast->nodes[targ].kind == ND_IDENT) ? ast->nodes[targ].sym : 0;
}

static bool sema_is_fresh_alloc_call(const char *fn) {
    return strcmp(fn, "vec_new") == 0 ||
           strcmp(fn, "Vec__with_cap") == 0 || strcmp(fn, "Vec__fill") == 0 ||
           strcmp(fn, "Bytes__new") == 0 || strcmp(fn, "Bytes__with_cap") == 0 || strcmp(fn, "Bytes__zeros") == 0 ||
           strcmp(fn, "bytes_new") == 0 || strcmp(fn, "stack_vec_new") == 0 ||
           strcmp(fn, "Vec32__new") == 0 || strcmp(fn, "Vec32__with_cap") == 0;
}

static bool sema_is_single_container_mut(const char *fn) {
    return strcmp(fn, "vec_push") == 0 || strcmp(fn, "vec_pop") == 0 ||
           strcmp(fn, "vec_set") == 0 || strcmp(fn, "vec_clear") == 0 ||
           strcmp(fn, "vec_resize") == 0 || strcmp(fn, "Vec__push") == 0 ||
           strcmp(fn, "Vec__pop") == 0 || strcmp(fn, "Vec__set") == 0 ||
           strcmp(fn, "bytes_push") == 0 || strcmp(fn, "bytes_push_str") == 0 ||
           strcmp(fn, "bytes_set") == 0 || strcmp(fn, "Bytes__push") == 0 ||
           strcmp(fn, "Bytes__append") == 0 || strcmp(fn, "Bytes__append_bytes") == 0 ||
           strcmp(fn, "Bytes__set") == 0 || strcmp(fn, "stack_vec_push") == 0 ||
           strcmp(fn, "stack_vec_set") == 0;
}

static bool sema_expr_is_fresh_container(Sema *s, uint32_t nd) {
    if (!nd) return false;
    Node *n = &s->ast->nodes[nd];
    if (n->kind == ND_VEC_LIT) return true;
    if (n->kind == ND_CALL && n->sym) {
        return sema_is_fresh_alloc_call(strpool_get(s->ast->sp, n->sym));
    }
    return false;
}

// The functions of `sema_is_single_container_mut`, also before the type of `v.push(4)` is known. `pop` gives an item.
static bool gives_list_back(const char *fn) {
    const char *m = strstr(fn, "__");
    m = m ? m + 2 : !strncmp(fn, "stack_vec_", 10) ? fn + 10 : !strncmp(fn, "vec_", 4) ? fn + 4 : !strncmp(fn, "bytes_", 6) ? fn + 6 : fn;
    static const char *const names[] = { "push", "push_str", "append", "append_bytes", "set", "clear", "resize" };
    for (size_t i = 0; i < sizeof(names) / sizeof(names[0]); i++) if (!strcmp(m, names[i])) return true;
    return false;
}

static void sema_mark_escaped(Sema *s, uint32_t nd) {
    if (!nd) return;
    Node *n = &s->ast->nodes[nd];
    if (n->kind == ND_MOVE || n->kind == ND_EXPR_STMT) { sema_mark_escaped(s, n->a); return; }
    if (n->kind == ND_IF) { sema_mark_escaped(s, n->b); sema_mark_escaped(s, n->c); return; }
    if (n->kind == ND_MATCH) {
        for (uint32_t i = 0; i < n->kids_len; i++) sema_mark_escaped(s, s->ast->nodes[s->ast->kids[n->kids_off + i]].a);
        return;
    }
    if (n->kind == ND_BLOCK) { // each statement, as in `value else { .. }`
        for (uint32_t i = 0; i < n->kids_len; i++) sema_mark_escaped(s, s->ast->kids[n->kids_off + i]);
        return;
    }
    if (n->kind == ND_CALL && n->kids_len && gives_list_back(strpool_get(s->ast->sp, n->sym))) { // `let w = v.push(4)`
        sema_mark_escaped(s, s->ast->kids[n->kids_off]);
        return;
    }
    if (n->kind == ND_IDENT) {
        LocalVar *lv = find_local(s, n->sym);
        if (lv) lv->fresh_unique = false;
    }
}

static void sema_invalidate_nonfresh_containers(Sema *s) {
    for (uint32_t i = 0; i < s->local_count; i++) {
        uint32_t bid = s->locals[i].bounded_by_id;
        if (!bid) continue;
        bool is_fresh = false;
        for (uint32_t j = 0; j < s->local_count; j++) {
            if (s->locals[j].id == bid) { is_fresh = s->locals[j].fresh_unique; break; }
        }
        if (!is_fresh) s->locals[i].bounded_by_id = 0;
    }
}

static void sema_invalidate_sym(Sema *s, uint32_t sym) {
    if (!sym) return;
    LocalVar *target = find_local(s, sym);
    if (!target) return;
    uint32_t tid = target->id;
    target->bounded_nonneg = false;
    target->bounded_by_id = 0;
    for (uint32_t i = 0; i < s->local_count; i++) {
        if (s->locals[i].bounded_by_id == tid) {
            s->locals[i].bounded_by_id = 0;
        }
    }
}

static void sema_invalidate_container(Sema *s, uint32_t sym, bool single_mut) {
    if (!sym) { sema_invalidate_nonfresh_containers(s); return; }
    LocalVar *target = find_local(s, sym);
    if (!target) { sema_invalidate_nonfresh_containers(s); return; }
    uint32_t tid = target->id;
    for (uint32_t i = 0; i < s->local_count; i++) {
        if (s->locals[i].bounded_by_id == tid) {
            s->locals[i].bounded_by_id = 0;
        }
    }
    if (!single_mut || !target->fresh_unique) {
        sema_invalidate_nonfresh_containers(s);
    }
}

// Operations on memory by address, and system calls. Only a `trusted fn` may use them.
static bool is_raw_op(const char *name) {
    static const char *const ops[] = {
        "alloc", "ds_alloc", "ds_mark", "ds_reset", "free", "mmap", "munmap", "load8", "load16", "load32", "load64",
        "load_f32", "store8", "store16", "store32", "store64", "store_f32", "simd_f64_sum", "simd_f64_axpy",
        "simd_f64_dot", "simd_f64_bcast_vv", "simd_f64_bcast_vs", "simd_f32_dot", "simd_f32_axpy", "simd_f32_sum",
        "simd_i32_sum", "simd_i64_sum", "bss_get", "bss_set", "atomic_load", "atomic_store", "atomic_add", "atomic_cas",
        "fn_call1", "rt_spawn", "vec_add4",
    };
    for (size_t i = 0; i < sizeof(ops) / sizeof(ops[0]); i++) if (strcmp(ops[i], name) == 0) return true;
    return strncmp(name, "syscall", 7) == 0;
}

static bool sema_is_intrinsic_name(const char *fn) {
    return strcmp(fn, "#same") == 0 ||
           strcmp(fn, "load8") == 0 || strcmp(fn, "store8") == 0 ||
           strcmp(fn, "load16") == 0 || strcmp(fn, "store16") == 0 ||
           strcmp(fn, "load32") == 0 || strcmp(fn, "store32") == 0 ||
           strcmp(fn, "load64") == 0 || strcmp(fn, "store64") == 0 ||
           strcmp(fn, "alloc") == 0 || strcmp(fn, "ds_alloc") == 0 ||
           strcmp(fn, "ds_mark") == 0 || strcmp(fn, "ds_reset") == 0 ||
           strcmp(fn, "bss_get") == 0 || strcmp(fn, "bss_set") == 0 ||
           strcmp(fn, "argc") == 0 || strcmp(fn, "argv") == 0 ||
           strcmp(fn, "syscall0") == 0 || strcmp(fn, "syscall1") == 0 ||
           strcmp(fn, "syscall2") == 0 || strcmp(fn, "syscall3") == 0 ||
           strcmp(fn, "syscall4") == 0 || strcmp(fn, "syscall5") == 0 ||
           strcmp(fn, "syscall6") == 0 || strcmp(fn, "gpu_dispatch") == 0 ||
           strcmp(fn, "gpu_device_name") == 0 || strcmp(fn, "gpu_code") == 0 ||
           strcmp(fn, "cpu_dispatch") == 0 || strcmp(fn, "vec_add4") == 0 ||
           strcmp(fn, "popcnt64") == 0 || strcmp(fn, "clz64") == 0 || strcmp(fn, "ctz64") == 0 ||
           strcmp(fn, "load_f32") == 0 || strcmp(fn, "store_f32") == 0 || strcmp(fn, "fma_f64") == 0 ||
           strcmp(fn, "simd_f64_sum") == 0 || strcmp(fn, "simd_f64_axpy") == 0 ||
           strcmp(fn, "simd_f32_dot") == 0 || strcmp(fn, "simd_f32_axpy") == 0 ||
           strcmp(fn, "simd_f32_sum") == 0;
}

static bool sema_is_readonly_call(const char *fn) {
    return strcmp(fn, "vec_len") == 0 || strcmp(fn, "stack_vec_len") == 0 ||
           strcmp(fn, "bytes_len") == 0 || strcmp(fn, "str_len") == 0 ||
           strcmp(fn, "str__len") == 0 || strcmp(fn, "Bytes__len") == 0 ||
           strcmp(fn, "Vec__len") == 0 || strcmp(fn, "Vec32__len") == 0 ||
           strcmp(fn, "VecF64__len") == 0 || strcmp(fn, "Map__len") == 0 ||
           strcmp(fn, "len") == 0 ||
           strcmp(fn, "vec_get") == 0 || strcmp(fn, "bytes_get") == 0 ||
           strcmp(fn, "load8") == 0 || strcmp(fn, "load16") == 0 || strcmp(fn, "load32") == 0 ||
           strcmp(fn, "load64") == 0 || strcmp(fn, "load_f32") == 0 ||
           strcmp(fn, "popcnt64") == 0 || strcmp(fn, "clz64") == 0 || strcmp(fn, "ctz64") == 0 ||
           strcmp(fn, "fma_f64") == 0 || strcmp(fn, "simd_f64_sum") == 0 ||
           strcmp(fn, "simd_f32_dot") == 0 || strcmp(fn, "simd_f32_sum") == 0 ||
           strcmp(fn, "assert") == 0 ||
           strcmp(fn, "assert_eq") == 0 || strcmp(fn, "println") == 0 ||
           strcmp(fn, "eprintln") == 0 || strcmp(fn, "print") == 0 ||
           strcmp(fn, "eprint") == 0;
}

static void sema_invalidate_subtree_muts(Sema *s, uint32_t nd, int depth) {
    if (!nd || depth > 64) return;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_LET && n.a) {
        sema_mark_escaped(s, n.a);
    } else if (n.kind == ND_ASSIGN && n.a) {
        sema_mark_escaped(s, n.b);
        if (s->ast->nodes[n.a].kind == ND_IDENT) {
            sema_invalidate_sym(s, s->ast->nodes[n.a].sym);
        } else if (s->ast->nodes[n.a].kind == ND_FIELD_GET) {
            uint32_t base = s->ast->nodes[n.a].a;
            if (base && s->ast->nodes[base].kind == ND_IDENT) {
                sema_invalidate_container(s, s->ast->nodes[base].sym, true);
            } else {
                sema_invalidate_nonfresh_containers(s);
            }
        }
    } else if (n.kind == ND_CALL && n.sym) {
        const char *fn = strpool_get(s->ast->sp, n.sym);
        if (!sema_is_readonly_call(fn)) {
            bool sm = sema_is_single_container_mut(fn);
            if (!sm) sema_invalidate_nonfresh_containers(s);
            for (uint32_t i = 0; i < n.kids_len; i++) {
                uint32_t arg = s->ast->kids[n.kids_off + i];
                if (!sm || i > 0) sema_mark_escaped(s, arg);
                if (s->ast->nodes[arg].kind == ND_IDENT) {
                    if (s->ast->nodes[arg].flags & EXPR_FLAG_MUT_ARG) sema_invalidate_sym(s, s->ast->nodes[arg].sym);
                    else if (sm && i == 0) sema_invalidate_container(s, s->ast->nodes[arg].sym, true);
                    else sema_invalidate_container(s, s->ast->nodes[arg].sym, false);
                }
            }
        }
    } else if (n.kind == ND_STRUCT_LIT || n.kind == ND_VEC_LIT || n.kind == ND_TUPLE_LIT) {
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t knd = s->ast->kids[n.kids_off + i];
            if (n.kind == ND_STRUCT_LIT) sema_mark_escaped(s, s->ast->nodes[knd].a);
            else sema_mark_escaped(s, knd);
        }
    }
    if (n.a) sema_invalidate_subtree_muts(s, n.a, depth + 1);
    if (n.b) sema_invalidate_subtree_muts(s, n.b, depth + 1);
    if (n.c) sema_invalidate_subtree_muts(s, n.c, depth + 1);
    for (uint32_t i = 0; i < n.kids_len; i++) {
        sema_invalidate_subtree_muts(s, s->ast->kids[n.kids_off + i], depth + 1);
    }
}

static void sema_propagate_bounds(Sema *s, uint32_t cond) {
    if (!cond) return;
    const Node *n = &s->ast->nodes[cond];
    if (n->kind != ND_BINOP) return;
    if (n->op == TOK_ANDAND) {
        sema_propagate_bounds(s, n->a);
        sema_propagate_bounds(s, n->b);
        return;
    }
    int64_t cv = 0;
    if (n->op == TOK_GE && s->ast->nodes[n->a].kind == ND_IDENT &&
        sema_eval_const(s->ast, n->b, 0, &cv) && cv >= 0) {
        LocalVar *lv = find_local(s, s->ast->nodes[n->a].sym);
        if (lv) lv->bounded_nonneg = true;
    } else if (n->op == TOK_GT && s->ast->nodes[n->a].kind == ND_IDENT &&
               sema_eval_const(s->ast, n->b, 0, &cv) && cv >= -1) {
        LocalVar *lv = find_local(s, s->ast->nodes[n->a].sym);
        if (lv) lv->bounded_nonneg = true;
    } else if (n->op == TOK_LE && sema_eval_const(s->ast, n->a, 0, &cv) && cv >= 0 &&
               s->ast->nodes[n->b].kind == ND_IDENT) {
        LocalVar *lv = find_local(s, s->ast->nodes[n->b].sym);
        if (lv) lv->bounded_nonneg = true;
    } else if (n->op == TOK_LT && s->ast->nodes[n->a].kind == ND_IDENT) {
        uint32_t arr = sema_len_target(s->ast, n->b);
        if (arr) {
            LocalVar *lv = find_local(s, s->ast->nodes[n->a].sym);
            LocalVar *av = find_local(s, arr);
            if (lv && av) lv->bounded_by_id = av->id;
        }
    }
}

static bool sema_eval_const_decl(Sema *s, uint32_t nd, int depth, uint8_t *out_k, int64_t *out_v) {
    if (!nd || depth > 32) return false;
    const Node *n = &s->ast->nodes[nd];
    if (n->kind == ND_INT) { *out_k = 1; *out_v = n->ival; return true; }
    if (n->kind == ND_BOOL) { *out_k = 2; *out_v = n->ival; return true; }
    if (n->kind == ND_STR) { *out_k = 3; *out_v = (int64_t)n->sym; return true; }
    if (n->kind == ND_IDENT) {
        for (uint32_t i = 0; i < s->const_count; i++) {
            if (s->const_syms[i] == n->sym) {
                *out_k = s->const_kinds[i];
                *out_v = s->const_vals[i];
                return true;
            }
        }
        return false;
    }
    if (n->kind == ND_UNOP) {
        uint8_t k = 0; int64_t v = 0;
        if (!sema_eval_const_decl(s, n->a, depth + 1, &k, &v) || k == 3) return false;
        if (n->op == TOK_MINUS) { *out_k = 1; *out_v = (int64_t)(-(uint64_t)v); return true; }
        if (n->op == TOK_BANG) { *out_k = 2; *out_v = !v; return true; }
        return false;
    }
    if (n->kind == ND_BINOP) {
        uint8_t ka = 0, kb = 0; int64_t a = 0, b = 0;
        if (!sema_eval_const_decl(s, n->a, depth + 1, &ka, &a) || ka == 3) return false;
        if (!sema_eval_const_decl(s, n->b, depth + 1, &kb, &b) || kb == 3) return false;
        *out_k = 1;
        switch (n->op) {
        case TOK_PLUS:  *out_v = (int64_t)((uint64_t)a + (uint64_t)b); return true;
        case TOK_MINUS: *out_v = (int64_t)((uint64_t)a - (uint64_t)b); return true;
        case TOK_STAR:  *out_v = (int64_t)((uint64_t)a * (uint64_t)b); return true;
        case TOK_SLASH: if (b == 0 || (a == INT64_MIN && b == -1)) return false; *out_v = a / b; return true;
        case TOK_PERCENT: if (b == 0 || (a == INT64_MIN && b == -1)) return false; *out_v = a % b; return true;
        case TOK_AMP:   *out_v = a & b; return true;
        case TOK_PIPE:  *out_v = a | b; return true;
        case TOK_CARET: *out_v = a ^ b; return true;
        case TOK_SHL:   if (b < 0 || b >= 64) return false; *out_v = (int64_t)((uint64_t)a << (uint64_t)b); return true;
        case TOK_SHR:   if (b < 0 || b >= 64) return false; *out_v = (int64_t)((uint64_t)a >> (uint64_t)b); return true;
        case TOK_EQEQ:  *out_k = 2; *out_v = (a == b); return true;
        case TOK_NEQ:   *out_k = 2; *out_v = (a != b); return true;
        case TOK_LT:    *out_k = 2; *out_v = (a < b); return true;
        case TOK_LE:    *out_k = 2; *out_v = (a <= b); return true;
        case TOK_GT:    *out_k = 2; *out_v = (a > b); return true;
        case TOK_GE:    *out_k = 2; *out_v = (a >= b); return true;
        case TOK_ANDAND:*out_k = 2; *out_v = (a && b); return true;
        case TOK_OROR:  *out_k = 2; *out_v = (a || b); return true;
        default: return false;
        }
    }
    return false;
}

static bool sema_is_assert_proved(Sema *s, uint32_t cond) {
    if (!cond) return false;
    int64_t cv = 0;
    if (sema_eval_const(s->ast, cond, 0, &cv)) return cv != 0;
    const Node *n = &s->ast->nodes[cond];
    if (n->kind != ND_BINOP) return false;
    if (n->op == TOK_ANDAND) return sema_is_assert_proved(s, n->a) && sema_is_assert_proved(s, n->b);
    if (n->op == TOK_EQEQ && s->ast->nodes[n->a].kind == ND_IDENT &&
        s->ast->nodes[n->b].kind == ND_IDENT &&
        s->ast->nodes[n->a].sym == s->ast->nodes[n->b].sym &&
        sema_infer_ty(s, n->a) != s->sym_f64) return true;
    if (n->op == TOK_GE && s->ast->nodes[n->a].kind == ND_IDENT &&
        sema_eval_const(s->ast, n->b, 0, &cv) && cv == 0) {
        LocalVar *lv = find_local(s, s->ast->nodes[n->a].sym);
        if (lv && lv->bounded_nonneg) return true;
    }
    if (n->op == TOK_LE && sema_eval_const(s->ast, n->a, 0, &cv) && cv == 0 &&
        s->ast->nodes[n->b].kind == ND_IDENT) {
        LocalVar *lv = find_local(s, s->ast->nodes[n->b].sym);
        if (lv && lv->bounded_nonneg) return true;
    }
    if (n->op == TOK_LT && s->ast->nodes[n->a].kind == ND_IDENT) {
        uint32_t arr = sema_len_target(s->ast, n->b);
        if (arr) {
            LocalVar *lv = find_local(s, s->ast->nodes[n->a].sym);
            LocalVar *av = find_local(s, arr);
            if (lv && av && lv->bounded_by_id != 0 && lv->bounded_by_id == av->id) return true;
        }
    }
    return false;
}

// Turn for-loop `fnd` into a counting loop over the `(lo..hi)` node `range`.
static void sema_for_range(Ast *ast, uint32_t fnd, uint32_t range) {
    ast->nodes[fnd].op = 0;
    ast->nodes[fnd].a = ast->nodes[range].a;
    ast->nodes[fnd].b = ast->nodes[range].b;
}

// Turns a bare function name passed to `.map`, `.filter`, or `.fold` into a call on `params`.
// Anything else, such as an expression on `_`, is returned unchanged.
static uint32_t sema_call_named_fn(Sema *s, uint32_t arg, const uint32_t *params, uint32_t n_params) {
    Node an = s->ast->nodes[arg];
    if (an.kind == ND_FIELD_GET && s->ast->nodes[an.a].kind == ND_IDENT && !find_local(s, s->ast->nodes[an.a].sym)) { // `Hut.from_row`
        uint32_t ms = method_sym(s, s->ast->nodes[an.a].sym, an.sym);
        if (ms) { an.kind = ND_IDENT; an.sym = ms; }
    }
    if (an.kind != ND_IDENT || strcmp(strpool_get(s->ast->sp, an.sym), "_") == 0) return arg;
    if (find_local(s, an.sym)) {
        uint32_t ty = sema_infer_ty(s, arg);
        const char *tn = ty ? strpool_get(s->ast->sp, ty) : "";
        if (strcmp(tn, "i64") == 0 || strcmp(tn, "f64") == 0 || strcmp(tn, "bool") == 0 || strcmp(tn, "str") == 0) return arg;
    } else if (!find_fn(s, an.sym)) {
        return arg;
    }
    uint32_t ids[2] = { 0, 0 };
    for (uint32_t i = 0; i < n_params; i++) {
        ids[i] = ast_new(s->ast, ND_IDENT, an.line);
        s->ast->nodes[ids[i]].sym = params[i];
    }
    uint32_t call = ast_new(s->ast, ND_CALL, an.line);
    s->ast->nodes[call].sym = an.sym;
    ast_set_kids(s->ast, call, ids, n_params);
    return call;
}

// Checks the types of `value?`, which the parser turned into a block. The first variant goes on with its value, and every
// other variant is returned as it is, so both functions must use the same enum.
static void check_try(Sema *s, uint32_t nd) {
    const Ast *ast = s->ast;
    Node n = ast->nodes[nd];
    uint32_t ty = sema_infer_ty(s, ast->nodes[ast->kids[n.kids_off]].a);
    const char *name = ty ? strpool_get(ast->sp, ty) : "";
    if (is_alts(s, ty)) { try_alts(s, nd, ty); return; }
    const EnumInfo *e = find_enum_by_name(s, ty);
    char msg[400];
    if (n.kids_len == 2) {
        snprintf(msg, sizeof(msg), "`else` needs a value that can be an error, such as `str | IoError`, not %s%s%s", ty ? "`" : "a value of unknown type", name, ty ? "`" : "");
        diag_error(s->diag, ast->filename, n.line, "try_type", msg);
        return;
    }
    if (!e) {
        snprintf(msg, sizeof(msg), "`?` needs an enum such as `Result`, not %s%s%s", ty ? "`" : "a value of unknown type", name, ty ? "`" : "");
        diag_error(s->diag, ast->filename, n.line, "try_type", msg);
        return;
    }
    uint32_t ret = s->cur_fn_ret_ty;
    if (ret != ty) {
        snprintf(msg, sizeof(msg), "`?` would return `%s`, but this function %s%s%s: use `match`, or return `%s`", name,
                 ret ? "returns `" : "has no result", ret ? strpool_get(ast->sp, ret) : "", ret ? "`" : "", name);
        diag_error(s->diag, ast->filename, n.line, "try_mismatch", msg);
        return;
    }
    if (e->var_arity[0] != 1) {
        snprintf(msg, sizeof(msg), "`?` needs one value in the first variant of `%s`, and `%s` has %u", name, strpool_get(ast->sp, e->vars[0]), (unsigned)e->var_arity[0]);
        diag_error(s->diag, ast->filename, n.line, "try_type", msg);
        return;
    }
    s->ast->nodes[nd].sym2 = e->var_pay_ty[0];
}

static uint32_t proto_node(const Ast *ast, uint32_t root, uint32_t name) {
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) {
        uint32_t it = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[it].kind == ND_PROTO && ast->nodes[it].sym == name) return it;
    }
    return 0;
}

static bool has_impl(Sema *s, uint32_t ty, uint32_t proto) {
    uint32_t base = sema_base_ty(s->ast->sp, ty);
    Node prog = s->ast->nodes[s->root];
    for (uint32_t i = 0; i < prog.kids_len; i++) {
        Node it = s->ast->nodes[s->ast->kids[prog.kids_off + i]];
        if (it.kind != ND_IMPL || it.sym != proto) continue;
        if (it.sym2 == ty || it.sym2 == base) return true;
        if (!(it.flags & FN_FLAG_GENERIC) || sema_base_ty(s->ast->sp, it.sym2) != base) continue;
        uint32_t elem = sema_vec_elem_ty(s->ast->sp, ty); // `impl<T: Show> Show for Vec<T>` asks for the same of `T`
        const Modules *mods = s->ast->mods;
        bool fits = elem != 0;
        for (uint32_t k = 0; k < mods->n_bounds && fits; k++) {
            if (mods->bounds[k].fn == s->ast->kids[prog.kids_off + i]) fits = has_impl(s, elem, mods->bounds[k].proto);
        }
        if (fits) return true;
    }
    return false;
}

// Checks `T: Show` for a call of the generic function `gen_nd`, whose type parameters `tps` are the types `tas`.
static bool check_bounds(Sema *s, uint32_t line, uint32_t gen_nd, const uint32_t *tps, const uint32_t *tas, uint32_t nt) {
    const Modules *mods = s->ast->mods;
    bool ok = true;
    for (uint32_t k = 0; k < mods->n_bounds; k++) {
        ModuleBound b = mods->bounds[k];
        for (uint32_t i = 0; b.fn == gen_nd && i < nt; i++) {
            if (tps[i] != b.param || has_impl(s, tas[i], b.proto)) continue;
            char msg[400];
            snprintf(msg, sizeof(msg), "`%s` takes a type with `impl %s`, and `%s` has none", strpool_get(s->ast->sp, s->ast->nodes[gen_nd].sym),
                     strpool_get(s->ast->sp, b.proto), strpool_get(s->ast->sp, tas[i]));
            diag_error(s->diag, s->ast->filename, line, "missing_impl", msg);
            ok = false;
        }
    }
    return ok;
}

// Are the parts of two types before `<`, such as `Vec` in `Vec<i64>`, the same?
static bool same_head(const char *a, const char *b) {
    size_t n = strcspn(a, "<");
    return n == strcspn(b, "<") && strncmp(a, b, n) == 0;
}

// Answers `x is_a T`. A proto asks for an `impl`, and a type without its parameters, such as `Vec`, stands for all of them.
static bool is_a(Sema *s, Node n) {
    StrPool *sp = s->ast->sp;
    uint32_t ty = value_ty(s, n.a);
    const char *have = ty ? strpool_get(sp, ty) : "", *asked = strpool_get(sp, n.sym2);
    char msg[400];
    bool open = strchr(asked, '<') && !strchr(have, '<') && same_head(have, asked);
    if (!ty || open) {
        snprintf(msg, sizeof(msg), "the type of `%s` is not fully known here: write it where the variable is defined", strpool_get(sp, s->ast->nodes[n.a].sym));
        diag_error(s->diag, s->ast->filename, n.line, "unknown_type", msg);
        return false;
    }
    if (proto_node(s->ast, s->root, n.sym2)) return has_impl(s, ty, n.sym2);
    static const char *const types[] = { "i64", "i32", "u8", "f64", "f32", "bool", "str", "ptr", "unit", "Vec", "Map", "Tuple", "Fn" };
    bool is_type = false;
    for (size_t i = 0; i < sizeof(types) / sizeof(types[0]); i++) is_type = is_type || same_head(types[i], asked);
    for (uint32_t i = 0; i < s->struct_count; i++) is_type = is_type || same_head(strpool_get(sp, s->structs[i].name), asked);
    for (uint32_t i = 0; i < s->enum_count; i++) is_type = is_type || same_head(strpool_get(sp, s->enums[i].name), asked);
    if (!is_type) {
        snprintf(msg, sizeof(msg), "`%s` is neither a type nor a `proto`", asked);
        diag_error(s->diag, s->ast->filename, n.line, "unknown_type", msg);
    }
    return strcmp(have, asked) == 0 || (!strchr(asked, '<') && same_head(have, asked));
}

static int known_bool(Sema *s, uint32_t nd, bool v) {
    s->ast->nodes[nd].kind = ND_BOOL;
    s->ast->nodes[nd].ival = v;
    return v;
}

// The answer, 0 or 1, of a condition that `is_a` decides at compile time, or -1. What can no longer matter, such as
// `x.show()` in `x is_a Show && x.show() == ""`, is dropped before it is checked.
static int fold_is_a(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_IS_A && is_alts(s, sema_infer_ty(s, n.a))) { ask_alts(s, nd); return -1; }
    if (n.kind == ND_IS_A) return known_bool(s, nd, is_a(s, n) != (n.flags != 0));
    if (n.kind == ND_UNOP && n.op == TOK_BANG) {
        int v = fold_is_a(s, n.a);
        return v < 0 ? -1 : known_bool(s, nd, !v);
    }
    if (n.kind != ND_BINOP || (n.op != TOK_ANDAND && n.op != TOK_OROR)) return -1;
    int decides = n.op == TOK_OROR;
    int l = fold_is_a(s, n.a);
    if (l == decides) return known_bool(s, nd, l);
    int r = fold_is_a(s, n.b);
    return l >= 0 && r >= 0 ? known_bool(s, nd, r) : -1;
}

// The declaration that the call `nd` goes to: a function, a function of a proto, or a variant; 0 for a primitive.
static uint32_t call_target(Sema *s, uint32_t nd) {
    const Ast *ast = s->ast;
    Node n = ast->nodes[nd];
    FnSig *f = n.op == 3 || !n.sym ? NULL : find_fn(s, n.sym);
    if (f) return f->node;
    uint32_t list = 0;
    if (n.op == 3 && ast->nodes[n.a].kind == ND_IDENT) {
        list = proto_node(ast, s->root, ast->nodes[n.a].sym);
    } else if (n.op == 0 && n.sym && !sema_is_intrinsic_name(strpool_get(ast->sp, n.sym))) {
        const EnumInfo *e = find_enum_by_variant(s, n.sym);
        list = e ? e->node : 0;
    }
    for (uint32_t i = 0; list && i < ast->nodes[list].kids_len; i++) {
        uint32_t k = ast->kids[ast->nodes[list].kids_off + i];
        if (ast->nodes[k].sym == n.sym) return k;
    }
    return 0;
}

// `Box.pick` for the internal `Box__pick__i64`, and `id` for `id__str`
static void shown_name(char *out, size_t cap, const char *name, bool is_method) {
    const char *sep = strstr(name, "__"), *rest = sep ? sep + 2 : "", *end = strstr(rest, "__");
    bool method = sep && sep != name && is_method;
    int head = sep && sep != name ? (int)(sep - name) : (int)strlen(name);
    int tail = method ? (end && end != rest ? (int)(end - rest) : (int)strlen(rest)) : 0;
    snprintf(out, cap, "%.*s%s%.*s", head, name, method ? "." : "", tail, rest);
}

static void check_arg_count(Sema *s, uint32_t nd) {
    const Ast *ast = s->ast;
    Node n = ast->nodes[nd];
    const char *name = n.sym ? strpool_get(ast->sp, n.sym) : "";
    uint32_t target = call_target(s, nd), given = n.kids_len - (n.op == 2 || n.op == 3);
    const char *on = n.a && ast->nodes[n.a].kind == ND_IDENT ? strpool_get(ast->sp, ast->nodes[n.a].sym) : "";
    if (!strcmp(name, "new") && (!strcmp(on, "Bytes") || !strcmp(on, "Vec32") || !strcmp(on, "Vec") || !strncmp(on, "Vec<", 4))) {
        diag_error(s->diag, ast->filename, n.line, "undefined_fn", "`Vec` has no `new`: write `[]`, as in `let names: Vec<str> = []`, or `Vec<str>.with_cap(n)` for a list that will grow to `n` items");
        return;
    }
    if (!target || given == ast->nodes[target].kids_len) return;
    uint32_t own = ast_takes_self(ast, target) && n.op != 2, takes = ast->nodes[target].kids_len - own;
    char msg[400], shown[300];
    shown_name(shown, sizeof(shown), name, ast->nodes[target].flags & FN_FLAG_METHOD);
    snprintf(msg, sizeof(msg), "`%s` takes %u value%s, not %u", shown, takes, takes == 1 ? "" : "s", given - own);
    diag_error(s->diag, ast->filename, n.line, "arg_count", msg);
}

// The type of a value that is passed on; unlike `sema_infer_ty` it also knows whole numbers and arithmetic.
static uint32_t value_ty(Sema *s, uint32_t nd) {
    uint32_t ty = sema_infer_ty(s, nd);
    if (ty || !nd) return ty;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_INT) return strpool_intern_cstr(s->ast->sp, "i64");
    LocalVar *lv = n.kind == ND_IDENT ? find_local(s, n.sym) : NULL;
    if (lv) return lv->is_int && n.ival <= lv->id ? strpool_intern_cstr(s->ast->sp, "i64") : 0;
    if (n.kind == ND_IDENT && !n.ival) {
        for (uint32_t i = 0; i < s->const_count; i++)
            if (s->const_syms[i] == n.sym && s->const_kinds[i] == 1) return strpool_intern_cstr(s->ast->sp, "i64");
    }
    uint32_t i64 = strpool_intern_cstr(s->ast->sp, "i64");
    if (n.kind == ND_EXPR_STMT) return value_ty(s, n.a);
    if (n.kind == ND_INDEX && sema_infer_ty(s, n.a) == s->sym_str) return i64;
    if (n.kind == ND_UNOP) {
        uint32_t ty = value_ty(s, n.a);
        return value_kind(s, ty) == VALUE_INT ? i64 : ty; // also for a `u8`
    }
    if (n.kind == ND_BLOCK && n.kids_len) return value_ty(s, s->ast->kids[n.kids_off + n.kids_len - 1]);
    if (n.kind == ND_IF) {
        uint32_t first = value_ty(s, n.b);
        return first ? first : value_ty(s, n.c);
    }
    if (n.kind == ND_MATCH) {
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t ty = value_ty(s, s->ast->nodes[s->ast->kids[n.kids_off + i]].a);
            if (ty) return ty;
        }
    }
    if (n.kind == ND_BINOP) {
        uint32_t left = value_ty(s, n.a), right = value_ty(s, n.b);
        if (value_kind(s, left) == VALUE_INT && value_kind(s, right) == VALUE_INT) return i64; // also for two `u8`
        return left == right ? left : 0;
    }
    return 0;
}

// The types of `str | IoError`
typedef struct { uint32_t n, t[32]; } Types;

static bool type_fits(Sema *s, uint32_t want, uint32_t have);
static bool diverges(Sema *s, uint32_t nd);

// --- Several types: `str | IoError` ---
//
// Such a value is two words: the tag of its type, and the value itself. The tag depends only on the name of the type,
// so a value keeps its form on the way from `str | IoError` to `i64 | IoError | BadText`.

// One type when there is no `|` outside of `<` and `>`
static Types alts_of_type(Sema *s, uint32_t ty) {
    Types out = {0};
    char *t = strdup(strpool_get(s->ast->sp, ty)); // the pool can move
    int depth = 0;
    size_t from = 0, n = strlen(t);
    for (size_t i = 0; i <= n; i++) {
        if (t[i] == '<') depth++;
        if (t[i] == '>') depth--;
        if (i < n && !(t[i] == '|' && depth == 0)) continue;
        size_t end = i < n ? i - 1 : n;
        uint32_t x = strpool_intern(s->ast->sp, t + from, (uint32_t)(end - from));
        if (out.n < 32) out.t[out.n++] = x;
        from = i + 2;
    }
    free(t);
    return out;
}

static bool is_alts(Sema *s, uint32_t ty) {
    return ty && strstr(strpool_get(s->ast->sp, ty), " | ") && alts_of_type(s, ty).n > 1;
}

static uint32_t join_alts(Sema *s, Types ts) {
    char buf[2048] = "";
    size_t pos = 0;
    for (uint32_t i = 0; i < ts.n && pos < sizeof(buf); i++)
        pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%s", i ? " | " : "", strpool_get(s->ast->sp, ts.t[i]));
    return strpool_intern_cstr(s->ast->sp, buf);
}

static int64_t alt_tag(Sema *s, uint32_t ty) {
    const char *t = strpool_get(s->ast->sp, ty);
    if (!strcmp(t, "Bytes")) t = "Vec<u8>";
    else if (!strcmp(t, "Vec32")) t = "Vec<i32>";
    else if (!strcmp(t, "u8") || !strcmp(t, "i32")) t = "i64";
    uint64_t h = 7;
    for (; *t; t++) h = (h * 1099511628211ull + (uint8_t)*t) & 4611686018427387903ull;
    return (int64_t)h;
}

// The one of the types `want` that a value of the type `have` becomes, or 0
static uint32_t alt_for(Sema *s, uint32_t want, uint32_t have) {
    Types ts = alts_of_type(s, want);
    for (uint32_t i = 0; i < ts.n; i++) if (alt_tag(s, ts.t[i]) == alt_tag(s, have)) return ts.t[i];
    if (value_kind(s, have) == VALUE_UNKNOWN) return 0;
    for (uint32_t i = 0; i < ts.n; i++)
        if (value_kind(s, ts.t[i]) != VALUE_UNKNOWN && type_fits(s, ts.t[i], have)) return ts.t[i];
    return 0;
}

static size_t type_head_len(const char *t) { return strcspn(t, "<"); }

static ValueKind value_kind(Sema *s, uint32_t ty) {
    if (!ty) return VALUE_UNKNOWN;
    const char *t = strpool_get(s->ast->sp, ty);
    if (is_alts(s, ty)) return VALUE_ALTS;
    if (!strcmp(t, "i64") || !strcmp(t, "i32") || !strcmp(t, "u8")) return VALUE_INT;
    if (!strcmp(t, "str")) return VALUE_STR;
    if (!strcmp(t, "bool")) return VALUE_BOOL;
    if (!strcmp(t, "f64")) return VALUE_FLOAT;
    if (!strcmp(t, "Vec") || !strcmp(t, "Bytes") || !strcmp(t, "Vec32") || !strncmp(t, "Vec<", 4)) return VALUE_VEC;
    uint32_t head = strpool_intern(s->ast->sp, t, (uint32_t)type_head_len(t));
    return find_struct(s, head) || find_enum_by_name(s, head) ? VALUE_NAMED : VALUE_UNKNOWN;
}

// `u8` for `Vec<u8>`, and 0 for a `Vec` that does not say what it holds
static uint32_t elem_name(Sema *s, uint32_t ty) {
    const char *t = strpool_get(s->ast->sp, ty);
    if (!strcmp(t, "Bytes")) return strpool_intern_cstr(s->ast->sp, "u8");
    if (!strcmp(t, "Vec32")) return strpool_intern_cstr(s->ast->sp, "i32");
    return strncmp(t, "Vec<", 4) ? 0 : strpool_intern(s->ast->sp, t + 4, (uint32_t)strlen(t) - 5);
}

// The types in `Tuple<A,B>`, and how many there are: 0 for all other types
static uint32_t tuple_types(Sema *s, uint32_t ty, uint32_t *types) {
    const char *t = ty ? strpool_get(s->ast->sp, ty) : "";
    if (strncmp(t, "Tuple<", 6)) return 0;
    return sema_split_csv_syms(s->ast->sp, strpool_intern(s->ast->sp, t + 6, (uint32_t)strlen(t) - 7), types, 32);
}

static bool type_fits(Sema *s, uint32_t want, uint32_t have);

// The same for the items of a `Vec` or a tuple, which are already stored
static bool item_fits(Sema *s, uint32_t want, uint32_t have) {
    if (!want || !have || want == have) return true;
    if (is_alts(s, want) || is_alts(s, have)) return type_fits(s, want, have) && type_fits(s, have, want); // in boxes
    return type_fits(s, want, have);
}

// The items of a `Vec` of `u8` or `i32` are packed.
static bool is_packed(Sema *s, uint32_t ty) {
    const char *t = ty ? strpool_get(s->ast->sp, ty) : "";
    return !strcmp(t, "u8") || !strcmp(t, "i32");
}

// Can a value of the type `have` stand where `want` is asked for? Yes as well when one of them is not known.
static bool type_fits(Sema *s, uint32_t want, uint32_t have) {
    if (want == have) return true;
    if (want && have && (is_alts(s, want) || is_alts(s, have))) {
        if (!is_alts(s, want)) return value_kind(s, want) == VALUE_UNKNOWN;
        Types h = alts_of_type(s, have);
        for (uint32_t i = 0; i < h.n; i++) if (!alt_for(s, want, h.t[i])) return false;
        return true;
    }
    ValueKind kind = value_kind(s, want), given = value_kind(s, have);
    uint32_t x[32], y[32], nx = tuple_types(s, want, x), ny = tuple_types(s, have, y);
    if (nx && ny) {
        for (uint32_t i = 0; i < nx && i < ny; i++) if (!item_fits(s, x[i], y[i])) return false;
        return nx == ny;
    }
    if (nx || ny) { // a tuple, and something else
        ValueKind other = nx ? given : kind;
        return other == VALUE_UNKNOWN || other == VALUE_INT;
    }
    if (kind == VALUE_UNKNOWN || given == VALUE_UNKNOWN) return true;
    if (kind != given) return false;
    if (kind == VALUE_NAMED) {
        const char *x = strpool_get(s->ast->sp, want), *y = strpool_get(s->ast->sp, have);
        return type_head_len(x) == type_head_len(y) && !strncmp(x, y, type_head_len(x));
    }
    if (kind != VALUE_VEC) return true;
    uint32_t item = elem_name(s, want), other = elem_name(s, have);
    if (item && other && item != other && (is_packed(s, item) || is_packed(s, other))) return false;
    return item_fits(s, item, other);
}

static uint32_t call_same(Sema *s, uint32_t helper, uint32_t x, uint32_t y) {
    uint32_t call = ast_new(s->ast, ND_CALL, s->ast->nodes[x].line), args[2] = { x, y };
    s->ast->nodes[call].sym = helper;
    ast_set_kids(s->ast, call, args, 2);
    return call;
}

// Turns the comparison `nd` of `x` and `y` into `helper(x, y)`, `!helper(x, y)`, or `helper(x, y) < 0`.
static void compare_with(Sema *s, uint32_t nd, uint32_t helper, uint32_t x, uint32_t y) {
    uint32_t op = s->ast->nodes[nd].op, line = s->ast->nodes[nd].line, call = call_same(s, helper, x, y), zero = 0;
    if (op == TOK_EQEQ) { s->ast->nodes[nd] = s->ast->nodes[call]; return; }
    if (op != TOK_NEQ) zero = ast_new(s->ast, ND_INT, line);
    Node r;
    memset(&r, 0, sizeof(r));
    r.kind = op == TOK_NEQ ? ND_UNOP : ND_BINOP;
    r.op = op == TOK_NEQ ? TOK_BANG : op;
    r.line = line;
    r.a = call;
    r.b = zero;
    s->ast->nodes[nd] = r;
}

typedef struct { char *text; size_t len, cap; } Text;

static void text_add(Text *t, const char *fmt, ...) {
    for (;;) {
        va_list ap;
        va_start(ap, fmt);
        int n = vsnprintf(t->text ? t->text + t->len : NULL, t->cap - t->len, fmt, ap);
        va_end(ap);
        if (t->len + (size_t)n < t->cap) { t->len += (size_t)n; return; }
        t->cap = (t->cap + (size_t)n) * 2 + 256;
        t->text = (char *)realloc(t->text, t->cap);
    }
}

// The function that compares two values of an enum, a struct, or a `Vec`, written here when it is first needed.
// 0 when `==` can compare the values directly. In the text, `T0`, `T1`, .. stand for types.
static uint32_t same_fn(Sema *s, uint32_t left, uint32_t right, uint32_t line) {
    Ast *ast = s->ast;
    if (!left || !right || value_kind(s, left) < VALUE_VEC || value_kind(s, right) < VALUE_VEC) return 0;
    uint32_t ty = strcmp(strpool_get(ast->sp, left), "Vec") ? left : right;
    const char *tn0 = strpool_get(ast->sp, ty), *unknown = !strcmp(tn0, "Vec") ? "does not say what it holds: write `Vec<str>` or the like"
                       : !strcmp(tn0, "Map") ? "cannot be compared as a whole: compare its keys and values" : NULL;
    if (unknown) {
        char msg[200];
        snprintf(msg, sizeof(msg), "this `%s` %s", tn0, unknown);
        diag_error(s->diag, ast->filename, line, "type_mismatch", msg);
        return 0;
    }
    Text t = {0};
    text_add(&t, "__same__%s", strpool_get(ast->sp, ty));
    uint32_t name = strpool_intern_cstr(ast->sp, t.text);
    if (find_fn(s, name)) { free(t.text); return name; }
    uint32_t cap = 16, n = 1, *names = (uint32_t *)malloc(cap * 4), *types = (uint32_t *)malloc(cap * 4);
    names[0] = strpool_intern_cstr(ast->sp, "T0");
    types[0] = ty;
    t.len = 0;
    text_add(&t, "trusted fn same(a: T0, b: T0) -> bool { if #same(a, b) { return true }; if #same(a, 0) || #same(b, 0) { return false }; ");
    StructInfo *st = find_struct(s, ty);
    EnumInfo *en = find_enum_by_name(s, ty);
    if (value_kind(s, ty) == VALUE_VEC) {
        text_add(&t, "if a.len() != b.len() { return false }; for i in 0..a.len() { if a[i] != b[i] { return false } }; ");
    } else if (st) {
        for (uint32_t i = 0; i < st->field_count; i++) {
            const char *f = strpool_get(ast->sp, st->fields[i]);
            text_add(&t, "if a.%s != b.%s { return false }; ", f, f);
        }
    } else if (is_alts(s, ty)) {
        text_add(&t, "if load64(a, 0) != load64(b, 0) { return false }; ");
        Types ts = alts_of_type(s, ty);
        names = (uint32_t *)realloc(names, (ts.n + 1) * 4);
        types = (uint32_t *)realloc(types, (ts.n + 1) * 4);
        for (uint32_t i = 0; i < ts.n; i++, n++) {
            char tn[16];
            snprintf(tn, sizeof(tn), "T%u", n);
            names[n] = strpool_intern_cstr(ast->sp, tn);
            types[n] = ts.t[i];
            text_add(&t, "if load64(a, 0) == %lld { let x: T%u = load64(a, 8); let y: T%u = load64(b, 8); return x == y }; ",
                     (long long)alt_tag(s, ts.t[i]), n, n);
        }
    } else {
        text_add(&t, "if load64(a, 0) != load64(b, 0) { return false }; ");
        Node decl = ast->nodes[en->node];
        for (uint32_t v = 0; v < decl.kids_len; v++) {
            Node variant = ast->nodes[ast->kids[decl.kids_off + v]];
            if (!variant.kids_len) continue;
            text_add(&t, "if load64(a, 0) == %u { ", v);
            for (uint32_t i = 0; i < variant.kids_len; i++, n++) {
                if (n == cap) {
                    cap *= 2;
                    names = (uint32_t *)realloc(names, cap * 4);
                    types = (uint32_t *)realloc(types, cap * 4);
                }
                char tn[16];
                snprintf(tn, sizeof(tn), "T%u", n);
                names[n] = strpool_intern_cstr(ast->sp, tn);
                types[n] = ast->nodes[ast->kids[variant.kids_off + i]].sym2;
                text_add(&t, "let x%u: T%u = load64(a, %u); let y%u: T%u = load64(b, %u); if x%u != y%u { return false }; ",
                         i, n, 8 + i * 8, i, n, 8 + i * 8, i, i);
            }
            text_add(&t, "}; ");
        }
    }
    text_add(&t, "return true }");
    TokenBuf tb;
    lex_init(&tb, t.text, (uint32_t)t.len, ast->filename);
    lex_all(&tb, ast->sp, s->diag);
    for (uint32_t i = 0; i < tb.count; i++) tb.line[i] = line; // an error in here belongs to the comparison
    uint32_t root = parse_program(ast, &tb, s->diag);
    lex_free(&tb);
    uint32_t fnd = sema_clone_ast_subst(ast, ast->kids[ast->nodes[root].kids_off], names, types, n);
    ast->nodes[fnd].sym = name;
    add_generated_fn(s, fnd);
    free(t.text); free(names); free(types);
    return name;
}

// Can the operator work on these two values? Reports an error if not.
static void type_error(Sema *s, uint32_t line, const char *code, const char *fmt, ...);
static const char *ty_str(Sema *s, uint32_t ty);

static bool check_operands(Sema *s, uint32_t op, uint32_t x, uint32_t y) {
    uint32_t xt = value_ty(s, x);
    if (xt && !is_open_list(s, xt)) settle_lists(s, xt, y);
    uint32_t yt = value_ty(s, y); // now that `y` has its type
    if (yt && !is_open_list(s, yt)) settle_lists(s, yt, x);
    check_same_type(s, x);
    check_same_type(s, y);
    uint32_t lt = value_ty(s, x), rt = value_ty(s, y);
    ValueKind left = value_kind(s, lt), right = value_kind(s, rt);
    Node a = s->ast->nodes[x], b = s->ast->nodes[y];
    bool equal = op == TOK_EQEQ || op == TOK_NEQ;
    char msg[400] = "";
    if (equal && left != right && (left == VALUE_ALTS || right == VALUE_ALTS)) { // `item == 1` for `i64 | str`
        bool on_left = left == VALUE_ALTS;
        uint32_t all = on_left ? lt : rt, one = on_left ? rt : lt;
        if (one && alt_for(s, all, one)) { to_alts(s, all, on_left ? y : x, "this value"); return true; }
        if (!one) {
            type_error(s, a.line, "unknown_type", "the type of the value compared with `%s` is not known: store it with `let x: T = ..` first", ty_str(s, all));
            return false;
        }
    }
    bool order = op == TOK_LT || op == TOK_LE || op == TOK_GT || op == TOK_GE;
    if (!equal && !order && !(check_one_type(s, x, lt) && check_one_type(s, y, rt))) return false;
    if (left == VALUE_UNKNOWN || right == VALUE_UNKNOWN) return true;
    const char *ln = strpool_get(s->ast->sp, lt), *rn = strpool_get(s->ast->sp, rt);
    if (equal || order) {
        // `x == 0` asks whether there is a value at all, until `A | NotFound` exists (roadmap item 226)
        bool none = (a.kind == ND_INT && a.ival == 0) || (b.kind == ND_INT && b.ival == 0);
        if (equal && none && left != VALUE_BOOL && right != VALUE_BOOL) return true;
        bool numbers = (left == VALUE_INT || left == VALUE_FLOAT) && (right == VALUE_INT || right == VALUE_FLOAT);
        if (!numbers && !type_fits(s, lt, rt)) snprintf(msg, sizeof(msg), "cannot compare `%s` with `%s`", ln, rn);
        else if (!equal && left >= VALUE_VEC) snprintf(msg, sizeof(msg), "`%s` has no order: `<`, `<=`, `>`, and `>=` compare numbers and text", ln);
    } else if (op == TOK_PLUS && (left == VALUE_STR || right == VALUE_STR)) {
        snprintf(msg, sizeof(msg), "`+` adds numbers; to join text, write f\"{a}{b}\"");
    }
    if (!msg[0]) return true;
    diag_error(s->diag, s->ast->filename, a.line, "type_mismatch", msg);
    return false;
}

static void type_error(Sema *s, uint32_t line, const char *code, const char *fmt, ...) {
    char msg[2400];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(msg, sizeof(msg), fmt, ap);
    va_end(ap);
    diag_error(s->diag, s->ast->filename, line, code, msg);
}

static const char *ty_str(Sema *s, uint32_t ty) { return ty ? strpool_get(s->ast->sp, ty) : ""; }

static uint32_t new_sym(Sema *s, const char *stem, uint32_t n) {
    char name[48];
    snprintf(name, sizeof(name), "%s%u", stem, n);
    return strpool_intern_cstr(s->ast->sp, name);
}

static uint32_t ident_nd(Sema *s, uint32_t sym, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_IDENT, line);
    s->ast->nodes[nd].sym = sym;
    return nd;
}

static uint32_t int_nd(Sema *s, int64_t v, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_INT, line);
    s->ast->nodes[nd].ival = v;
    return nd;
}

static uint32_t call_nd(Sema *s, const char *name, const uint32_t *args, uint32_t n, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_CALL, line);
    s->ast->nodes[nd].sym = strpool_intern_cstr(s->ast->sp, name);
    s->ast->nodes[nd].flags = CALL_FLAG_TRY;
    ast_set_kids(s->ast, nd, args, n);
    return nd;
}

static uint32_t stmt_nd(Sema *s, uint32_t value, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_EXPR_STMT, line);
    s->ast->nodes[nd].a = value;
    return nd;
}

static uint32_t let_nd(Sema *s, uint32_t sym, uint32_t ty, uint32_t value, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_LET, line);
    s->ast->nodes[nd].sym = sym;
    s->ast->nodes[nd].sym2 = ty;
    s->ast->nodes[nd].a = value;
    return nd;
}

static uint32_t binop_nd(Sema *s, uint32_t op, uint32_t x, uint32_t y, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_BINOP, line);
    s->ast->nodes[nd].op = (uint8_t)op;
    s->ast->nodes[nd].a = x;
    s->ast->nodes[nd].b = y;
    return nd;
}

// Makes `nd` a block of these statements; the value of the last one is the value of the block.
static void become_block(Sema *s, uint32_t nd, const uint32_t *stmts, uint32_t n) {
    Node b;
    memset(&b, 0, sizeof(b));
    b.kind = ND_BLOCK;
    b.line = s->ast->nodes[nd].line;
    s->ast->nodes[nd] = b;
    ast_set_kids(s->ast, nd, stmts, n);
}

static uint32_t block_nd(Sema *s, uint32_t first, uint32_t second, uint32_t line) {
    uint32_t nd = ast_new(s->ast, ND_BLOCK, line), stmts[2] = { first, second };
    ast_set_kids(s->ast, nd, stmts, 2);
    return nd;
}

// Is the value in the variable `sym` of one of these types?
static uint32_t tag_test(Sema *s, uint32_t sym, Types ts, uint32_t line) {
    uint32_t out = 0;
    for (uint32_t i = 0; i < ts.n; i++) {
        uint32_t args[2] = { ident_nd(s, sym, line), int_nd(s, 0, line) };
        uint32_t tag = call_nd(s, "load64", args, 2, line);
        uint32_t is_t = binop_nd(s, TOK_EQEQ, tag, int_nd(s, alt_tag(s, ts.t[i]), line), line);
        out = out ? binop_nd(s, TOK_OROR, out, is_t, line) : is_t;
    }
    return out;
}

// The value in the variable `sym` once its type is one of `ts`: the value itself for one type
static uint32_t alt_value(Sema *s, uint32_t sym, Types ts, uint32_t line) {
    if (ts.n != 1) { // the same value, known to have fewer types
        uint32_t out = ast_new(s->ast, ND_BLOCK, line), st = stmt_nd(s, ident_nd(s, sym, line), line);
        ast_set_kids(s->ast, out, &st, 1);
        uint32_t ty = join_alts(s, ts);
        s->ast->nodes[out].sym2 = ty;
        return out;
    }
    uint32_t args[2] = { ident_nd(s, sym, line), int_nd(s, 8, line) };
    return call_nd(s, "load64", args, 2, line);
}

// `value` becomes `{ let box = alloc(16); store64(box, 0, tag); store64(box, 8, value); box }`
static void wrap_alt(Sema *s, uint32_t want, uint32_t nd, uint32_t ty) {
    uint32_t line = s->ast->nodes[nd].line, value = ast_new(s->ast, ND_INT, line);
    s->ast->nodes[value] = s->ast->nodes[nd];
    uint32_t sym = new_sym(s, "__alt_", value), size = int_nd(s, 16, line), stmts[4];
    stmts[0] = let_nd(s, sym, want, call_nd(s, "alloc", &size, 1, line), line);
    for (uint32_t word = 0; word < 2; word++) {
        uint32_t args[3] = { ident_nd(s, sym, line), int_nd(s, word * 8, line), word ? value : int_nd(s, alt_tag(s, ty), line) };
        stmts[1 + word] = stmt_nd(s, call_nd(s, "store64", args, 3, line), line);
    }
    stmts[3] = stmt_nd(s, ident_nd(s, sym, line), line);
    become_block(s, nd, stmts, 4);
    s->ast->nodes[nd].sym2 = want;
}

// Turns the value `nd` into one of the types `want`, in every branch that gives a value.
static void to_alts(Sema *s, uint32_t want, uint32_t nd, const char *what) {
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_RETURN || n.kind == ND_BREAK || n.kind == ND_CONTINUE) return;
    if (n.kind == ND_EXPR_STMT) { to_alts(s, want, n.a, what); return; }
    if (n.kind == ND_IF && n.c) { to_alts(s, want, n.b, what); to_alts(s, want, n.c, what); return; }
    if (n.kind == ND_MATCH) {
        for (uint32_t i = 0; i < n.kids_len; i++) to_alts(s, want, s->ast->nodes[s->ast->kids[n.kids_off + i]].a, what);
        return;
    }
    if (n.kind == ND_BLOCK && !n.sym2 && n.kids_len) {
        if (!diverges(s, nd)) to_alts(s, want, s->ast->kids[n.kids_off + n.kids_len - 1], what);
        return;
    }
    uint32_t have = value_ty(s, nd);
    if (!have) {
        type_error(s, n.line, "unknown_type", "%s is `%s`, and the type of this value is not known: store it with `let x: T = ..` first", what, ty_str(s, want));
        return;
    }
    if (is_alts(s, have)) {
        if (!type_fits(s, want, have)) type_error(s, n.line, "type_mismatch", "%s is `%s`, not `%s`", what, ty_str(s, want), ty_str(s, have));
        return;
    }
    uint32_t t = alt_for(s, want, have);
    if (!t) { type_error(s, n.line, "type_mismatch", "%s is `%s`, not `%s`", what, ty_str(s, want), ty_str(s, have)); return; }
    wrap_alt(s, want, nd, t);
}

// `return` without a value in a function that gives `() | IoError`
static void return_unit(Sema *s, uint32_t nd) {
    uint32_t unit = strpool_intern_cstr(s->ast->sp, "unit"), line = s->ast->nodes[nd].line;
    if (!alt_for(s, s->cur_fn_ret_ty, unit)) {
        type_error(s, line, "type_mismatch", "the result is `%s`, and this `return` has no value", ty_str(s, s->cur_fn_ret_ty));
        return;
    }
    uint32_t value = int_nd(s, 0, line);
    wrap_alt(s, s->cur_fn_ret_ty, value, unit);
    s->ast->nodes[nd].a = value;
}

// Is there a `break` in `nd` that ends the loop around it?
static bool has_break(Sema *s, uint32_t nd) {
    if (!nd) return false;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_BREAK) return true;
    if (n.kind == ND_LOOP || n.kind == ND_LAMBDA) return false;
    if (n.kind == ND_WHILE) return has_break(s, n.a); // not the block, whose `break` ends this loop only
    if (n.kind == ND_FOR) return has_break(s, n.a) || has_break(s, n.b);
    if (has_break(s, n.a) || has_break(s, n.b) || has_break(s, n.c)) return true;
    for (uint32_t i = 0; i < n.kids_len; i++) if (has_break(s, s->ast->kids[n.kids_off + i])) return true;
    return false;
}

// Does one arm of the `match` always run? A `match` on an enum without `_` lists every variant, which is checked.
static bool match_is_total(Sema *s, Node m) {
    uint32_t bools = 0;
    for (uint32_t i = 0; i < m.kids_len; i++) {
        uint32_t arm = s->ast->kids[m.kids_off + i];
        if (s->ast->nodes[arm].b) continue; // has a guard
        for (uint32_t p = arm; p; p = s->ast->nodes[p].c) {
            Node pat = s->ast->nodes[p];
            if (pat.op == 0 && (!strcmp(ty_str(s, pat.sym), "_") || find_enum_by_variant(s, pat.sym))) return true;
            if (pat.flags & ARM_FLAG_BOOL) bools |= pat.ival ? 1 : 2;
        }
    }
    return bools == 3;
}

// Does the program never go on after `nd`?
static bool diverges(Sema *s, uint32_t nd) {
    if (!nd) return false;
    Node n = s->ast->nodes[nd];
    switch (n.kind) {
    case ND_RETURN: case ND_BREAK: case ND_CONTINUE: return true;
    case ND_LOOP: return !has_break(s, n.a);
    case ND_EXPR_STMT: case ND_REGION: case ND_PROVIDE: return diverges(s, n.a);
    case ND_IF: return diverges(s, n.b) && diverges(s, n.c);
    case ND_BLOCK: return n.kids_len && diverges(s, s->ast->kids[n.kids_off + n.kids_len - 1]);
    case ND_MATCH:
        if (!match_is_total(s, n)) return false;
        for (uint32_t i = 0; i < n.kids_len; i++) if (!diverges(s, s->ast->nodes[s->ast->kids[n.kids_off + i]].a)) return false;
        return true;
    case ND_CALL: return n.sym && !strcmp(ty_str(s, n.sym), "exit_proc"); // another `exit_proc` than that of the prelude gets a new name
    default: return false;
    }
}

static bool is_type_word(const char *t) {
    static const char *words[] = { "i64", "i32", "u8", "f64", "f32", "bool", "str", "ptr", "unit", "Vec", "Map", "Tuple", "Fn" };
    for (size_t i = 0; i < sizeof(words) / sizeof(words[0]); i++)
        if (strlen(words[i]) == type_head_len(t) && !strncmp(words[i], t, type_head_len(t))) return true;
    return false;
}

// A function that gives `str | IoError` must return on every way, and every type must exist. `() | IoError` gets its
// last `return` here.
static void check_alts_fn(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    Types ts = alts_of_type(s, s->cur_fn_ret_ty);
    for (uint32_t i = 0; i < ts.n; i++) {
        for (uint32_t j = 0; j < i; j++)
            if (alt_tag(s, ts.t[i]) == alt_tag(s, ts.t[j]))
                type_error(s, n.line, "duplicate_type", "`%s` is in `%s` twice", ty_str(s, ts.t[i]), ty_str(s, s->cur_fn_ret_ty));
        if (value_kind(s, ts.t[i]) == VALUE_UNKNOWN && !is_type_word(ty_str(s, ts.t[i])))
            type_error(s, n.line, "unknown_type", "`%s` is not a type", ty_str(s, ts.t[i]));
    }
    Node body = s->ast->nodes[n.a];
    if (body.kind != ND_BLOCK || diverges(s, n.a)) return;
    if (!alt_for(s, s->cur_fn_ret_ty, strpool_intern_cstr(s->ast->sp, "unit"))) {
        type_error(s, n.line, "missing_return", "this function can end without a `return` of `%s`", ty_str(s, s->cur_fn_ret_ty));
        return;
    }
    uint32_t *stmts = (uint32_t *)malloc((body.kids_len + 1) * sizeof(uint32_t));
    if (body.kids_len) memcpy(stmts, s->ast->kids + body.kids_off, body.kids_len * sizeof(uint32_t));
    stmts[body.kids_len] = ast_new(s->ast, ND_RETURN, n.line);
    ast_set_kids(s->ast, n.a, stmts, body.kids_len + 1);
    free(stmts);
}

// An error when a value that can have several types is used as if it had one
static bool check_one_type(Sema *s, uint32_t nd, uint32_t ty) {
    if (!is_alts(s, ty)) return true;
    type_error(s, s->ast->nodes[nd].line, "type_mismatch", "this value is `%s`: find out which one with `match`, or pass errors on with `?`", ty_str(s, ty));
    return false;
}

// Those of `ts` that the type or proto `sym` stands for
static Types alts_that_are(Sema *s, Types ts, uint32_t sym) {
    Types out = {0};
    bool is_proto = proto_node(s->ast, s->root, sym) != 0;
    for (uint32_t i = 0; i < ts.n; i++) {
        uint32_t t = ts.t[i];
        bool fits = value_kind(s, t) != VALUE_UNKNOWN && value_kind(s, sym) != VALUE_UNKNOWN && type_fits(s, sym, t);
        if (is_proto ? has_impl(s, t, sym) : fits || alt_tag(s, t) == alt_tag(s, sym)) out.t[out.n++] = t;
    }
    return out;
}

static Types alts_without(Types ts, Types gone) {
    Types out = {0};
    for (uint32_t i = 0; i < ts.n; i++) {
        bool keep = true;
        for (uint32_t j = 0; j < gone.n; j++) if (gone.t[j] == ts.t[i]) keep = false;
        if (keep) out.t[out.n++] = ts.t[i];
    }
    return out;
}

// An error when nobody looks at a value that can be an error
static void check_unused(Sema *s, uint32_t nd) {
    if (!nd) return;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_EXPR_STMT || n.kind == ND_REGION || n.kind == ND_PROVIDE) { check_unused(s, n.a); return; }
    if (n.kind == ND_IF) { check_unused(s, n.b); check_unused(s, n.c); return; }
    if (n.kind == ND_MATCH) {
        for (uint32_t i = 0; i < n.kids_len; i++) check_unused(s, s->ast->nodes[s->ast->kids[n.kids_off + i]].a);
        return;
    }
    if (n.kind == ND_BLOCK && !n.sym2) {
        if (n.kids_len) check_unused(s, s->ast->kids[n.kids_off + n.kids_len - 1]);
        return;
    }
    if (n.kind != ND_CALL && n.kind != ND_BLOCK) return;
    uint32_t ty = sema_infer_ty(s, nd);
    if (!is_alts(s, ty)) return;
    Types errors = alts_that_are(s, alts_of_type(s, ty), strpool_intern_cstr(s->ast->sp, "Error"));
    if (!errors.n) return;
    type_error(s, n.line, "unhandled_error", "this can be `%s`: handle it with `match`, pass it on with `?`, or write `else { }` to ignore it", ty_str(s, join_alts(s, errors)));
}

// `v is_a IoError` for a `v` of several types becomes a question about its tag.
static void ask_alts(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    uint32_t ty = sema_infer_ty(s, n.a), sym = new_sym(s, "__ask_", nd);
    uint32_t cond = tag_test(s, sym, alts_that_are(s, alts_of_type(s, ty), n.sym2), n.line);
    if (!cond) cond = ast_new(s->ast, ND_BOOL, n.line);
    if (n.flags) {
        uint32_t flipped = ast_new(s->ast, ND_UNOP, n.line);
        s->ast->nodes[flipped].op = TOK_BANG;
        s->ast->nodes[flipped].a = cond;
        cond = flipped;
    }
    uint32_t stmts[2] = { let_nd(s, sym, ty, n.a, n.line), stmt_nd(s, cond, n.line) };
    become_block(s, nd, stmts, 2);
    s->ast->nodes[nd].sym2 = s->sym_bool;
}

// `let sym: ty = value` for a variable that is known to have fewer types from here on
static uint32_t narrow_nd(Sema *s, uint32_t sym, uint32_t ty, uint32_t value, uint32_t line) {
    uint32_t nd = let_nd(s, sym, ty, value, line);
    s->ast->nodes[nd].flags |= VAR_FLAG_NARROWED;
    return nd;
}

static uint32_t narrowed(Sema *s, uint32_t body, uint32_t sym, Types ts) {
    if (!ts.n) return body;
    uint32_t line = s->ast->nodes[body].line;
    return block_nd(s, narrow_nd(s, sym, join_alts(s, ts), alt_value(s, sym, ts, line), line), stmt_nd(s, body, line), line);
}

// In `if v is_a IoError { .. } else { .. }`, `v` is an `IoError` in the first block, and the rest in the second.
static void narrow_if(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd], cond = s->ast->nodes[n.a];
    if (cond.kind != ND_IS_A || s->ast->nodes[cond.a].kind != ND_IDENT) return;
    uint32_t sym = s->ast->nodes[cond.a].sym;
    LocalVar *lv = find_local(s, sym);
    if (!lv || (lv->flags & VAR_FLAG_MUT) || !is_alts(s, lv->ty)) return; // a `mut` variable can change
    Types all = alts_of_type(s, lv->ty), yes = alts_that_are(s, all, cond.sym2), no = alts_without(all, yes);
    uint32_t b = narrowed(s, n.b, sym, cond.flags ? no : yes), c = n.c ? narrowed(s, n.c, sym, cond.flags ? yes : no) : 0;
    s->ast->nodes[nd].b = b;
    s->ast->nodes[nd].c = c;
}

// After `if v is_not_a str { return }`, `v` is a `str`. Returns `let v: str = ..` for the statements that follow, or 0.
// `cond` is the question before it was checked, and `ty` the type of `v`.
static uint32_t narrow_rest(Sema *s, uint32_t nd, Node cond, uint32_t ty) {
    Node n = s->ast->nodes[nd];
    bool first = diverges(s, n.b), second = n.c && diverges(s, n.c);
    if (first == second) return 0;
    Types all = alts_of_type(s, ty), yes = alts_that_are(s, all, cond.sym2), no = alts_without(all, yes);
    Types rest = (cond.flags != 0) == first ? yes : no;
    uint32_t sym = s->ast->nodes[cond.a].sym;
    return rest.n ? narrow_nd(s, sym, join_alts(s, rest), alt_value(s, sym, rest, n.line), n.line) : 0;
}

// The type of `v` when `nd` is the statement `if v is_a .. { .. }` for a `v` of several types that cannot change, or 0
static uint32_t asked_type(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_EXPR_STMT) return asked_type(s, n.a);
    if (n.kind != ND_IF || s->ast->nodes[n.a].kind != ND_IS_A || s->ast->nodes[s->ast->nodes[n.a].a].kind != ND_IDENT) return 0;
    LocalVar *lv = find_local(s, s->ast->nodes[s->ast->nodes[n.a].a].sym);
    return lv && !(lv->flags & VAR_FLAG_MUT) && is_alts(s, lv->ty) ? lv->ty : 0;
}

// `nd` becomes `{ let name: ty = value; chain }`. The value is checked already, the chain is not.
static void take_apart(Sema *s, uint32_t nd, uint32_t name, uint32_t ty, uint32_t value, uint32_t chain, bool is_ret) {
    uint32_t saved = s->local_count, line = s->ast->nodes[nd].line;
    LocalVar *lv = sema_push_local(s, name);
    if (lv) lv->ty = ty;
    sema_expr(s, chain, is_ret);
    s->local_count = saved;
    uint32_t stmts[2] = { let_nd(s, name, ty, value, line), stmt_nd(s, chain, line) };
    become_block(s, nd, stmts, 2);
}

// A `match` on a value of several types becomes a chain of `if`s. The value `nd.a` is checked already.
static void match_alts(Sema *s, uint32_t nd, uint32_t ty, bool is_ret) {
    Node m = s->ast->nodes[nd];
    Types all = alts_of_type(s, ty), left = all;
    uint32_t value = new_sym(s, "__value_", nd), n = 0;
    uint32_t *conds = (uint32_t *)malloc((m.kids_len + 1) * 4), *bodies = (uint32_t *)malloc((m.kids_len + 1) * 4);
    bool is_sure = false; // the last arm takes everything that is left
    LocalVar *lv = s->ast->nodes[m.a].kind == ND_IDENT ? find_local(s, s->ast->nodes[m.a].sym) : NULL;
    uint32_t same = lv && !(lv->flags & VAR_FLAG_MUT) ? lv->name : 0; // `x` in `match x { str => x.len(), .. }` has the type of the arm
    for (uint32_t i = 0; i < m.kids_len; i++) {
        uint32_t arm = s->ast->kids[m.kids_off + i];
        Node a = s->ast->nodes[arm];
        Types ts = {0};
        bool any = false;
        for (uint32_t pat = arm; pat; pat = s->ast->nodes[pat].c) {
            Node pn = s->ast->nodes[pat];
            if (pn.op != ARM_TYPE && pn.op != 0) {
                type_error(s, a.line, "invalid_pattern", "this value is `%s`: match its type first, as in `str as s => ..`", ty_str(s, ty));
                free(conds); free(bodies);
                return;
            }
            if (!strcmp(ty_str(s, pn.sym), "_")) { any = true; continue; }
            Types found = alts_that_are(s, all, pn.sym);
            for (uint32_t k = 0; k < found.n && ts.n < 32; k++) ts.t[ts.n++] = found.t[k];
            if (!found.n && value_kind(s, pn.sym) == VALUE_UNKNOWN && !proto_node(s->ast, s->root, pn.sym) && !is_type_word(ty_str(s, pn.sym)))
                type_error(s, pn.line, "unknown_type", "`%s` is not one of the types in `%s`", ty_str(s, pn.sym), ty_str(s, ty));
        }
        if (any) ts = left.n && !a.kids_len ? left : all;
        if (!ts.n) continue; // a type that the value no longer has: the list became shorter
        uint32_t cond = any ? 0 : tag_test(s, value, ts, a.line), guard = a.b, body = a.a;
        if (!guard) left = alts_without(left, ts);
        if (a.kids_len || same) {
            uint32_t name = a.kids_len ? s->ast->nodes[s->ast->kids[a.kids_off]].sym : same;
            uint32_t (*bind)(Sema *, uint32_t, uint32_t, uint32_t, uint32_t) = a.kids_len ? let_nd : narrow_nd;
            if (guard) guard = block_nd(s, bind(s, name, join_alts(s, ts), alt_value(s, value, ts, a.line), a.line), stmt_nd(s, guard, a.line), a.line);
            body = block_nd(s, bind(s, name, join_alts(s, ts), alt_value(s, value, ts, a.line), a.line), stmt_nd(s, body, a.line), a.line);
        }
        if (guard) cond = cond ? binop_nd(s, TOK_ANDAND, cond, guard, a.line) : guard;
        conds[n] = cond;
        bodies[n++] = body;
        is_sure = !a.b;
    }
    if (left.n) {
        type_error(s, m.line, "non_exhaustive_match", "this `match` has no arm for `%s`", ty_str(s, join_alts(s, left)));
        free(conds); free(bodies);
        return;
    }
    uint32_t chain = 0;
    for (uint32_t i = n; i-- > 0;) {
        if (!conds[i] || (!chain && is_sure)) { chain = bodies[i]; continue; }
        uint32_t step = ast_new(s->ast, ND_IF, s->ast->nodes[bodies[i]].line);
        s->ast->nodes[step].a = conds[i];
        s->ast->nodes[step].b = bodies[i];
        s->ast->nodes[step].c = chain;
        chain = step;
    }
    free(conds); free(bodies);
    take_apart(s, nd, value, ty, m.a, chain, is_ret);
}

// `e.message()` for an `e` of several types calls the `message` of the one it is, so all of them must have it.
static void call_alts(Sema *s, uint32_t nd, uint32_t ty, bool is_ret) {
    Node n = s->ast->nodes[nd];
    Types all = alts_of_type(s, ty);
    for (uint32_t i = 0; i < all.n; i++) {
        if (method_sym(s, all.t[i], n.sym)) continue;
        type_error(s, n.line, "type_mismatch", "this value is `%s`, and `%s` has no `%s`: find out which one it is with `match`", ty_str(s, ty), ty_str(s, all.t[i]), ty_str(s, n.sym));
        return;
    }
    uint32_t whole = new_sym(s, "__value_", nd), one = new_sym(s, "__one_", nd), chain = 0;
    for (uint32_t i = all.n; i-- > 0;) {
        Types only = { .n = 1, .t = { all.t[i] } };
        uint32_t *args = (uint32_t *)malloc((n.kids_len + 1) * 4), call = ast_new(s->ast, ND_CALL, n.line);
        args[0] = ident_nd(s, one, n.line);
        for (uint32_t k = 1; k < n.kids_len; k++) args[k] = sema_clone_ast_subst(s->ast, s->ast->kids[n.kids_off + k], NULL, NULL, 0);
        s->ast->nodes[call].op = 1;
        s->ast->nodes[call].sym = n.sym;
        s->ast->nodes[call].a = args[0];
        ast_set_kids(s->ast, call, args, n.kids_len);
        free(args);
        uint32_t block = block_nd(s, let_nd(s, one, only.t[0], alt_value(s, whole, only, n.line), n.line), stmt_nd(s, call, n.line), n.line);
        if (!chain) { chain = block; continue; }
        uint32_t cond = tag_test(s, whole, only, n.line), step = ast_new(s->ast, ND_IF, n.line);
        s->ast->nodes[step].a = cond;
        s->ast->nodes[step].b = block;
        s->ast->nodes[step].c = chain;
        chain = step;
    }
    take_apart(s, nd, whole, ty, n.a, chain, is_ret);
}

// `value?` and `value else { .. }` for a value of several types: every type with `impl Error` is returned or handled,
// and the others go on.
static void try_alts(Sema *s, uint32_t nd, uint32_t ty) {
    Node n = s->ast->nodes[nd];
    Types all = alts_of_type(s, ty), errors = alts_that_are(s, all, strpool_intern_cstr(s->ast->sp, "Error")), rest = alts_without(all, errors);
    bool is_else = n.kids_len == 2;
    uint32_t unit = strpool_intern_cstr(s->ast->sp, "unit"), goes_on = rest.n ? join_alts(s, rest) : unit;
    s->ast->nodes[nd].sym2 = goes_on;
    if (!errors.n) {
        type_error(s, n.line, "try_type", "%s errors, and no type in `%s` has `impl Error`", is_else ? "`else` handles" : "`?` returns", ty_str(s, ty));
        return;
    }
    uint32_t kept = s->ast->nodes[s->ast->kids[n.kids_off]].sym;
    if (is_else) { // `value else { .. }`
        uint32_t step = s->ast->nodes[s->ast->kids[n.kids_off + 1]].a, cond = tag_test(s, kept, errors, n.line);
        s->ast->nodes[step].a = cond;
        if (goes_on == unit) { s->ast->nodes[step].c = 0; return; }
        uint32_t value = alt_value(s, kept, rest, n.line);
        s->ast->nodes[step].c = value;
        if (!diverges(s, s->ast->nodes[step].b)) check_type(s, goes_on, s->ast->nodes[step].b, "the value of this `else`");
        return;
    }
    Types missing = {0};
    for (uint32_t i = 0; i < errors.n; i++)
        if (!is_alts(s, s->cur_fn_ret_ty) || !alt_for(s, s->cur_fn_ret_ty, errors.t[i])) missing.t[missing.n++] = errors.t[i];
    if (missing.n) {
        type_error(s, n.line, "try_mismatch", "`?` can return `%s`, and this function gives `%s`: add it there, or use `match`",
                   ty_str(s, join_alts(s, missing)), s->cur_fn_ret_ty ? ty_str(s, s->cur_fn_ret_ty) : "()");
        return;
    }
    uint32_t cond = tag_test(s, kept, errors, n.line), value = rest.n ? alt_value(s, kept, rest, n.line) : int_nd(s, 0, n.line);
    s->ast->nodes[s->ast->kids[n.kids_off + 1]].a = cond;
    s->ast->nodes[s->ast->kids[n.kids_off + 2]].a = value;
}

// Is this the type of `[]`, `[[]]`, and so on, which says nothing about the items?
static bool is_open_list(Sema *s, uint32_t ty) {
    const char *t = strpool_get(s->ast->sp, ty);
    for (const char *v = strstr(t, "Vec"); v; v = strstr(v + 3, "Vec"))
        if ((v == t || v[-1] == '<' || v[-1] == ',') && (!v[3] || v[3] == '>' || v[3] == ',')) return true;
    return false;
}

// The type of a list literal from its items: that of the first one whose type is known. `[]` is a bare `Vec`.
static uint32_t list_ty(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    uint32_t item = 0;
    for (uint32_t i = 0; i < n.kids_len && (!item || is_open_list(s, item)); i++) {
        uint32_t ty = value_ty(s, s->ast->kids[n.kids_off + i]);
        if (ty && (!item || !is_open_list(s, ty))) item = ty;
    }
    if (!item) return strpool_intern_cstr(s->ast->sp, "Vec");
    char name[600];
    snprintf(name, sizeof(name), "Vec<%s>", strpool_get(s->ast->sp, item));
    return strpool_intern_cstr(s->ast->sp, name);
}

// `nd` is `{ let list = vec_new(); vec_push(list, item); ..; list }`. `want` is 0 when its place asks for no type.
static void settle_list(Sema *s, uint32_t want, uint32_t nd) {
    Ast *ast = s->ast;
    Node n = ast->nodes[nd];
    uint32_t ty = want, count = n.kids_len - 2, found = n.sym2, lists = 0; // `found` is the type from the items
    if (is_alts(s, want)) {
        Types ts = alts_of_type(s, want);
        ty = 0;
        for (uint32_t i = 0; i < ts.n; i++) {
            if (value_kind(s, ts.t[i]) != VALUE_VEC) continue;
            lists++;
            if (ts.t[i] == found || (count && ty != found && type_fits(s, elem_name(s, ts.t[i]), elem_name(s, found))) || lists == 1) ty = ts.t[i];
        }
        if (!count && lists > 1) ty = 0;
    }
    if (!ty && !count) {
        type_error(s, n.line, "unknown_type", "the type of `[]` is not known here: write it, as in `let names: Vec<str> = []`");
        return;
    }
    uint32_t first = ast->kids[n.kids_off], asked = value_kind(s, ty) == VALUE_VEC ? elem_name(s, ty) : 0;
    if (asked && (!strncmp(strpool_get(ast->sp, asked), "Tuple<", 6) || value_kind(s, asked) != VALUE_UNKNOWN)) ast->nodes[nd].sym2 = ast->nodes[first].sym2 = ty;
    uint32_t elem = elem_name(s, ast->nodes[nd].sym2);
    bool bare = !asked && value_kind(s, ty) == VALUE_VEC; // the place does not know about packed items
    if (bare) ast->nodes[nd].sym2 = ast->nodes[first].sym2 = ty;
    if (!elem) return;
    bool u8 = !bare && !strcmp(strpool_get(ast->sp, elem), "u8"), i32 = !bare && !strcmp(strpool_get(ast->sp, elem), "i32");
    if (u8 || i32) { // stored packed
        uint32_t made = ast->nodes[first].a;
        ast->nodes[made].sym = strpool_intern_cstr(ast->sp, u8 ? "bytes_new" : "vec32_new");
        if (u8) {
            uint32_t size = int_nd(s, count, n.line);
            ast_set_kids(ast, made, &size, 1);
        }
    }
    for (uint32_t i = 1; i <= count; i++) {
        uint32_t push = ast->nodes[ast->kids[n.kids_off + i]].a;
        if (u8 || i32) ast->nodes[push].sym = strpool_intern_cstr(ast->sp, u8 ? "bytes_push" : "vec32_push");
        if (ty || !is_open_list(s, elem)) check_type(s, elem, ast->kids[ast->nodes[push].kids_off + 1], "each item of the list");
    }
}

// Gives the list literals in the value `nd` the type `want`, in every branch that gives a value.
static void settle_lists(Sema *s, uint32_t want, uint32_t nd) {
    if (!nd || !want || !s->n_lists) return;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_EXPR_STMT) { settle_lists(s, want, n.a); return; }
    if (n.kind == ND_IF) { settle_lists(s, want, n.b); settle_lists(s, want, n.c); return; }
    if (n.kind == ND_MATCH) {
        for (uint32_t i = 0; i < n.kids_len; i++) settle_lists(s, want, s->ast->nodes[s->ast->kids[n.kids_off + i]].a);
        return;
    }
    if (n.kind != ND_BLOCK || !n.kids_len) return;
    for (uint32_t i = 0; i < s->n_lists; i++) {
        if (s->lists[i] != nd) continue;
        s->lists[i] = s->lists[--s->n_lists];
        settle_list(s, want, nd);
        return;
    }
    if (!n.sym2) settle_lists(s, want, s->ast->kids[n.kids_off + n.kids_len - 1]);
}

// The type of the first branch of `nd` whose value is a list with a type of its own, not a list literal
static uint32_t branch_list_ty(Sema *s, uint32_t nd) {
    if (!nd) return 0;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_EXPR_STMT) return branch_list_ty(s, n.a);
    if (n.kind == ND_IF) {
        uint32_t ty = branch_list_ty(s, n.b);
        return ty ? ty : branch_list_ty(s, n.c);
    }
    if (n.kind == ND_MATCH) {
        for (uint32_t i = 0; i < n.kids_len; i++) {
            Node arm = s->ast->nodes[s->ast->kids[n.kids_off + i]];
            uint32_t ty = branch_list_ty(s, arm.a);
            if (ty) return ty;
        }
        return 0;
    }
    if (n.kind == ND_BLOCK && !n.sym2) return !n.kids_len ? 0 : branch_list_ty(s, s->ast->kids[n.kids_off + n.kids_len - 1]);
    for (uint32_t i = 0; i < s->n_lists; i++) if (s->lists[i] == nd) return 0;
    uint32_t ty = sema_infer_ty(s, nd);
    return value_kind(s, ty) == VALUE_VEC ? ty : 0;
}

// The lists whose place asked for no type. The outer one comes last, and decides about those in it.
static void settle_rest(Sema *s) {
    while (s->n_lists) settle_list(s, 0, s->lists[--s->n_lists]);
}

// Checks every branch that gives a value, and returns true if `value` has branches.
static bool check_branches(Sema *s, uint32_t want, uint32_t value, const char *what) {
    Node n = s->ast->nodes[value];
    switch (n.kind) {
    case ND_RETURN: case ND_BREAK: case ND_CONTINUE: return true;
    case ND_EXPR_STMT: check_type(s, want, n.a, what); return true;
    case ND_IF: check_type(s, want, n.b, what); check_type(s, want, n.c, what); return true;
    case ND_MATCH:
        for (uint32_t i = 0; i < n.kids_len; i++) {
            Node arm = s->ast->nodes[s->ast->kids[n.kids_off + i]];
            check_type(s, want, arm.a, what);
        }
        return true;
    case ND_BLOCK:
        if (n.sym2) return false;
        if (n.kids_len && !diverges(s, value)) check_type(s, want, s->ast->kids[n.kids_off + n.kids_len - 1], what);
        return true;
    default: return false;
    }
}

// How many values the tuple literal `nd` has: 0 when it is something else. It is `{ let t = alloc(..); store64(t, 0, a); ..; t }`.
static uint32_t tuple_len(Sema *s, uint32_t nd) {
    Node n = s->ast->nodes[nd];
    if (n.kind != ND_BLOCK || n.kids_len < 3) return 0;
    Node first = s->ast->nodes[s->ast->kids[n.kids_off]];
    return first.kind == ND_LET && !strncmp(strpool_get(s->ast->sp, first.sym), "__tp_", 5) ? n.kids_len - 2 : 0;
}

static uint32_t tuple_value(Sema *s, uint32_t nd, uint32_t i) {
    uint32_t store = s->ast->nodes[s->ast->kids[s->ast->nodes[nd].kids_off + i + 1]].a;
    return s->ast->kids[s->ast->nodes[store].kids_off + 2];
}

static void set_block_ty(Sema *s, uint32_t nd, uint32_t ty) {
    s->ast->nodes[nd].sym2 = s->ast->nodes[s->ast->kids[s->ast->nodes[nd].kids_off]].sym2 = ty;
}

// Checks the values of `(a, b)` against the types in `want`, and returns true if `value` is such a literal.
static bool check_tuple(Sema *s, uint32_t want, uint32_t value, const char *what) {
    uint32_t types[32], count = tuple_types(s, want, types);
    if (!count || tuple_len(s, value) != count) return false;
    for (uint32_t i = 0; i < count; i++) {
        char part[600];
        snprintf(part, sizeof(part), "value %u of %s", i + 1, what);
        check_type(s, types[i], tuple_value(s, value, i), part);
    }
    set_block_ty(s, value, want);
    return true;
}

// `Tuple<A,B>` for values of these types, with `?` for one that is not known
static uint32_t tuple_ty(Sema *s, const uint32_t *values, uint32_t count) {
    char buf[2048];
    size_t pos = (size_t)snprintf(buf, sizeof(buf), "Tuple<");
    for (uint32_t i = 0; i < count && pos < sizeof(buf); i++) {
        uint32_t ty = value_ty(s, values[i]);
        pos += (size_t)snprintf(buf + pos, sizeof(buf) - pos, "%s%s", i ? "," : "", ty ? strpool_get(s->ast->sp, ty) : "?");
    }
    if (pos < sizeof(buf)) snprintf(buf + pos, sizeof(buf) - pos, ">");
    return strpool_intern_cstr(s->ast->sp, buf);
}

// For a value whose place asks for no type: all its branches must have the same one. List literals take it from the others.
static void check_same_type(Sema *s, uint32_t nd) {
    if (!nd) return;
    Node n = s->ast->nodes[nd];
    uint32_t count = tuple_len(s, nd), values[32];
    if (count && count <= 32) {
        for (uint32_t i = 0; i < count; i++) check_same_type(s, values[i] = tuple_value(s, nd, i));
        set_block_ty(s, nd, tuple_ty(s, values, count));
        return;
    }
    if (n.kind == ND_EXPR_STMT) { check_same_type(s, n.a); return; }
    if (n.kind != ND_IF && n.kind != ND_MATCH && (n.kind != ND_BLOCK || n.sym2)) return;
    settle_lists(s, branch_list_ty(s, nd), nd);
    uint32_t ty = value_ty(s, nd);
    if (ty && !is_open_list(s, ty)) check_branches(s, ty, nd, "the value of each branch");
}

// An error when `value` cannot stand where the type `want` is asked for. `what` names the place.
static void check_type(Sema *s, uint32_t want, uint32_t value, const char *what) {
    if (!value) return;
    uint32_t types[32];
    if (!want || (value_kind(s, want) == VALUE_UNKNOWN && !tuple_types(s, want, types))) { check_same_type(s, value); return; }
    settle_lists(s, want, value);
    if (is_alts(s, want)) { to_alts(s, want, value, what); return; }
    if (check_branches(s, want, value, what) || check_tuple(s, want, value, what)) return;
    uint32_t have = value_ty(s, value);
    if (s->cur_fn_gpu || type_fits(s, want, have)) return; // only Stage 1 knows the types in `@gpu` functions
    ValueKind kind = value_kind(s, want);
    Node v = s->ast->nodes[value];
    // `0` stands for "nothing" until `A | NotFound` exists (roadmap item 226)
    if (v.kind == ND_INT && v.ival == 0 && (kind == VALUE_VEC || kind == VALUE_NAMED)) return;
    char msg[700];
    bool could = is_alts(s, have) && alt_for(s, have, want);
    snprintf(msg, sizeof(msg), "%s is `%s`, not `%s`%s", what, strpool_get(s->ast->sp, want), strpool_get(s->ast->sp, have), could ? ": find out which one it is with `is_a` or `match`" : "");
    diag_error(s->diag, s->ast->filename, v.line, "type_mismatch", msg);
}

static void check_arg_types(Sema *s, uint32_t nd) {
    const Ast *ast = s->ast;
    Node n = ast->nodes[nd];
    uint32_t target = call_target(s, nd), skip = n.op == 2 || n.op == 3;
    if (!target) return;
    const char *name = strpool_get(ast->sp, n.sym);
    char shown[300], what[500];
    shown_name(shown, sizeof(shown), name, ast->nodes[target].flags & FN_FLAG_METHOD);
    bool holds = !strcmp(name, "vec_push") || !strcmp(name, "vec_set") || !strcmp(name, "Vec__push");
    uint32_t count = ast->nodes[target].kids_len;
    for (uint32_t i = 0; i < count && i + skip < n.kids_len; i++) {
        Node par = ast->nodes[ast->kids[ast->nodes[target].kids_off + i]];
        // The last value goes into the `Vec`, so it must be what the `Vec` holds
        uint32_t want = holds && i == count - 1 ? sema_vec_elem_ty(ast->sp, sema_infer_ty(s, ast->kids[n.kids_off + skip])) : par.sym2;
        if (par.sym) snprintf(what, sizeof(what), "`%s` of `%s`", strpool_get(ast->sp, par.sym), shown);
        else snprintf(what, sizeof(what), "value %u of `%s`", i + 1, shown);
        check_type(s, want, ast->kids[n.kids_off + i + skip], what);
    }
}

// The function `m` of the type `ty`, or 0. `impl Vec<i64>` comes before `impl Vec`.
static uint32_t method_sym(Sema *s, uint32_t ty, uint32_t m) {
    if (!ty) return 0;
    uint32_t types[2] = { ty, sema_base_ty(s->ast->sp, ty) };
    for (int i = 0; i < 2; i++) {
        char buf[256];
        snprintf(buf, sizeof(buf), "%s__%s", strpool_get(s->ast->sp, types[i]), strpool_get(s->ast->sp, m));
        uint32_t ms = strpool_intern_cstr(s->ast->sp, buf);
        if (find_fn(s, ms)) return ms;
    }
    return 0;
}

// The default value of a field must be known while compiling. Constants in it become their values, so that a variable
// with the same name next to a struct literal changes nothing.
static bool fix_default(Sema *s, uint32_t nd) {
    if (!nd) return true;
    Node n = s->ast->nodes[nd];
    switch (n.kind) {
    case ND_INT: case ND_FLOAT: case ND_BOOL: case ND_STR: return true;
    case ND_IDENT:
        for (uint32_t i = 0; i < s->const_count; i++) {
            if (s->const_syms[i] != n.sym) continue;
            static const uint8_t kinds[] = { 0, ND_INT, ND_BOOL, ND_STR };
            Node *value = &s->ast->nodes[nd];
            value->kind = kinds[s->const_kinds[i]];
            value->ival = value->kind == ND_STR ? 0 : s->const_vals[i];
            value->sym = value->kind == ND_STR ? (uint32_t)s->const_vals[i] : 0;
            return true;
        }
        if (is_plain_struct(s, n.sym)) { s->ast->nodes[nd].kind = ND_STRUCT_LIT; s->ast->nodes[nd].flags = 1; return true; }
        return find_enum_by_variant(s, n.sym) != NULL;
    case ND_CALL:
        if (n.op || !find_enum_by_variant(s, n.sym)) return false;
        [[fallthrough]];
    case ND_UNOP: case ND_BINOP: case ND_VEC_LIT: case ND_TUPLE_LIT: case ND_STRUCT_LIT: case ND_FIELD:
        if (!fix_default(s, n.a) || !fix_default(s, n.b)) return false;
        for (uint32_t i = 0; i < n.kids_len; i++) if (!fix_default(s, s->ast->kids[n.kids_off + i])) return false;
        return true;
    default: return false;
    }
}

// Checks the default values in a struct declaration. A wrong one is reported once, here, and not at every literal.
static void check_defaults(Sema *s, const StructInfo *st) {
    for (uint32_t f = 0; f < st->field_count; f++) {
        uint32_t fld = s->ast->kids[s->ast->nodes[st->node].kids_off + f], value = s->ast->nodes[fld].a;
        if (!value) continue;
        uint32_t before = s->diag->count;
        char what[400];
        snprintf(what, sizeof(what), "`%s.%s`", strpool_get(s->ast->sp, st->name), strpool_get(s->ast->sp, st->fields[f]));
        if (!fix_default(s, value)) {
            type_error(s, s->ast->nodes[fld].line, "default_value", "the default value of %s must be known while compiling: a number, text, constant, enum value, list, or struct", what);
        } else {
            uint32_t copy = sema_clone_ast_subst(s->ast, value, NULL, NULL, 0);
            s->ast->nodes[fld].flags |= FIELD_FLAG_IN_CHECK;
            sema_expr(s, copy, false);
            s->ast->nodes[fld].flags &= (uint16_t)~FIELD_FLAG_IN_CHECK;
            check_type(s, st->field_tys[f], copy, what);
        }
        if (s->diag->count != before) s->ast->nodes[fld].flags |= FIELD_FLAG_BAD_DEFAULT;
    }
}

// Adds the default values of the fields that the struct literal `nd` leaves out
static void fill_struct_lit(Sema *s, uint32_t nd, const StructInfo *st) {
    Node n = s->ast->nodes[nd];
    uint32_t all[256], count = 0;
    char missing[1024] = "";
    size_t pos = 0;
    for (; count < n.kids_len && count < 128; count++) all[count] = s->ast->kids[n.kids_off + count];
    for (uint32_t f = 0; f < st->field_count; f++) {
        bool given = false;
        for (uint32_t i = 0; i < n.kids_len && !given; i++) given = s->ast->nodes[s->ast->kids[n.kids_off + i]].sym == st->fields[f];
        if (given) continue;
        Node decl = s->ast->nodes[s->ast->kids[s->ast->nodes[st->node].kids_off + f]];
        if (decl.flags & FIELD_FLAG_BAD_DEFAULT) continue;
        if (decl.flags & FIELD_FLAG_IN_CHECK) {
            type_error(s, decl.line, "default_value", "the default value of `%s.%s` contains itself", strpool_get(s->ast->sp, st->name), strpool_get(s->ast->sp, decl.sym));
            continue;
        }
        if (!decl.a) {
            if (pos < sizeof(missing)) pos += (size_t)snprintf(missing + pos, sizeof(missing) - pos, "%s`%s`", pos ? ", " : "", strpool_get(s->ast->sp, decl.sym));
            continue;
        }
        uint32_t value = sema_clone_ast_subst(s->ast, decl.a, NULL, NULL, 0), fld = ast_new(s->ast, ND_FIELD, n.line);
        s->ast->nodes[fld].sym = decl.sym;
        s->ast->nodes[fld].a = value;
        all[count++] = fld;
    }
    if (pos) type_error(s, n.line, "missing_field", "this `%s` has no value for %s: a field without a default value must be given", strpool_get(s->ast->sp, st->name), missing);
    if (count > n.kids_len) ast_set_kids(s->ast, nd, all, count);
}

static void sema_expr(Sema *s, uint32_t nd, bool is_return_pos) {
    if (!nd) return;
    // Copy Node by value so `ast_new`/`ast_set_kids` reallocs (e.g. in ND_FSTR) never dangle pointers
    Node nc = s->ast->nodes[nd];
    Node *n = &nc;

    switch (n->kind) {
    case ND_INT:
    case ND_BOOL:
    case ND_STR:
    case ND_P_REFL:
    case ND_P_OMEGA:
    case ND_P_DECIDE:
    case ND_P_SORRY:
        return;

    case ND_FSTR: {
        // Elaborate template string `f"a {x} b"` into `str_concat` calls with typed conversions!
        uint32_t fline = n->line;
        uint32_t np = n->kids_len;
        uint32_t parts[64];
        if (np > 64) np = 64;
        for (uint32_t i = 0; i < np; i++) parts[i] = s->ast->kids[n->kids_off + i];
        uint32_t acc = 0;
        for (uint32_t i = 0; i < np; i++) {
            uint32_t pnd = parts[i];
            sema_expr(s, pnd, false);
            uint32_t pty = sema_infer_ty(s, pnd);
            if (!check_one_type(s, pnd, pty)) return;
            uint32_t str_part = pnd;
            if (pty != s->sym_str) {
                if (pty == s->sym_bool) {
                    uint32_t st = ast_new(s->ast, ND_STR, fline);
                    s->ast->nodes[st].sym = strpool_intern_cstr(s->ast->sp, "true");
                    uint32_t sf = ast_new(s->ast, ND_STR, fline);
                    s->ast->nodes[sf].sym = strpool_intern_cstr(s->ast->sp, "false");
                    uint32_t ifn = ast_new(s->ast, ND_IF, fline);
                    s->ast->nodes[ifn].a = pnd;
                    s->ast->nodes[ifn].b = st;
                    s->ast->nodes[ifn].c = sf;
                    str_part = ifn;
                } else {
                    uint32_t cv = ast_new(s->ast, ND_CALL, fline);
                    s->ast->nodes[cv].sym = (pty == s->sym_f64) ? s->sym_f64_to_str : s->sym_int_to_str;
                    ast_set_kids(s->ast, cv, &pnd, 1);
                    str_part = cv;
                }
            }
            if (acc == 0) {
                acc = str_part;
            } else {
                uint32_t cat = ast_new(s->ast, ND_CALL, fline);
                s->ast->nodes[cat].sym = s->sym_str_concat;
                uint32_t cargs[2] = { acc, str_part };
                ast_set_kids(s->ast, cat, cargs, 2);
                acc = cat;
            }
        }
        if (acc != 0) {
            s->ast->nodes[nd] = s->ast->nodes[acc];
        } else {
            s->ast->nodes[nd].kind = ND_STR;
            s->ast->nodes[nd].sym = strpool_intern_cstr(s->ast->sp, "");
        }
        return;
    }

    case ND_IDENT: {
        LocalVar *lv = find_local(s, n->sym);
        if (lv) {
            // Remembers the variable and its type for when its block has ended
            s->ast->nodes[nd].ival = lv->id;
            s->ast->nodes[nd].sym2 = lv->ty ? lv->ty : lv->is_int ? strpool_intern_cstr(s->ast->sp, "i64") : 0;
            if (lv->moved) {
                char msg[128];
                snprintf(msg, sizeof(msg), "use of moved linear/owned value '%s'",
                         strpool_get(s->ast->sp, n->sym));
                diag_error(s->diag, s->ast->filename, n->line, "use_after_move", msg);
            }
            if (is_return_pos && lv->region_owned && lv->region_depth > 0) {
                char msg[128];
                snprintf(msg, sizeof(msg), "region-allocated reference '%s' escapes its data-stack region",
                         strpool_get(s->ast->sp, n->sym));
                diag_error(s->diag, s->ast->filename, n->line, "region_escape", msg);
            }
            if (is_return_pos && lv->slice_owner_sym != 0 && (s->cur_fn_safe || s->region_depth > 0)) {
                char msg[160];
                snprintf(msg, sizeof(msg), "slice '%s' borrows local '%s' and cannot escape",
                         strpool_get(s->ast->sp, lv->name), strpool_get(s->ast->sp, lv->slice_owner_sym));
                diag_error(s->diag, s->ast->filename, n->line, "slice_escape", msg);
            }
        } else {
            for (uint32_t i = 0; i < s->const_count; i++) {
                if (s->const_syms[i] == n->sym) {
                    uint8_t ck = s->const_kinds[i];
                    int64_t cv = s->const_vals[i];
                    if (ck == 1) {
                        s->ast->nodes[nd].kind = ND_INT;
                        s->ast->nodes[nd].ival = cv;
                    } else if (ck == 2) {
                        s->ast->nodes[nd].kind = ND_BOOL;
                        s->ast->nodes[nd].ival = cv;
                    } else if (ck == 3) {
                        s->ast->nodes[nd].kind = ND_STR;
                        s->ast->nodes[nd].sym = (uint32_t)cv;
                    }
                    return;
                }
            }
            if (is_plain_struct(s, n->sym)) {
                const EnumInfo *e = find_enum_by_variant(s, n->sym);
                if (e) type_error(s, n->line, "ambiguous", "`%s` is a struct and a variant of `%s`: rename one of them", ty_str(s, n->sym), ty_str(s, e->name));
                s->ast->nodes[nd].kind = ND_STRUCT_LIT;
                s->ast->nodes[nd].flags = 1; // written without braces
                return;
            }
            const char *name = strpool_get(s->ast->sp, n->sym);
            if (find_struct(s, n->sym)) {
                type_error(s, n->line, "undefined_var", "`%s` is a struct with fields: write `%s { .. }`", name, name);
            } else if (!s->in_quote && !s->cur_fn_gpu && !find_fn(s, n->sym) && !find_enum_by_variant(s, n->sym)) {
                type_error(s, n->line, "undefined_var", "there is no variable, constant, or function `%s` here", name, "");
            }
        }
        return;
    }

    case ND_MOVE: {
        uint32_t inner = n->a;
        if (inner && s->ast->nodes[inner].kind == ND_IDENT) {
            LocalVar *lv = find_local(s, s->ast->nodes[inner].sym);
            if (lv) {
                if (lv->moved) {
                    char msg[128];
                    snprintf(msg, sizeof(msg), "double move of linear/owned value '%s'",
                             strpool_get(s->ast->sp, lv->name));
                    diag_error(s->diag, s->ast->filename, n->line, "use_after_move", msg);
                }
                if (is_return_pos && lv->region_owned && lv->region_depth > 0) {
                    char msg[128];
                    snprintf(msg, sizeof(msg), "region-allocated reference '%s' escapes its data-stack region",
                             strpool_get(s->ast->sp, lv->name));
                    diag_error(s->diag, s->ast->filename, n->line, "region_escape", msg);
                }
                if (is_return_pos && lv->slice_owner_sym != 0 && (s->cur_fn_safe || s->region_depth > 0)) {
                    char msg[160];
                    snprintf(msg, sizeof(msg), "slice '%s' borrows local '%s' and cannot escape",
                             strpool_get(s->ast->sp, lv->name), strpool_get(s->ast->sp, lv->slice_owner_sym));
                    diag_error(s->diag, s->ast->filename, n->line, "slice_escape", msg);
                }
                mark_moved(s, lv);
            }
        } else {
            sema_expr(s, inner, is_return_pos);
        }
        return;
    }

    case ND_UNOP:
        sema_expr(s, n->a, false);
        check_one_type(s, n->a, sema_infer_ty(s, n->a));
        if (n->op == TOK_MINUS && sema_infer_ty(s, n->a) == s->sym_f64) {
            s->ast->nodes[nd].flags |= 1;
        }
        return;

    case ND_IS_A:
        if (fold_is_a(s, nd) < 0) sema_expr(s, nd, false);
        return;
    case ND_BINOP: {
        if (fold_is_a(s, nd) >= 0) return;
        uint32_t orig_op = nc.op;
        uint32_t orig_a = nc.a;
        uint32_t orig_b = nc.b;
        uint32_t orig_line = nc.line;
        sema_expr(s, orig_a, false);
        sema_expr(s, orig_b, false);
        if (!check_operands(s, orig_op, orig_a, orig_b)) return;
        uint32_t flt_l = sema_infer_ty(s, orig_a);
        uint32_t flt_r = sema_infer_ty(s, orig_b);
        if (orig_op == TOK_DOT_PLUS || orig_op == TOK_DOT_MINUS ||
            orig_op == TOK_DOT_STAR || orig_op == TOK_DOT_SLASH) {
            int64_t bop = (orig_op == TOK_DOT_PLUS) ? 0 : (orig_op == TOK_DOT_MINUS) ? 1 :
                          (orig_op == TOK_DOT_STAR) ? 2 : 3;
            const char *ltn = flt_l ? strpool_get(s->ast->sp, flt_l) : "";
            const char *rtn = flt_r ? strpool_get(s->ast->sp, flt_r) : "";
            bool l_f64 = (strcmp(ltn, "Vec<f64>") == 0);
            bool l_i32 = (strcmp(ltn, "Vec<i32>") == 0 || strcmp(ltn, "Vec32") == 0);
            bool r_vec = (strncmp(rtn, "Vec", 3) == 0);
            const char *fn_nm = l_f64 ? (r_vec ? "vec_f64_bcast_vv" : "vec_f64_bcast_vs")
                              : l_i32 ? (r_vec ? "vec_i32_bcast_vv" : "vec_i32_bcast_vs")
                                      : (r_vec ? "vec_i64_bcast_vv" : "vec_i64_bcast_vs");
            uint32_t op_nd = ast_new(s->ast, ND_INT, orig_line);
            s->ast->nodes[op_nd].ival = bop;
            uint32_t cargs[3] = { orig_a, orig_b, op_nd };
            ast_set_kids(s->ast, nd, cargs, 3);
            s->ast->nodes[nd].kind = ND_CALL;
            s->ast->nodes[nd].op = 0;
            s->ast->nodes[nd].sym = strpool_intern_cstr(s->ast->sp, fn_nm);
            s->ast->nodes[nd].a = 0;
            s->ast->nodes[nd].b = 0;
            return;
        }
        if (flt_l == s->sym_f64 || flt_r == s->sym_f64) {
            s->ast->nodes[nd].flags |= 1;
            return;
        }
        if (orig_op == TOK_STAR && flt_l == s->sym_str) {
            uint32_t cargs[2] = { orig_a, orig_b };
            ast_set_kids(s->ast, nd, cargs, 2);
            s->ast->nodes[nd].kind = ND_CALL;
            s->ast->nodes[nd].op = 0;
            s->ast->nodes[nd].sym = strpool_intern_cstr(s->ast->sp, "str_repeat");
            s->ast->nodes[nd].a = 0;
            s->ast->nodes[nd].b = 0;
            return;
        }
        if (s->cur_fn_abortfree && (orig_op == TOK_SLASH || orig_op == TOK_PERCENT)) {
            int64_t dv = 0;
            if (!sema_eval_const(s->ast, orig_b, 0, &dv) || dv == 0 || dv == -1) {
                diag_error(s->diag, s->ast->filename, orig_line, "abortfree_violation",
                           "unchecked division/modulo in @abortfree function");
            }
        }
        if (orig_op == TOK_EQEQ || orig_op == TOK_NEQ || orig_op == TOK_LT ||
            orig_op == TOK_LE || orig_op == TOK_GT || orig_op == TOK_GE) {
            uint32_t lt = sema_infer_ty(s, orig_a);
            uint32_t rt = sema_infer_ty(s, orig_b);
            if (lt == s->sym_str && rt == s->sym_str) {
                bool is_eq = (orig_op == TOK_EQEQ || orig_op == TOK_NEQ);
                uint32_t helper = is_eq ? s->sym_str_eq : s->sym_str_cmp;
                if (!find_fn(s, helper)) {
                    diag_error(s->diag, s->ast->filename, orig_line, "undefined_fn",
                               is_eq ? "string equality requires 'str_eq' from std/prelude.rama"
                                     : "string comparison requires 'str_cmp' from std/prelude.rama");
                    return;
                }
                compare_with(s, nd, helper, orig_a, orig_b);
            } else if (orig_op == TOK_EQEQ || orig_op == TOK_NEQ) {
                uint32_t same = same_fn(s, lt, rt, orig_line);
                if (same) compare_with(s, nd, same, orig_a, orig_b);
            }
        }
        return;
    }

    case ND_TUPLE_LIT: {
        uint32_t koff = n->kids_off;
        uint32_t klen = n->kids_len;
        uint32_t line = n->line;
        uint32_t *elems = (uint32_t *)malloc((klen ? klen : 1) * sizeof(uint32_t));
        for (uint32_t i = 0; i < klen; i++) {
            elems[i] = s->ast->kids[koff + i];
            sema_mark_escaped(s, elems[i]);
            sema_expr(s, elems[i], false);
        }
        uint32_t tty = tuple_ty(s, elems, klen);
        char vbuf[32];
        snprintf(vbuf, sizeof(vbuf), "__tp_%u", nd);
        uint32_t tsym = strpool_intern_cstr(s->ast->sp, vbuf);
        uint32_t sz_nd = ast_new(s->ast, ND_INT, line);
        s->ast->nodes[sz_nd].ival = (int64_t)(klen * 8);
        uint32_t alc = ast_new(s->ast, ND_CALL, line);
        s->ast->nodes[alc].sym = strpool_intern_cstr(s->ast->sp, "alloc");
        ast_set_kids(s->ast, alc, &sz_nd, 1);
        uint32_t lt = ast_new(s->ast, ND_LET, line);
        s->ast->nodes[lt].sym = tsym;
        s->ast->nodes[lt].sym2 = tty;
        s->ast->nodes[lt].a = alc;
        uint32_t *stmts = (uint32_t *)malloc((klen + 2) * sizeof(uint32_t));
        stmts[0] = lt;
        uint32_t s64 = strpool_intern_cstr(s->ast->sp, "store64");
        for (uint32_t i = 0; i < klen; i++) {
            uint32_t id = ast_new(s->ast, ND_IDENT, line);
            s->ast->nodes[id].sym = tsym;
            uint32_t off_nd = ast_new(s->ast, ND_INT, line);
            s->ast->nodes[off_nd].ival = (int64_t)(i * 8);
            uint32_t sc = ast_new(s->ast, ND_CALL, line);
            s->ast->nodes[sc].sym = s64;
            uint32_t sa[3] = { id, off_nd, elems[i] };
            ast_set_kids(s->ast, sc, sa, 3);
            uint32_t es = ast_new(s->ast, ND_EXPR_STMT, line);
            s->ast->nodes[es].a = sc;
            stmts[i + 1] = es;
        }
        uint32_t rid = ast_new(s->ast, ND_IDENT, line);
        s->ast->nodes[rid].sym = tsym;
        uint32_t res = ast_new(s->ast, ND_EXPR_STMT, line);
        s->ast->nodes[res].a = rid;
        stmts[klen + 1] = res;
        ast_set_kids(s->ast, nd, stmts, klen + 2);
        s->ast->nodes[nd].kind = ND_BLOCK;
        s->ast->nodes[nd].sym2 = tty;
        free(elems);
        free(stmts);
        return;
    }

    case ND_LET_TUPLE: {
        uint32_t rhs = n->a;
        uint32_t koff = n->kids_off;
        uint32_t klen = n->kids_len;
        uint32_t line = n->line;
        uint32_t bnds[16];
        for (uint32_t i = 0; i < klen && i < 16; i++) bnds[i] = s->ast->kids[koff + i];
        sema_expr(s, rhs, false);
        check_same_type(s, rhs);
        uint32_t rty = sema_infer_ty(s, rhs);
        uint32_t etys[32] = {0}, known = tuple_types(s, rty, etys);
        for (uint32_t i = 0; i < known; i++) if (!strcmp(strpool_get(s->ast->sp, etys[i]), "?")) etys[i] = 0;
        char tbuf[32];
        snprintf(tbuf, sizeof(tbuf), "__dt_%u", nd);
        uint32_t tsym = strpool_intern_cstr(s->ast->sp, tbuf);
        uint32_t lt = ast_new(s->ast, ND_LET, line);
        s->ast->nodes[lt].sym = tsym;
        s->ast->nodes[lt].a = rhs;
        uint32_t stmts[17];
        stmts[0] = lt;
        uint32_t l64 = strpool_intern_cstr(s->ast->sp, "load64");
        for (uint32_t i = 0; i < klen && i < 16; i++) {
            uint32_t bsym = s->ast->nodes[bnds[i]].sym;
            uint16_t bflags = s->ast->nodes[bnds[i]].flags;
            uint32_t id = ast_new(s->ast, ND_IDENT, line);
            s->ast->nodes[id].sym = tsym;
            uint32_t off_nd = ast_new(s->ast, ND_INT, line);
            s->ast->nodes[off_nd].ival = (int64_t)(i * 8);
            uint32_t ld = ast_new(s->ast, ND_CALL, line);
            s->ast->nodes[ld].sym = l64;
            uint32_t la[2] = { id, off_nd };
            ast_set_kids(s->ast, ld, la, 2);
            uint32_t bl = ast_new(s->ast, ND_LET, line);
            s->ast->nodes[bl].sym = bsym;
            s->ast->nodes[bl].sym2 = etys[i];
            s->ast->nodes[bl].flags = bflags;
            s->ast->nodes[bl].a = ld;
            stmts[i + 1] = bl;
            LocalVar *lv = sema_push_local(s, bsym);
            if (lv) {
                lv->ty = etys[i];
                lv->flags = bflags;
            }
        }
        ast_set_kids(s->ast, nd, stmts, (klen < 16 ? klen : 16) + 1);
        s->ast->nodes[nd].kind = ND_BLOCK;
        s->ast->nodes[nd].op = 1; // flat/unscoped block: keep destructured locals in enclosing scope
        s->ast->nodes[nd].a = 0;
        return;
    }

    case ND_VEC_LIT: {
        uint32_t koff = n->kids_off;
        uint32_t klen = n->kids_len;
        uint32_t line = n->line;
        uint32_t *elems = (uint32_t *)malloc((klen ? klen : 1) * sizeof(uint32_t));
        for (uint32_t i = 0; i < klen; i++) {
            elems[i] = s->ast->kids[koff + i];
            sema_mark_escaped(s, elems[i]);
            sema_expr(s, elems[i], false);
        }
        uint32_t vty = list_ty(s, nd);
        char tbuf[32];
        snprintf(tbuf, sizeof(tbuf), "__vl_%u", nd);
        uint32_t tsym = strpool_intern_cstr(s->ast->sp, tbuf);
        uint32_t vnew = ast_new(s->ast, ND_CALL, line);
        s->ast->nodes[vnew].sym = strpool_intern_cstr(s->ast->sp, "vec_new");
        uint32_t lt = ast_new(s->ast, ND_LET, line);
        s->ast->nodes[lt].sym = tsym;
        s->ast->nodes[lt].sym2 = vty;
        s->ast->nodes[lt].a = vnew;
        uint32_t *stmts = (uint32_t *)malloc((klen + 2) * sizeof(uint32_t));
        stmts[0] = lt;
        uint32_t psym = strpool_intern_cstr(s->ast->sp, "vec_push");
        for (uint32_t i = 0; i < klen; i++) {
            uint32_t id = ast_new(s->ast, ND_IDENT, line);
            s->ast->nodes[id].sym = tsym;
            uint32_t pc = ast_new(s->ast, ND_CALL, line);
            s->ast->nodes[pc].sym = psym;
            uint32_t pa[2] = { id, elems[i] };
            ast_set_kids(s->ast, pc, pa, 2);
            uint32_t es = ast_new(s->ast, ND_EXPR_STMT, line);
            s->ast->nodes[es].a = pc;
            stmts[i + 1] = es;
        }
        uint32_t rid = ast_new(s->ast, ND_IDENT, line);
        s->ast->nodes[rid].sym = tsym;
        uint32_t res = ast_new(s->ast, ND_EXPR_STMT, line);
        s->ast->nodes[res].a = rid;
        stmts[klen + 1] = res;
        ast_set_kids(s->ast, nd, stmts, klen + 2);
        s->ast->nodes[nd].kind = ND_BLOCK;
        s->ast->nodes[nd].sym2 = vty;
        s->lists = (uint32_t *)realloc(s->lists, (s->n_lists + 1) * sizeof(uint32_t));
        s->lists[s->n_lists++] = nd;
        free(elems);
        free(stmts);
        return;
    }

    case ND_MAP_LIT: {
        uint32_t koff = n->kids_off;
        uint32_t klen = n->kids_len;
        uint32_t line = n->line;
        uint32_t npairs = klen / 2;
        uint32_t *kv = (uint32_t *)malloc((klen ? klen : 1) * sizeof(uint32_t));
        for (uint32_t i = 0; i < klen; i++) {
            kv[i] = s->ast->kids[koff + i];
            sema_expr(s, kv[i], false);
        }
        uint32_t mty = strpool_intern_cstr(s->ast->sp, "Map");
        char tbuf[32];
        snprintf(tbuf, sizeof(tbuf), "__ml_%u", nd);
        uint32_t tsym = strpool_intern_cstr(s->ast->sp, tbuf);
        uint32_t mnew = ast_new(s->ast, ND_CALL, line);
        s->ast->nodes[mnew].sym = strpool_intern_cstr(s->ast->sp, "Map__new");
        uint32_t lt = ast_new(s->ast, ND_LET, line);
        s->ast->nodes[lt].sym = tsym;
        s->ast->nodes[lt].sym2 = mty;
        s->ast->nodes[lt].a = mnew;
        uint32_t *stmts = (uint32_t *)malloc((npairs + 2) * sizeof(uint32_t));
        stmts[0] = lt;
        uint32_t set_s = strpool_intern_cstr(s->ast->sp, "Map__set");
        uint32_t set_i = strpool_intern_cstr(s->ast->sp, "Map__set_i64");
        for (uint32_t i = 0; i < npairs; i++) {
            uint32_t id = ast_new(s->ast, ND_IDENT, line);
            s->ast->nodes[id].sym = tsym;
            uint32_t vty = sema_infer_ty(s, kv[i * 2 + 1]);
            uint32_t sc = ast_new(s->ast, ND_CALL, line);
            s->ast->nodes[sc].sym = (vty == s->sym_str) ? set_s : set_i;
            uint32_t sa[3] = { id, kv[i * 2], kv[i * 2 + 1] };
            ast_set_kids(s->ast, sc, sa, 3);
            uint32_t es = ast_new(s->ast, ND_EXPR_STMT, line);
            s->ast->nodes[es].a = sc;
            stmts[i + 1] = es;
        }
        uint32_t rid = ast_new(s->ast, ND_IDENT, line);
        s->ast->nodes[rid].sym = tsym;
        uint32_t res = ast_new(s->ast, ND_EXPR_STMT, line);
        s->ast->nodes[res].a = rid;
        stmts[npairs + 1] = res;
        ast_set_kids(s->ast, nd, stmts, npairs + 2);
        s->ast->nodes[nd].kind = ND_BLOCK;
        s->ast->nodes[nd].sym2 = mty;
        free(kv);
        free(stmts);
        return;
    }

    case ND_RANGE:
        diag_error(s->diag, s->ast->filename, n->line, "range_value",
                   "a range can only be looped over or used with .sum(), .fold(), .map(), or .filter()");
        return;

    case ND_SLICE: {
        uint32_t base = n->a;
        uint32_t lo = n->b;
        uint32_t hi = n->c;
        uint8_t has_hi = n->op;
        uint32_t line = n->line;
        sema_expr(s, base, false);
        check_same_type(s, base);
        if (lo) sema_expr(s, lo, false);
        if (hi) sema_expr(s, hi, false);
        uint32_t rty = sema_infer_ty(s, base);
        const char *hname = "vec_view";
        if (rty == s->sym_str) hname = "str_view";
        else if (rty == s->sym_bytes || rty == s->sym_vec_u8) hname = "bytes_view";
        else if (rty == s->sym_vec_i32) hname = "vec32_view";
        uint32_t lo_nd = lo ? lo : ast_new(s->ast, ND_INT, line);
        if (!lo) s->ast->nodes[lo_nd].ival = 0;
        uint32_t hi_nd = hi ? hi : ast_new(s->ast, ND_INT, line);
        if (!hi) s->ast->nodes[hi_nd].ival = 0;
        uint32_t hh_nd = ast_new(s->ast, ND_INT, line);
        s->ast->nodes[hh_nd].ival = has_hi;
        uint32_t args[4] = { base, lo_nd, hi_nd, hh_nd };
        ast_set_kids(s->ast, nd, args, 4);
        s->ast->nodes[nd].kind = ND_CALL;
        s->ast->nodes[nd].op = 0;
        s->ast->nodes[nd].sym = strpool_intern_cstr(s->ast->sp, hname);
        s->ast->nodes[nd].sym2 = (rty && sema_vec_elem_ty(s->ast->sp, rty)) ? rty : 0;
        s->ast->nodes[nd].a = 0;
        s->ast->nodes[nd].b = 0;
        s->ast->nodes[nd].c = 0;
        return;
    }

    case ND_INDEX: {
        sema_expr(s, n->a, false);
        check_same_type(s, n->a);
        sema_expr(s, n->b, false);
        uint32_t ity = sema_infer_ty(s, n->a);
        if (ity == s->sym_str) s->ast->nodes[nd].op = 1;
        else if (ity == s->sym_bytes || ity == s->sym_vec_u8) s->ast->nodes[nd].op = 2;
        else if (ity == s->sym_vec_i32) s->ast->nodes[nd].op = 4;
        // Static BCE verification: mark proved indices (flags |= 1) and enforce in @checkfree
        bool proven = false;
        if (s->ast->nodes[n->b].kind == ND_IDENT && s->ast->nodes[n->a].kind == ND_IDENT) {
            LocalVar *iv = find_local(s, s->ast->nodes[n->b].sym);
            LocalVar *av = find_local(s, s->ast->nodes[n->a].sym);
            if (iv && iv->bounded_nonneg && av &&
                iv->bounded_by_id != 0 && iv->bounded_by_id == av->id) {
                proven = true;
            }
        }
        if (proven) s->ast->nodes[nd].flags |= 1;
        if (s->cur_fn_checkfree && !proven) {
            diag_error(s->diag, s->ast->filename, n->line, "checkfree_violation",
                       "index expression not statically proven in-bounds in checkfree fn");
        }
        return;
    }

    case ND_FIELD_GET: {
        sema_expr(s, n->a, false);
        check_same_type(s, n->a);
        uint32_t bty = sema_infer_ty(s, n->a);
        if (bty != 0) s->ast->nodes[nd].sym2 = bty;
        if (!check_one_type(s, s->ast->nodes[nd].a, bty)) return;
        check_struct_field(s, find_struct(s, bty), n->sym, n->line);
        return;
    }

    case ND_STRUCT_LIT: {
        StructInfo *st = find_struct(s, n->sym);
        if (st && st->field_count == 0 && n->kids_len == 0 && !n->flags) {
            type_error(s, n->line, "empty_braces", "a struct without fields has no braces: write `%s`", ty_str(s, n->sym));
        }
        if (st) fill_struct_lit(s, nd, st);
        uint32_t off = s->ast->nodes[nd].kids_off;
        uint32_t len = s->ast->nodes[nd].kids_len;
        for (uint32_t i = 0; i < len; i++) {
            uint32_t fld = s->ast->kids[off + i];
            Node *fn = &s->ast->nodes[fld];
            check_struct_field(s, st, fn->sym, fn->line);
            sema_mark_escaped(s, fn->a);
            sema_expr(s, fn->a, false);
            for (uint32_t f = 0; st && f < st->field_count; f++) {
                Node given = s->ast->nodes[fld];
                if (st->fields[f] != given.sym) continue;
                char what[400];
                snprintf(what, sizeof(what), "`%s.%s`", strpool_get(s->ast->sp, s->ast->nodes[nd].sym), strpool_get(s->ast->sp, given.sym));
                check_type(s, st->field_tys[f], given.a, what);
            }
        }
        return;
    }

    case ND_QUOTE:
    case ND_SPLICE: {
        bool before = s->in_quote;
        s->in_quote = n->kind == ND_QUOTE;
        sema_expr(s, n->a, false);
        s->in_quote = before;
        return;
    }

    case ND_QUERY:
        sema_expr(s, n->a, false);
        sema_expr(s, n->b, false);
        return;

    case ND_CALL: {
        uint32_t args_off = n->kids_off;
        uint32_t args_len = n->kids_len;

        // First-class power-assert intrinsics: assert(cond[, msg]) & assert_eq(got, want[, msg])
        if (n->op == 0 && (n->sym == s->sym_assert || n->sym == s->sym_assert_eq)) {
            bool is_eq = (n->sym == s->sym_assert_eq);
            if ((!is_eq && (args_len < 1 || args_len > 2)) ||
                (is_eq && (args_len < 2 || args_len > 3))) {
                diag_error(s->diag, s->ast->filename, n->line, "invalid_assert",
                           is_eq ? "assert_eq expects 2 or 3 arguments" : "assert expects 1 or 2 arguments");
                return;
            }
            bool proved = false;
            if (is_eq) {
                uint32_t a0 = s->ast->kids[args_off];
                uint32_t a1 = s->ast->kids[args_off + 1];
                sema_expr(s, a0, false);
                sema_expr(s, a1, false);
                if (args_len == 3) sema_expr(s, s->ast->kids[args_off + 2], false);
                if (!check_operands(s, TOK_EQEQ, a0, a1)) return;
                uint32_t t0 = sema_infer_ty(s, a0);
                uint32_t t1 = sema_infer_ty(s, a1);
                uint32_t same = same_fn(s, t0, t1, n->line);
                if (same) { // becomes `assert(same(a0, a1), message)`
                    uint32_t args[2] = { call_same(s, same, a0, a1), args_len == 3 ? s->ast->kids[args_off + 2] : 0 };
                    ast_set_kids(s->ast, nd, args, args_len - 1);
                    s->ast->nodes[nd].sym = s->sym_assert;
                    if (s->cur_fn_abortfree)
                        diag_error(s->diag, s->ast->filename, s->ast->nodes[nd].line, "abortfree_violation", "unproved assert in @abortfree function");
                    return;
                }
                if (t0 == s->sym_str && t1 == s->sym_str) {
                    if (!find_fn(s, s->sym_str_eq)) {
                        diag_error(s->diag, s->ast->filename, n->line, "undefined_fn",
                                   "string assert_eq requires 'str_eq' from std/prelude.rama");
                        return;
                    }
                    s->ast->nodes[nd].flags |= CALL_FLAG_STR_ASSERT;
                } else {
                    if (t0 == s->sym_f64 || t1 == s->sym_f64) {
                        s->ast->nodes[nd].flags |= CALL_FLAG_FLOAT_ASSERT;
                    }
                    int64_t v0 = 0, v1 = 0;
                    if (sema_eval_const(s->ast, a0, 0, &v0) && sema_eval_const(s->ast, a1, 0, &v1) && v0 == v1) {
                        proved = true;
                    } else if (s->ast->nodes[a0].kind == ND_IDENT && s->ast->nodes[a1].kind == ND_IDENT &&
                               s->ast->nodes[a0].sym == s->ast->nodes[a1].sym &&
                               t0 != s->sym_f64) {
                        proved = true;
                    }
                }
            } else {
                uint32_t cond = s->ast->kids[args_off];
                Node cc = s->ast->nodes[cond];
                bool is_cmp = (cc.kind == ND_BINOP &&
                               (cc.op == TOK_EQEQ || cc.op == TOK_NEQ || cc.op == TOK_LT ||
                                cc.op == TOK_LE || cc.op == TOK_GT || cc.op == TOK_GE));
                if (is_cmp) {
                    sema_expr(s, cc.a, false);
                    sema_expr(s, cc.b, false);
                    if (!check_operands(s, cc.op, cc.a, cc.b)) return;
                    uint32_t lt = sema_infer_ty(s, cc.a);
                    uint32_t rt = sema_infer_ty(s, cc.b);
                    uint32_t same = cc.op == TOK_EQEQ || cc.op == TOK_NEQ ? same_fn(s, lt, rt, n->line) : 0;
                    if (same) compare_with(s, cond, same, cc.a, cc.b);
                    if (lt == s->sym_f64 || rt == s->sym_f64) {
                        s->ast->nodes[cond].flags |= 1;
                    }
                    if (lt == s->sym_str && rt == s->sym_str) {
                        bool eq_op = (cc.op == TOK_EQEQ || cc.op == TOK_NEQ);
                        uint32_t helper = eq_op ? s->sym_str_eq : s->sym_str_cmp;
                        if (!find_fn(s, helper)) {
                            diag_error(s->diag, s->ast->filename, n->line, "undefined_fn",
                                       eq_op ? "string assert requires 'str_eq' from std/prelude.rama"
                                             : "string assert requires 'str_cmp' from std/prelude.rama");
                            return;
                        }
                        s->ast->nodes[nd].flags |= CALL_FLAG_STR_ASSERT;
                    }
                } else {
                    sema_expr(s, cond, false);
                }
                if (args_len == 2) sema_expr(s, s->ast->kids[args_off + 1], false);
                if ((s->ast->nodes[nd].flags & CALL_FLAG_STR_ASSERT) == 0) {
                    proved = sema_is_assert_proved(s, cond);
                    sema_propagate_bounds(s, cond);
                }
            }
            if (proved) {
                s->ast->nodes[nd].flags |= CALL_FLAG_PROVED_ASSERT;
            } else if (s->cur_fn_abortfree) {
                diag_error(s->diag, s->ast->filename, n->line, "abortfree_violation",
                           "unproved assert in @abortfree function");
            }
            return;
        }

        // Polymorphic core `len(x)` -> `x.len()` (dispatches to str/Bytes/Vec/Vec32/VecF64/Map/etc.)
        if (n->op == 0 && args_len == 1 && n->sym &&
            strcmp(strpool_get(s->ast->sp, n->sym), "len") == 0 && !find_fn(s, n->sym)) {
            uint32_t arg0 = s->ast->kids[args_off];
            s->ast->nodes[nd].op = 1;
            s->ast->nodes[nd].a = arg0;
            n = &s->ast->nodes[nd];
            nc = *n;
        }

        // Handle instance method (on identifier or chained expression), active provider,
        // static Type.method, or dynamic Proto.op
        uint64_t checked = 0; // one bit for each argument that was checked before the others
        if (n->op == 1 && n->a) {
            uint32_t meth_sym = n->sym;
            const char *mname = strpool_get(s->ast->sp, meth_sym);
            // Zero-overhead inline `n.times(|i| ...)` / `n.times(|| ...)` / `n.times(expr)`
            if (args_len == 2 && strcmp(mname, "times") == 0) {
                uint32_t recv = n->a;
                uint32_t line = n->line;
                uint32_t fn_arg = s->ast->kids[args_off + 1];
                uint32_t p0_sym = strpool_intern_cstr(s->ast->sp, "_");
                uint32_t body_e = fn_arg;
                if (s->ast->nodes[fn_arg].kind == ND_LAMBDA) {
                    if (s->ast->nodes[fn_arg].kids_len > 0) {
                        p0_sym = s->ast->nodes[s->ast->kids[s->ast->nodes[fn_arg].kids_off]].sym;
                    }
                    body_e = s->ast->nodes[fn_arg].a;
                }
                uint32_t z = ast_new(s->ast, ND_INT, line);
                s->ast->nodes[z].ival = 0;
                uint32_t fbody = body_e;
                if (s->ast->nodes[body_e].kind != ND_BLOCK) {
                    uint32_t es = ast_new(s->ast, ND_EXPR_STMT, line);
                    s->ast->nodes[es].a = body_e;
                    fbody = ast_new(s->ast, ND_BLOCK, line);
                    ast_set_kids(s->ast, fbody, &es, 1);
                }
                uint32_t fnd = ast_new(s->ast, ND_FOR, line);
                s->ast->nodes[fnd].op = 0;
                s->ast->nodes[fnd].sym = p0_sym;
                s->ast->nodes[fnd].a = z;
                s->ast->nodes[fnd].b = recv;
                s->ast->nodes[fnd].c = fbody;
                ast_set_kids(s->ast, nd, &fnd, 1);
                s->ast->nodes[nd].kind = ND_BLOCK;
                s->ast->nodes[nd].op = 0;
                s->ast->nodes[nd].a = 0;
                sema_expr(s, nd, false);
                return;
            }
            // `(lo..hi).sum()` -> `(lo..hi).fold(0, __acc + _)`
            if (args_len == 1 && strcmp(mname, "sum") == 0 && s->ast->nodes[n->a].kind == ND_RANGE) {
                uint32_t line = n->line;
                uint32_t z = ast_new(s->ast, ND_INT, line);
                s->ast->nodes[z].ival = 0;
                uint32_t ac = ast_new(s->ast, ND_IDENT, line);
                s->ast->nodes[ac].sym = strpool_intern_cstr(s->ast->sp, "__acc");
                uint32_t el = ast_new(s->ast, ND_IDENT, line);
                s->ast->nodes[el].sym = strpool_intern_cstr(s->ast->sp, "_");
                uint32_t add = ast_new(s->ast, ND_BINOP, line);
                s->ast->nodes[add].op = (uint8_t)TOK_PLUS;
                s->ast->nodes[add].a = ac;
                s->ast->nodes[add].b = el;
                uint32_t fa[3] = { s->ast->nodes[nd].a, z, add };
                ast_set_kids(s->ast, nd, fa, 3);
                s->ast->nodes[nd].sym = strpool_intern_cstr(s->ast->sp, "fold");
                sema_expr(s, nd, false);
                return;
            }
            // Zero-overhead inline `.filter(...)`, `.map(...)`, `.fold(init, ...)` with `_` placeholder or `|x|` lambda
            if ((args_len == 2 && (strcmp(mname, "filter") == 0 || strcmp(mname, "map") == 0)) ||
                (args_len == 3 && strcmp(mname, "fold") == 0)) {
                bool is_filter = (strcmp(mname, "filter") == 0);
                bool is_map = (strcmp(mname, "map") == 0);
                uint32_t recv = n->a;
                uint32_t line = n->line;
                if (is_filter || is_map) {
                    uint32_t fn_arg = s->ast->kids[args_off + 1];
                    uint32_t p0_sym = strpool_intern_cstr(s->ast->sp, "_");
                    uint32_t body_e = fn_arg;
                    if (s->ast->nodes[fn_arg].kind == ND_LAMBDA) {
                        if (s->ast->nodes[fn_arg].kids_len > 0) {
                            p0_sym = s->ast->nodes[s->ast->kids[s->ast->nodes[fn_arg].kids_off]].sym;
                        }
                        body_e = s->ast->nodes[fn_arg].a;
                    } else {
                        body_e = sema_call_named_fn(s, fn_arg, &p0_sym, 1);
                    }
                    char obuf[32];
                    snprintf(obuf, sizeof(obuf), "__ho_%u", nd);
                    uint32_t osym = strpool_intern_cstr(s->ast->sp, obuf);
                    uint32_t vnew = ast_new(s->ast, ND_CALL, line);
                    s->ast->nodes[vnew].sym = strpool_intern_cstr(s->ast->sp, "vec_new");
                    uint32_t lt = ast_new(s->ast, ND_LET, line);
                    s->ast->nodes[lt].sym = osym;
                    s->ast->nodes[lt].a = vnew;

                    uint32_t oid = ast_new(s->ast, ND_IDENT, line);
                    s->ast->nodes[oid].sym = osym;
                    uint32_t psym = strpool_intern_cstr(s->ast->sp, "vec_push");
                    uint32_t loop_stmt = 0;
                    if (is_filter) {
                        uint32_t pid = ast_new(s->ast, ND_IDENT, line);
                        s->ast->nodes[pid].sym = p0_sym;
                        uint32_t pc = ast_new(s->ast, ND_CALL, line);
                        s->ast->nodes[pc].sym = psym;
                        uint32_t pa[2] = { oid, pid };
                        ast_set_kids(s->ast, pc, pa, 2);
                        uint32_t pes = ast_new(s->ast, ND_EXPR_STMT, line);
                        s->ast->nodes[pes].a = pc;
                        uint32_t tb = ast_new(s->ast, ND_BLOCK, line);
                        ast_set_kids(s->ast, tb, &pes, 1);
                        uint32_t ifn = ast_new(s->ast, ND_IF, line);
                        s->ast->nodes[ifn].a = body_e;
                        s->ast->nodes[ifn].b = tb;
                        uint32_t ies = ast_new(s->ast, ND_EXPR_STMT, line);
                        s->ast->nodes[ies].a = ifn;
                        loop_stmt = ies;
                    } else {
                        uint32_t pc = ast_new(s->ast, ND_CALL, line);
                        s->ast->nodes[pc].sym = psym;
                        uint32_t pa[2] = { oid, body_e };
                        ast_set_kids(s->ast, pc, pa, 2);
                        uint32_t pes = ast_new(s->ast, ND_EXPR_STMT, line);
                        s->ast->nodes[pes].a = pc;
                        loop_stmt = pes;
                    }
                    uint32_t fbody = ast_new(s->ast, ND_BLOCK, line);
                    ast_set_kids(s->ast, fbody, &loop_stmt, 1);
                    uint32_t fnd = ast_new(s->ast, ND_FOR, line);
                    s->ast->nodes[fnd].op = 2; // for-in Vec
                    s->ast->nodes[fnd].sym = p0_sym;
                    s->ast->nodes[fnd].a = recv;
                    if (s->ast->nodes[recv].kind == ND_RANGE) sema_for_range(s->ast, fnd, recv);
                    s->ast->nodes[fnd].c = fbody;
                    uint32_t rid = ast_new(s->ast, ND_IDENT, line);
                    s->ast->nodes[rid].sym = osym;
                    uint32_t res = ast_new(s->ast, ND_EXPR_STMT, line);
                    s->ast->nodes[res].a = rid;
                    uint32_t stmts[3] = { lt, fnd, res };
                    ast_set_kids(s->ast, nd, stmts, 3);
                    s->ast->nodes[nd].kind = ND_BLOCK;
                    s->ast->nodes[nd].op = 0;
                    s->ast->nodes[nd].a = 0;
                    sema_expr(s, nd, false);
                    if (is_filter) {
                        uint32_t rty = sema_infer_ty(s, recv);
                        // The result holds 8-byte elements even when the source is packed
                        if (rty == s->sym_bytes || rty == s->sym_vec_u8 || rty == s->sym_vec_i32) rty = strpool_intern_cstr(s->ast->sp, "Vec<i64>");
                        s->ast->nodes[nd].sym2 = rty ? rty : strpool_intern_cstr(s->ast->sp, "Vec");
                    } else {
                        uint32_t bty = value_ty(s, body_e);
                        if (value_kind(s, bty) == VALUE_INT) bty = strpool_intern_cstr(s->ast->sp, "i64"); // not packed
                        char vb[600];
                        snprintf(vb, sizeof(vb), bty ? "Vec<%s>" : "Vec", bty ? strpool_get(s->ast->sp, bty) : "");
                        s->ast->nodes[nd].sym2 = strpool_intern_cstr(s->ast->sp, vb);
                    }
                    return;
                } else {
                    // `.fold(init, |acc, x| body)`
                    uint32_t init_e = s->ast->kids[args_off + 1];
                    uint32_t fn_arg = s->ast->kids[args_off + 2];
                    uint32_t acc_sym = strpool_intern_cstr(s->ast->sp, "__acc");
                    uint32_t el_sym = strpool_intern_cstr(s->ast->sp, "_");
                    uint32_t body_e = fn_arg;
                    if (s->ast->nodes[fn_arg].kind == ND_LAMBDA) {
                        uint32_t kl = s->ast->nodes[fn_arg].kids_len;
                        uint32_t ko = s->ast->nodes[fn_arg].kids_off;
                        if (kl >= 1) acc_sym = s->ast->nodes[s->ast->kids[ko]].sym;
                        if (kl >= 2) el_sym = s->ast->nodes[s->ast->kids[ko + 1]].sym;
                        body_e = s->ast->nodes[fn_arg].a;
                    } else {
                        uint32_t params[2] = { acc_sym, el_sym };
                        body_e = sema_call_named_fn(s, fn_arg, params, 2);
                    }
                    uint32_t lt = ast_new(s->ast, ND_LET, line);
                    s->ast->nodes[lt].sym = acc_sym;
                    s->ast->nodes[lt].flags = VAR_FLAG_MUT;
                    s->ast->nodes[lt].a = init_e;
                    uint32_t aid = ast_new(s->ast, ND_IDENT, line);
                    s->ast->nodes[aid].sym = acc_sym;
                    uint32_t asg = ast_new(s->ast, ND_ASSIGN, line);
                    s->ast->nodes[asg].op = (uint8_t)TOK_ASSIGN;
                    s->ast->nodes[asg].a = aid;
                    s->ast->nodes[asg].b = body_e;
                    uint32_t fbody = ast_new(s->ast, ND_BLOCK, line);
                    ast_set_kids(s->ast, fbody, &asg, 1);
                    uint32_t fnd = ast_new(s->ast, ND_FOR, line);
                    s->ast->nodes[fnd].op = 2;
                    s->ast->nodes[fnd].sym = el_sym;
                    s->ast->nodes[fnd].a = recv;
                    s->ast->nodes[fnd].c = fbody;
                    uint32_t stmts[5];
                    uint32_t ns = 0;
                    if (s->ast->nodes[recv].kind == ND_RANGE) {
                        // Bind bounds before the accumulator so its name cannot capture them.
                        for (int side = 0; side < 2; side++) {
                            uint32_t be = side ? s->ast->nodes[recv].b : s->ast->nodes[recv].a;
                            if (s->ast->nodes[be].kind == ND_INT ||
                                strcmp(strpool_get(s->ast->sp, acc_sym), "__acc") == 0) continue;
                            char bb[40];
                            snprintf(bb, sizeof(bb), "__r%d_%u", side, nd);
                            uint32_t bsym = strpool_intern_cstr(s->ast->sp, bb);
                            uint32_t bl = ast_new(s->ast, ND_LET, line);
                            s->ast->nodes[bl].sym = bsym;
                            s->ast->nodes[bl].a = be;
                            uint32_t bi = ast_new(s->ast, ND_IDENT, line);
                            s->ast->nodes[bi].sym = bsym;
                            if (side) s->ast->nodes[recv].b = bi;
                            else s->ast->nodes[recv].a = bi;
                            stmts[ns++] = bl;
                        }
                        sema_for_range(s->ast, fnd, recv);
                    }
                    uint32_t rid = ast_new(s->ast, ND_IDENT, line);
                    s->ast->nodes[rid].sym = acc_sym;
                    uint32_t res = ast_new(s->ast, ND_EXPR_STMT, line);
                    s->ast->nodes[res].a = rid;
                    stmts[ns++] = lt;
                    stmts[ns++] = fnd;
                    stmts[ns++] = res;
                    ast_set_kids(s->ast, nd, stmts, ns);
                    s->ast->nodes[nd].kind = ND_BLOCK;
                    s->ast->nodes[nd].op = 0;
                    s->ast->nodes[nd].a = 0;
                    sema_expr(s, nd, false);
                    s->ast->nodes[nd].sym2 = sema_infer_ty(s, init_e);
                    return;
                }
            }
            char mangled[256];
            if (s->ast->nodes[n->a].kind == ND_IDENT && !is_value_name(s, s->ast->nodes[n->a].sym, meth_sym, args_len)) {
                uint32_t lhs_sym = s->ast->nodes[n->a].sym;
                LocalVar *lv = find_local(s, lhs_sym);
                if (lv && is_alts(s, lv->ty)) { call_alts(s, nd, lv->ty, is_return_pos); return; }
                if (lv) {
                    bool resolved = false;
                    uint32_t recv_ty = lv->ty ? lv->ty : lv->is_int ? strpool_intern_cstr(s->ast->sp, "i64") : 0;
                    if (recv_ty) {
                        uint32_t bty = sema_base_ty(s->ast->sp, recv_ty);
                        uint32_t ms = method_sym(s, recv_ty, meth_sym);
                        if (ms) {
                            s->ast->nodes[nd].sym = ms;
                            s->ast->nodes[nd].op = 0; // pass receiver as arg 0!
                            if (bty != recv_ty && strcmp(strpool_get(s->ast->sp, meth_sym), "split_at") == 0) {
                                char tb[256];
                                const char *lts = strpool_get(s->ast->sp, recv_ty);
                                snprintf(tb, sizeof(tb), "Tuple<%s,%s>", lts, lts);
                                uint32_t tts = strpool_intern_cstr(s->ast->sp, tb);
                                s->ast->nodes[nd].sym2 = tts;
                                nc.sym2 = tts;
                            }
                            nc.sym = ms;
                            nc.op = 0;
                            resolved = true;
                        }
                    }
                    // Nim-style UFCS fallback: `x.foo(y)` -> `foo(x, y)`
                    if (!resolved && call_free_fn(s, nd)) {
                        nc.sym = s->ast->nodes[nd].sym;
                        nc.op = 0;
                    }
                } else {
                    uint32_t impl_sym = lookup_provider_impl(s, lhs_sym);
                    if (impl_sym != 0) {
                        snprintf(mangled, sizeof(mangled), "%s__%s",
                                 strpool_get(s->ast->sp, impl_sym),
                                 strpool_get(s->ast->sp, meth_sym));
                        uint32_t ms = strpool_intern_cstr(s->ast->sp, mangled);
                        s->ast->nodes[nd].sym = ms;
                        s->ast->nodes[nd].op = 2; // resolved static call (skip arg 0 receiver!)
                        nc.sym = ms;
                        nc.op = 2;
                    } else if (is_proto_sym(s, lhs_sym)) {
                        if (cur_fn_declares_need(s, lhs_sym)) {
                            s->ast->nodes[nd].op = 3;
                            nc.op = 3;
                        } else {
                            char msg[256];
                            snprintf(msg, sizeof(msg),
                                     "`%s` is neither provided with `with` nor listed in the `needs` of this function",
                                     strpool_get(s->ast->sp, lhs_sym));
                            diag_error(s->diag, s->ast->filename, n->line, "missing_provider", msg);
                        }
                    } else {
                        uint32_t bty = sema_base_ty(s->ast->sp, lhs_sym);
                        snprintf(mangled, sizeof(mangled), "%s__%s",
                                 strpool_get(s->ast->sp, bty),
                                 strpool_get(s->ast->sp, meth_sym));
                        uint32_t ms = strpool_intern_cstr(s->ast->sp, mangled);
                        if (find_fn(s, ms)) {
                            s->ast->nodes[nd].sym = ms;
                            s->ast->nodes[nd].op = 2; // static call Type.method(args...)
                            if (strcmp(mangled, "Bytes__new") == 0 && args_len == 1) {
                                uint32_t defcap = ast_new(s->ast, ND_INT, n->line);
                                s->ast->nodes[defcap].ival = 64;
                                uint32_t bargs[2] = { s->ast->kids[args_off], defcap };
                                ast_set_kids(s->ast, nd, bargs, 2);
                                args_off = s->ast->nodes[nd].kids_off;
                                args_len = 2;
                            }
                            if (bty != lhs_sym) {
                                s->ast->nodes[nd].sym2 = lhs_sym;
                                nc.sym2 = lhs_sym;
                            }
                            nc.sym = ms;
                            nc.op = 2;
                        } else if (cur_fn_declares_need(s, lhs_sym)) {
                            s->ast->nodes[nd].op = 3;
                            nc.op = 3;
                        } else {
                            // Method call on a top-level `str` constant (e.g., GREET.len())
                            for (uint32_t ci = 0; ci < s->const_count; ci++) {
                                if (s->const_syms[ci] == lhs_sym && s->const_kinds[ci] == 3) {
                                    snprintf(mangled, sizeof(mangled), "str__%s", strpool_get(s->ast->sp, meth_sym));
                                    uint32_t sms = strpool_intern_cstr(s->ast->sp, mangled);
                                    if (find_fn(s, sms)) {
                                        s->ast->nodes[nd].sym = sms;
                                        s->ast->nodes[nd].op = 0;
                                        nc.sym = sms;
                                        nc.op = 0;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            } else {
                // Fluent method chaining on arbitrary expression (e.g., MjCtx.new().set(...), cx.status(201).json(...))
                sema_expr(s, n->a, false);
                check_same_type(s, n->a);
                checked = 1;
                uint32_t rty = sema_infer_ty(s, n->a);
                if (is_alts(s, rty)) { call_alts(s, nd, rty, is_return_pos); return; }
                uint8_t rk = s->ast->nodes[n->a].kind;
                if (!rty && (rk == ND_INT || rk == ND_BINOP || rk == ND_UNOP)) rty = strpool_intern_cstr(s->ast->sp, "i64");
                uint32_t ms = method_sym(s, rty, meth_sym);
                if (ms) {
                    s->ast->nodes[nd].sym = ms;
                    s->ast->nodes[nd].op = 0; // pass receiver expression as arg 0!
                    nc.sym = ms;
                    nc.op = 0;
                } else if (call_free_fn(s, nd)) {
                    nc.sym = s->ast->nodes[nd].sym;
                    nc.op = 0;
                }
            }
        }

        // Look up callee signature for capability (`needs`), @abortfree, generic monomorphization, and ownership/mut-aliasing checks
        FnSig *callee = (nc.op == 3) ? NULL : find_fn(s, n->sym);
        if (callee && (callee->flags & FN_FLAG_GENERIC)) {
            uint32_t gen_nd = callee->node;
            uint32_t tps[8], tas[8];
            uint32_t nt = sema_split_csv_syms(s->ast->sp, s->ast->nodes[gen_nd].d, tps, 8);
            memset(tas, 0, sizeof(tas));
            if (nc.sym2) {
                sema_split_csv_syms(s->ast->sp, nc.sym2, tas, 8);
                if (strncmp(strpool_get(s->ast->sp, s->ast->nodes[gen_nd].sym), "Vec__", 5) == 0) tas[0] = sema_vec_elem_ty(s->ast->sp, tas[0]); // `Vec<T>.name(..)`
            } else {
                uint32_t gn_koff = s->ast->nodes[gen_nd].kids_off;
                uint32_t gn_klen = s->ast->nodes[gen_nd].kids_len;
                uint32_t sa = (nc.op == 2) ? 1 : 0;
                for (uint32_t pi = 0; pi < gn_klen && sa + pi < args_len; pi++) {
                    uint32_t pty = s->ast->nodes[s->ast->kids[gn_koff + pi]].sym2;
                    uint32_t arg_nd = s->ast->kids[args_off + sa + pi];
                    if (sa + pi < 63 && !(checked >> (sa + pi) & 1) && !(s->ast->nodes[arg_nd].kind == ND_IDENT && find_local(s, s->ast->nodes[arg_nd].sym))) { // its type decides what `T` is
                        sema_expr(s, arg_nd, false);
                        checked |= (uint64_t)1 << (sa + pi);
                        n = &s->ast->nodes[nd];
                    }
                    uint32_t aty = sema_infer_ty(s, arg_nd);
                    uint32_t p_elem = sema_vec_elem_ty(s->ast->sp, pty);
                    for (uint32_t ti = 0; ti < nt; ti++) {
                        if (tas[ti]) continue;
                        if (pty == tps[ti]) {
                            tas[ti] = aty ? aty : strpool_intern_cstr(s->ast->sp, "i64");
                        } else if (p_elem && p_elem == tps[ti]) {
                            uint32_t ae = sema_vec_elem_ty(s->ast->sp, aty);
                            tas[ti] = ae ? ae : strpool_intern_cstr(s->ast->sp, "i64");
                        }
                    }
                }
            }
            uint32_t i64_sym = strpool_intern_cstr(s->ast->sp, "i64");
            for (uint32_t ti = 0; ti < nt; ti++) { if (!tas[ti]) tas[ti] = i64_sym; }
            if (!check_bounds(s, n->line, gen_nd, tps, tas, nt)) return;
            uint32_t msym = sema_instantiate_generic(s, gen_nd, tps, tas, nt);
            n = &s->ast->nodes[nd]; // the list of nodes can move
            n->sym = msym;
            s->ast->nodes[nd].sym2 = 0;
            nc.sym = msym;
            nc.sym2 = 0;
            callee = find_fn(s, msym);
        }
        const char *call_fn_name = n->sym ? strpool_get(s->ast->sp, n->sym) : "";
        check_arg_count(s, nd);
        if ((nc.flags & CALL_FLAG_INTRINSIC) && !sema_is_intrinsic_name(call_fn_name)) {
            char msg[256];
            snprintf(msg, sizeof(msg), "unknown compiler intrinsic '#%s'", call_fn_name);
            diag_error(s->diag, s->ast->filename, n->line, "unknown_intrinsic", msg);
        }
        if (!s->cur_fn_trusted && !(n->flags & CALL_FLAG_TRY) && is_raw_op(call_fn_name)) {
            type_error(s, n->line, "unsafe_op", "`#%s` is a raw operation, which the compiler cannot check: use it only in a `trusted fn`", call_fn_name, "");
        }
        if (s->cur_fn_safe && nc.kids_len > 0 &&
            (strcmp(call_fn_name, "vec_push") == 0 || strcmp(call_fn_name, "vec_pop") == 0 ||
             strcmp(call_fn_name, "vec_clear") == 0 || strcmp(call_fn_name, "vec32_push") == 0 ||
             strcmp(call_fn_name, "bytes_push") == 0 || strcmp(call_fn_name, "bytes_clear") == 0 ||
             strcmp(call_fn_name, "Vec__push") == 0 || strcmp(call_fn_name, "Vec__pop") == 0 ||
             strcmp(call_fn_name, "Vec__clear") == 0 || strcmp(call_fn_name, "Bytes__push") == 0)) {
            uint32_t a0 = s->ast->kids[nc.kids_off];
            if (a0 && s->ast->nodes[a0].kind == ND_IDENT) {
                uint32_t osym = s->ast->nodes[a0].sym;
                for (uint32_t li = 0; li < s->local_count; li++) {
                    if (s->locals[li].slice_owner_sym == osym) {
                        char msg[160];
                        snprintf(msg, sizeof(msg), "cannot mutate '%s' while live slice '%s' borrows it",
                                 strpool_get(s->ast->sp, osym), strpool_get(s->ast->sp, s->locals[li].name));
                        diag_error(s->diag, s->ast->filename, n->line, "slice_invalidation", msg);
                        break;
                    }
                }
            }
        }
        if (s->cur_fn_checkfree && callee && (callee->flags & FN_FLAG_EXTERN)) {
            diag_error(s->diag, s->ast->filename, n->line, "checkfree_violation",
                       "cannot call extern FFI function from @checkfree function");
        }
        if (s->cur_fn_abortfree) {
            if (nc.op == 3) {
                diag_error(s->diag, s->ast->filename, n->line, "abortfree_violation",
                           "cannot call a function of a `proto` from an @abortfree function");
            } else if (callee && !(callee->flags & FN_FLAG_ABORTFREE)) {
                diag_error(s->diag, s->ast->filename, n->line, "abortfree_violation",
                           "cannot call non-@abortfree function from @abortfree function");
            } else if (!callee && (strcmp(call_fn_name, "exit") == 0 ||
                                   strncmp(call_fn_name, "syscall", 7) == 0)) {
                diag_error(s->diag, s->ast->filename, n->line, "abortfree_violation",
                           "cannot call syscall/exit from @abortfree function");
            }
        }
        if (callee && callee->needs_count > 0) {
            for (uint32_t ni = 0; ni < callee->needs_count; ni++) {
                uint32_t req_srv = callee->needs_syms[ni];
                if (!has_provider(s, req_srv)) {
                    char msg[256];
                    snprintf(msg, sizeof(msg),
                             "function '%s' needs '%s', which is neither provided nor listed in the `needs` of its caller",
                             strpool_get(s->ast->sp, callee->name),
                             strpool_get(s->ast->sp, req_srv));
                    diag_error(s->diag, s->ast->filename, n->line, "missing_provider", msg);
                }
            }
        }

        // Check aliased `mut` borrows in call arguments
        uint32_t start_arg = (n->op == 2 || n->op == 3) ? 1 : 0;
        uint32_t mut_syms[256];
        uint32_t mut_cnt = 0;
        uint32_t all_syms[256];
        uint32_t all_cnt = 0;

        for (uint32_t i = start_arg; i < args_len; i++) {
            uint32_t arg = s->ast->kids[args_off + i];
            uint32_t p_idx = i - start_arg;
            bool param_is_mut = (s->ast->nodes[arg].flags & EXPR_FLAG_MUT_ARG) != 0;
            bool param_is_own = false;
            if (callee && p_idx < callee->param_count) {
                if (callee->param_flags[p_idx] & VAR_FLAG_MUT) param_is_mut = true;
                if (callee->param_flags[p_idx] & VAR_FLAG_OWN) param_is_own = true;
            }
            if (s->ast->nodes[arg].kind == ND_IDENT) {
                uint32_t asym = s->ast->nodes[arg].sym;
                if (param_is_mut) {
                    LocalVar *lv = find_local(s, asym);
                    if (lv && !(lv->flags & VAR_FLAG_MUT)) {
                        char msg[128];
                        snprintf(msg, sizeof(msg), "cannot pass immutable binding '%s' as mut borrow",
                                 strpool_get(s->ast->sp, asym));
                        diag_error(s->diag, s->ast->filename, n->line, "immutable_borrow", msg);
                    }
                    for (uint32_t k = 0; k < all_cnt; k++) {
                        if (all_syms[k] == asym) {
                            diag_error(s->diag, s->ast->filename, n->line, "aliased_mut_borrow",
                                       "cannot alias a mutable borrow with another argument in the same call");
                        }
                    }
                    if (mut_cnt < 256) mut_syms[mut_cnt++] = asym;
                } else {
                    for (uint32_t k = 0; k < mut_cnt; k++) {
                        if (mut_syms[k] == asym) {
                            diag_error(s->diag, s->ast->filename, n->line, "aliased_mut_borrow",
                                       "cannot read a binding while it is mutably borrowed in the same call");
                        }
                    }
                }
                if (all_cnt < 256) all_syms[all_cnt++] = asym;
                sema_expr(s, arg, false);
                if (param_is_own) {
                    LocalVar *lv = find_local(s, asym);
                    if (lv && arg != n->a) { // the value before the dot needs no `move`
                        type_error(s, n->line, "needs_move", "`%s` takes `%s` for itself: write `move` before it", call_fn_name, ty_str(s, asym));
                    }
                    if (lv) mark_moved(s, lv);
                }
                if (param_is_mut) {
                    sema_mark_escaped(s, arg);
                    sema_invalidate_sym(s, asym);
                } else if (!sema_is_readonly_call(call_fn_name)) {
                    bool sm = sema_is_single_container_mut(call_fn_name);
                    if (!sm || i > 0) sema_mark_escaped(s, arg);
                    sema_invalidate_container(s, asym, sm && i == 0);
                }
            } else {
                if (!sema_is_readonly_call(call_fn_name)) {
                    bool sm = sema_is_single_container_mut(call_fn_name);
                    if (!sm || i > 0) sema_mark_escaped(s, arg);
                }
                if (i > 62 || !(checked >> i & 1)) sema_expr(s, arg, false);
            }
        }
        if (!sema_is_readonly_call(call_fn_name) && !sema_is_single_container_mut(call_fn_name)) {
            sema_invalidate_nonfresh_containers(s);
        }
        // `bytes.append(x)` takes a `str` or another `Vec<u8>`
        uint32_t app_ty = (nc.op == 0 && args_len == 2 && strcmp(call_fn_name, "Bytes__append") == 0)
                        ? sema_infer_ty(s, s->ast->kids[args_off + 1]) : 0;
        if (app_ty && (app_ty == s->sym_bytes || app_ty == s->sym_vec_u8)) {
            uint32_t ab = strpool_intern_cstr(s->ast->sp, "Bytes__append_bytes");
            if (find_fn(s, ab)) s->ast->nodes[nd].sym = ab;
        }
        check_arg_types(s, nd);
        return;
    }

    case ND_IF: {
        narrow_if(s, nd);
        nc = s->ast->nodes[nd];
        n = &nc;
        int known = fold_is_a(s, n->a);
        if (known >= 0) { // only one branch is part of the program
            uint32_t branch = known ? n->b : n->c, n_stmts = branch != 0;
            uint32_t *stmts = (uint32_t *)malloc(sizeof(uint32_t));
            if (branch && s->ast->nodes[branch].kind == ND_BLOCK) {
                Node b = s->ast->nodes[branch];
                n_stmts = b.kids_len;
                stmts = (uint32_t *)realloc(stmts, (n_stmts + 1) * sizeof(uint32_t));
                if (n_stmts) memcpy(stmts, s->ast->kids + b.kids_off, n_stmts * sizeof(uint32_t));
            } else if (branch) {
                stmts[0] = ast_new(s->ast, ND_EXPR_STMT, n->line);
                s->ast->nodes[stmts[0]].a = branch;
            }
            s->ast->nodes[nd].kind = ND_BLOCK;
            s->ast->nodes[nd].a = s->ast->nodes[nd].b = s->ast->nodes[nd].c = 0;
            s->ast->nodes[nd].kids_len = 0;
            if (n_stmts) ast_set_kids(s->ast, nd, stmts, n_stmts);
            free(stmts);
            sema_expr(s, nd, is_return_pos);
            return;
        }
        sema_expr(s, n->a, false);
        check_one_type(s, n->a, sema_infer_ty(s, n->a));
        uint32_t saved_n = s->local_count;
        bool saved_moved[256], saved_nn[256], then_moved[256], then_nn[256];
        uint32_t saved_bid[256], then_bid[256];
        for (uint32_t i = 0; i < saved_n; i++) {
            saved_moved[i] = s->locals[i].moved;
            saved_nn[i] = s->locals[i].bounded_nonneg;
            saved_bid[i] = s->locals[i].bounded_by_id;
        }
        sema_expr(s, n->b, is_return_pos);
        for (uint32_t i = 0; i < saved_n; i++) {
            then_moved[i] = s->locals[i].moved;
            then_nn[i] = s->locals[i].bounded_nonneg;
            then_bid[i] = s->locals[i].bounded_by_id;
            s->locals[i].moved = saved_moved[i];
            s->locals[i].bounded_nonneg = saved_nn[i];
            s->locals[i].bounded_by_id = saved_bid[i];
        }
        if (n->c) sema_expr(s, n->c, is_return_pos);
        for (uint32_t i = 0; i < saved_n; i++) {
            s->locals[i].moved = then_moved[i] || s->locals[i].moved;
            s->locals[i].bounded_nonneg = then_nn[i] && s->locals[i].bounded_nonneg;
            if (then_bid[i] != s->locals[i].bounded_by_id) s->locals[i].bounded_by_id = 0;
        }
        return;
    }

    case ND_MATCH: {
        sema_expr(s, n->a, false);
        uint32_t scrut_ty = sema_infer_ty(s, s->ast->nodes[nd].a);
        if (is_alts(s, scrut_ty)) { match_alts(s, nd, scrut_ty, is_return_pos); return; }
        uint32_t off = n->kids_off;
        uint32_t len = n->kids_len;
        EnumInfo *matched_enum = NULL;
        bool has_wildcard = false;
        bool covered[64];
        memset(covered, 0, sizeof(covered));

        uint32_t saved_n = s->local_count;
        bool pre_moved[256], join_moved[256], pre_nn[256], meet_nn[256];
        uint32_t pre_bid[256], meet_bid[256];
        for (uint32_t k = 0; k < saved_n; k++) {
            pre_moved[k] = join_moved[k] = s->locals[k].moved;
            pre_nn[k] = meet_nn[k] = s->locals[k].bounded_nonneg;
            pre_bid[k] = meet_bid[k] = s->locals[k].bounded_by_id;
        }

        for (uint32_t i = 0; i < len; i++) {
            uint32_t arm = s->ast->kids[off + i];
            Node ac = s->ast->nodes[arm];
            Node *an = &ac;
            uint32_t p = arm;
            while (p) {
                if (s->ast->nodes[p].op == ARM_TYPE) {
                    type_error(s, s->ast->nodes[p].line, "invalid_pattern", "`%s` is a type: it needs a value of several types, such as `str | IoError`, but the type of this one is %s%s%s",
                               ty_str(s, s->ast->nodes[p].sym), scrut_ty ? "`" : "not known here", ty_str(s, scrut_ty), scrut_ty ? "`" : "");
                    return;
                }
                resolve_const_pat(s, p);
                Node pn = s->ast->nodes[p];
                check_match_pat(s, pn, an->b != 0, &matched_enum, &has_wildcard, covered);
                p = pn.c;
            }
            for (uint32_t k = 0; k < saved_n; k++) {
                s->locals[k].moved = pre_moved[k];
                s->locals[k].bounded_nonneg = pre_nn[k];
                s->locals[k].bounded_by_id = pre_bid[k];
            }
            uint32_t saved_l = s->local_count;
            uint32_t variant = 0;
            for (uint32_t vi = 0; matched_enum && an->sym && vi < matched_enum->var_count; vi++) {
                if (matched_enum->vars[vi] == an->sym) { variant = s->ast->kids[s->ast->nodes[matched_enum->node].kids_off + vi]; break; }
            }
            for (uint32_t b = 0; b < an->kids_len; b++) {
                uint32_t bnd = s->ast->kids[an->kids_off + b];
                LocalVar *lv = sema_push_local(s, s->ast->nodes[bnd].sym);
                if (lv && variant && b < s->ast->nodes[variant].kids_len) lv->ty = s->ast->nodes[s->ast->kids[s->ast->nodes[variant].kids_off + b]].sym2;
            }
            if (an->b) sema_expr(s, an->b, false);
            sema_expr(s, an->a, is_return_pos);
            for (uint32_t k = 0; k < saved_n; k++) {
                join_moved[k] = join_moved[k] || s->locals[k].moved;
                meet_nn[k] = meet_nn[k] && s->locals[k].bounded_nonneg;
                if (meet_bid[k] != s->locals[k].bounded_by_id) meet_bid[k] = 0;
            }
            s->local_count = saved_l;
        }
        for (uint32_t k = 0; k < saved_n; k++) {
            s->locals[k].moved = join_moved[k];
            s->locals[k].bounded_nonneg = meet_nn[k];
            s->locals[k].bounded_by_id = meet_bid[k];
        }
        if (matched_enum && !has_wildcard) {
            for (uint32_t v = 0; v < matched_enum->var_count && v < 64; v++) {
                if (!covered[v]) {
                    char msg[160];
                    snprintf(msg, sizeof(msg), "non-exhaustive match on '%s': missing variant '%s'",
                             strpool_get(s->ast->sp, matched_enum->name),
                             strpool_get(s->ast->sp, matched_enum->vars[v]));
                    diag_error(s->diag, s->ast->filename, n->line, "non_exhaustive_match", msg);
                }
            }
        }
        return;
    }

    case ND_BLOCK: {
        uint32_t saved = s->local_count;
        uint32_t off = n->kids_off;
        uint32_t len = n->kids_len;
        for (uint32_t i = 0; i < len; i++) {
            uint32_t st = s->ast->kids[off + i], asked = i + 1 < len ? asked_type(s, st) : 0;
            Node test = s->ast->nodes[s->ast->nodes[st].kind == ND_EXPR_STMT ? s->ast->nodes[st].a : st], is_a = s->ast->nodes[test.a];
            if (is_return_pos && i + 1 == len && s->ast->nodes[st].kind == ND_EXPR_STMT) {
                sema_expr(s, s->ast->nodes[st].a, true);
            } else {
                sema_stmt(s, st);
            }
            if (i + 1 < len) check_unused(s, st);
            uint32_t rest = asked ? narrow_rest(s, s->ast->nodes[st].kind == ND_EXPR_STMT ? s->ast->nodes[st].a : st, is_a, asked) : 0;
            if (rest) { // comes after this statement
                uint32_t *kids = (uint32_t *)malloc((len + 1) * 4);
                for (uint32_t k = 0; k <= len; k++) kids[k] = k == i + 1 ? rest : s->ast->kids[off + k - (k > i)];
                ast_set_kids(s->ast, nd, kids, ++len);
                off = s->ast->nodes[nd].kids_off;
                free(kids);
            }
        }
        if (s->ast->nodes[nd].flags & CALL_FLAG_TRY) check_try(s, nd);
        s->local_count = saved;
        return;
    }

    case ND_LAMBDA: {
        uint32_t saved = s->local_count;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t pn = s->ast->kids[n->kids_off + i];
            LocalVar *lv = sema_push_local(s, s->ast->nodes[pn].sym);
            if (lv) lv->ty = s->ast->nodes[pn].sym2;
        }
        sema_expr(s, n->a, false);
        s->local_count = saved;
        return;
    }

    default:
        return;
    }
}

static void sema_stmt(Sema *s, uint32_t nd) {
    if (!nd) return;
    Node nc = s->ast->nodes[nd];
    Node *n = &nc;

    switch (n->kind) {
    case ND_LET_TUPLE:
        sema_expr(s, nd, false);
        return;

    case ND_LET: {
        bool rhs_reg = (s->region_depth > 0 && expr_is_region_alloc(s, n->a));
        bool rhs_fresh = sema_expr_is_fresh_container(s, n->a);
        sema_mark_escaped(s, n->a);
        sema_expr(s, n->a, false);
        uint32_t ty = n->sym2;
        if (!ty && n->a) { // from the value
            check_same_type(s, n->a);
            ty = sema_infer_ty(s, n->a);
        } else {
            char what[300];
            snprintf(what, sizeof(what), "`%s`", strpool_get(s->ast->sp, n->sym));
            check_type(s, ty, n->a, what);
        }
        Node init = s->ast->nodes[n->a];
        bool nothing = (n->flags & VAR_FLAG_MUT) && init.kind == ND_INT && !init.ival; // `mut best = 0` may become anything
        bool is_int = !ty && !nothing && value_kind(s, value_ty(s, n->a)) == VALUE_INT;
        LocalVar *lv = sema_push_local(s, n->sym);
        if (lv) {
            lv->ty = ty;
            lv->is_int = is_int;
            lv->flags = n->flags;
            lv->region_depth = s->region_depth;
            lv->region_owned = rhs_reg;
            lv->fresh_unique = rhs_fresh;
            if (n->a && s->ast->nodes[n->a].kind == ND_CALL && s->ast->nodes[n->a].kids_len >= 1) {
                const char *vn = s->ast->nodes[n->a].sym ? strpool_get(s->ast->sp, s->ast->nodes[n->a].sym) : "";
                if (strcmp(vn, "vec_view") == 0 || strcmp(vn, "vec32_view") == 0 || strcmp(vn, "bytes_view") == 0) {
                    uint32_t b0 = s->ast->kids[s->ast->nodes[n->a].kids_off];
                    if (b0 && s->ast->nodes[b0].kind == ND_IDENT) lv->slice_owner_sym = s->ast->nodes[b0].sym;
                }
            }
        }
        return;
    }

    case ND_ASSIGN: {
        if (n->op != TOK_ASSIGN && n->a && s->ast->nodes[n->a].kind == ND_INDEX)
            diag_error(s->diag, s->ast->filename, n->line, "invalid_assign", "stage 0 has no `v[i] += x`; write `v[i] = v[i] + x`");
        bool rhs_reg = expr_is_region_alloc(s, n->b);
        bool rhs_fresh = (n->op == TOK_ASSIGN) && sema_expr_is_fresh_container(s, n->b);
        sema_mark_escaped(s, n->b);
        sema_expr(s, n->b, false);
        if (n->a && s->ast->nodes[n->a].kind == ND_IDENT) {
            uint32_t vsym = s->ast->nodes[n->a].sym;
            LocalVar *lv = find_local(s, vsym);
            if (!lv) {
                char msg[128];
                snprintf(msg, sizeof(msg), "cannot assign to undeclared variable '%s'",
                         strpool_get(s->ast->sp, vsym));
                diag_error(s->diag, s->ast->filename, n->line, "undefined_var", msg);
            } else {
                if (!(lv->flags & VAR_FLAG_MUT)) {
                    char msg[128];
                    snprintf(msg, sizeof(msg), "cannot assign to immutable binding '%s' (declare with 'mut')",
                             strpool_get(s->ast->sp, vsym));
                    diag_error(s->diag, s->ast->filename, n->line, "immutable_assign", msg);
                }
                if (n->op != TOK_ASSIGN && lv->moved) {
                    char msg[128];
                    snprintf(msg, sizeof(msg), "use of moved linear/owned value '%s'",
                             strpool_get(s->ast->sp, vsym));
                    diag_error(s->diag, s->ast->filename, n->line, "use_after_move", msg);
                }
                if (rhs_reg && s->region_depth > lv->region_depth) {
                    char msg[128];
                    snprintf(msg, sizeof(msg), "region-allocated reference assigned to outer '%s' escapes its data-stack region",
                             strpool_get(s->ast->sp, vsym));
                    diag_error(s->diag, s->ast->filename, n->line, "region_escape", msg);
                }
                if (n->op == TOK_ASSIGN) {
                    lv->moved = false; // reinitializing restores moved binding (checked RHS first)
                    lv->fresh_unique = rhs_fresh;
                    if (s->region_depth > 0 && rhs_reg) lv->region_owned = true;
                } else {
                    lv->fresh_unique = false;
                    if (!lv->ty && value_kind(s, value_ty(s, n->b)) == VALUE_INT) lv->is_int = true; // `mut n = 0`, then `n += 1`
                }
                sema_invalidate_sym(s, vsym);
            }
        } else if (n->a && (s->ast->nodes[n->a].kind == ND_FIELD_GET ||
                            s->ast->nodes[n->a].kind == ND_INDEX)) {
            sema_expr(s, n->a, false);
            if (s->ast->nodes[n->a].kind == ND_FIELD_GET) {
                uint32_t base = s->ast->nodes[n->a].a;
                if (base && s->ast->nodes[base].kind == ND_IDENT) {
                    sema_invalidate_container(s, s->ast->nodes[base].sym, true);
                } else {
                    sema_invalidate_nonfresh_containers(s);
                }
            } else if (s->ast->nodes[n->a].kind == ND_INDEX && s->ast->nodes[n->a].op == 1) {
                diag_error(s->diag, s->ast->filename, n->line, "immutable_str_index",
                           "strings are immutable; cannot assign to str index");
            }
        } else {
            diag_error(s->diag, s->ast->filename, n->line, "invalid_assign",
                       "left-hand side of assignment must be a variable, field, or index expression");
            if (n->a) sema_expr(s, n->a, false);
        }
        if (n->op == TOK_ASSIGN && n->a) {
            Node to = s->ast->nodes[n->a];
            char what[300];
            snprintf(what, sizeof(what), "`%s`", to.sym ? strpool_get(s->ast->sp, to.sym) : "");
            uint32_t want = sema_infer_ty(s, n->a);
            if (!want) check_one_type(s, n->b, sema_infer_ty(s, n->b));
            check_type(s, want, n->b, to.kind == ND_INDEX ? "an element" : what);
        }
        if (n->op != TOK_ASSIGN) {
            check_one_type(s, n->a, sema_infer_ty(s, n->a));
            check_one_type(s, n->b, sema_infer_ty(s, n->b));
        }
        if (n->op != TOK_ASSIGN && (sema_infer_ty(s, n->a) == s->sym_f64 || sema_infer_ty(s, n->b) == s->sym_f64)) {
            s->ast->nodes[nd].flags |= 1;
        }
        return;
    }

    case ND_WHILE: {
        sema_invalidate_subtree_muts(s, n->a, 0);
        sema_invalidate_subtree_muts(s, n->b, 0);
        uint32_t saved_n = s->local_count;
        bool pre_nn[256];
        uint32_t pre_bid[256];
        for (uint32_t k = 0; k < saved_n; k++) {
            pre_nn[k] = s->locals[k].bounded_nonneg;
            pre_bid[k] = s->locals[k].bounded_by_id;
        }
        sema_expr(s, n->a, false);
        check_one_type(s, n->a, sema_infer_ty(s, n->a));
        sema_expr(s, n->b, false);
        check_unused(s, s->ast->nodes[nd].b);
        for (uint32_t k = 0; k < saved_n; k++) {
            s->locals[k].bounded_nonneg = pre_nn[k] && s->locals[k].bounded_nonneg;
            if (pre_bid[k] != s->locals[k].bounded_by_id) s->locals[k].bounded_by_id = 0;
        }
        return;
    }

    case ND_FOR: {
        sema_expr(s, n->a, false);
        check_same_type(s, n->a);
        check_one_type(s, n->a, sema_infer_ty(s, n->a));
        if (n->op == 0) {
            sema_expr(s, n->b, false);
            check_one_type(s, n->b, sema_infer_ty(s, n->b));
        } else {
            uint32_t ity = sema_infer_ty(s, n->a);
            s->ast->nodes[nd].op = (ity == s->sym_str) ? 1 :
                                   (ity == s->sym_bytes || ity == s->sym_vec_u8) ? 3 :
                                   (ity == s->sym_vec_i32) ? 4 : 2;
        }
        sema_invalidate_subtree_muts(s, n->c, 0);
        uint32_t saved = s->local_count;
        bool pre_nn[256];
        uint32_t pre_bid[256];
        for (uint32_t k = 0; k < saved; k++) {
            pre_nn[k] = s->locals[k].bounded_nonneg;
            pre_bid[k] = s->locals[k].bounded_by_id;
        }
        LocalVar *lv = sema_push_local(s, n->sym);
        if (lv) {
            lv->is_int = s->ast->nodes[nd].op != 2;
            if (s->ast->nodes[nd].op == 0) {
                // Static BCE fact: `for i in 0..vec_len(buf)` proves 0 <= i < len(buf)
                if (n->a && s->ast->nodes[n->a].kind == ND_INT && s->ast->nodes[n->a].ival >= 0) {
                    lv->bounded_nonneg = true;
                    uint32_t arr = sema_len_target(s->ast, n->b);
                    if (arr) {
                        LocalVar *av = find_local(s, arr);
                        if (av) lv->bounded_by_id = av->id;
                    }
                }
            } else if (s->ast->nodes[nd].op == 1) {
                lv->bounded_nonneg = true; // byte in 0..255
            } else if (s->ast->nodes[nd].op == 2) {
                uint32_t ety = sema_vec_elem_ty(s->ast->sp, sema_infer_ty(s, n->a));
                if (ety) lv->ty = ety;
            }
            // If loop body mutates the container, invalidate lv->bounded_by_id before checking body
            sema_invalidate_subtree_muts(s, n->c, 0);
        }
        sema_expr(s, n->c, false);
        check_unused(s, s->ast->nodes[nd].c);
        for (uint32_t k = 0; k < saved; k++) {
            s->locals[k].bounded_nonneg = pre_nn[k] && s->locals[k].bounded_nonneg;
            if (pre_bid[k] != s->locals[k].bounded_by_id) s->locals[k].bounded_by_id = 0;
        }
        s->local_count = saved;
        Node *fn_now = &s->ast->nodes[nd];
        if ((fn_now->flags & 1) && (fn_now->op == 4 || fn_now->op == 2) &&
            fn_now->c && s->ast->nodes[fn_now->c].kind == ND_BLOCK && s->ast->nodes[fn_now->c].kids_len == 1) {
            uint32_t st = s->ast->kids[s->ast->nodes[fn_now->c].kids_off];
            Node *sn = &s->ast->nodes[st];
            if (sn->kind == ND_ASSIGN && sn->op == TOK_PLUS_EQ &&
                sn->a && s->ast->nodes[sn->a].kind == ND_IDENT &&
                sn->b && s->ast->nodes[sn->b].kind == ND_IDENT &&
                s->ast->nodes[sn->b].sym == fn_now->sym &&
                sema_infer_ty(s, sn->a) != s->sym_f64 &&
                (fn_now->op == 4 || sema_vec_elem_ty(s->ast->sp, sema_infer_ty(s, fn_now->a)) != s->sym_f64)) {
                const char *hname = (fn_now->op == 4) ? "vec_i32_sum" : "vec_i64_sum";
                uint32_t hsym = strpool_intern_cstr(s->ast->sp, hname);
                if (find_fn(s, hsym)) {
                    uint32_t call_nd = ast_new(s->ast, ND_CALL, fn_now->line);
                    uint32_t cargs[1] = { fn_now->a };
                    ast_set_kids(s->ast, call_nd, cargs, 1);
                    s->ast->nodes[call_nd].sym = hsym;
                    uint32_t acc_nd = sn->a;
                    s->ast->nodes[nd].kind = ND_ASSIGN;
                    s->ast->nodes[nd].op = TOK_PLUS_EQ;
                    s->ast->nodes[nd].a = acc_nd;
                    s->ast->nodes[nd].b = call_nd;
                    s->ast->nodes[nd].c = 0;
                    s->ast->nodes[nd].flags = 0;
                }
            }
        }
        return;
    }

    case ND_LOOP: {
        sema_invalidate_subtree_muts(s, n->a, 0);
        uint32_t saved_n = s->local_count;
        bool pre_nn[256];
        uint32_t pre_bid[256];
        for (uint32_t k = 0; k < saved_n; k++) {
            pre_nn[k] = s->locals[k].bounded_nonneg;
            pre_bid[k] = s->locals[k].bounded_by_id;
        }
        sema_expr(s, n->a, false);
        check_unused(s, s->ast->nodes[nd].a);
        for (uint32_t k = 0; k < saved_n; k++) {
            s->locals[k].bounded_nonneg = pre_nn[k] && s->locals[k].bounded_nonneg;
            if (pre_bid[k] != s->locals[k].bounded_by_id) s->locals[k].bounded_by_id = 0;
        }
        return;
    }

    case ND_RETURN:
        sema_expr(s, n->a, true);
        if (!s->ast->nodes[nd].a && is_alts(s, s->cur_fn_ret_ty)) { return_unit(s, nd); return; }
        // `check_try` has a clearer message for the `return` of `value?`
        if (!(s->ast->nodes[nd].flags & CALL_FLAG_TRY)) check_type(s, s->cur_fn_ret_ty, s->ast->nodes[nd].a, "the result");
        return;

    case ND_DEFER:
        sema_expr(s, n->a, false);
        if (n->op == 1 && n->a && s->ast->nodes[n->a].kind == ND_CALL && s->ast->nodes[n->a].op == 1) {
            diag_error(s->diag, s->ast->filename, n->line, "missing_close",
                       "type used in 'with ... as name' must define 'fn close(self)'");
        }
        return;

    case ND_REGION: {
        s->region_depth++;
        sema_expr(s, n->a, false);
        s->region_depth--;
        return;
    }

    case ND_PROVIDE: {
        uint32_t saved_p = s->active_provider_count;
        for (uint32_t i = 0; i < n->kids_len && s->active_provider_count < 64; i++) {
            uint32_t bnd = s->ast->kids[n->kids_off + i];
            s->active_providers[s->active_provider_count] = s->ast->nodes[bnd].sym;
            s->active_provider_impls[s->active_provider_count] = s->ast->nodes[bnd].sym2;
            s->active_provider_count++;
        }
        sema_expr(s, n->a, false);
        s->active_provider_count = saved_p;
        return;
    }

    case ND_EXPR_STMT:
        sema_expr(s, n->a, false);
        return;

    case ND_BREAK:
    case ND_CONTINUE:
        return;

    default:
        sema_expr(s, nd, false);
        return;
    }
}

// The head of a function for messages, such as `fn sleep(ns: i64) -> bool`
static void fn_head(const Ast *ast, uint32_t fnd, const char *name, char *out, size_t cap) {
    Node f = ast->nodes[fnd];
    size_t n = (size_t)snprintf(out, cap, "fn %s(", name);
    for (uint32_t i = 0; i < f.kids_len && n < cap; i++) {
        Node p = ast->nodes[ast->kids[f.kids_off + i]];
        const char *pn = strpool_get(ast->sp, p.sym);
        bool bare = p.sym2 == 0 || strcmp(pn, "self") == 0;
        n += (size_t)snprintf(out + n, cap - n, "%s%s%s%s", i ? ", " : "", pn, bare ? "" : ": ", bare ? "" : strpool_get(ast->sp, p.sym2));
    }
    if (n < cap) snprintf(out + n, cap - n, ")%s%s", f.sym2 ? " -> " : "", f.sym2 ? strpool_get(ast->sp, f.sym2) : "");
}

// Do two functions take and return the same types? The names of the parameters may differ.
static bool same_types(const Ast *ast, uint32_t x, uint32_t y) {
    Node a = ast->nodes[x], b = ast->nodes[y];
    bool self = ast_takes_self(ast, x);
    if (a.kids_len != b.kids_len || a.sym2 != b.sym2 || self != ast_takes_self(ast, y)) return false;
    for (uint32_t i = self ? 1 : 0; i < a.kids_len; i++) {
        if (ast->nodes[ast->kids[a.kids_off + i]].sym2 != ast->nodes[ast->kids[b.kids_off + i]].sym2) return false;
    }
    return true;
}

// A function of a proto, with the type for `Self`
static uint32_t with_self(Ast *ast, uint32_t fn, uint32_t type) {
    uint32_t self = strpool_intern_cstr(ast->sp, "Self");
    return sema_clone_ast_subst(ast, fn, &self, &type, 1);
}

// `impl P for T` must define exactly the functions that `proto P` lists. `pre` is `T__`.
static void check_impl(Ast *ast, Diag *diag, uint32_t root, Node impl, const char *pre) {
    char msg[1024], h1[400], h2[400];
    const char *pname = strpool_get(ast->sp, impl.sym), *tname = strpool_get(ast->sp, impl.sym2);
    uint32_t pnd = proto_node(ast, root, impl.sym);
    if (!pnd) {
        snprintf(msg, sizeof(msg), "`%s` is not a `proto`", pname);
        diag_error(diag, ast->filename, impl.line, "unknown_proto", msg);
        return;
    }
    Node proto = ast->nodes[pnd];
    bool *found = (bool *)calloc(proto.kids_len + 1, sizeof(bool));
    for (uint32_t i = 0; i < impl.kids_len; i++) {
        uint32_t m = ast->kids[impl.kids_off + i];
        const char *name = strpool_get(ast->sp, ast->nodes[m].sym);
        if (strncmp(name, pre, strlen(pre)) == 0) name += strlen(pre);
        uint32_t at = 0;
        while (at < proto.kids_len && strcmp(strpool_get(ast->sp, ast->nodes[ast->kids[proto.kids_off + at]].sym), name) != 0) at++;
        if (at == proto.kids_len) {
            snprintf(msg, sizeof(msg), "`%s` is not part of `%s`: move it to `impl %s { .. }`", name, pname, tname);
            diag_error(diag, ast->filename, ast->nodes[m].line, "extra_method", msg);
            continue;
        }
        found[at] = true;
        uint32_t want = with_self(ast, ast->kids[proto.kids_off + at], impl.sym2);
        if (!same_types(ast, want, m)) {
            fn_head(ast, want, name, h1, sizeof(h1));
            fn_head(ast, m, name, h2, sizeof(h2));
            snprintf(msg, sizeof(msg), "`%s` asks for `%s`, not `%s`", pname, h1, h2);
            diag_error(diag, ast->filename, ast->nodes[m].line, "method_mismatch", msg);
        }
    }
    for (uint32_t i = 0; i < proto.kids_len; i++) {
        if (found[i]) continue;
        uint32_t want = with_self(ast, ast->kids[proto.kids_off + i], impl.sym2);
        fn_head(ast, want, strpool_get(ast->sp, ast->nodes[want].sym), h1, sizeof(h1));
        snprintf(msg, sizeof(msg), "`%s` lacks `%s`, which `%s` asks for", tname, h1, pname);
        diag_error(diag, ast->filename, impl.line, "missing_method", msg);
    }
    free(found);
}

static uint32_t prov_stk_lookup(const uint32_t *srvs, const uint32_t *impls, uint32_t n, uint32_t srv) {
    for (int i = (int)n - 1; i >= 0; i--) {
        if (srvs[i] == srv) return impls[i] ? impls[i] : srv;
    }
    return 0;
}

static bool p15_find_local(const uint32_t *loc_names, const uint32_t *loc_tys, uint32_t loc_n,
                           uint32_t sym, uint32_t *out_ty) {
    for (int k = (int)loc_n - 1; k >= 0; k--) {
        if (loc_names[k] == sym) { *out_ty = loc_tys[k]; return true; }
    }
    return false;
}

static uint32_t infer_expr_ty_p15(Sema *s, uint32_t nd, const uint32_t *loc_names,
                                  const uint32_t *loc_tys, uint32_t loc_n, int depth) {
    if (!nd || depth > 16) return 0;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_STR || n.kind == ND_FSTR) return s->sym_str;
    if (n.kind == ND_STRUCT_LIT) return n.sym;
    if (n.kind == ND_IDENT) {
        uint32_t ty = 0;
        return p15_find_local(loc_names, loc_tys, loc_n, n.sym, &ty) ? ty : is_plain_struct(s, n.sym) ? n.sym : 0;
    }
    if (n.kind == ND_CALL) {
        FnSig *cf = NULL;
        if (n.op == 1 && n.a) {
            uint32_t pref = 0;
            if (s->ast->nodes[n.a].kind == ND_IDENT) {
                uint32_t lhs = s->ast->nodes[n.a].sym;
                uint32_t lty = 0;
                bool is_loc = p15_find_local(loc_names, loc_tys, loc_n, lhs, &lty);
                pref = is_loc ? lty : lhs;
            } else {
                pref = infer_expr_ty_p15(s, n.a, loc_names, loc_tys, loc_n, depth + 1);
            }
            if (pref) {
                char mangled[256];
                snprintf(mangled, sizeof(mangled), "%s__%s",
                         strpool_get(s->ast->sp, pref), strpool_get(s->ast->sp, n.sym));
                cf = find_fn(s, strpool_intern_cstr(s->ast->sp, mangled));
            }
        } else if (n.sym) {
            cf = find_fn(s, n.sym);
        }
        return cf ? cf->ret_ty : 0;
    }
    if (n.kind == ND_FIELD_GET) {
        uint32_t bty = infer_expr_ty_p15(s, n.a, loc_names, loc_tys, loc_n, depth + 1);
        StructInfo *st = find_struct(s, bty);
        if (st) {
            for (uint32_t f = 0; f < st->field_count; f++) {
                if (st->fields[f] == n.sym) return st->field_tys[f];
            }
        }
        return 0;
    }
    if (n.kind == ND_IF) {
        uint32_t t = infer_expr_ty_p15(s, n.b, loc_names, loc_tys, loc_n, depth + 1);
        return t ? t : infer_expr_ty_p15(s, n.c, loc_names, loc_tys, loc_n, depth + 1);
    }
    if (n.kind == ND_BLOCK && n.kids_len > 0) {
        uint32_t last = s->ast->kids[n.kids_off + n.kids_len - 1];
        Node ln = s->ast->nodes[last];
        if (ln.kind == ND_EXPR_STMT || ln.kind == ND_RETURN) {
            return infer_expr_ty_p15(s, ln.a, loc_names, loc_tys, loc_n, depth + 1);
        }
    }
    return 0;
}

static void add_callee_needs_p15(Sema *s, FnSig *fs, const FnSig *callee, const uint32_t *prov_srvs,
                                 const uint32_t *prov_impls, uint32_t prov_n, bool *changed) {
    if (!callee) return;
    for (uint32_t k = 0; k < callee->needs_count; k++) {
        uint32_t srv = callee->needs_syms[k];
        if (!prov_stk_lookup(prov_srvs, prov_impls, prov_n, srv)) {
            if (fn_add_need(fs, srv)) *changed = true;
        }
    }
}

static void infer_call_needs_p15(Sema *s, FnSig *fs, Node n, const uint32_t *prov_srvs,
                                 const uint32_t *prov_impls, uint32_t prov_n,
                                 const uint32_t *loc_names, const uint32_t *loc_tys,
                                 uint32_t loc_n, bool *changed) {
    FnSig *callee = NULL;
    if (n.op == 1 && n.kids_len >= 2) {
        // `xs.map(f)`, `xs.filter(f)`, and `xs.fold(init, f)` call the named function `f`
        const char *mn = strpool_get(s->ast->sp, n.sym);
        Node last = s->ast->nodes[s->ast->kids[n.kids_off + n.kids_len - 1]];
        uint32_t ignored = 0;
        if (last.kind == ND_IDENT && (strcmp(mn, "map") == 0 || strcmp(mn, "filter") == 0 || strcmp(mn, "fold") == 0) &&
            !p15_find_local(loc_names, loc_tys, loc_n, last.sym, &ignored)) {
            add_callee_needs_p15(s, fs, find_fn(s, last.sym), prov_srvs, prov_impls, prov_n, changed);
        } else if (last.kind == ND_FIELD_GET && s->ast->nodes[last.a].kind == ND_IDENT && (strcmp(mn, "map") == 0 || strcmp(mn, "filter") == 0 || strcmp(mn, "fold") == 0) &&
                   !p15_find_local(loc_names, loc_tys, loc_n, s->ast->nodes[last.a].sym, &ignored)) {
            uint32_t ms = method_sym(s, s->ast->nodes[last.a].sym, last.sym);
            if (ms) add_callee_needs_p15(s, fs, find_fn(s, ms), prov_srvs, prov_impls, prov_n, changed);
        }
    }
    if (n.op == 1 && n.a && s->ast->nodes[n.a].kind == ND_IDENT) {
        uint32_t lhs = s->ast->nodes[n.a].sym;
        uint32_t lty = 0;
        if (p15_find_local(loc_names, loc_tys, loc_n, lhs, &lty)) {
            if (lty) {
                char mangled[256];
                snprintf(mangled, sizeof(mangled), "%s__%s",
                         strpool_get(s->ast->sp, lty), strpool_get(s->ast->sp, n.sym));
                callee = find_fn(s, strpool_intern_cstr(s->ast->sp, mangled));
                if (!callee) callee = find_fn(s, free_fn_sym(&n)); // `x.foo(y)` may call the free function `foo(x, y)`
            }
        } else {
            uint32_t imp = prov_stk_lookup(prov_srvs, prov_impls, prov_n, lhs);
            if (imp != 0) {
                char mangled[256];
                snprintf(mangled, sizeof(mangled), "%s__%s",
                         strpool_get(s->ast->sp, imp), strpool_get(s->ast->sp, n.sym));
                callee = find_fn(s, strpool_intern_cstr(s->ast->sp, mangled));
            } else if (is_proto_sym(s, lhs)) {
                if (fn_add_need(fs, lhs)) *changed = true;
                return;
            } else {
                char mangled[256];
                snprintf(mangled, sizeof(mangled), "%s__%s",
                         strpool_get(s->ast->sp, lhs), strpool_get(s->ast->sp, n.sym));
                callee = find_fn(s, strpool_intern_cstr(s->ast->sp, mangled));
            }
        }
    } else if (n.op == 1 && n.a) {
        uint32_t rty = infer_expr_ty_p15(s, n.a, loc_names, loc_tys, loc_n, 0);
        if (rty) {
            char mangled[256];
            snprintf(mangled, sizeof(mangled), "%s__%s",
                     strpool_get(s->ast->sp, rty), strpool_get(s->ast->sp, n.sym));
            callee = find_fn(s, strpool_intern_cstr(s->ast->sp, mangled));
            if (!callee) callee = find_fn(s, free_fn_sym(&n));
        }
    } else if (n.sym) {
        callee = find_fn(s, n.sym);
    }
    add_callee_needs_p15(s, fs, callee, prov_srvs, prov_impls, prov_n, changed);
}

static void infer_needs_walk(Sema *s, FnSig *fs, uint32_t nd, uint32_t *prov_srvs,
                             uint32_t *prov_impls, uint32_t prov_n,
                             uint32_t *loc_names, uint32_t *loc_tys, uint32_t *loc_n, bool *changed) {
    if (!nd) return;
    Node n = s->ast->nodes[nd];
    if (n.kind == ND_PROVIDE) {
        uint32_t new_n = prov_n;
        for (uint32_t i = 0; i < n.kids_len && new_n < 64; i++) {
            uint32_t bnd = s->ast->kids[n.kids_off + i];
            prov_srvs[new_n] = s->ast->nodes[bnd].sym;
            prov_impls[new_n] = s->ast->nodes[bnd].sym2;
            new_n++;
        }
        // Propagate transitive needs of provided handler implementations
        for (uint32_t i = prov_n; i < new_n; i++) {
            uint32_t imp = prov_impls[i];
            for (uint32_t f = 0; f < s->fn_count; f++) {
                if (s->fns[f].recv_ty == imp) {
                    add_callee_needs_p15(s, fs, &s->fns[f], prov_srvs, prov_impls, new_n, changed);
                }
            }
        }
        infer_needs_walk(s, fs, n.a, prov_srvs, prov_impls, new_n, loc_names, loc_tys, loc_n, changed);
        return;
    }
    if (n.kind == ND_BLOCK) {
        uint32_t saved_l = *loc_n;
        for (uint32_t i = 0; i < n.kids_len; i++) {
            infer_needs_walk(s, fs, s->ast->kids[n.kids_off + i], prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
        }
        *loc_n = saved_l;
        return;
    }
    if (n.kind == ND_LET) {
        infer_needs_walk(s, fs, n.a, prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
        if (*loc_n < 256) {
            uint32_t ty = n.sym2 ? n.sym2 : infer_expr_ty_p15(s, n.a, loc_names, loc_tys, *loc_n, 0);
            loc_names[*loc_n] = n.sym;
            loc_tys[*loc_n] = ty;
            (*loc_n)++;
        }
        return;
    }
    if (n.kind == ND_CALL) {
        if (n.op != 1 && n.a) infer_needs_walk(s, fs, n.a, prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
        for (uint32_t i = 0; i < n.kids_len; i++) {
            infer_needs_walk(s, fs, s->ast->kids[n.kids_off + i], prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
        }
        infer_call_needs_p15(s, fs, n, prov_srvs, prov_impls, prov_n, loc_names, loc_tys, *loc_n, changed);
        return;
    }
    if (n.a) infer_needs_walk(s, fs, n.a, prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
    if (n.b) infer_needs_walk(s, fs, n.b, prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
    if (n.c) infer_needs_walk(s, fs, n.c, prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
    for (uint32_t i = 0; i < n.kids_len; i++) {
        infer_needs_walk(s, fs, s->ast->kids[n.kids_off + i], prov_srvs, prov_impls, prov_n, loc_names, loc_tys, loc_n, changed);
    }
}

// A function with `T: Show` needs what the implementations of `Show` need, because it can call each of them.
static void add_bound_needs(Sema *s, FnSig *fs, bool *changed) {
    Node prog = s->ast->nodes[s->root];
    for (uint32_t k = 0; k < s->ast->mods->n_bounds; k++) {
        ModuleBound b = s->ast->mods->bounds[k];
        for (uint32_t i = 0; b.fn == fs->node && i < prog.kids_len; i++) {
            Node it = s->ast->nodes[s->ast->kids[prog.kids_off + i]];
            for (uint32_t m = 0; it.kind == ND_IMPL && it.sym == b.proto && m < it.kids_len; m++) {
                const FnSig *impl = find_fn(s, s->ast->nodes[s->ast->kids[it.kids_off + m]].sym);
                for (uint32_t j = 0; impl && j < impl->needs_count; j++) if (fn_add_need(fs, impl->needs_syms[j])) *changed = true;
            }
        }
    }
}

static void sema_infer_all_needs(Sema *s) {
    bool any = s->proto_count != 0;
    for (uint32_t i = 0; i < s->fn_count && !any; i++) any = s->fns[i].needs_count != 0;
    if (!any) return;
    uint32_t ffi_sym = strpool_intern_cstr(s->ast->sp, "Ffi");
    uint32_t sym_result = strpool_intern_cstr(s->ast->sp, "result");
    uint32_t max_iters = s->fn_count * 32 + 1;
    for (uint32_t iter = 0; iter < max_iters; iter++) {
        bool changed = false;
        for (uint32_t i = 0; i < s->fn_count; i++) {
            FnSig *real_fs = &s->fns[i];
            if (real_fs->explicit_needs) continue;
            FnSig root_fs;
            bool root_changed = false;
            bool is_root = real_fs->root_needs;
            if (is_root) root_fs = *real_fs;
            FnSig *fs = is_root ? &root_fs : real_fs;
            bool *chg = is_root ? &root_changed : &changed;
            Node fn = s->ast->nodes[fs->node];
            if (fn.a == 0 && fn.b == 0 && fn.c == 0) continue;
            if (fn.flags & FN_FLAG_GENERIC) add_bound_needs(s, fs, chg);
            uint32_t prov_srvs[64], prov_impls[64];
            uint32_t loc_names[256], loc_tys[256];
            uint32_t loc_n = 0;
            for (uint32_t p = 0; p < fn.kids_len && loc_n < 256; p++) {
                uint32_t pnd = s->ast->kids[fn.kids_off + p];
                loc_names[loc_n] = s->ast->nodes[pnd].sym;
                loc_tys[loc_n] = s->ast->nodes[pnd].sym2;
                loc_n++;
            }
            if (fn.b) infer_needs_walk(s, fs, fn.b, prov_srvs, prov_impls, 0, loc_names, loc_tys, &loc_n, chg);
            if (fn.a) infer_needs_walk(s, fs, fn.a, prov_srvs, prov_impls, 0, loc_names, loc_tys, &loc_n, chg);
            if (fn.c) {
                uint32_t saved_l = loc_n;
                if (loc_n < 256) { loc_names[loc_n] = sym_result; loc_tys[loc_n] = fn.sym2; loc_n++; }
                infer_needs_walk(s, fs, fn.c, prov_srvs, prov_impls, 0, loc_names, loc_tys, &loc_n, chg);
                loc_n = saved_l;
            }
            if (is_root) {
                for (uint32_t k = 0; k < root_fs.needs_count; k++) {
                    if (root_fs.needs_syms[k] == ffi_sym && fn_add_need(real_fs, ffi_sym)) changed = true;
                }
            }
        }
        if (!changed) break;
    }
}

static void sema_rewrite_inner_calls(Ast *ast, uint32_t nd, const uint32_t *orig, const uint32_t *mangled, uint32_t cnt) {
    if (!nd || cnt == 0) return;
    Node n = ast->nodes[nd];
    if (n.kind == ND_FN) return;
    if (n.kind == ND_CALL && n.op == 0 && n.sym) {
        for (uint32_t i = 0; i < cnt; i++) {
            if (n.sym == orig[i]) {
                ast->nodes[nd].sym = mangled[i];
                break;
            }
        }
    }
    if (n.a) sema_rewrite_inner_calls(ast, n.a, orig, mangled, cnt);
    if (n.b) sema_rewrite_inner_calls(ast, n.b, orig, mangled, cnt);
    if (n.c) sema_rewrite_inner_calls(ast, n.c, orig, mangled, cnt);
    for (uint32_t i = 0; i < n.kids_len; i++) {
        sema_rewrite_inner_calls(ast, ast->kids[n.kids_off + i], orig, mangled, cnt);
    }
}

static void sema_collect_inner_fns(Sema *s, uint32_t nd, uint32_t parent_sym,
                                   uint32_t *orig, uint32_t *mangled, uint32_t *inner_nds, uint32_t *cnt,
                                   uint32_t **extra_fns, uint32_t *n_extra, uint32_t *extra_cap) {
    if (!nd) return;
    Ast *ast = s->ast;
    Node n = ast->nodes[nd];
    if (n.kind == ND_FN) return;
    if (n.kind == ND_BLOCK) {
        for (uint32_t i = 0; i < n.kids_len; i++) {
            uint32_t knd = ast->kids[n.kids_off + i];
            if (ast->nodes[knd].kind == ND_FN) {
                uint32_t osym = ast->nodes[knd].sym;
                char mbuf[256];
                snprintf(mbuf, sizeof(mbuf), "%s__%s",
                         strpool_get(ast->sp, parent_sym), strpool_get(ast->sp, osym));
                uint32_t msym = strpool_intern_cstr(ast->sp, mbuf);
                ast->nodes[knd].sym = msym;
                register_fn(s, knd);
                if (*n_extra >= *extra_cap) {
                    *extra_cap = *extra_cap ? (*extra_cap) * 2 : 64;
                    *extra_fns = (uint32_t *)realloc(*extra_fns, (*extra_cap) * sizeof(uint32_t));
                }
                (*extra_fns)[(*n_extra)++] = knd;
                if (*cnt < 32) {
                    orig[*cnt] = osym;
                    mangled[*cnt] = msym;
                    inner_nds[*cnt] = knd;
                    (*cnt)++;
                }
                uint32_t none_nd = ast_new(ast, ND_NONE, ast->nodes[knd].line);
                ast->kids[ast->nodes[nd].kids_off + i] = none_nd;
            } else {
                sema_collect_inner_fns(s, knd, parent_sym, orig, mangled, inner_nds, cnt, extra_fns, n_extra, extra_cap);
            }
        }
        return;
    }
    if (n.a) sema_collect_inner_fns(s, n.a, parent_sym, orig, mangled, inner_nds, cnt, extra_fns, n_extra, extra_cap);
    if (n.b) sema_collect_inner_fns(s, n.b, parent_sym, orig, mangled, inner_nds, cnt, extra_fns, n_extra, extra_cap);
    if (n.c) sema_collect_inner_fns(s, n.c, parent_sym, orig, mangled, inner_nds, cnt, extra_fns, n_extra, extra_cap);
    for (uint32_t i = 0; i < n.kids_len; i++) {
        sema_collect_inner_fns(s, ast->kids[n.kids_off + i], parent_sym, orig, mangled, inner_nds, cnt, extra_fns, n_extra, extra_cap);
    }
}

static void sema_hoist_inner_fns(Sema *s, uint32_t fn_nd,
                                 uint32_t **extra_fns, uint32_t *n_extra, uint32_t *extra_cap) {
    uint32_t body = s->ast->nodes[fn_nd].a;
    if (!body) return;
    uint32_t parent_sym = s->ast->nodes[fn_nd].sym;
    uint32_t orig[32], mangled[32], inner_nds[32];
    uint32_t cnt = 0;
    sema_collect_inner_fns(s, body, parent_sym, orig, mangled, inner_nds, &cnt, extra_fns, n_extra, extra_cap);
    if (cnt > 0) {
        sema_rewrite_inner_calls(s->ast, body, orig, mangled, cnt);
        for (uint32_t i = 0; i < cnt; i++) {
            uint32_t ibody = s->ast->nodes[inner_nds[i]].a;
            if (ibody) sema_rewrite_inner_calls(s->ast, ibody, orig, mangled, cnt);
            sema_hoist_inner_fns(s, inner_nds[i], extra_fns, n_extra, extra_cap);
        }
    }
}

bool sema_check_and_elaborate(Ast *ast, uint32_t root, Diag *diag) {
    Sema s;
    memset(&s, 0, sizeof(s));
    s.ast = ast;
    s.diag = diag;
    s.root = root;
    s.sym_str = strpool_intern_cstr(ast->sp, "str");
    s.sym_bytes = strpool_intern_cstr(ast->sp, "Bytes");
    s.sym_bool = strpool_intern_cstr(ast->sp, "bool");
    s.sym_f64 = strpool_intern_cstr(ast->sp, "f64");
    s.sym_vec_u8 = strpool_intern_cstr(ast->sp, "Vec<u8>");
    s.sym_vec_i32 = strpool_intern_cstr(ast->sp, "Vec<i32>");
    s.sym_str_concat = strpool_intern_cstr(ast->sp, "str_concat");
    s.sym_int_to_str = strpool_intern_cstr(ast->sp, "int_to_str");
    s.sym_f64_to_str = strpool_intern_cstr(ast->sp, "f64_to_str");
    s.sym_str_eq = strpool_intern_cstr(ast->sp, "str_eq");
    s.sym_str_cmp = strpool_intern_cstr(ast->sp, "str_cmp");
    s.sym_assert = strpool_intern_cstr(ast->sp, "assert");
    s.sym_assert_eq = strpool_intern_cstr(ast->sp, "assert_eq");

    uint32_t off = ast->nodes[root].kids_off;
    uint32_t len = ast->nodes[root].kids_len;

    for (uint32_t i = 0; i < ast->mods->n_bounds; i++) {
        ModuleBound b = ast->mods->bounds[i];
        if (proto_node(ast, root, b.proto)) continue;
        char msg[256];
        snprintf(msg, sizeof(msg), "`%s` is not a `proto`", strpool_get(ast->sp, b.proto));
        diag_error(diag, ast->filename, ast->nodes[b.fn].line, "unknown_proto", msg);
    }

    // Pass 1: Collect structs, enums, inductives, protos, impls (elaborating impl methods to top-level fns)
    uint32_t *extra_fns = NULL;
    uint32_t n_extra = 0, extra_cap = 0;

    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = ast->kids[off + i];
        Node *n = &ast->nodes[nd];
        if (n->kind == ND_FN) {
            // Mangle Type.method into Type__method once (idempotent if sema runs twice)
            if (n->d != 0 && !(n->flags & FN_FLAG_GENERIC)) {
                char pre[256];
                snprintf(pre, sizeof(pre), "%s__", strpool_get(ast->sp, n->d));
                const char *cur = strpool_get(ast->sp, n->sym);
                if (strncmp(cur, pre, strlen(pre)) != 0) {
                    char mangled[256];
                    snprintf(mangled, sizeof(mangled), "%s%s", pre, cur);
                    n->sym = strpool_intern_cstr(ast->sp, mangled);
                }
            }
            register_fn(&s, nd);
            sema_hoist_inner_fns(&s, nd, &extra_fns, &n_extra, &extra_cap);
        } else if (n->kind == ND_IMPL) {
            // Elaborate `impl [Proto for] Type { fn m(...) }` into monomorphized `Type__m` (idempotent)
            char pre[256];
            bool is_generic = n->flags & FN_FLAG_GENERIC;
            snprintf(pre, sizeof(pre), "%s__", strpool_get(ast->sp, is_generic ? sema_base_ty(ast->sp, n->sym2) : n->sym2));
            size_t pre_len = strlen(pre);
            if (n->sym) check_impl(ast, diag, root, *n, pre);
            for (uint32_t m = 0; m < n->kids_len; m++) {
                uint32_t mnd = ast->kids[n->kids_off + m];
                Node *mn = &ast->nodes[mnd];
                // Allow bare `self` (without `: Type`) inside `impl Type { ... }`
                if (mn->kids_len > 0) {
                    uint32_t p0 = ast->kids[mn->kids_off];
                    if (ast->nodes[p0].sym2 == 0 &&
                        strcmp(strpool_get(ast->sp, ast->nodes[p0].sym), "self") == 0) {
                        ast->nodes[p0].sym2 = n->sym2;
                    }
                }
                const char *cur = strpool_get(ast->sp, mn->sym);
                if (strncmp(cur, pre, pre_len) == 0) continue;
                char mangled[256], dup[400];
                snprintf(mangled, sizeof(mangled), "%s%s", pre, cur);
                snprintf(dup, sizeof(dup), "`%s` already has a function `%s`", strpool_get(ast->sp, n->sym2), cur);
                mn->sym = strpool_intern_cstr(ast->sp, mangled);
                if (find_fn(&s, mn->sym)) diag_error(diag, ast->filename, mn->line, "duplicate_method", dup);
                if (!(mn->flags & FN_FLAG_GENERIC)) mn->d = n->sym2;
                register_fn(&s, mnd);
                if (n_extra >= extra_cap) {
                    extra_cap = extra_cap ? extra_cap * 2 : 64;
                    extra_fns = (uint32_t *)realloc(extra_fns, extra_cap * sizeof(uint32_t));
                }
                extra_fns[n_extra++] = mnd;
                sema_hoist_inner_fns(&s, mnd, &extra_fns, &n_extra, &extra_cap);
            }
        } else if (n->kind == ND_EXTERN) {
            uint32_t ffi_sym = strpool_intern_cstr(ast->sp, "Ffi");
            for (uint32_t m = 0; m < n->kids_len; m++) {
                uint32_t fnd = ast->kids[n->kids_off + m];
                register_fn(&s, fnd);
                FnSig *efs = find_fn(&s, ast->nodes[fnd].sym);
                if (efs) {
                    efs->flags |= FN_FLAG_EXTERN;
                    efs->explicit_needs = true;
                    fn_add_need(efs, ffi_sym);
                }
            }
        } else if (n->kind == ND_CONST) {
            bool dup = false;
            for (uint32_t ci = 0; ci < s.const_count; ci++) {
                if (s.const_syms[ci] == n->sym) { dup = true; break; }
            }
            if (dup) {
                diag_error(diag, ast->filename, n->line, "duplicate_const",
                           "duplicate const declaration");
                continue;
            }
            uint8_t ck = 0; int64_t cv = 0;
            if (!sema_eval_const_decl(&s, n->a, 0, &ck, &cv)) {
                diag_error(diag, ast->filename, n->line, "non_const_expr",
                           "const declaration initializer must be a compile-time constant");
            } else {
                if (n->sym2 != 0) {
                    const char *tn = strpool_get(ast->sp, n->sym2);
                    bool ok_ty = (ck == 1 && strcmp(tn, "i64") == 0) ||
                                 (ck == 2 && strcmp(tn, "bool") == 0) ||
                                 (ck == 3 && strcmp(tn, "str") == 0);
                    if (!ok_ty) {
                        diag_error(diag, ast->filename, n->line, "type_mismatch",
                                   "const type annotation does not match initializer");
                        continue;
                    }
                }
                if (s.const_count >= s.const_cap) {
                    s.const_cap = s.const_cap ? s.const_cap * 2 : 64;
                    s.const_syms = (uint32_t *)realloc(s.const_syms, s.const_cap * sizeof(uint32_t));
                    s.const_kinds = (uint8_t *)realloc(s.const_kinds, s.const_cap * sizeof(uint8_t));
                    s.const_vals = (int64_t *)realloc(s.const_vals, s.const_cap * sizeof(int64_t));
                }
                s.const_syms[s.const_count] = n->sym;
                s.const_kinds[s.const_count] = ck;
                s.const_vals[s.const_count] = cv;
                s.const_count++;
            }
        } else if (n->kind == ND_PROTO) {
            bool has_slot = false;
            for (uint32_t m = 0; m < n->kids_len; m++) has_slot = has_slot || !ast_takes_self(ast, ast->kids[n->kids_off + m]);
            if (!has_slot) continue;
            if (s.proto_count >= s.proto_cap) {
                s.proto_cap = s.proto_cap ? s.proto_cap * 2 : 16;
                s.protos = (uint32_t *)realloc(s.protos, s.proto_cap * sizeof(uint32_t));
            }
            s.protos[s.proto_count++] = n->sym;
        } else if (n->kind == ND_STRUCT) {
            if (s.struct_count >= s.struct_cap) {
                s.struct_cap = s.struct_cap ? s.struct_cap * 2 : 32;
                s.structs = (StructInfo *)realloc(s.structs, s.struct_cap * sizeof(StructInfo));
            }
            StructInfo *si = &s.structs[s.struct_count++];
            memset(si, 0, sizeof(*si));
            si->name = n->sym;
            si->node = nd;
            si->field_count = n->kids_len < 128 ? n->kids_len : 128;
            for (uint32_t f = 0; f < si->field_count; f++) {
                uint32_t fnd = ast->kids[n->kids_off + f];
                si->fields[f] = ast->nodes[fnd].sym;
                si->field_tys[f] = ast->nodes[fnd].sym2;
            }
        } else if (n->kind == ND_ENUM || n->kind == ND_INDUCTIVE) {
            if (n->kind == ND_INDUCTIVE && n->a != 0) continue; // Erased indexed Prop family
            if (s.enum_count >= s.enum_cap) {
                s.enum_cap = s.enum_cap ? s.enum_cap * 2 : 32;
                s.enums = (EnumInfo *)realloc(s.enums, s.enum_cap * sizeof(EnumInfo));
            }
            EnumInfo *ei = &s.enums[s.enum_count++];
            memset(ei, 0, sizeof(*ei));
            ei->name = n->sym;
            ei->node = nd;
            ei->is_inductive = (n->kind == ND_INDUCTIVE);
            ei->var_count = n->kids_len < 64 ? n->kids_len : 64;
            for (uint32_t v = 0; v < ei->var_count; v++) {
                uint32_t vnd = ast->kids[n->kids_off + v];
                ei->vars[v] = ast->nodes[vnd].sym;
                ei->var_arity[v] = ast->nodes[vnd].kids_len;
                ei->var_pay_ty[v] = (ast->nodes[vnd].kids_len > 0) ? ast->nodes[ast->kids[ast->nodes[vnd].kids_off]].sym2 : 0;
            }
        }
    }

    // Append elaborated impl methods to root so codegen emits them directly!
    if (n_extra > 0) {
        uint32_t *combined = (uint32_t *)malloc((len + n_extra) * sizeof(uint32_t));
        memcpy(combined, ast->kids + off, len * sizeof(uint32_t));
        memcpy(combined + len, extra_fns, n_extra * sizeof(uint32_t));
        ast_set_kids(ast, root, combined, len + n_extra);
        free(combined);
        off = ast->nodes[root].kids_off;
        len = ast->nodes[root].kids_len;
    }
    free(extra_fns);

    for (uint32_t i = 0; i < s.struct_count; i++) check_defaults(&s, &s.structs[i]);

    // Pass 1.5: Automatic transitive `needs` capability inference (fixed-point over call graph)
    sema_infer_all_needs(&s);

    // Pass 2: Check every function, test, and fuzz body (ownership, linearity, borrow aliasing, region escape, BCE, needs/provide)
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = ast->kids[off + i];
        Node fn_copy = ast->nodes[nd];
        Node *n = &fn_copy;
        settle_rest(&s);
        if (n->kind == ND_TEST || n->kind == ND_FUZZ) {
            s.local_count = 0;
            s.region_depth = 0;
            s.active_provider_count = 0;
            s.cur_fn_needs_count = 0;
            s.cur_fn_checkfree = false;
            s.cur_fn_abortfree = false;
            s.cur_fn_safe = false;
            s.cur_fn_trusted = false;
            s.cur_fn_ret_ty = 0;
            s.cur_fn_req = 0;
            uint32_t np = n->b ? ast->nodes[n->b].kids_len : 0;
            if (n->kind == ND_TEST && n->kids_len > 0) {
                for (uint32_t r = 0; r < n->kids_len; r++) {
                    uint32_t rnd = ast->kids[n->kids_off + r];
                    Node rn = ast->nodes[rnd];
                    if (rn.kids_len != np) {
                        diag_error(s.diag, s.ast->filename, rn.line, "test_row_arity",
                                   "parameterized test row has wrong number of arguments");
                    }
                    for (uint32_t c = 0; c < rn.kids_len; c++) {
                        sema_expr(&s, ast->kids[rn.kids_off + c], false);
                    }
                }
            }
            if (n->b) {
                Node pl = ast->nodes[n->b];
                for (uint32_t p = 0; p < np; p++) {
                    uint32_t pnd = ast->kids[pl.kids_off + p];
                    LocalVar *lv = sema_push_local(&s, ast->nodes[pnd].sym);
                    if (lv) lv->ty = ast->nodes[pnd].sym2;
                }
            }
            if (n->a) sema_expr(&s, n->a, true);
            continue;
        }
        if (n->kind != ND_FN || n->a == 0 || (n->flags & FN_FLAG_GENERIC)) continue;

        s.local_count = 0;
        s.region_depth = 0;
        s.active_provider_count = 0;
        FnSig *cur_fs = NULL;
        for (uint32_t fi = 0; fi < s.fn_count; fi++) {
            if (s.fns[fi].node == nd) { cur_fs = &s.fns[fi]; break; }
        }
        if (cur_fs) {
            s.cur_fn_needs_count = cur_fs->needs_count;
            if (cur_fs->needs_count > 0) {
                memcpy(s.cur_fn_needs, cur_fs->needs_syms, cur_fs->needs_count * sizeof(uint32_t));
            }
        } else {
            s.cur_fn_needs_count = extract_needs_list(ast, (uint32_t)n->ival, s.cur_fn_needs, 32);
        }
        s.cur_fn_gpu = (n->flags & FN_FLAG_GPU) != 0;
        s.cur_fn_checkfree = (n->flags & FN_FLAG_CHECKFREE) != 0;
        s.cur_fn_abortfree = (n->flags & FN_FLAG_ABORTFREE) != 0;
        s.cur_fn_safe = (n->flags & FN_FLAG_SAFE) != 0;
        s.cur_fn_trusted = (n->flags & FN_FLAG_TRUSTED) != 0;
        s.cur_fn_ret_ty = n->sym2;
        s.cur_fn_req = n->b;
        if (s.cur_fn_abortfree && (n->b || n->c)) {
            diag_error(s.diag, s.ast->filename, n->line, "abortfree_violation",
                       "@abortfree function cannot have runtime requires/ensures contract");
        }

        for (uint32_t p = 0; p < n->kids_len; p++) {
            uint32_t pnd = ast->kids[n->kids_off + p];
            LocalVar *lv = sema_push_local(&s, ast->nodes[pnd].sym);
            if (lv) {
                lv->ty = ast->nodes[pnd].sym2;
                lv->flags = ast->nodes[pnd].flags;
            }
        }
        if (n->b) {
            sema_expr(&s, n->b, false);
            sema_propagate_bounds(&s, n->b);
        }
        if (!is_alts(&s, s.cur_fn_ret_ty)) { sema_expr(&s, n->a, true); check_unused(&s, n->a); }
        else { check_alts_fn(&s, nd); sema_expr(&s, n->a, true); }
        if (n->c) {
            uint32_t saved_l = s.local_count;
            LocalVar *rlv = sema_push_local(&s, strpool_intern_cstr(ast->sp, "result"));
            if (rlv) rlv->ty = n->sym2;
            sema_expr(&s, n->c, false);
            s.local_count = saved_l;
        }
    }

    // Pass 2b: Check newly monomorphized generic instantiations (worklist handles nested/recursive generics)
    for (uint32_t mi = 0; mi < s.mono_count; mi++) {
        uint32_t nd = s.mono_fns[mi];
        Node fn_copy = ast->nodes[nd];
        Node *n = &fn_copy;
        settle_rest(&s);
        if (n->a == 0) continue;
        s.local_count = 0;
        s.region_depth = 0;
        s.active_provider_count = 0;
        FnSig *cur_fs = NULL;
        for (uint32_t fi = 0; fi < s.fn_count; fi++) {
            if (s.fns[fi].node == nd) { cur_fs = &s.fns[fi]; break; }
        }
        if (cur_fs) {
            s.cur_fn_needs_count = cur_fs->needs_count;
            if (cur_fs->needs_count > 0) {
                memcpy(s.cur_fn_needs, cur_fs->needs_syms, cur_fs->needs_count * sizeof(uint32_t));
            }
        } else {
            s.cur_fn_needs_count = extract_needs_list(ast, (uint32_t)n->ival, s.cur_fn_needs, 32);
        }
        s.cur_fn_gpu = (n->flags & FN_FLAG_GPU) != 0;
        s.cur_fn_checkfree = (n->flags & FN_FLAG_CHECKFREE) != 0;
        s.cur_fn_abortfree = (n->flags & FN_FLAG_ABORTFREE) != 0;
        s.cur_fn_safe = (n->flags & FN_FLAG_SAFE) != 0;
        s.cur_fn_trusted = (n->flags & FN_FLAG_TRUSTED) != 0;
        s.cur_fn_ret_ty = n->sym2;
        s.cur_fn_req = n->b;
        if (s.cur_fn_abortfree && (n->b || n->c)) {
            diag_error(s.diag, s.ast->filename, n->line, "abortfree_violation",
                       "@abortfree function cannot have runtime requires/ensures contract");
        }
        for (uint32_t p = 0; p < n->kids_len; p++) {
            uint32_t pnd = ast->kids[n->kids_off + p];
            LocalVar *lv = sema_push_local(&s, ast->nodes[pnd].sym);
            if (lv) {
                lv->ty = ast->nodes[pnd].sym2;
                lv->flags = ast->nodes[pnd].flags;
            }
        }
        if (n->b) {
            sema_expr(&s, n->b, false);
            sema_propagate_bounds(&s, n->b);
        }
        if (!is_alts(&s, s.cur_fn_ret_ty)) { sema_expr(&s, n->a, true); check_unused(&s, n->a); }
        else { check_alts_fn(&s, nd); sema_expr(&s, n->a, true); }
        if (n->c) {
            uint32_t saved_l = s.local_count;
            LocalVar *rlv = sema_push_local(&s, strpool_intern_cstr(ast->sp, "result"));
            if (rlv) rlv->ty = n->sym2;
            sema_expr(&s, n->c, false);
            s.local_count = saved_l;
        }
    }
    settle_rest(&s);

    if (s.mono_count > 0) {
        off = ast->nodes[root].kids_off;
        len = ast->nodes[root].kids_len;
        uint32_t *combined = (uint32_t *)malloc((len + s.mono_count) * sizeof(uint32_t));
        memcpy(combined, ast->kids + off, len * sizeof(uint32_t));
        memcpy(combined + len, s.mono_fns, s.mono_count * sizeof(uint32_t));
        ast_set_kids(ast, root, combined, len + s.mono_count);
        free(combined);
    }

    free(s.lists);
    if (s.fns) munmap(s.fns, s.fn_cap * sizeof(FnSig));
    free(s.fn_ht);
    free(s.structs);
    free(s.enums);
    free(s.protos);
    free(s.const_syms);
    free(s.const_kinds);
    free(s.const_vals);
    free(s.mono_fns);
    return !diag->had_error;
}
