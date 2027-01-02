#include "rama.h"
#include "proof_lia.h"
#include "proof_bv.h"

// =============================================================================
// Rama Built-In Dependent Proof Kernel & Certificate Emitter (Stage 0)
// Soundness guarantees:
//   - Strict duplicate rejection (inductives, constructors, total fns, theorems)
//   - Strict total fn purity, exhaustiveness, return-path typing, structural recursion
//   - Concrete-only wildcard matching & bool/i64 literal arm separation
//   - Full type-checking & scope-checking of every proposition and proof term
//   - Capture-avoiding substitution for Forall / Exists binders
//   - Distinct unbounded `Int` (Z) vs machine `i64` (2's-complement 64-bit):
//       * General LIA `omega` with Farkas/GCD-cut certificates verified by
//         `lia_verify_cert()` + automatic `i64` overflow-freedom verification
//       * Multivariate `ring` over Z / Z/2^64Z with explicit ideal reduction check
//       * Exact 64-bit `bv_decide` (Tseitin + CDCL + RUP certificate verifier)
//   - Complete constructive logic: Forall, Exists, Implies (intro+elim),
//     And (pair/fst/snd), Or (inl/inr/match_or), Not (intro+elim), Eq
//     (refl/sym/trans/cong/rw/rw_rev/inj/subst), Absurd, Match induction
//   - Optional `--emit-cert <path.ramacert>` export for independent rechecking
// =============================================================================

typedef enum {
    PT_VAR = 0,
    PT_INT,
    PT_BOOL,
    PT_CTOR,
    PT_APP,
    PT_BINOP,
    PT_EQ,
    PT_AND,
    PT_OR,
    PT_NOT,
    PT_IMP,
    PT_LE,
    PT_LT,
    PT_FALSE,
    PT_TRUE,
    PT_FORALL,
    PT_EXISTS,
    PT_FAM,
    PT_LAM,
    PT_HAPP,
} PTermKind;

typedef struct PTerm PTerm;
struct PTerm {
    PTermKind kind;
    uint32_t sym;     // var / ctor / fn / binder name
    uint32_t ty_sym;  // binder type symbol for PT_FORALL / PT_EXISTS
    uint8_t op;       // binop TokKind
    int64_t ival;
    uint32_t nargs;
    PTerm **args;
};

typedef struct {
    PTerm *pool;
    uint32_t count;
    uint32_t cap;
    PTerm **overflow;
    uint32_t ov_count;
    uint32_t ov_cap;
} PArena;

static void parena_init(PArena *pa) {
    memset(pa, 0, sizeof(*pa));
    pa->cap = 8192;
    pa->pool = (PTerm *)calloc(pa->cap, sizeof(PTerm));
}

static void parena_free(PArena *pa) {
    for (uint32_t i = 0; i < pa->count; i++) free(pa->pool[i].args);
    free(pa->pool);
    for (uint32_t i = 0; i < pa->ov_count; i++) {
        free(pa->overflow[i]->args);
        free(pa->overflow[i]);
    }
    free(pa->overflow);
    memset(pa, 0, sizeof(*pa));
}

static PTerm *pt_new(PArena *pa, PTermKind k) {
    if (pa->count >= pa->cap) {
        PTerm *t = (PTerm *)calloc(1, sizeof(PTerm));
        t->kind = k;
        if (pa->ov_count >= pa->ov_cap) {
            pa->ov_cap = pa->ov_cap ? pa->ov_cap * 2 : 1024;
            pa->overflow = (PTerm **)realloc(pa->overflow, pa->ov_cap * sizeof(PTerm *));
        }
        pa->overflow[pa->ov_count++] = t;
        return t;
    }
    PTerm *t = &pa->pool[pa->count++];
    memset(t, 0, sizeof(*t));
    t->kind = k;
    return t;
}

static PTerm *pt_var(PArena *pa, uint32_t sym) {
    PTerm *t = pt_new(pa, PT_VAR);
    t->sym = sym;
    return t;
}

static PTerm *pt_int_ty(PArena *pa, int64_t v, uint32_t ty_sym) {
    PTerm *t = pt_new(pa, PT_INT);
    t->ival = v;
    t->ty_sym = ty_sym;
    return t;
}

static PTerm *pt_int(PArena *pa, int64_t v) {
    return pt_int_ty(pa, v, 0);
}

static PTerm *pt_bool(PArena *pa, int64_t v) {
    PTerm *t = pt_new(pa, PT_BOOL);
    t->ival = v ? 1 : 0;
    return t;
}

static PTerm *pt_call(PArena *pa, PTermKind k, uint32_t sym, PTerm **args, uint32_t n) {
    PTerm *t = pt_new(pa, k);
    t->sym = sym;
    t->nargs = n;
    if (n > 0) {
        t->args = (PTerm **)malloc(n * sizeof(PTerm *));
        memcpy(t->args, args, n * sizeof(PTerm *));
    }
    return t;
}

static PTerm *pt_bin(PArena *pa, PTermKind k, uint8_t op, PTerm *a, PTerm *b) {
    PTerm *arr[2] = { a, b };
    PTerm *t = pt_call(pa, k, 0, arr, 2);
    t->op = op;
    return t;
}

static PTerm *pt_quant(PArena *pa, PTermKind k, uint32_t var, uint32_t ty_sym, PTerm *body) {
    PTerm *t = pt_call(pa, k, var, &body, 1);
    t->ty_sym = ty_sym;
    return t;
}

static bool ty_split_fn_sym(StrPool *sp, uint32_t ty_sym, uint32_t *out_dom, uint32_t *out_cod) {
    if (!sp || !ty_sym) return false;
    const char *s = strpool_get(sp, ty_sym);
    size_t n = strlen(s);
    if (n < 6 || strncmp(s, "Fn<", 3) != 0 || s[n - 1] != '>') return false;
    int depth = 0;
    size_t comma = 0;
    for (size_t i = 3; i + 1 < n; i++) {
        if (s[i] == '<') depth++;
        else if (s[i] == '>') depth--;
        else if (s[i] == ',' && depth == 0) { comma = i; break; }
    }
    if (comma == 0) return false;
    size_t dl = comma - 3, cl = (n - 1) - (comma + 1);
    if (dl == 0 || cl == 0) return false;
    char *tmp = (char *)malloc(n + 1);
    if (!tmp) return false;
    memcpy(tmp, s, n + 1);
    uint32_t dom = strpool_intern(sp, tmp + 3, (uint32_t)dl);
    uint32_t cod = strpool_intern(sp, tmp + comma + 1, (uint32_t)cl);
    free(tmp);
    if (out_dom) *out_dom = dom;
    if (out_cod) *out_cod = cod;
    return true;
}

static uint32_t ty_make_fn_sym(StrPool *sp, uint32_t dom, uint32_t cod) {
    if (!sp || !dom || !cod) return 0;
    const char *ds = strpool_get(sp, dom);
    const char *cs = strpool_get(sp, cod);
    size_t dl = strlen(ds), cl = strlen(cs);
    char *out = (char *)malloc(dl + cl + 6);
    if (!out) return 0;
    memcpy(out, "Fn<", 3);
    memcpy(out + 3, ds, dl);
    out[3 + dl] = ',';
    memcpy(out + 4 + dl, cs, cl);
    out[4 + dl + cl] = '>';
    out[5 + dl + cl] = '\0';
    uint32_t res = strpool_intern(sp, out, (uint32_t)(5 + dl + cl));
    free(out);
    return res;
}

static bool ty_sym_has_var(StrPool *sp, uint32_t ty_sym, uint32_t var) {
    if (!ty_sym || !var) return false;
    if (ty_sym == var) return true;
    if (!sp) return false;
    const char *ts = strpool_get(sp, ty_sym);
    if (strncmp(ts, "Fn<", 3) == 0) {
        uint32_t dom = 0, cod = 0;
        if (!ty_split_fn_sym(sp, ty_sym, &dom, &cod)) return true; // fail closed
        return ty_sym_has_var(sp, dom, var) || ty_sym_has_var(sp, cod, var);
    }
    return false;
}

static uint32_t ty_sym_subst(StrPool *sp, uint32_t ty_sym, uint32_t var, uint32_t rep_sym) {
    if (!ty_sym || !var || !rep_sym) return ty_sym;
    if (ty_sym == var) return rep_sym;
    if (!sp) return ty_sym;
    const char *ts = strpool_get(sp, ty_sym);
    if (strncmp(ts, "Fn<", 3) == 0) {
        uint32_t dom = 0, cod = 0;
        if (!ty_split_fn_sym(sp, ty_sym, &dom, &cod)) return 0; // fail closed
        uint32_t nd = ty_sym_subst(sp, dom, var, rep_sym);
        uint32_t nc = ty_sym_subst(sp, cod, var, rep_sym);
        if (nd == 0 || nc == 0) return 0;
        if (nd == dom && nc == cod) return ty_sym;
        return ty_make_fn_sym(sp, nd, nc);
    }
    return ty_sym;
}

static bool pt_has_free_var_sp(StrPool *sp, const PTerm *t, uint32_t var) {
    if (!t) return false;
    if (t->kind == PT_VAR) return t->sym == var;
    if (t->kind == PT_FORALL || t->kind == PT_EXISTS || t->kind == PT_LAM) {
        if (ty_sym_has_var(sp, t->ty_sym, var)) return true;
        if (t->sym == var) return false;
    }
    for (uint32_t i = 0; i < t->nargs; i++) {
        if (pt_has_free_var_sp(sp, t->args[i], var)) return true;
    }
    return false;
}

static bool ty_str_is_univ(StrPool *sp, uint32_t ty_sym) {
    if (!sp || !ty_sym) return false;
    const char *s = strpool_get(sp, ty_sym);
    return strcmp(s, "Type") == 0 || strcmp(s, "Type0") == 0 ||
           strcmp(s, "Type1") == 0 || strcmp(s, "Type2") == 0;
}

static uint32_t ty_sym_subst_all(StrPool *sp, uint32_t ty_sym,
                                 const uint32_t *vars, PTerm **reps, const bool *is_ty, uint32_t nv) {
    if (!ty_sym || nv == 0) return ty_sym;
    for (uint32_t i = 0; i < nv; i++) {
        if (is_ty[i] && vars[i] == ty_sym) {
            if (reps[i] && reps[i]->kind == PT_VAR) return reps[i]->sym;
            return 0; // Fail closed: non-symbolic type replacement cannot be silently ignored
        }
    }
    if (!sp) return ty_sym;
    const char *ts = strpool_get(sp, ty_sym);
    if (strncmp(ts, "Fn<", 3) == 0) {
        uint32_t dom = 0, cod = 0;
        if (!ty_split_fn_sym(sp, ty_sym, &dom, &cod)) return 0; // fail closed
        uint32_t nd = ty_sym_subst_all(sp, dom, vars, reps, is_ty, nv);
        uint32_t nc = ty_sym_subst_all(sp, cod, vars, reps, is_ty, nv);
        if (nd == 0 || nc == 0) return 0;
        if (nd == dom && nc == cod) return ty_sym;
        return ty_make_fn_sym(sp, nd, nc);
    }
    return ty_sym;
}

static PTerm *pt_subst_ex(PArena *pa, StrPool *sp, uint32_t *alpha_seq, PTerm *t, uint32_t var, PTerm *rep, bool is_ty);

static PTerm *pt_subst(PArena *pa, StrPool *sp, uint32_t *alpha_seq, PTerm *t, uint32_t var, PTerm *rep) {
    return pt_subst_ex(pa, sp, alpha_seq, t, var, rep, false);
}

static bool pt_alpha_eq(PArena *pa, StrPool *sp, uint32_t *alpha_seq, const PTerm *a, const PTerm *b) {
    if (!a || !b) return false;
    if (a == b) return true;
    if (a->kind != b->kind) return false;
    if (a->kind == PT_FORALL || a->kind == PT_EXISTS || a->kind == PT_LAM) {
        if (a->ty_sym != b->ty_sym || a->nargs != 1 || b->nargs != 1) return false;
        if (a->sym == b->sym) return pt_alpha_eq(pa, sp, alpha_seq, a->args[0], b->args[0]);
        char buf[32];
        snprintf(buf, sizeof(buf), "#a%u", (*alpha_seq)++);
        uint32_t fresh = strpool_intern_cstr(sp, buf);
        PTerm *fv = pt_var(pa, fresh);
        bool b_is_ty = ty_str_is_univ(sp, a->ty_sym);
        PTerm *ba = pt_subst_ex(pa, sp, alpha_seq, a->args[0], a->sym, fv, b_is_ty);
        PTerm *bb = pt_subst_ex(pa, sp, alpha_seq, b->args[0], b->sym, fv, b_is_ty);
        return pt_alpha_eq(pa, sp, alpha_seq, ba, bb);
    }
    if (a->sym != b->sym || a->ty_sym != b->ty_sym || a->op != b->op || a->ival != b->ival || a->nargs != b->nargs) {
        return false;
    }
    for (uint32_t i = 0; i < a->nargs; i++) {
        if (!pt_alpha_eq(pa, sp, alpha_seq, a->args[i], b->args[i])) return false;
    }
    return true;
}

static bool pt_eq(const PTerm *a, const PTerm *b) {
    if (!a || !b) return false;
    if (a == b) return true;
    if (a->kind != b->kind) return false;
    if (a->sym != b->sym || a->ty_sym != b->ty_sym || a->op != b->op || a->ival != b->ival || a->nargs != b->nargs) {
        return false;
    }
    for (uint32_t i = 0; i < a->nargs; i++) {
        if (!pt_eq(a->args[i], b->args[i])) return false;
    }
    return true;
}

static PTerm *pt_subst_ex(PArena *pa, StrPool *sp, uint32_t *alpha_seq, PTerm *t, uint32_t var, PTerm *rep, bool is_ty) {
    if (!t) return NULL;
    if (t->kind == PT_VAR && t->sym == var) return rep;
    if (t->kind == PT_FORALL || t->kind == PT_EXISTS || t->kind == PT_LAM) {
        uint32_t nty = t->ty_sym;
        if (is_ty && ty_sym_has_var(sp, t->ty_sym, var)) {
            if (!rep || rep->kind != PT_VAR) return NULL;
            nty = ty_sym_subst(sp, t->ty_sym, var, rep->sym);
            if (nty == 0) return NULL;
        }
        if (t->sym == var) {
            return (nty == t->ty_sym) ? t : pt_quant(pa, t->kind, t->sym, nty, t->args[0]);
        }
        uint32_t bvar = t->sym;
        PTerm *body = t->args[0];
        if (sp && alpha_seq && pt_has_free_var_sp(sp, rep, bvar)) {
            char buf[32];
            snprintf(buf, sizeof(buf), "#a%u", (*alpha_seq)++);
            uint32_t fresh = strpool_intern_cstr(sp, buf);
            bool b_is_ty = ty_str_is_univ(sp, t->ty_sym);
            body = pt_subst_ex(pa, sp, alpha_seq, body, bvar, pt_var(pa, fresh), b_is_ty);
            if (!body) return NULL;
            bvar = fresh;
        }
        PTerm *nb = pt_subst_ex(pa, sp, alpha_seq, body, var, rep, is_ty);
        if (!nb) return NULL;
        if (bvar == t->sym && nty == t->ty_sym && nb == t->args[0]) return t;
        return pt_quant(pa, t->kind, bvar, nty, nb);
    }
    if (t->nargs == 0) return t;
    PTerm *args[32];
    uint32_t n = t->nargs < 32 ? t->nargs : 32;
    bool changed = false;
    for (uint32_t i = 0; i < n; i++) {
        args[i] = pt_subst_ex(pa, sp, alpha_seq, t->args[i], var, rep, is_ty);
        if (!args[i]) return NULL;
        if (args[i] != t->args[i]) changed = true;
    }
    if (!changed) return t;
    PTerm *r = pt_call(pa, t->kind, t->sym, args, n);
    r->ty_sym = t->ty_sym;
    r->op = t->op;
    r->ival = t->ival;
    return r;
}

static PTerm *pt_subst_all_ex(PArena *pa, StrPool *sp, uint32_t *alpha_seq,
                              PTerm *t, const uint32_t *vars, PTerm **reps, const bool *is_ty, uint32_t nv) {
    if (!t) return NULL;
    if (t->kind == PT_VAR) {
        for (uint32_t i = 0; i < nv; i++) {
            if (vars[i] == t->sym) return reps[i];
        }
        return t;
    }
    if (t->kind == PT_FORALL || t->kind == PT_EXISTS || t->kind == PT_LAM) {
        if (nv > 64) return NULL;
        uint32_t nty = ty_sym_subst_all(sp, t->ty_sym, vars, reps, is_ty, nv);
        if (t->ty_sym != 0 && nty == 0) return NULL;
        uint32_t fvars[64];
        PTerm *freps[64];
        bool fis_ty[64];
        uint32_t fnv = 0;
        bool need_alpha = false;
        for (uint32_t i = 0; i < nv; i++) {
            if (vars[i] == t->sym) continue;
            fvars[fnv] = vars[i];
            freps[fnv] = reps[i];
            fis_ty[fnv] = is_ty[i];
            if (pt_has_free_var_sp(sp, reps[i], t->sym)) need_alpha = true;
            fnv++;
        }
        if (fnv == 0) {
            return (nty == t->ty_sym) ? t : pt_quant(pa, t->kind, t->sym, nty, t->args[0]);
        }
        uint32_t bvar = t->sym;
        PTerm *body = t->args[0];
        if (need_alpha && sp && alpha_seq) {
            char buf[32];
            snprintf(buf, sizeof(buf), "#a%u", (*alpha_seq)++);
            uint32_t fresh = strpool_intern_cstr(sp, buf);
            bool b_is_ty = ty_str_is_univ(sp, t->ty_sym);
            body = pt_subst_ex(pa, sp, alpha_seq, body, bvar, pt_var(pa, fresh), b_is_ty);
            if (!body) return NULL;
            bvar = fresh;
        }
        PTerm *nb = pt_subst_all_ex(pa, sp, alpha_seq, body, fvars, freps, fis_ty, fnv);
        if (!nb) return NULL;
        if (bvar == t->sym && nty == t->ty_sym && nb == t->args[0]) return t;
        return pt_quant(pa, t->kind, bvar, nty, nb);
    }
    if (t->nargs == 0) return t;
    PTerm *args[32];
    uint32_t n = t->nargs < 32 ? t->nargs : 32;
    bool changed = false;
    for (uint32_t i = 0; i < n; i++) {
        args[i] = pt_subst_all_ex(pa, sp, alpha_seq, t->args[i], vars, reps, is_ty, nv);
        if (!args[i]) return NULL;
        if (args[i] != t->args[i]) changed = true;
    }
    if (!changed) return t;
    PTerm *r = pt_call(pa, t->kind, t->sym, args, n);
    r->ty_sym = t->ty_sym;
    r->op = t->op;
    r->ival = t->ival;
    return r;
}

static PTerm *pt_rewrite(PArena *pa, StrPool *sp, PTerm *t, const PTerm *from, PTerm *to) {
    if (!t) return NULL;
    if (pt_eq(t, from)) return to;
    if (t->kind == PT_FORALL || t->kind == PT_EXISTS || t->kind == PT_LAM) {
        if (pt_has_free_var_sp(sp, from, t->sym) || pt_has_free_var_sp(sp, to, t->sym)) return t;
        PTerm *nb = pt_rewrite(pa, sp, t->args[0], from, to);
        return (nb == t->args[0]) ? t : pt_quant(pa, t->kind, t->sym, t->ty_sym, nb);
    }
    if (t->nargs == 0) return t;
    PTerm *args[32];
    uint32_t n = t->nargs < 32 ? t->nargs : 32;
    bool changed = false;
    for (uint32_t i = 0; i < n; i++) {
        args[i] = pt_rewrite(pa, sp, t->args[i], from, to);
        if (args[i] != t->args[i]) changed = true;
    }
    if (!changed) return t;
    PTerm *r = pt_call(pa, t->kind, t->sym, args, n);
    r->ty_sym = t->ty_sym;
    r->op = t->op;
    r->ival = t->ival;
    return r;
}

typedef struct {
    uint32_t name;
    uint32_t node;
    int univ_level;        // 0 = Prop, 1 = Type0, 2 = Type1, 3 = Type2
    uint32_t idx_count;    // 0 = plain data inductive, 1..8 = indexed inductive family
    uint32_t idx_syms[8];
    uint32_t idx_tys[8];
    uint32_t var_count;
    uint32_t vars[64];
    uint32_t var_arity[64];
    uint32_t var_param_syms[64][24];
    uint32_t var_field_tys[64][24];
    PTerm *var_field_hyps[64][24];
    PTerm *var_ret_idxs[64][8];
} PInductive;

typedef struct {
    uint32_t name;
    uint32_t node;
    uint32_t param_count;
    uint32_t params[16];
    uint32_t param_tys[16];
    uint32_t ret_ty;
    uint32_t body;
    int dec_idx;           // decreasing inductive param index (-1 if non-recursive)
    bool is_opaque;
    bool verified;
} PTotalFn;

typedef struct {
    uint32_t name;
    uint32_t node;
    uint32_t param_count;
    uint32_t param_syms[32];
    uint32_t param_tys[32];
    PTerm *param_hyps[32];
    PTerm *goal;
} PTheorem;

typedef struct {
    uint32_t var;
    uint32_t ty;
    PTerm *hyp;
    uint32_t smaller_of;
} PCtxEntry;

// Simple growable string buffer for `.ramacert` proof certificate output
typedef struct {
    char *data;
    size_t len;
    size_t cap;
} CertBuf;

static void cb_append(CertBuf *b, const char *s) {
    if (!b || !s) return;
    size_t sl = strlen(s);
    if (b->len + sl + 1 > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 4096;
        while (ncap < b->len + sl + 1) ncap *= 2;
        b->data = (char *)realloc(b->data, ncap);
        b->cap = ncap;
    }
    memcpy(b->data + b->len, s, sl);
    b->len += sl;
    b->data[b->len] = '\0';
}

static void cb_append_i128(CertBuf *b, __int128 v) {
    if (!b) return;
    char tmp[64];
    bool neg = false;
    unsigned __int128 u;
    if (v < 0) { neg = true; u = (unsigned __int128)(-(v + 1)) + 1; }
    else u = (unsigned __int128)v;
    int pos = 63;
    tmp[pos--] = '\0';
    if (u == 0) tmp[pos--] = '0';
    while (u > 0) { tmp[pos--] = (char)('0' + (u % 10)); u /= 10; }
    if (neg) tmp[pos--] = '-';
    cb_append(b, tmp + pos + 1);
}

typedef struct {
    Ast *ast;
    Diag *diag;
    PArena pa;
    uint32_t sym_i64;
    uint32_t sym_Int;
    uint32_t sym_bool;
    uint32_t sym_num_lit; // sentinel for polymorphic integer literal (unifies with i64 or Int)
    uint32_t alpha_seq;
    PInductive *inds;
    uint32_t ind_count;
    uint32_t ind_cap;
    PTotalFn *fns;
    uint32_t fn_count;
    uint32_t fn_cap;
    PTheorem *thms;
    uint32_t thm_count;
    uint32_t thm_cap;
    PCtxEntry ctx[256];
    uint32_t ctx_len;
    uint32_t unfolded_fns[64];
    uint32_t unfolded_len;
    uint32_t cur_thm_name;
    uint32_t cur_thm_params[32];
    uint32_t cur_thm_nparams;
    int cur_thm_dec_idx;
    uint32_t pos_vars[32];
    uint32_t pos_vars_len;
    uint32_t *tfn_nd_ty;
    uint32_t *tfn_nd_dom;
    uint32_t tfn_nd_cap;
    ProofStats *stats;
    bool emit_cert;
    CertBuf cert;
} ProofKernel;

static bool is_ctor_ex(const ProofKernel *pk, uint32_t sym, PInductive **out_ind,
                       uint32_t *out_arity, uint32_t *out_vidx) {
    if (sym == 0) return false;
    for (uint32_t i = 0; i < pk->ind_count; i++) {
        if (pk->inds[i].name == 0) continue;
        for (uint32_t v = 0; v < pk->inds[i].var_count; v++) {
            if (pk->inds[i].vars[v] == sym) {
                if (out_ind) *out_ind = (PInductive *)&pk->inds[i];
                if (out_arity) *out_arity = pk->inds[i].var_arity[v];
                if (out_vidx) *out_vidx = v;
                return true;
            }
        }
    }
    return false;
}

static bool is_ctor(const ProofKernel *pk, uint32_t sym, PInductive **out_ind, uint32_t *out_arity) {
    return is_ctor_ex(pk, sym, out_ind, out_arity, NULL);
}

static PInductive *find_ind(ProofKernel *pk, uint32_t name) {
    if (name == 0) return NULL;
    for (uint32_t i = 0; i < pk->ind_count; i++) {
        if (pk->inds[i].name == name) return &pk->inds[i];
    }
    return NULL;
}

static PTotalFn *find_total_fn(ProofKernel *pk, uint32_t name) {
    if (name == 0) return NULL;
    for (uint32_t i = 0; i < pk->fn_count; i++) {
        if (pk->fns[i].name == name) return &pk->fns[i];
    }
    return NULL;
}

static PTheorem *find_thm(ProofKernel *pk, uint32_t name) {
    if (name == 0) return NULL;
    for (uint32_t i = 0; i < pk->thm_count; i++) {
        if (pk->thms[i].name == name) return &pk->thms[i];
    }
    return NULL;
}

static bool pk_is_numeric_ty(const ProofKernel *pk, uint32_t ty) {
    return ty == pk->sym_i64 || ty == pk->sym_Int || ty == pk->sym_num_lit;
}

static uint32_t pk_unify_ty(const ProofKernel *pk, uint32_t a, uint32_t b) {
    if (a == 0 || b == 0) return 0;
    if (a == b) return a;
    if (a == pk->sym_num_lit && (b == pk->sym_i64 || b == pk->sym_Int)) return b;
    if (b == pk->sym_num_lit && (a == pk->sym_i64 || a == pk->sym_Int)) return a;
    return 0;
}

static int pk_univ_level(const ProofKernel *pk, uint32_t ty) {
    if (ty == 0) return -1;
    const char *s = strpool_get(pk->ast->sp, ty);
    if (strcmp(s, "Prop") == 0) return 0;
    if (strcmp(s, "Type0") == 0 || strcmp(s, "Type") == 0) return 1;
    if (strcmp(s, "Type1") == 0) return 2;
    if (strcmp(s, "Type2") == 0) return 3;
    return -1;
}

static bool pk_split_fn_ty(ProofKernel *pk, uint32_t ty, uint32_t *out_dom, uint32_t *out_cod) {
    return ty_split_fn_sym(pk->ast->sp, ty, out_dom, out_cod);
}

static bool pk_ctx_is_ty_var(const ProofKernel *pk, uint32_t ty) {
    for (int i = (int)pk->ctx_len - 1; i >= 0; i--) {
        if (pk->ctx[i].var == ty && pk_univ_level(pk, pk->ctx[i].ty) >= 1) return true;
    }
    return false;
}

static bool pk_is_valid_value_ty(ProofKernel *pk, uint32_t ty) {
    if (ty == 0) return false;
    if (ty == pk->sym_i64 || ty == pk->sym_Int || ty == pk->sym_bool) return true;
    if (pk_univ_level(pk, ty) >= 0) return true;
    if (pk_ctx_is_ty_var(pk, ty)) return true;
    PInductive *ind = find_ind(pk, ty);
    if (ind && ind->idx_count == 0) return true;
    uint32_t dom = 0, cod = 0;
    if (pk_split_fn_ty(pk, ty, &dom, &cod)) {
        return pk_is_valid_value_ty(pk, dom) && pk_is_valid_value_ty(pk, cod);
    }
    return false;
}

static bool pk_is_internal_name(const ProofKernel *pk, uint32_t sym) {
    if (!sym) return false;
    const char *s = strpool_get(pk->ast->sp, sym);
    return s[0] == '#' || (s[0] == '_' && s[1] == '_' && s[2] == 'a');
}

static bool pk_is_reserved_type_name(const ProofKernel *pk, uint32_t sym) {
    if (!sym) return true;
    const char *s = strpool_get(pk->ast->sp, sym);
    if (s[0] == '#' || (s[0] == '_' && s[1] == '_' && s[2] == 'a')) return true;
    if (strchr(s, '<') || strchr(s, '>') || strchr(s, ',') || strchr(s, '#')) return true;
    return strcmp(s, "i64") == 0 || strcmp(s, "Int") == 0 || strcmp(s, "bool") == 0 ||
           strcmp(s, "f64") == 0 || strcmp(s, "str") == 0 || strcmp(s, "ptr") == 0 ||
           strcmp(s, "unit") == 0 || strcmp(s, "Prop") == 0 || strcmp(s, "Type") == 0 ||
           strcmp(s, "Type0") == 0 || strcmp(s, "Type1") == 0 || strcmp(s, "Type2") == 0 ||
           strcmp(s, "Fn") == 0 || strcmp(s, "Eq") == 0 || strcmp(s, "And") == 0 ||
           strcmp(s, "Or") == 0 || strcmp(s, "Not") == 0 || strcmp(s, "False") == 0 ||
           strcmp(s, "True") == 0 || strcmp(s, "Exists") == 0 || strcmp(s, "Forall") == 0 ||
           strcmp(s, "__num_lit") == 0 || strcmp(s, "_") == 0;
}

static bool pk_is_bad_binder(ProofKernel *pk, uint32_t sym) {
    if (!sym) return true;
    return pk_is_reserved_type_name(pk, sym) || find_ind(pk, sym) != NULL || is_ctor(pk, sym, NULL, NULL);
}

static int find_ind_idx(const ProofKernel *pk, uint32_t name) {
    if (name == 0) return -1;
    for (uint32_t i = 0; i < pk->ind_count; i++) {
        if (pk->inds[i].name == name) return (int)i;
    }
    return -1;
}

static bool pk_check_no_forward_ty(ProofKernel *pk, uint32_t max_idx, uint32_t ty) {
    if (!ty) return true;
    int oi = find_ind_idx(pk, ty);
    if (oi >= 0 && (uint32_t)oi > max_idx) return false;
    uint32_t dom = 0, cod = 0;
    if (pk_split_fn_ty(pk, ty, &dom, &cod)) {
        return pk_check_no_forward_ty(pk, max_idx, dom) && pk_check_no_forward_ty(pk, max_idx, cod);
    }
    return true;
}

static bool pk_check_no_forward_prop(ProofKernel *pk, uint32_t max_idx, const PTerm *p) {
    if (!p) return true;
    if (p->kind == PT_FAM) {
        int oi = find_ind_idx(pk, p->sym);
        if (oi >= 0 && (uint32_t)oi > max_idx) return false;
    }
    if (p->kind == PT_FORALL || p->kind == PT_EXISTS || p->kind == PT_LAM) {
        if (!pk_check_no_forward_ty(pk, max_idx, p->ty_sym)) return false;
    }
    for (uint32_t i = 0; i < p->nargs; i++) {
        if (!pk_check_no_forward_prop(pk, max_idx, p->args[i])) return false;
    }
    return true;
}

// Strict positivity check: forbids `ind_name` appearing to the left of any arrow (`Fn<dom, cod>`)
static bool pk_check_strict_pos_ty(ProofKernel *pk, uint32_t ind_name, uint32_t ty, bool in_neg) {
    if (ty == 0) return true;
    if (ty == ind_name) return !in_neg;
    uint32_t dom = 0, cod = 0;
    if (pk_split_fn_ty(pk, ty, &dom, &cod)) {
        // Strict positivity: ind_name MUST NOT occur anywhere inside `dom` (even doubly negated!)
        return pk_check_strict_pos_ty(pk, ind_name, dom, true) &&
               pk_check_strict_pos_ty(pk, ind_name, cod, in_neg);
    }
    return true;
}

static bool pk_check_strict_pos_prop(ProofKernel *pk, uint32_t ind_name, const PTerm *p, bool in_neg) {
    if (!p) return true;
    if (p->kind == PT_FAM && p->sym == ind_name) return !in_neg;
    if (p->kind == PT_IMP) {
        return pk_check_strict_pos_prop(pk, ind_name, p->args[0], true) &&
               pk_check_strict_pos_prop(pk, ind_name, p->args[1], in_neg);
    }
    if (p->kind == PT_NOT) {
        return pk_check_strict_pos_prop(pk, ind_name, p->args[0], true);
    }
    if (p->kind == PT_FORALL || p->kind == PT_EXISTS) {
        if (!pk_check_strict_pos_ty(pk, ind_name, p->ty_sym, true)) return false;
        return pk_check_strict_pos_prop(pk, ind_name, p->args[0], in_neg);
    }
    for (uint32_t i = 0; i < p->nargs; i++) {
        if (!pk_check_strict_pos_prop(pk, ind_name, p->args[i], in_neg)) return false;
    }
    return true;
}

// Universe stratification check for inductive field types:
// No constructor of `ind` (at universe `ind->univ_level`) may contain a universe >= `ind->univ_level`
// or an inductive living at a strictly higher universe.
static bool pk_check_univ_ty(ProofKernel *pk, int target_lvl, uint32_t ty) {
    if (ty == 0) return true;
    int ul = pk_univ_level(pk, ty);
    if (ul >= 0) return ul < target_lvl;
    PInductive *other = find_ind(pk, ty);
    if (other && other->univ_level > target_lvl && target_lvl > 0) return false;
    uint32_t dom = 0, cod = 0;
    if (pk_split_fn_ty(pk, ty, &dom, &cod)) {
        return pk_check_univ_ty(pk, target_lvl, dom) && pk_check_univ_ty(pk, target_lvl, cod);
    }
    return true;
}

static bool pk_is_fn_unfolded(const ProofKernel *pk, uint32_t sym) {
    for (uint32_t i = 0; i < pk->unfolded_len; i++) {
        if (pk->unfolded_fns[i] == sym) return true;
    }
    return false;
}

static bool pk_ctx_has_var(const ProofKernel *pk, uint32_t sym) {
    for (uint32_t i = 0; i < pk->ctx_len; i++) {
        if (pk->ctx[i].var == sym) return true;
    }
    return false;
}

// Strict type inference for value PTerms (returns 0 on unbound var, impure fn, or type mismatch)
static uint32_t pk_infer_term_ty(ProofKernel *pk, const PTerm *t) {
    if (!t) return 0;
    switch (t->kind) {
    case PT_INT:  return t->ty_sym ? t->ty_sym : pk->sym_num_lit;
    case PT_BOOL: return pk->sym_bool;
    case PT_VAR: {
        for (int i = (int)pk->ctx_len - 1; i >= 0; i--) {
            if (pk->ctx[i].var == t->sym) return pk->ctx[i].ty;
        }
        return 0;
    }
    case PT_CTOR: {
        PInductive *ind = NULL;
        uint32_t arity = 0, vidx = 0;
        if (!is_ctor_ex(pk, t->sym, &ind, &arity, &vidx)) return 0;
        if (ind->idx_count > 0 || t->nargs != arity) return 0;
        for (uint32_t i = 0; i < t->nargs; i++) {
            uint32_t aty = pk_infer_term_ty(pk, t->args[i]);
            uint32_t exp = (i < 24) ? ind->var_field_tys[vidx][i] : 0;
            if (exp == 0 || pk_unify_ty(pk, aty, exp) == 0) return 0;
        }
        return ind->name;
    }
    case PT_APP: {
        PTotalFn *tf = find_total_fn(pk, t->sym);
        if (!tf || !tf->verified || t->nargs != tf->param_count) return 0;
        for (uint32_t i = 0; i < t->nargs; i++) {
            uint32_t aty = pk_infer_term_ty(pk, t->args[i]);
            if (tf->param_tys[i] == 0 || pk_unify_ty(pk, aty, tf->param_tys[i]) == 0) return 0;
        }
        return tf->ret_ty;
    }
    case PT_HAPP: {
        if (t->nargs != 2) return 0;
        uint32_t fty = pk_infer_term_ty(pk, t->args[0]);
        uint32_t dom = 0, cod = 0;
        if (!pk_split_fn_ty(pk, fty, &dom, &cod)) return 0;
        uint32_t aty = pk_infer_term_ty(pk, t->args[1]);
        if (pk_unify_ty(pk, aty, dom) == 0) return 0;
        return cod;
    }
    case PT_LAM: {
        if (t->nargs != 1 || !pk_is_valid_value_ty(pk, t->ty_sym) || pk_is_bad_binder(pk, t->sym)) return 0;
        if (pk->ctx_len >= 256) return 0;
        uint32_t bsym = t->sym;
        PTerm *body = t->args[0];
        if (pk_ctx_has_var(pk, bsym)) {
            char fbuf[32];
            uint32_t fsym = 0;
            do {
                snprintf(fbuf, sizeof(fbuf), "#l%u", ++pk->alpha_seq);
                fsym = strpool_intern_cstr(pk->ast->sp, fbuf);
            } while (pk_ctx_has_var(pk, fsym) || pt_has_free_var_sp(pk->ast->sp, body, fsym));
            body = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, body, bsym,
                               pt_var(&pk->pa, fsym), ty_str_is_univ(pk->ast->sp, t->ty_sym));
            if (!body) return 0;
            bsym = fsym;
        }
        uint32_t saved = pk->ctx_len;
        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
        memset(e, 0, sizeof(*e));
        e->var = bsym;
        e->ty = t->ty_sym;
        uint32_t rty = pk_infer_term_ty(pk, body);
        pk->ctx_len = saved;
        if (rty == 0) return 0;
        if (rty == pk->sym_num_lit) rty = pk->sym_Int;
        if (ty_sym_has_var(pk->ast->sp, rty, bsym)) return 0; // non-dependent Fn<dom,cod> cannot bind bsym in cod
        return ty_make_fn_sym(pk->ast->sp, t->ty_sym, rty);
    }
    case PT_BINOP: {
        if (t->nargs != 2) return 0;
        uint32_t lt = pk_infer_term_ty(pk, t->args[0]);
        uint32_t rt = pk_infer_term_ty(pk, t->args[1]);
        uint32_t ut = pk_unify_ty(pk, lt, rt);
        if (ut == 0) return 0;
        switch (t->op) {
        case TOK_PLUS: case TOK_MINUS: case TOK_STAR: case TOK_SLASH: case TOK_PERCENT:
            return pk_is_numeric_ty(pk, ut) ? ut : 0;
        case TOK_AMP: case TOK_PIPE: case TOK_CARET: case TOK_SHL: case TOK_SHR:
            return (ut == pk->sym_i64 || ut == pk->sym_num_lit) ? pk->sym_i64 : 0;
        case TOK_LT: case TOK_LE: case TOK_GT: case TOK_GE:
            return pk_is_numeric_ty(pk, ut) ? pk->sym_bool : 0;
        case TOK_EQEQ: case TOK_NEQ:
            return pk->sym_bool;
        case TOK_ANDAND: case TOK_OROR:
            return (ut == pk->sym_bool) ? pk->sym_bool : 0;
        default:
            return 0;
        }
    }
    case PT_NOT: {
        if (t->nargs != 1) return 0;
        return (pk_infer_term_ty(pk, t->args[0]) == pk->sym_bool) ? pk->sym_bool : 0;
    }
    default:
        return 0;
    }
}

// Strictly type-check and scope-check a proposition PTerm
static bool pk_check_prop(ProofKernel *pk, const PTerm *p, uint32_t line) {
    if (!p) {
        diag_error(pk->diag, pk->ast->filename, line, "proof_type_mismatch",
                   "missing or invalid proposition term");
        return false;
    }
    switch (p->kind) {
    case PT_TRUE:
    case PT_FALSE:
        return true;
    case PT_EQ: {
        uint32_t lt = pk_infer_term_ty(pk, p->args[0]);
        uint32_t rt = pk_infer_term_ty(pk, p->args[1]);
        if (pk_unify_ty(pk, lt, rt) == 0) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_type_mismatch",
                       "ill-typed, impure, or unbound term inside Eq(...) proposition");
            return false;
        }
        return true;
    }
    case PT_LE:
    case PT_LT: {
        uint32_t lt = pk_infer_term_ty(pk, p->args[0]);
        uint32_t rt = pk_infer_term_ty(pk, p->args[1]);
        uint32_t ut = pk_unify_ty(pk, lt, rt);
        if (!pk_is_numeric_ty(pk, ut)) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_type_mismatch",
                       "inequality proposition requires matching i64 or Int terms");
            return false;
        }
        return true;
    }
    case PT_AND:
    case PT_OR:
    case PT_IMP:
        return pk_check_prop(pk, p->args[0], line) && pk_check_prop(pk, p->args[1], line);
    case PT_NOT:
        return pk_check_prop(pk, p->args[0], line);
    case PT_FORALL:
    case PT_EXISTS: {
        if (pk_is_bad_binder(pk, p->sym)) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_reserved_name",
                       "quantifier binder cannot use a reserved type, inductive, constructor, or internal name");
            return false;
        }
        if (!pk_is_valid_value_ty(pk, p->ty_sym)) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_unknown_type",
                       "quantifier binder has unknown or invalid value type");
            return false;
        }
        if (pk->ctx_len >= 256) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_ctx_limit",
                       "proof context exceeded maximum nesting depth (256)");
            return false;
        }
        uint32_t bsym = p->sym;
        PTerm *body = p->args[0];
        if (pk_ctx_has_var(pk, bsym)) {
            char fbuf[32];
            uint32_t fsym = 0;
            do {
                snprintf(fbuf, sizeof(fbuf), "#l%u", ++pk->alpha_seq);
                fsym = strpool_intern_cstr(pk->ast->sp, fbuf);
            } while (pk_ctx_has_var(pk, fsym) || pt_has_free_var_sp(pk->ast->sp, body, fsym));
            body = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, body, bsym,
                               pt_var(&pk->pa, fsym), ty_str_is_univ(pk->ast->sp, p->ty_sym));
            if (!body) {
                diag_error(pk->diag, pk->ast->filename, line, "proof_subst_failed",
                           "quantifier binder alpha-renaming failed");
                return false;
            }
            bsym = fsym;
        }
        uint32_t saved = pk->ctx_len;
        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
        memset(e, 0, sizeof(*e));
        e->var = bsym;
        e->ty = p->ty_sym;
        bool ok = pk_check_prop(pk, body, line);
        pk->ctx_len = saved;
        return ok;
    }
    case PT_FAM: {
        PInductive *ind = find_ind(pk, p->sym);
        if (!ind || ind->idx_count == 0) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_unknown_family",
                       "unknown indexed inductive family in proposition");
            return false;
        }
        if (p->nargs != ind->idx_count) {
            diag_error(pk->diag, pk->ast->filename, line, "proof_family_arity",
                       "indexed inductive family argument count mismatch");
            return false;
        }
        for (uint32_t i = 0; i < ind->idx_count; i++) {
            uint32_t aty = pk_infer_term_ty(pk, p->args[i]);
            if (pk_unify_ty(pk, aty, ind->idx_tys[i]) == 0) {
                diag_error(pk->diag, pk->ast->filename, line, "proof_type_mismatch",
                           "indexed inductive family index argument type mismatch");
                return false;
            }
        }
        return true;
    }
    default:
        diag_error(pk->diag, pk->ast->filename, line, "proof_type_mismatch",
                   "invalid proposition form in proof signature or goal");
        return false;
    }
}

// Check if a numeric PTerm is division/modulo-trap free (safe for `0 * x -> 0` simplification)
static bool pt_is_div_free(const PTerm *t) {
    if (!t) return false;
    if (t->kind == PT_BINOP) {
        if (t->op == TOK_SLASH || t->op == TOK_PERCENT) {
            if (t->nargs != 2) return false;
            if (t->args[1]->kind != PT_INT || t->args[1]->ival == 0) return false;
            if (t->args[1]->ival == -1) return false; // guard INT64_MIN / -1
        }
    }
    for (uint32_t i = 0; i < t->nargs; i++) {
        if (!pt_is_div_free(t->args[i])) return false;
    }
    return true;
}

// Convert AST expression/proposition into kernel PTerm
static PTerm *ast_to_pterm(ProofKernel *pk, uint32_t nd) {
    if (!nd) return pt_new(&pk->pa, PT_TRUE);
    Node *n = &pk->ast->nodes[nd];
    switch (n->kind) {
    case ND_INT:  return pt_int(&pk->pa, n->ival);
    case ND_BOOL: return pt_bool(&pk->pa, n->ival);
    case ND_IDENT: {
        const char *s = strpool_get(pk->ast->sp, n->sym);
        if (strcmp(s, "False") == 0) return pt_new(&pk->pa, PT_FALSE);
        if (strcmp(s, "True") == 0) return pt_new(&pk->pa, PT_TRUE);
        if (is_ctor(pk, n->sym, NULL, NULL)) {
            return pt_call(&pk->pa, PT_CTOR, n->sym, NULL, 0);
        }
        return pt_var(&pk->pa, n->sym);
    }
    case ND_BINOP: {
        PTerm *a = ast_to_pterm(pk, n->a);
        PTerm *b = ast_to_pterm(pk, n->b);
        if (!a || !b) return NULL;
        return pt_bin(&pk->pa, PT_BINOP, n->op, a, b);
    }
    case ND_UNOP: {
        PTerm *a = ast_to_pterm(pk, n->a);
        if (!a) return NULL;
        if (n->op == TOK_MINUS) {
            return pt_bin(&pk->pa, PT_BINOP, TOK_MINUS, pt_int(&pk->pa, 0), a);
        }
        if (n->op == TOK_BANG) {
            return pt_call(&pk->pa, PT_NOT, 0, &a, 1);
        }
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_unsupported_term",
                   "unsupported unary operator in proof term");
        return NULL;
    }
    case ND_CALL: {
        const char *cn = strpool_get(pk->ast->sp, n->sym);
        if (strcmp(cn, "Exists") == 0 && n->kids_len == 3) {
            uint32_t vn = pk->ast->kids[n->kids_off];
            uint32_t tn = pk->ast->kids[n->kids_off + 1];
            uint32_t bn = pk->ast->kids[n->kids_off + 2];
            if (pk->ast->nodes[vn].kind == ND_IDENT && pk->ast->nodes[tn].kind == ND_IDENT) {
                uint32_t saved = pk->ctx_len;
                if (pk->ctx_len < 256) {
                    PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                    memset(e, 0, sizeof(*e));
                    e->var = pk->ast->nodes[vn].sym;
                    e->ty = pk->ast->nodes[tn].sym;
                }
                PTerm *body = ast_to_pterm(pk, bn);
                pk->ctx_len = saved;
                if (!body) return NULL;
                return pt_quant(&pk->pa, PT_EXISTS, pk->ast->nodes[vn].sym, pk->ast->nodes[tn].sym, body);
            }
        }
        if (strcmp(cn, "app") == 0 && n->kids_len == 2) {
            PTerm *fn_t = ast_to_pterm(pk, pk->ast->kids[n->kids_off]);
            PTerm *arg_t = ast_to_pterm(pk, pk->ast->kids[n->kids_off + 1]);
            if (!fn_t || !arg_t) return NULL;
            return pt_bin(&pk->pa, PT_HAPP, 0, fn_t, arg_t);
        }
        PTerm *args[32];
        if (n->kids_len > 32) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_unsupported_term",
                       "too many arguments in proof term call");
            return NULL;
        }
        uint32_t na = n->kids_len;
        for (uint32_t i = 0; i < na; i++) {
            args[i] = ast_to_pterm(pk, pk->ast->kids[n->kids_off + i]);
            if (!args[i]) return NULL;
        }
        PInductive *fam = find_ind(pk, n->sym);
        if (fam && fam->idx_count > 0) {
            return pt_call(&pk->pa, PT_FAM, n->sym, args, na);
        }
        // Higher-order call `f(x)` where `f` is a local variable in scope (check BEFORE global total fn!)
        if (na == 1 && !is_ctor(pk, n->sym, NULL, NULL)) {
            for (int ci = (int)pk->ctx_len - 1; ci >= 0; ci--) {
                if (pk->ctx[ci].var == n->sym && pk->ctx[ci].hyp == NULL) {
                    return pt_bin(&pk->pa, PT_HAPP, 0, pt_var(&pk->pa, n->sym), args[0]);
                }
            }
        }
        PTermKind tk = is_ctor(pk, n->sym, NULL, NULL) ? PT_CTOR : PT_APP;
        return pt_call(&pk->pa, tk, n->sym, args, na);
    }
    case ND_LAMBDA: {
        if (n->kids_len == 1) {
            uint32_t pn = pk->ast->kids[n->kids_off];
            uint32_t vsym = pk->ast->nodes[pn].sym;
            uint32_t vty = pk->ast->nodes[pn].sym2;
            uint32_t saved = pk->ctx_len;
            if (pk->ctx_len < 256) {
                PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                memset(e, 0, sizeof(*e));
                e->var = vsym;
                e->ty = vty;
            }
            PTerm *body = ast_to_pterm(pk, n->a);
            pk->ctx_len = saved;
            if (!body) return NULL;
            return pt_quant(&pk->pa, PT_LAM, vsym, vty, body);
        }
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_unsupported_term",
                   "lambda in proof term expects a single parameter");
        return NULL;
    }
    case ND_P_EQ: {
        PTerm *a = ast_to_pterm(pk, n->a), *b = ast_to_pterm(pk, n->b);
        return (a && b) ? pt_bin(&pk->pa, PT_EQ, 0, a, b) : NULL;
    }
    case ND_P_AND: {
        PTerm *a = ast_to_pterm(pk, n->a), *b = ast_to_pterm(pk, n->b);
        return (a && b) ? pt_bin(&pk->pa, PT_AND, 0, a, b) : NULL;
    }
    case ND_P_OR: {
        PTerm *a = ast_to_pterm(pk, n->a), *b = ast_to_pterm(pk, n->b);
        return (a && b) ? pt_bin(&pk->pa, PT_OR, 0, a, b) : NULL;
    }
    case ND_P_NOT: {
        PTerm *a = ast_to_pterm(pk, n->a);
        return a ? pt_call(&pk->pa, PT_NOT, 0, &a, 1) : NULL;
    }
    case ND_P_IMPLIES: {
        PTerm *a = ast_to_pterm(pk, n->a), *b = ast_to_pterm(pk, n->b);
        return (a && b) ? pt_bin(&pk->pa, PT_IMP, 0, a, b) : NULL;
    }
    case ND_P_FORALL: {
        uint32_t saved = pk->ctx_len;
        if (pk->ctx_len < 256) {
            PCtxEntry *e = &pk->ctx[pk->ctx_len++];
            memset(e, 0, sizeof(*e));
            e->var = n->sym;
            e->ty = n->sym2;
        }
        PTerm *body = ast_to_pterm(pk, n->a);
        pk->ctx_len = saved;
        return body ? pt_quant(&pk->pa, n->op ? PT_EXISTS : PT_FORALL, n->sym, n->sym2, body) : NULL;
    }
    case ND_P_LE: {
        PTerm *a = ast_to_pterm(pk, n->a), *b = ast_to_pterm(pk, n->b);
        return (a && b) ? pt_bin(&pk->pa, PT_LE, 0, a, b) : NULL;
    }
    case ND_P_LT: {
        PTerm *a = ast_to_pterm(pk, n->a), *b = ast_to_pterm(pk, n->b);
        return (a && b) ? pt_bin(&pk->pa, PT_LT, 0, a, b) : NULL;
    }
    case ND_BLOCK:
        if (n->kids_len == 1) {
            uint32_t last = pk->ast->kids[n->kids_off];
            if (pk->ast->nodes[last].kind == ND_EXPR_STMT) return ast_to_pterm(pk, pk->ast->nodes[last].a);
            if (pk->ast->nodes[last].kind == ND_RETURN) return ast_to_pterm(pk, pk->ast->nodes[last].a);
            return ast_to_pterm(pk, last);
        }
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_unsupported_term",
                   "unsupported multi-statement block in proof term expression");
        return NULL;
    default:
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_unsupported_term",
                   "unsupported expression form inside proof term");
        return NULL;
    }
}

// =============================================================================
// Sound Pure Evaluator for Verified `total fn` Bodies
// =============================================================================
typedef struct {
    uint32_t sym;
    PTerm *val;
} PBind;

// Elaborate polymorphic numeric literals (`PT_INT` with `ty_sym == 0`) into their exact
// domain (`i64` vs `Int`), preserving domains across substitution, normalization, and certificates.
static PTerm *pt_elab_domain(ProofKernel *pk, PTerm *t, uint32_t expected_ty) {
    if (!t) return NULL;
    switch (t->kind) {
    case PT_INT: {
        if (t->ty_sym != 0) return t;
        if (expected_ty == pk->sym_i64) return pt_int_ty(&pk->pa, t->ival, pk->sym_i64);
        if (expected_ty == pk->sym_Int) return pt_int_ty(&pk->pa, t->ival, pk->sym_Int);
        return t;
    }
    case PT_BINOP: {
        if (t->nargs != 2) return t;
        uint32_t dom = 0;
        if (t->op == TOK_AMP || t->op == TOK_PIPE || t->op == TOK_CARET ||
            t->op == TOK_SHL || t->op == TOK_SHR) {
            dom = pk->sym_i64;
        } else if (t->op == TOK_PLUS || t->op == TOK_MINUS || t->op == TOK_STAR ||
                   t->op == TOK_SLASH || t->op == TOK_PERCENT) {
            if (expected_ty == pk->sym_i64 || expected_ty == pk->sym_Int) {
                dom = expected_ty;
            } else {
                uint32_t lt = pk_infer_term_ty(pk, t->args[0]);
                uint32_t rt = pk_infer_term_ty(pk, t->args[1]);
                uint32_t ut = pk_unify_ty(pk, lt, rt);
                dom = (ut == pk->sym_i64) ? pk->sym_i64 : (ut == pk->sym_Int) ? pk->sym_Int : 0;
            }
        } else if (t->op == TOK_LT || t->op == TOK_LE || t->op == TOK_GT ||
                   t->op == TOK_GE || t->op == TOK_EQEQ || t->op == TOK_NEQ) {
            uint32_t lt = pk_infer_term_ty(pk, t->args[0]);
            uint32_t rt = pk_infer_term_ty(pk, t->args[1]);
            uint32_t ut = pk_unify_ty(pk, lt, rt);
            dom = (ut == pk->sym_i64) ? pk->sym_i64 :
                  (ut == pk->sym_Int || ut == pk->sym_num_lit) ? pk->sym_Int : 0;
        }
        PTerm *a = pt_elab_domain(pk, t->args[0], dom);
        PTerm *b = pt_elab_domain(pk, t->args[1], dom);
        if (a != t->args[0] || b != t->args[1]) return pt_bin(&pk->pa, PT_BINOP, t->op, a, b);
        return t;
    }
    case PT_EQ: case PT_LE: case PT_LT: {
        if (t->nargs != 2) return t;
        uint32_t lt = pk_infer_term_ty(pk, t->args[0]);
        uint32_t rt = pk_infer_term_ty(pk, t->args[1]);
        uint32_t ut = pk_unify_ty(pk, lt, rt);
        uint32_t dom = (ut == pk->sym_i64) ? pk->sym_i64 :
                       (ut == pk->sym_Int || ut == pk->sym_num_lit) ? pk->sym_Int : 0;
        PTerm *a = pt_elab_domain(pk, t->args[0], dom);
        PTerm *b = pt_elab_domain(pk, t->args[1], dom);
        if (a != t->args[0] || b != t->args[1]) return pt_bin(&pk->pa, t->kind, t->op, a, b);
        return t;
    }
    case PT_APP: {
        PTotalFn *tf = find_total_fn(pk, t->sym);
        PTerm *args[32];
        uint32_t n = t->nargs < 32 ? t->nargs : 32;
        bool ch = false;
        for (uint32_t i = 0; i < n; i++) {
            uint32_t exp = (tf && i < tf->param_count) ? tf->param_tys[i] : 0;
            args[i] = pt_elab_domain(pk, t->args[i], exp);
            if (args[i] != t->args[i]) ch = true;
        }
        return ch ? pt_call(&pk->pa, PT_APP, t->sym, args, n) : t;
    }
    case PT_CTOR: {
        PInductive *ind = NULL;
        uint32_t arity = 0, vidx = 0;
        is_ctor_ex(pk, t->sym, &ind, &arity, &vidx);
        PTerm *args[32];
        uint32_t n = t->nargs < 32 ? t->nargs : 32;
        bool ch = false;
        for (uint32_t i = 0; i < n; i++) {
            uint32_t exp = (ind && ind->idx_count == 0 && i < 24 && i < arity) ? ind->var_field_tys[vidx][i] : 0;
            args[i] = pt_elab_domain(pk, t->args[i], exp);
            if (args[i] != t->args[i]) ch = true;
        }
        return ch ? pt_call(&pk->pa, PT_CTOR, t->sym, args, n) : t;
    }
    case PT_FAM: {
        PInductive *ind = find_ind(pk, t->sym);
        PTerm *args[32];
        uint32_t n = t->nargs < 32 ? t->nargs : 32;
        bool ch = false;
        for (uint32_t i = 0; i < n; i++) {
            uint32_t exp = (ind && i < ind->idx_count) ? ind->idx_tys[i] : 0;
            args[i] = pt_elab_domain(pk, t->args[i], exp);
            if (args[i] != t->args[i]) ch = true;
        }
        return ch ? pt_call(&pk->pa, PT_FAM, t->sym, args, n) : t;
    }
    case PT_HAPP: {
        if (t->nargs != 2) return t;
        uint32_t dom = 0, cod = 0;
        if (t->args[0] && t->args[0]->kind == PT_LAM) {
            dom = t->args[0]->ty_sym;
        } else {
            uint32_t fty = pk_infer_term_ty(pk, t->args[0]);
            if (fty) pk_split_fn_ty(pk, fty, &dom, &cod);
        }
        PTerm *fn_t = pt_elab_domain(pk, t->args[0], 0);
        PTerm *arg_t = pt_elab_domain(pk, t->args[1], dom);
        if (fn_t != t->args[0] || arg_t != t->args[1]) return pt_bin(&pk->pa, PT_HAPP, 0, fn_t, arg_t);
        return t;
    }
    case PT_LAM: {
        if (t->nargs != 1) return t;
        uint32_t dom = 0, cod = 0;
        if (expected_ty) pk_split_fn_ty(pk, expected_ty, &dom, &cod);
        uint32_t saved = pk->ctx_len;
        if (pk->ctx_len < 256) {
            PCtxEntry *e = &pk->ctx[pk->ctx_len++];
            memset(e, 0, sizeof(*e));
            e->var = t->sym;
            e->ty = t->ty_sym;
        }
        if (cod == 0) {
            uint32_t rty = pk_infer_term_ty(pk, t->args[0]);
            if (rty == pk->sym_i64) cod = pk->sym_i64;
            else if (rty == pk->sym_Int || rty == pk->sym_num_lit) cod = pk->sym_Int;
        }
        PTerm *nb = pt_elab_domain(pk, t->args[0], cod);
        pk->ctx_len = saved;
        if (nb != t->args[0]) return pt_quant(&pk->pa, PT_LAM, t->sym, t->ty_sym, nb);
        return t;
    }
    case PT_FORALL: case PT_EXISTS: {
        if (t->nargs != 1) return t;
        uint32_t saved = pk->ctx_len;
        if (pk->ctx_len < 256) {
            PCtxEntry *e = &pk->ctx[pk->ctx_len++];
            memset(e, 0, sizeof(*e));
            e->var = t->sym;
            e->ty = t->ty_sym;
        }
        PTerm *nb = pt_elab_domain(pk, t->args[0], 0);
        pk->ctx_len = saved;
        if (nb != t->args[0]) return pt_quant(&pk->pa, t->kind, t->sym, t->ty_sym, nb);
        return t;
    }
    case PT_AND: case PT_OR: case PT_IMP: {
        if (t->nargs != 2) return t;
        PTerm *a = pt_elab_domain(pk, t->args[0], 0);
        PTerm *b = pt_elab_domain(pk, t->args[1], 0);
        if (a != t->args[0] || b != t->args[1]) return pt_bin(&pk->pa, t->kind, t->op, a, b);
        return t;
    }
    case PT_NOT: {
        if (t->nargs != 1) return t;
        PTerm *a = pt_elab_domain(pk, t->args[0], 0);
        if (a != t->args[0]) return pt_call(&pk->pa, PT_NOT, 0, &a, 1);
        return t;
    }
    default:
        return t;
    }
}

static PTerm *pt_norm(ProofKernel *pk, PTerm *t, int fuel);

static PTerm *eval_ast_body(ProofKernel *pk, uint32_t nd, const PBind *env, uint32_t nenv, uint32_t expect_ty, int fuel) {
    if (!nd || fuel <= 0) return NULL;
    Node *n = &pk->ast->nodes[nd];
    switch (n->kind) {
    case ND_BLOCK: {
        if (n->kids_len == 0) return NULL;
        if (nenv > 64) return NULL;
        PBind local[64];
        uint32_t nl = nenv;
        if (nl > 0) memcpy(local, env, nl * sizeof(PBind));
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = pk->ast->kids[n->kids_off + i];
            Node *sn = &pk->ast->nodes[st];
            bool is_last = (i + 1 == n->kids_len);
            if (!is_last) {
                // ONLY immutable `let` bindings are valid non-final statements; never drop stuck/impure stmts!
                if (sn->kind != ND_LET || (sn->flags & VAR_FLAG_MUT)) return NULL;
                uint32_t lty = sn->sym2 ? sn->sym2 : (st < pk->tfn_nd_cap ? pk->tfn_nd_ty[st] : 0);
                PTerm *v = eval_ast_body(pk, sn->a, local, nl, lty, fuel - 1);
                if (!v || nl >= 64) return NULL;
                if (lty != 0) v = pt_elab_domain(pk, v, lty);
                local[nl].sym = sn->sym;
                local[nl].val = v;
                nl++;
            } else {
                if (sn->kind == ND_RETURN) return eval_ast_body(pk, sn->a, local, nl, expect_ty, fuel - 1);
                if (sn->kind == ND_EXPR_STMT) return eval_ast_body(pk, sn->a, local, nl, expect_ty, fuel - 1);
                return eval_ast_body(pk, st, local, nl, expect_ty, fuel - 1);
            }
        }
        return NULL;
    }
    case ND_INT:
        if (expect_ty == pk->sym_i64 || expect_ty == pk->sym_Int) return pt_int_ty(&pk->pa, n->ival, expect_ty);
        return pt_int(&pk->pa, n->ival);
    case ND_BOOL: return pt_bool(&pk->pa, n->ival);
    case ND_IDENT: {
        for (int i = (int)nenv - 1; i >= 0; i--) {
            if (env[i].sym == n->sym) return env[i].val;
        }
        PInductive *cind = NULL;
        uint32_t car = 0, cvidx = 0;
        if (is_ctor_ex(pk, n->sym, &cind, &car, &cvidx) && cind && cind->idx_count == 0 && car == 0) {
            return pt_call(&pk->pa, PT_CTOR, n->sym, NULL, 0);
        }
        return NULL; // never manufacture unbound vars during evaluation
    }
    case ND_BINOP: {
        uint32_t nd_dom = (nd < pk->tfn_nd_cap) ? pk->tfn_nd_dom[nd] : 0;
        uint32_t op_exp = nd_dom;
        if (op_exp == 0) {
            if (n->op == TOK_AMP || n->op == TOK_PIPE || n->op == TOK_CARET ||
                n->op == TOK_SHL || n->op == TOK_SHR) {
                op_exp = pk->sym_i64;
            } else if (n->op == TOK_PLUS || n->op == TOK_MINUS || n->op == TOK_STAR ||
                       n->op == TOK_SLASH || n->op == TOK_PERCENT) {
                op_exp = expect_ty;
            }
        }
        PTerm *a = eval_ast_body(pk, n->a, env, nenv, op_exp, fuel - 1);
        PTerm *b = eval_ast_body(pk, n->b, env, nenv, op_exp, fuel - 1);
        if (!a || !b) return NULL;
        if (op_exp != 0) {
            a = pt_elab_domain(pk, a, op_exp);
            b = pt_elab_domain(pk, b, op_exp);
        }
        PTerm *bin = pt_elab_domain(pk, pt_bin(&pk->pa, PT_BINOP, n->op, a, b), expect_ty);
        return pt_norm(pk, bin, fuel - 1);
    }
    case ND_UNOP: {
        uint32_t uexp = (n->op == TOK_MINUS)
            ? ((expect_ty == pk->sym_i64 || expect_ty == pk->sym_Int) ? expect_ty : (nd < pk->tfn_nd_cap ? pk->tfn_nd_ty[nd] : 0))
            : pk->sym_bool;
        PTerm *a = eval_ast_body(pk, n->a, env, nenv, uexp, fuel - 1);
        if (!a) return NULL;
        if (n->op == TOK_MINUS) {
            if (uexp != 0) a = pt_elab_domain(pk, a, uexp);
            uint32_t zty = (uexp == pk->sym_i64 || uexp == pk->sym_Int) ? uexp : 0;
            return pt_norm(pk, pt_bin(&pk->pa, PT_BINOP, TOK_MINUS, pt_int_ty(&pk->pa, 0, zty), a), fuel - 1);
        }
        if (n->op == TOK_BANG) {
            return pt_norm(pk, pt_call(&pk->pa, PT_NOT, 0, &a, 1), fuel - 1);
        }
        return NULL;
    }
    case ND_IF: {
        if (!n->c) return NULL;
        PTerm *c = eval_ast_body(pk, n->a, env, nenv, pk->sym_bool, fuel - 1);
        if (!c) return NULL;
        c = pt_norm(pk, c, fuel - 1);
        if (c->kind == PT_BOOL) {
            uint32_t ity = (expect_ty == pk->sym_i64 || expect_ty == pk->sym_Int) ? expect_ty :
                           (nd < pk->tfn_nd_cap ? pk->tfn_nd_ty[nd] : 0);
            PTerm *res = eval_ast_body(pk, c->ival ? n->b : n->c, env, nenv, ity, fuel - 1);
            if (res && ity != 0) res = pt_elab_domain(pk, res, ity);
            return res;
        }
        return NULL; // stuck on symbolic condition
    }
    case ND_CALL: {
        const char *cn = strpool_get(pk->ast->sp, n->sym);
        PTerm *args[32];
        if (n->kids_len > 32) return NULL;
        uint32_t na = n->kids_len;
        // Lexical scoping FIRST: local Fn<A,B> bindings ALWAYS take precedence over app, constructors & global total fns!
        for (int i = (int)nenv - 1; i >= 0; i--) {
            if (env[i].sym == n->sym) {
                if (na != 1) return NULL;
                uint32_t dom = 0, cod = 0;
                if (env[i].val && env[i].val->kind == PT_LAM) {
                    dom = env[i].val->ty_sym;
                } else {
                    uint32_t fty = pk_infer_term_ty(pk, env[i].val);
                    if (fty) pk_split_fn_ty(pk, fty, &dom, &cod);
                }
                PTerm *a0 = eval_ast_body(pk, pk->ast->kids[n->kids_off], env, nenv, dom, fuel - 1);
                if (!a0) return NULL;
                a0 = pt_elab_domain(pk, a0, dom);
                return pt_norm(pk, pt_bin(&pk->pa, PT_HAPP, 0, env[i].val, a0), fuel - 1);
            }
        }
        if (strcmp(cn, "app") == 0 && n->kids_len == 2) {
            PTerm *fn_v = eval_ast_body(pk, pk->ast->kids[n->kids_off], env, nenv, 0, fuel - 1);
            if (!fn_v) return NULL;
            uint32_t dom = 0, cod = 0;
            if (fn_v->kind == PT_LAM) {
                dom = fn_v->ty_sym;
            } else {
                uint32_t fty = pk_infer_term_ty(pk, fn_v);
                if (fty) pk_split_fn_ty(pk, fty, &dom, &cod);
            }
            PTerm *arg_v = eval_ast_body(pk, pk->ast->kids[n->kids_off + 1], env, nenv, dom, fuel - 1);
            if (!arg_v) return NULL;
            arg_v = pt_elab_domain(pk, arg_v, dom);
            return pt_norm(pk, pt_bin(&pk->pa, PT_HAPP, 0, fn_v, arg_v), fuel - 1);
        }
        PInductive *cind = NULL;
        uint32_t car = 0, cvidx = 0;
        bool is_c = is_ctor_ex(pk, n->sym, &cind, &car, &cvidx) && cind && cind->idx_count == 0;
        PTotalFn *ctf = is_c ? NULL : find_total_fn(pk, n->sym);
        if (!is_c && !ctf) return NULL;
        for (uint32_t i = 0; i < na; i++) {
            uint32_t aexp = 0;
            if (is_c && cind && cind->idx_count == 0 && i < 24 && i < car) aexp = cind->var_field_tys[cvidx][i];
            else if (ctf && i < ctf->param_count) aexp = ctf->param_tys[i];
            args[i] = eval_ast_body(pk, pk->ast->kids[n->kids_off + i], env, nenv, aexp, fuel - 1);
            if (!args[i]) return NULL;
            args[i] = pt_elab_domain(pk, args[i], aexp);
        }
        PTermKind tk = is_c ? PT_CTOR : PT_APP;
        return pt_norm(pk, pt_call(&pk->pa, tk, n->sym, args, na), fuel - 1);
    }
    case ND_MATCH: {
        PTerm *sc = eval_ast_body(pk, n->a, env, nenv, 0, fuel - 1);
        if (!sc) return NULL;
        sc = pt_norm(pk, sc, fuel - 1);
        // SOUNDNESS: only reduce match when scrutinee is a concrete value (CTOR, INT, or BOOL)!
        bool sc_concrete = (sc->kind == PT_CTOR || sc->kind == PT_INT || sc->kind == PT_BOOL);
        if (!sc_concrete) return NULL;
        uint32_t mty = (expect_ty == pk->sym_i64 || expect_ty == pk->sym_Int) ? expect_ty :
                       (nd < pk->tfn_nd_cap ? pk->tfn_nd_ty[nd] : 0);
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t arm = pk->ast->kids[n->kids_off + i];
            Node *an = &pk->ast->nodes[arm];
            if (an->op == 1) {
                bool is_bool_pat = (an->flags & ARM_FLAG_BOOL) != 0;
                if (is_bool_pat && sc->kind == PT_BOOL && sc->ival == an->ival) {
                    PTerm *res = eval_ast_body(pk, an->a, env, nenv, mty, fuel - 1);
                    return (res && mty != 0) ? pt_elab_domain(pk, res, mty) : res;
                }
                if (!is_bool_pat && sc->kind == PT_INT && sc->ival == an->ival) {
                    PTerm *res = eval_ast_body(pk, an->a, env, nenv, mty, fuel - 1);
                    return (res && mty != 0) ? pt_elab_domain(pk, res, mty) : res;
                }
            } else if (an->op == 0 && an->sym) {
                const char *pname = strpool_get(pk->ast->sp, an->sym);
                if (strcmp(pname, "_") == 0 && an->kids_len == 0) {
                    // Sound because sc_concrete is verified true and all preceding arms failed!
                    PTerm *res = eval_ast_body(pk, an->a, env, nenv, mty, fuel - 1);
                    return (res && mty != 0) ? pt_elab_domain(pk, res, mty) : res;
                }
                if (sc->kind == PT_CTOR && sc->sym == an->sym && sc->nargs == an->kids_len) {
                    if (nenv + an->kids_len > 64) return NULL;
                    PBind local[64];
                    uint32_t nl = nenv;
                    if (nl > 0) memcpy(local, env, nl * sizeof(PBind));
                    for (uint32_t b = 0; b < an->kids_len; b++) {
                        uint32_t bnd = pk->ast->kids[an->kids_off + b];
                        uint32_t bsym = pk->ast->nodes[bnd].sym;
                        if (strcmp(strpool_get(pk->ast->sp, bsym), "_") != 0) {
                            local[nl].sym = bsym;
                            local[nl].val = sc->args[b];
                            nl++;
                        }
                    }
                    PTerm *res = eval_ast_body(pk, an->a, local, nl, mty, fuel - 1);
                    return (res && mty != 0) ? pt_elab_domain(pk, res, mty) : res;
                }
            }
        }
        return NULL;
    }
    default:
        return NULL;
    }
}

// Normalize a PTerm (beta/iota/delta reduction + sound arithmetic simplification)
static PTerm *pt_norm(ProofKernel *pk, PTerm *t, int fuel) {
    if (!t || fuel <= 0) return t;
    if (t->kind == PT_NOT && t->nargs == 1) {
        PTerm *a = pt_norm(pk, t->args[0], fuel - 1);
        if (a && a->kind == PT_BOOL) return pt_bool(&pk->pa, !a->ival);
        if (a != t->args[0]) return pt_call(&pk->pa, PT_NOT, 0, &a, 1);
        return t;
    }
    if (t->kind == PT_BINOP && t->nargs == 2) {
        PTerm *a = pt_norm(pk, t->args[0], fuel - 1);
        PTerm *b = pt_norm(pk, t->args[1], fuel - 1);
        if (a->kind == PT_INT && b->kind == PT_INT &&
            (a->ty_sym == b->ty_sym || a->ty_sym == 0 || b->ty_sym == 0)) {
            uint32_t res_ty = a->ty_sym ? a->ty_sym : b->ty_sym;
            __int128 ia = (__int128)a->ival, ib = (__int128)b->ival, ir = 0;
            switch (t->op) {
            case TOK_PLUS:
                ir = ia + ib;
                if (ir >= INT64_MIN && ir <= INT64_MAX) return pt_int_ty(&pk->pa, (int64_t)ir, res_ty);
                break;
            case TOK_MINUS:
                ir = ia - ib;
                if (ir >= INT64_MIN && ir <= INT64_MAX) return pt_int_ty(&pk->pa, (int64_t)ir, res_ty);
                break;
            case TOK_STAR:
                ir = ia * ib;
                if (ir >= INT64_MIN && ir <= INT64_MAX) return pt_int_ty(&pk->pa, (int64_t)ir, res_ty);
                break;
            case TOK_SLASH:
                if (b->ival != 0 && !(a->ival == INT64_MIN && b->ival == -1)) {
                    return pt_int_ty(&pk->pa, a->ival / b->ival, res_ty);
                }
                break;
            case TOK_PERCENT:
                if (b->ival != 0 && !(a->ival == INT64_MIN && b->ival == -1)) {
                    return pt_int_ty(&pk->pa, a->ival % b->ival, res_ty);
                }
                break;
            case TOK_AMP:     return pt_int_ty(&pk->pa, a->ival & b->ival, pk->sym_i64);
            case TOK_PIPE:    return pt_int_ty(&pk->pa, a->ival | b->ival, pk->sym_i64);
            case TOK_CARET:   return pt_int_ty(&pk->pa, a->ival ^ b->ival, pk->sym_i64);
            case TOK_SHL:     return pt_int_ty(&pk->pa, (int64_t)((uint64_t)a->ival << ((uint64_t)b->ival & 63ULL)), pk->sym_i64);
            case TOK_SHR:     return pt_int_ty(&pk->pa, (int64_t)((uint64_t)a->ival >> ((uint64_t)b->ival & 63ULL)), pk->sym_i64);
            case TOK_LT:      return pt_bool(&pk->pa, a->ival < b->ival);
            case TOK_LE:      return pt_bool(&pk->pa, a->ival <= b->ival);
            case TOK_GT:      return pt_bool(&pk->pa, a->ival > b->ival);
            case TOK_GE:      return pt_bool(&pk->pa, a->ival >= b->ival);
            case TOK_EQEQ:    return pt_bool(&pk->pa, a->ival == b->ival);
            case TOK_NEQ:     return pt_bool(&pk->pa, a->ival != b->ival);
            default: break;
            }
        }
        if (a->kind == PT_BOOL && b->kind == PT_BOOL) {
            if (t->op == TOK_ANDAND) return pt_bool(&pk->pa, a->ival && b->ival);
            if (t->op == TOK_OROR)   return pt_bool(&pk->pa, a->ival || b->ival);
            if (t->op == TOK_EQEQ)   return pt_bool(&pk->pa, a->ival == b->ival);
            if (t->op == TOK_NEQ)    return pt_bool(&pk->pa, a->ival != b->ival);
        }
        if (t->op == TOK_ANDAND && a->kind == PT_BOOL) return a->ival ? b : pt_bool(&pk->pa, 0);
        if (t->op == TOK_OROR && a->kind == PT_BOOL)   return a->ival ? pt_bool(&pk->pa, 1) : b;
        // Sound algebraic identities (preserve domain & never drop potential div-by-zero traps!)
        if (t->op == TOK_PLUS && b->kind == PT_INT && b->ival == 0 && pt_is_div_free(a)) return a;
        if (t->op == TOK_PLUS && a->kind == PT_INT && a->ival == 0 && pt_is_div_free(b)) return b;
        if (t->op == TOK_MINUS && b->kind == PT_INT && b->ival == 0 && pt_is_div_free(a)) return a;
        if (t->op == TOK_STAR && b->kind == PT_INT && b->ival == 1 && pt_is_div_free(a)) return a;
        if (t->op == TOK_STAR && a->kind == PT_INT && a->ival == 1 && pt_is_div_free(b)) return b;
        if (t->op == TOK_STAR && b->kind == PT_INT && b->ival == 0 && pt_is_div_free(a)) {
            if (b->ty_sym == 0) {
                uint32_t aty = pk_infer_term_ty(pk, a);
                if (aty == pk->sym_i64 || aty == pk->sym_Int) return pt_int_ty(&pk->pa, 0, aty);
            }
            return b;
        }
        if (t->op == TOK_STAR && a->kind == PT_INT && a->ival == 0 && pt_is_div_free(b)) {
            if (a->ty_sym == 0) {
                uint32_t bty = pk_infer_term_ty(pk, b);
                if (bty == pk->sym_i64 || bty == pk->sym_Int) return pt_int_ty(&pk->pa, 0, bty);
            }
            return a;
        }
        if (a != t->args[0] || b != t->args[1]) return pt_bin(&pk->pa, PT_BINOP, t->op, a, b);
        return t;
    }
    if (t->kind == PT_HAPP && t->nargs == 2) {
        PTerm *fn_v = pt_norm(pk, t->args[0], fuel - 1);
        PTerm *arg_v = pt_norm(pk, t->args[1], fuel - 1);
        if (fn_v && fn_v->kind == PT_LAM && fn_v->nargs == 1) {
            arg_v = pt_elab_domain(pk, arg_v, fn_v->ty_sym);
            bool lam_is_ty = ty_str_is_univ(pk->ast->sp, fn_v->ty_sym);
            PTerm *sub = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, fn_v->args[0], fn_v->sym, arg_v, lam_is_ty);
            if (!sub) {
                if (fn_v != t->args[0] || arg_v != t->args[1]) return pt_bin(&pk->pa, PT_HAPP, 0, fn_v, arg_v);
                return t;
            }
            return pt_norm(pk, sub, fuel - 1);
        }
        if (fn_v != t->args[0] || arg_v != t->args[1]) return pt_bin(&pk->pa, PT_HAPP, 0, fn_v, arg_v);
        return t;
    }
    if (t->kind == PT_CTOR || t->kind == PT_FAM) {
        PTerm *args[32];
        uint32_t n = t->nargs < 32 ? t->nargs : 32;
        bool ch = false;
        for (uint32_t i = 0; i < n; i++) {
            args[i] = pt_norm(pk, t->args[i], fuel - 1);
            if (args[i] != t->args[i]) ch = true;
        }
        return ch ? pt_call(&pk->pa, t->kind, t->sym, args, n) : t;
    }
    if (t->kind == PT_APP) {
        PTerm *args[32];
        uint32_t n = t->nargs < 32 ? t->nargs : 32;
        for (uint32_t i = 0; i < n; i++) {
            args[i] = pt_norm(pk, t->args[i], fuel - 1);
        }
        PTotalFn *tf = find_total_fn(pk, t->sym);
        if (tf && tf->verified && tf->param_count == n && n <= 16 && (!tf->is_opaque || pk_is_fn_unfolded(pk, tf->name))) {
            PBind env[16];
            for (uint32_t i = 0; i < n; i++) {
                env[i].sym = tf->params[i];
                env[i].val = pt_elab_domain(pk, args[i], tf->param_tys[i]);
            }
            PTerm *res = eval_ast_body(pk, tf->body, env, n, tf->ret_ty, fuel - 1);
            if (res) {
                res = pt_elab_domain(pk, res, tf->ret_ty);
                return pt_norm(pk, res, fuel - 1);
            }
        }
        return pt_call(&pk->pa, PT_APP, t->sym, args, n);
    }
    if (t->kind == PT_EQ || t->kind == PT_LE || t->kind == PT_LT || t->kind == PT_AND ||
        t->kind == PT_OR || t->kind == PT_IMP) {
        PTerm *a = pt_norm(pk, t->args[0], fuel - 1);
        PTerm *b = pt_norm(pk, t->args[1], fuel - 1);
        if (a != t->args[0] || b != t->args[1]) return pt_bin(&pk->pa, t->kind, t->op, a, b);
    }
    if (t->kind == PT_FORALL || t->kind == PT_EXISTS) {
        if (pk->ctx_len >= 256) return t;
        uint32_t saved = pk->ctx_len;
        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
        memset(e, 0, sizeof(*e));
        e->var = t->sym;
        e->ty = t->ty_sym;
        PTerm *nb = pt_norm(pk, t->args[0], fuel - 1);
        pk->ctx_len = saved;
        if (nb != t->args[0]) return pt_quant(&pk->pa, t->kind, t->sym, t->ty_sym, nb);
    }
    return t;
}

// =============================================================================
// General LIA Solver (`omega`) with Checkable Farkas/Cut Certificates +
// Automatic `i64` Overflow-Freedom Verification
// =============================================================================

typedef struct {
    __int128 coeff[LIA_MAX_VARS];
    __int128 constant;
} LinExpr;

typedef struct {
    PTerm *atoms[LIA_MAX_VARS];
    uint32_t atom_tys[LIA_MAX_VARS];
    int nvars;
} LinAtomMap;

static int lin_atom_id(LinAtomMap *m, PTerm *t, uint32_t ty) {
    for (int i = 0; i < m->nvars; i++) {
        if (pt_eq(m->atoms[i], t)) return i;
    }
    if (m->nvars >= LIA_MAX_VARS) return -1;
    m->atoms[m->nvars] = t;
    m->atom_tys[m->nvars] = ty;
    return m->nvars++;
}

static bool extract_lin(ProofKernel *pk, PTerm *t, LinAtomMap *m, LinExpr *out) {
    memset(out, 0, sizeof(*out));
    if (!t) return false;
    if (t->kind == PT_INT) { out->constant = (__int128)t->ival; return true; }
    if (t->kind == PT_BINOP && t->nargs == 2 &&
        (t->op == TOK_PLUS || t->op == TOK_MINUS || t->op == TOK_STAR)) {
        if (pk_infer_term_ty(pk, t) == 0) return false;
        LinExpr l, r;
        if (!extract_lin(pk, t->args[0], m, &l) || !extract_lin(pk, t->args[1], m, &r)) return false;
        if (t->op == TOK_PLUS) {
            if (__builtin_add_overflow(l.constant, r.constant, &out->constant)) return false;
            for (int i = 0; i < LIA_MAX_VARS; i++) {
                if (__builtin_add_overflow(l.coeff[i], r.coeff[i], &out->coeff[i])) return false;
            }
            return true;
        }
        if (t->op == TOK_MINUS) {
            if (__builtin_sub_overflow(l.constant, r.constant, &out->constant)) return false;
            for (int i = 0; i < LIA_MAX_VARS; i++) {
                if (__builtin_sub_overflow(l.coeff[i], r.coeff[i], &out->coeff[i])) return false;
            }
            return true;
        }
        if (t->op == TOK_STAR) {
            bool l_const = true, r_const = true;
            for (int i = 0; i < LIA_MAX_VARS; i++) { if (l.coeff[i]) l_const = false; if (r.coeff[i]) r_const = false; }
            if (l_const) {
                if (__builtin_mul_overflow(l.constant, r.constant, &out->constant)) return false;
                for (int i = 0; i < LIA_MAX_VARS; i++) {
                    if (__builtin_mul_overflow(l.constant, r.coeff[i], &out->coeff[i])) return false;
                }
                return true;
            }
            if (r_const) {
                if (__builtin_mul_overflow(l.constant, r.constant, &out->constant)) return false;
                for (int i = 0; i < LIA_MAX_VARS; i++) {
                    if (__builtin_mul_overflow(r.constant, l.coeff[i], &out->coeff[i])) return false;
                }
                return true;
            }
        }
        return false;
    }
    if (t->kind == PT_VAR || t->kind == PT_APP || t->kind == PT_CTOR || t->kind == PT_HAPP) {
        uint32_t ty = pk_infer_term_ty(pk, t);
        if (!pk_is_numeric_ty(pk, ty)) return false;
        int id = lin_atom_id(m, t, ty);
        if (id < 0) return false;
        out->coeff[id] = 1;
        return true;
    }
    return false;
}

static bool lin_make_le_row(const LinExpr *lhs, const LinExpr *rhs, __int128 extra_lhs, LiaRow *out) {
    memset(out, 0, sizeof(*out));
    for (int i = 0; i < LIA_MAX_VARS; i++) {
        if (__builtin_sub_overflow(lhs->coeff[i], rhs->coeff[i], &out->c[i])) return false;
    }
    __int128 lc = 0;
    if (__builtin_add_overflow(lhs->constant, extra_lhs, &lc)) return false;
    if (__builtin_sub_overflow(rhs->constant, lc, &out->rhs)) return false;
    return true;
}

static bool pt_has_arith_op(const PTerm *t) {
    if (!t) return false;
    if (t->kind == PT_BINOP && (t->op == TOK_PLUS || t->op == TOK_MINUS || t->op == TOK_STAR)) {
        // Constant negation `0 - lit` for integer literal is safe if literal isn't INT64_MIN
        if (t->op == TOK_MINUS && t->args[0]->kind == PT_INT && t->args[0]->ival == 0 &&
            t->args[1]->kind == PT_INT && t->args[1]->ival != INT64_MIN) {
            return false;
        }
        return true;
    }
    for (uint32_t i = 0; i < t->nargs; i++) {
        if (pt_has_arith_op(t->args[i])) return true;
    }
    return false;
}

// Collect compound i64 arithmetic subexpressions (`a + b`, `a - b`, `c * a`) for overflow-freedom checks.
// Sets *truncated = true if more than max_n subexpressions occur (never silently drops checks!).
static void collect_i64_arith_subs(ProofKernel *pk, PTerm *t, PTerm **out, int *cnt, int max_n, bool *truncated) {
    if (!t) return;
    if (t->kind == PT_BINOP && (t->op == TOK_PLUS || t->op == TOK_MINUS || t->op == TOK_STAR)) {
        collect_i64_arith_subs(pk, t->args[0], out, cnt, max_n, truncated);
        collect_i64_arith_subs(pk, t->args[1], out, cnt, max_n, truncated);
        if (t->op == TOK_MINUS && t->args[0]->kind == PT_INT && t->args[0]->ival == 0 &&
            t->args[1]->kind == PT_INT && t->args[1]->ival != INT64_MIN) {
            return;
        }
        uint32_t ty = pk_infer_term_ty(pk, t);
        if (ty != pk->sym_Int) {
            if (*cnt < max_n) {
                out[(*cnt)++] = t;
            } else if (truncated) {
                *truncated = true;
            }
        }
        return;
    }
    for (uint32_t i = 0; i < t->nargs; i++) {
        collect_i64_arith_subs(pk, t->args[i], out, cnt, max_n, truncated);
    }
}

static void emit_omega_cert_sexpr(CertBuf *b, const OmegaCert *oc);

// Prove `INT64_MIN <= sub <= INT64_MAX` under currently active verified LIA rows
static bool prove_i64_sub_no_overflow(ProofKernel *pk, PTerm *sub, LinAtomMap *vm,
                                      const LiaRow *active_rows, int n_active,
                                      OmegaCert *out_hi, OmegaCert *out_lo) {
    LinExpr e;
    if (!extract_lin(pk, sub, vm, &e)) return false;
    LiaRow test[LIA_MAX_ROWS];
    if (n_active + 1 >= LIA_MAX_ROWS) return false;
    for (int i = 0; i < n_active; i++) test[i] = active_rows[i];

    // Check upper bound: negate `e <= INT64_MAX` => `-e <= -(INT64_MAX + 1)`
    LinExpr hi = { .constant = (__int128)INT64_MAX };
    if (!lin_make_le_row(&hi, &e, 1, &test[n_active])) return false;
    if (!lia_solve_unsat(test, n_active + 1, vm->nvars, out_hi)) return false;

    // Check lower bound: negate `INT64_MIN <= e` => `e <= INT64_MIN - 1`
    LinExpr lo = { .constant = (__int128)INT64_MIN };
    if (!lin_make_le_row(&e, &lo, 1, &test[n_active])) return false;
    if (!lia_solve_unsat(test, n_active + 1, vm->nvars, out_lo)) return false;
    return true;
}

static bool prop_uses_i64(ProofKernel *pk, const PTerm *p) {
    if (!p) return false;
    if (p->kind == PT_EQ || p->kind == PT_LE || p->kind == PT_LT) {
        uint32_t lt = pk_infer_term_ty(pk, p->args[0]);
        uint32_t rt = pk_infer_term_ty(pk, p->args[1]);
        uint32_t ut = pk_unify_ty(pk, lt, rt);
        // Fail closed: ill-typed comparison (ut == 0) is NEVER treated as safe Int!
        return ut == pk->sym_i64 || ut == 0;
    }
    return false;
}

static bool omega_prove_ex(ProofKernel *pk, PTerm *goal, bool *out_i64_overflow,
                           OmegaCert *out_cert1, OmegaCert *out_cert2, bool *out_two_certs,
                           CertBuf *out_ov_hyps, CertBuf *out_ov_goal) {
    if (out_i64_overflow) *out_i64_overflow = false;
    if (out_two_certs) *out_two_certs = false;

    LinAtomMap vm;
    memset(&vm, 0, sizeof(vm));
    LiaRow rows[LIA_MAX_ROWS];
    int n_rows = 0;

    goal = pt_norm(pk, goal, 32);

    // Pre-scan hypotheses and goal to determine whether i64 domain is in play
    PTerm *hyps[128];
    int hyp_ctx_idx[128];
    int nh = 0;
    bool any_i64 = prop_uses_i64(pk, goal);
    for (uint32_t i = 0; i < pk->ctx_len && nh < 128; i++) {
        PTerm *h = pk->ctx[i].hyp;
        if (!h) continue;
        h = pt_norm(pk, h, 32);
        if (h->kind == PT_LE || h->kind == PT_LT || h->kind == PT_EQ) {
            uint32_t lt = pk_infer_term_ty(pk, h->args[0]);
            uint32_t rt = pk_infer_term_ty(pk, h->args[1]);
            uint32_t ut = pk_unify_ty(pk, lt, rt);
            if (!pk_is_numeric_ty(pk, ut)) continue;
            if (ut == pk->sym_i64) any_i64 = true;
            hyp_ctx_idx[nh] = (int)i;
            hyps[nh++] = h;
        }
    }

    // Pre-register atoms from goal and hypotheses so i64 domain bounds are ready upfront
    LinExpr gl, gr;
    bool goal_is_bin = (goal->kind == PT_LE || goal->kind == PT_LT || goal->kind == PT_EQ);
    if (goal_is_bin) {
        if (!extract_lin(pk, goal->args[0], &vm, &gl) || !extract_lin(pk, goal->args[1], &vm, &gr)) return false;
    } else if (goal->kind != PT_FALSE) {
        return false;
    }
    LinExpr hl[128], hr[128];
    bool h_lin_ok[128];
    bool h_active[128];
    bool h_is_i64[128];
    for (int i = 0; i < nh; i++) {
        h_lin_ok[i] = extract_lin(pk, hyps[i]->args[0], &vm, &hl[i]) &&
                      extract_lin(pk, hyps[i]->args[1], &vm, &hr[i]);
        h_active[i] = false;
        h_is_i64[i] = prop_uses_i64(pk, hyps[i]);
    }

    // Add exact i64 domain bounds `INT64_MIN <= v <= INT64_MAX` for every i64 atom
    if (any_i64) {
        for (int v = 0; v < vm.nvars; v++) {
            if (vm.atom_tys[v] == pk->sym_i64 && n_rows + 2 < LIA_MAX_ROWS) {
                LiaRow r_hi, r_lo;
                memset(&r_hi, 0, sizeof(r_hi));
                memset(&r_lo, 0, sizeof(r_lo));
                r_hi.c[v] = 1;  r_hi.rhs = (__int128)INT64_MAX;
                r_lo.c[v] = -1; r_lo.rhs = -(__int128)INT64_MIN;
                rows[n_rows++] = r_hi;
                rows[n_rows++] = r_lo;
            }
        }
    }

    // Activate all Int hypotheses and all arithmetic-free i64 hypotheses immediately
    for (int i = 0; i < nh; i++) {
        if (!h_lin_ok[i]) continue;
        bool needs_ov = h_is_i64[i] && (pt_has_arith_op(hyps[i]->args[0]) || pt_has_arith_op(hyps[i]->args[1]));
        if (!needs_ov) {
            h_active[i] = true;
            if (hyps[i]->kind == PT_LE && n_rows < LIA_MAX_ROWS) {
                if (lin_make_le_row(&hl[i], &hr[i], 0, &rows[n_rows])) n_rows++;
            } else if (hyps[i]->kind == PT_LT && n_rows < LIA_MAX_ROWS) {
                if (lin_make_le_row(&hl[i], &hr[i], 1, &rows[n_rows])) n_rows++;
            } else if (hyps[i]->kind == PT_EQ && n_rows + 1 < LIA_MAX_ROWS) {
                if (lin_make_le_row(&hl[i], &hr[i], 0, &rows[n_rows])) n_rows++;
                if (lin_make_le_row(&hr[i], &hl[i], 0, &rows[n_rows])) n_rows++;
            }
        }
    }

    // Fixed-point overflow-freedom activation for arithmetic i64 hypotheses
    if (any_i64) {
        bool progress = true;
        OmegaCert *sub_hi = (OmegaCert *)calloc(256, sizeof(OmegaCert));
        OmegaCert *sub_lo = (OmegaCert *)calloc(256, sizeof(OmegaCert));
        for (int pass = 0; pass < 8 && progress; pass++) {
            progress = false;
            for (int i = 0; i < nh; i++) {
                if (!h_lin_ok[i] || h_active[i] || !h_is_i64[i]) continue;
                PTerm *subs[256];
                int nsub = 0;
                bool trunc = false;
                collect_i64_arith_subs(pk, hyps[i]->args[0], subs, &nsub, 256, &trunc);
                collect_i64_arith_subs(pk, hyps[i]->args[1], subs, &nsub, 256, &trunc);
                if (trunc) continue;
                bool all_ok = true;
                for (int s = 0; s < nsub; s++) {
                    if (!prove_i64_sub_no_overflow(pk, subs[s], &vm, rows, n_rows,
                                                   out_ov_hyps ? &sub_hi[s] : NULL,
                                                   out_ov_hyps ? &sub_lo[s] : NULL)) {
                        all_ok = false;
                        break;
                    }
                }
                if (all_ok) {
                    if (out_ov_hyps) {
                        cb_append(out_ov_hyps, " (");
                        cb_append_i128(out_ov_hyps, hyp_ctx_idx[i]);
                        for (int s = 0; s < nsub; s++) {
                            cb_append(out_ov_hyps, " ");
                            emit_omega_cert_sexpr(out_ov_hyps, &sub_hi[s]);
                            cb_append(out_ov_hyps, " ");
                            emit_omega_cert_sexpr(out_ov_hyps, &sub_lo[s]);
                        }
                        cb_append(out_ov_hyps, ")");
                    }
                    h_active[i] = true;
                    progress = true;
                    if (hyps[i]->kind == PT_LE && n_rows < LIA_MAX_ROWS) {
                        if (lin_make_le_row(&hl[i], &hr[i], 0, &rows[n_rows])) n_rows++;
                    } else if (hyps[i]->kind == PT_LT && n_rows < LIA_MAX_ROWS) {
                        if (lin_make_le_row(&hl[i], &hr[i], 1, &rows[n_rows])) n_rows++;
                    } else if (hyps[i]->kind == PT_EQ && n_rows + 1 < LIA_MAX_ROWS) {
                        if (lin_make_le_row(&hl[i], &hr[i], 0, &rows[n_rows])) n_rows++;
                        if (lin_make_le_row(&hr[i], &hl[i], 0, &rows[n_rows])) n_rows++;
                    }
                }
            }
        }
        free(sub_hi);
        free(sub_lo);
        // Verify every i64 arithmetic subexpression in the goal is provably overflow-free!
        if (goal_is_bin && prop_uses_i64(pk, goal)) {
            PTerm *gsubs[256];
            int ngsub = 0;
            bool gtrunc = false;
            collect_i64_arith_subs(pk, goal->args[0], gsubs, &ngsub, 256, &gtrunc);
            collect_i64_arith_subs(pk, goal->args[1], gsubs, &ngsub, 256, &gtrunc);
            if (gtrunc) {
                if (out_i64_overflow) *out_i64_overflow = true;
                return false;
            }
            for (int s = 0; s < ngsub; s++) {
                OmegaCert ghi, glo;
                if (!prove_i64_sub_no_overflow(pk, gsubs[s], &vm, rows, n_rows,
                                               out_ov_goal ? &ghi : NULL,
                                               out_ov_goal ? &glo : NULL)) {
                    if (out_i64_overflow) *out_i64_overflow = true;
                    return false;
                }
                if (out_ov_goal) {
                    cb_append(out_ov_goal, " (");
                    emit_omega_cert_sexpr(out_ov_goal, &ghi);
                    cb_append(out_ov_goal, " ");
                    emit_omega_cert_sexpr(out_ov_goal, &glo);
                    cb_append(out_ov_goal, ")");
                }
            }
        }
    }

    // Solve goal via general LIA + Farkas/GCD-cut certificate self-check
    if (goal->kind == PT_LE) {
        if (n_rows >= LIA_MAX_ROWS) return false;
        if (!lin_make_le_row(&gr, &gl, 1, &rows[n_rows])) return false;
        bool ok = lia_solve_unsat(rows, n_rows + 1, vm.nvars, out_cert1);
        if (!ok && any_i64) {
            // Check if unactivated i64 arithmetic hypotheses caused the failure
            for (int i = 0; i < nh; i++) if (h_lin_ok[i] && !h_active[i] && h_is_i64[i]) {
                if (out_i64_overflow) *out_i64_overflow = true;
                break;
            }
        }
        return ok;
    }
    if (goal->kind == PT_LT) {
        if (n_rows >= LIA_MAX_ROWS) return false;
        if (!lin_make_le_row(&gr, &gl, 0, &rows[n_rows])) return false;
        bool ok = lia_solve_unsat(rows, n_rows + 1, vm.nvars, out_cert1);
        if (!ok && any_i64) {
            for (int i = 0; i < nh; i++) if (h_lin_ok[i] && !h_active[i] && h_is_i64[i]) {
                if (out_i64_overflow) *out_i64_overflow = true;
                break;
            }
        }
        return ok;
    }
    if (goal->kind == PT_EQ) {
        if (n_rows >= LIA_MAX_ROWS) return false;
        if (!lin_make_le_row(&gr, &gl, 1, &rows[n_rows])) return false;
        bool ok1 = lia_solve_unsat(rows, n_rows + 1, vm.nvars, out_cert1);
        if (!ok1) return false;
        if (!lin_make_le_row(&gl, &gr, 1, &rows[n_rows])) return false;
        bool ok2 = lia_solve_unsat(rows, n_rows + 1, vm.nvars, out_cert2);
        if (ok2 && out_two_certs) *out_two_certs = true;
        return ok2;
    }
    if (goal->kind == PT_FALSE) {
        return lia_solve_unsat(rows, n_rows, vm.nvars, out_cert1);
    }
    return false;
}

// =============================================================================
// Strict `total fn` Purity, Type, Exhaustiveness & Structural Termination Check
// =============================================================================

typedef struct {
    uint32_t sym;
    uint32_t ty;
} TfnLocal;

static void pk_pos_add(ProofKernel *pk, uint32_t sym) {
    if (!sym || pk->pos_vars_len >= 32) return;
    for (uint32_t i = 0; i < pk->pos_vars_len; i++) if (pk->pos_vars[i] == sym) return;
    pk->pos_vars[pk->pos_vars_len++] = sym;
}

static bool pk_pos_has(const ProofKernel *pk, uint32_t sym) {
    for (uint32_t i = 0; i < pk->pos_vars_len; i++) if (pk->pos_vars[i] == sym) return true;
    return false;
}

static void pk_pos_remove(ProofKernel *pk, uint32_t sym) {
    uint32_t w = 0;
    for (uint32_t i = 0; i < pk->pos_vars_len; i++) {
        if (pk->pos_vars[i] != sym) pk->pos_vars[w++] = pk->pos_vars[i];
    }
    pk->pos_vars_len = w;
}

// Collect variables proven strictly > 0 (rules out BOTH 0 and -1 for INT64_MIN/-1 safety!)
static void pk_pos_from_cond(ProofKernel *pk, uint32_t nd, bool want_true) {
    if (!nd) return;
    Node *n = &pk->ast->nodes[nd];
    if (n->kind == ND_UNOP && n->op == TOK_BANG) {
        pk_pos_from_cond(pk, n->a, !want_true);
        return;
    }
    if (n->kind == ND_BINOP) {
        if (n->op == TOK_ANDAND) {
            if (want_true) { pk_pos_from_cond(pk, n->a, true); pk_pos_from_cond(pk, n->b, true); }
            return;
        }
        if (n->op == TOK_OROR) {
            if (!want_true) { pk_pos_from_cond(pk, n->a, false); pk_pos_from_cond(pk, n->b, false); }
            return;
        }
        Node *ln = &pk->ast->nodes[n->a];
        Node *rn = &pk->ast->nodes[n->b];
        if (ln->kind == ND_IDENT && rn->kind == ND_INT) {
            if (want_true && ((n->op == TOK_GT && rn->ival >= 0) || (n->op == TOK_GE && rn->ival >= 1) ||
                              (n->op == TOK_EQEQ && rn->ival > 0))) {
                pk_pos_add(pk, ln->sym);
            } else if (!want_true && ((n->op == TOK_LE && rn->ival >= 0) || (n->op == TOK_LT && rn->ival >= 1))) {
                pk_pos_add(pk, ln->sym);
            }
        } else if (rn->kind == ND_IDENT && ln->kind == ND_INT) {
            if (want_true && ((n->op == TOK_LT && ln->ival >= 0) || (n->op == TOK_LE && ln->ival >= 1) ||
                              (n->op == TOK_EQEQ && ln->ival > 0))) {
                pk_pos_add(pk, rn->sym);
            } else if (!want_true && ((n->op == TOK_GE && ln->ival >= 0) || (n->op == TOK_GT && ln->ival >= 1))) {
                pk_pos_add(pk, rn->sym);
            }
        }
    }
}

static uint32_t check_total_fn_expr(ProofKernel *pk, const PTotalFn *tf, uint32_t dec_param,
                                    uint32_t dec_param_ty, uint32_t allowed_fns,
                                    const uint32_t *smaller, uint32_t n_smaller,
                                    const TfnLocal *locals, uint32_t n_locals,
                                    uint32_t nd, uint32_t expected_ty) {
    if (!nd) {
        diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[tf->node].line, "total_fn_return",
                   "total fn missing return expression");
        return 0;
    }
    Node *n = &pk->ast->nodes[nd];
    switch (n->kind) {
    case ND_WHILE:
    case ND_LOOP:
        diag_error(pk->diag, pk->ast->filename, n->line, "not_structural",
                   "while/loop is forbidden in total fn");
        return 0;
    case ND_FOR:
    case ND_ASSIGN:
    case ND_DEFER:
    case ND_REGION:
    case ND_PROVIDE:
    case ND_BREAK:
    case ND_CONTINUE:
    case ND_INDEX:
    case ND_FIELD_GET:
    case ND_STRUCT_LIT:
    case ND_LAMBDA:
    case ND_QUOTE:
    case ND_SPLICE:
    case ND_STR:
    case ND_FLOAT:
    case ND_VEC_LIT:
    case ND_MAP_LIT:
    case ND_IS_A:
        diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                   "impure or unsupported construct inside total fn");
        return 0;
    case ND_INT:
        return pk->sym_num_lit;
    case ND_BOOL:
        return pk->sym_bool;
    case ND_IDENT: {
        for (int i = (int)n_locals - 1; i >= 0; i--) {
            if (locals[i].sym == n->sym) return locals[i].ty;
        }
        PInductive *ind = NULL;
        uint32_t ar = 0;
        if (is_ctor(pk, n->sym, &ind, &ar) && ind && ind->idx_count == 0 && ar == 0) return ind->name;
        diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                   "unbound identifier inside total fn");
        return 0;
    }
    case ND_UNOP: {
        uint32_t at = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                          smaller, n_smaller, locals, n_locals, n->a, 0);
        if (!at) return 0;
        if (n->op == TOK_MINUS && pk_is_numeric_ty(pk, at)) {
            if (nd < pk->tfn_nd_cap && at != pk->sym_num_lit) pk->tfn_nd_ty[nd] = at;
            return at;
        }
        if (n->op == TOK_BANG && at == pk->sym_bool) return pk->sym_bool;
        diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                   "ill-typed unary operator in total fn");
        return 0;
    }
    case ND_BINOP: {
        uint32_t lt = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                          smaller, n_smaller, locals, n_locals, n->a, 0);
        uint32_t rt = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                          smaller, n_smaller, locals, n_locals, n->b, 0);
        uint32_t ut = pk_unify_ty(pk, lt, rt);
        if (!ut) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                       "type mismatch in binary operator inside total fn");
            return 0;
        }
        switch (n->op) {
        case TOK_PLUS: case TOK_MINUS: case TOK_STAR:
            if (!pk_is_numeric_ty(pk, ut)) return 0;
            if (nd < pk->tfn_nd_cap && (ut == pk->sym_i64 || ut == pk->sym_Int)) pk->tfn_nd_dom[nd] = ut;
            return ut;
        case TOK_SLASH: case TOK_PERCENT: {
            Node *rn = &pk->ast->nodes[n->b];
            bool ok_div = (rn->kind == ND_INT && rn->ival != 0 && rn->ival != -1) ||
                          (rn->kind == ND_IDENT && pk_pos_has(pk, rn->sym));
            if (!ok_div) {
                diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                           "division/modulo in total fn requires a non-zero non-(-1) constant or >0 guarded divisor");
                return 0;
            }
            if (!pk_is_numeric_ty(pk, ut)) return 0;
            if (nd < pk->tfn_nd_cap && (ut == pk->sym_i64 || ut == pk->sym_Int)) pk->tfn_nd_dom[nd] = ut;
            return ut;
        }
        case TOK_AMP: case TOK_PIPE: case TOK_CARET: case TOK_SHL: case TOK_SHR:
            if (ut != pk->sym_i64 && ut != pk->sym_num_lit) return 0;
            if (nd < pk->tfn_nd_cap) pk->tfn_nd_dom[nd] = pk->sym_i64;
            return pk->sym_i64;
        case TOK_LT: case TOK_LE: case TOK_GT: case TOK_GE:
            if (!pk_is_numeric_ty(pk, ut)) return 0;
            if (nd < pk->tfn_nd_cap && (ut == pk->sym_i64 || ut == pk->sym_Int)) pk->tfn_nd_dom[nd] = ut;
            return pk->sym_bool;
        case TOK_EQEQ: case TOK_NEQ:
            if (nd < pk->tfn_nd_cap && (ut == pk->sym_i64 || ut == pk->sym_Int)) pk->tfn_nd_dom[nd] = ut;
            return pk->sym_bool;
        case TOK_ANDAND: case TOK_OROR:
            return (ut == pk->sym_bool) ? pk->sym_bool : 0;
        default:
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                       "unsupported binary operator in total fn");
            return 0;
        }
    }
    case ND_BLOCK: {
        if (n->kids_len == 0) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                       "empty block cannot return a value in total fn");
            return 0;
        }
        uint32_t sub[32];
        uint32_t ns = n_smaller < 32 ? n_smaller : 32;
        if (ns > 0) memcpy(sub, smaller, ns * sizeof(uint32_t));
        TfnLocal loc[64];
        uint32_t nl = n_locals < 64 ? n_locals : 64;
        if (nl > 0) memcpy(loc, locals, nl * sizeof(TfnLocal));
        uint32_t dp = dec_param;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = pk->ast->kids[n->kids_off + i];
            Node *sn = &pk->ast->nodes[st];
            bool is_last = (i + 1 == n->kids_len);
            if (!is_last) {
                if (sn->kind == ND_WHILE || sn->kind == ND_LOOP) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "not_structural",
                               "while/loop is forbidden in total fn");
                    return 0;
                }
                if (sn->kind != ND_LET) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "total_fn_impure",
                               "only immutable 'let' bindings may precede the return expression in total fn");
                    return 0;
                }
                if (sn->flags & VAR_FLAG_MUT) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "total_fn_impure",
                               "mutable binding 'mut' is forbidden in total fn");
                    return 0;
                }
                const char *lbn = sn->sym ? strpool_get(pk->ast->sp, sn->sym) : "";
                if (!sn->sym || strcmp(lbn, "_") == 0 || pk_is_internal_name(pk, sn->sym) ||
                    is_ctor(pk, sn->sym, NULL, NULL)) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "total_fn_impure",
                               "let binder in total fn cannot be '_', a constructor, or use reserved internal prefix");
                    return 0;
                }
                uint32_t vt = check_total_fn_expr(pk, tf, dp, dec_param_ty, allowed_fns,
                                                  sub, ns, loc, nl, sn->a, sn->sym2);
                if (!vt) return 0;
                uint32_t bty = sn->sym2 ? pk_unify_ty(pk, vt, sn->sym2) : vt;
                if (!bty) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "total_fn_return",
                               "let binding type mismatch in total fn");
                    return 0;
                }
                if (nl >= 64) return 0;
                if (st < pk->tfn_nd_cap && bty != pk->sym_num_lit) pk->tfn_nd_ty[st] = bty;
                loc[nl].sym = sn->sym;
                loc[nl].ty = bty;
                nl++;
                // Remove shadowed binding from smaller & pos_vars sets and clear dp if shadowed
                uint32_t w = 0;
                for (uint32_t k = 0; k < ns; k++) if (sub[k] != sn->sym) sub[w++] = sub[k];
                ns = w;
                if (dp == sn->sym) dp = 0;
                pk_pos_remove(pk, sn->sym);
            } else {
                if (sn->kind == ND_LET) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "total_fn_return",
                               "total fn block cannot end with a 'let' statement without returning a value");
                    return 0;
                }
                uint32_t inner = (sn->kind == ND_RETURN || sn->kind == ND_EXPR_STMT) ? sn->a : st;
                uint32_t res = check_total_fn_expr(pk, tf, dp, dec_param_ty, allowed_fns,
                                                   sub, ns, loc, nl, inner, expected_ty);
                return res;
            }
        }
        return 0;
    }
    case ND_IF: {
        if (!n->c) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                       "if expression in total fn requires an else branch");
            return 0;
        }
        uint32_t ct = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                          smaller, n_smaller, locals, n_locals, n->a, pk->sym_bool);
        if (ct != pk->sym_bool) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                       "if condition in total fn must have type bool");
            return 0;
        }
        uint32_t saved_pos[32];
        uint32_t saved_pos_len = pk->pos_vars_len;
        if (saved_pos_len > 0) memcpy(saved_pos, pk->pos_vars, saved_pos_len * sizeof(uint32_t));
        pk_pos_from_cond(pk, n->a, true);
        uint32_t tt = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                          smaller, n_smaller, locals, n_locals, n->b, expected_ty);
        if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
        pk->pos_vars_len = saved_pos_len;
        pk_pos_from_cond(pk, n->a, false);
        uint32_t et = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                          smaller, n_smaller, locals, n_locals, n->c, expected_ty);
        if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
        pk->pos_vars_len = saved_pos_len;
        uint32_t ut = pk_unify_ty(pk, tt, et);
        if (!ut) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                       "if/else branches in total fn have incompatible return types");
            return 0;
        }
        if (nd < pk->tfn_nd_cap && ut != pk->sym_num_lit) pk->tfn_nd_ty[nd] = ut;
        return ut;
    }
    case ND_CALL: {
        if (n->op == 1) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                       "method calls are forbidden in total fn");
            return 0;
        }
        // Lexical scoping FIRST: local Fn<A,B> bindings ALWAYS shadow recursive/global functions
        for (int li = (int)n_locals - 1; li >= 0; li--) {
            if (locals[li].sym == n->sym) {
                uint32_t dom = 0, cod = 0;
                if (n->kids_len == 1 && pk_split_fn_ty(pk, locals[li].ty, &dom, &cod)) {
                    uint32_t at = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                                      smaller, n_smaller, locals, n_locals,
                                                      pk->ast->kids[n->kids_off], dom);
                    if (pk_unify_ty(pk, at, dom) == 0) return 0;
                    return cod;
                }
                diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                           "local variable is not a 1-argument Fn<A,B>");
                return 0;
            }
        }
        if (n->sym == tf->name) {
            if (dec_param == 0 || tf->dec_idx < 0 || (uint32_t)tf->dec_idx >= n->kids_len ||
                !find_ind(pk, dec_param_ty) || n->kids_len != tf->param_count || n->kids_len == 0) {
                diag_error(pk->diag, pk->ast->filename, n->line, "not_structural",
                           "recursive call in total fn requires structural descent on an inductive parameter");
                return 0;
            }
            uint32_t arg_dec = pk->ast->kids[n->kids_off + (uint32_t)tf->dec_idx];
            if (pk->ast->nodes[arg_dec].kind != ND_IDENT) {
                diag_error(pk->diag, pk->ast->filename, n->line, "not_structural",
                           "recursive call decreasing argument in total fn must be a strictly smaller pattern variable");
                return 0;
            }
            uint32_t asym = pk->ast->nodes[arg_dec].sym;
            bool ok = false;
            for (uint32_t i = 0; i < n_smaller; i++) if (smaller[i] == asym) { ok = true; break; }
            if (!ok) {
                diag_error(pk->diag, pk->ast->filename, n->line, "not_structural",
                           "recursive call in total fn does not structurally decrease inductive parameter");
                return 0;
            }
            for (uint32_t i = 0; i < n->kids_len; i++) {
                uint32_t at = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                                  smaller, n_smaller, locals, n_locals,
                                                  pk->ast->kids[n->kids_off + i], tf->param_tys[i]);
                if (pk_unify_ty(pk, at, tf->param_tys[i]) == 0) return 0;
            }
            return tf->ret_ty;
        }
        const char *cn = strpool_get(pk->ast->sp, n->sym);
        if (strcmp(cn, "app") == 0 && n->kids_len == 2) {
            uint32_t fty = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                               smaller, n_smaller, locals, n_locals,
                                               pk->ast->kids[n->kids_off], 0);
            uint32_t dom = 0, cod = 0;
            if (!pk_split_fn_ty(pk, fty, &dom, &cod)) {
                diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                           "app expects a Fn<A,B> first argument");
                return 0;
            }
            uint32_t at = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                              smaller, n_smaller, locals, n_locals,
                                              pk->ast->kids[n->kids_off + 1], dom);
            if (pk_unify_ty(pk, at, dom) == 0) return 0;
            return cod;
        }
        PInductive *cind = NULL;
        uint32_t car = 0, cvidx = 0;
        if (is_ctor_ex(pk, n->sym, &cind, &car, &cvidx) && cind->idx_count == 0) {
            if (n->kids_len != car) {
                diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                           "constructor arity mismatch in total fn");
                return 0;
            }
            for (uint32_t i = 0; i < car; i++) {
                uint32_t fty = (i < 24) ? cind->var_field_tys[cvidx][i] : 0;
                uint32_t at = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                                  smaller, n_smaller, locals, n_locals,
                                                  pk->ast->kids[n->kids_off + i], fty);
                if (pk_unify_ty(pk, at, fty) == 0) return 0;
            }
            return cind->name;
        }
        // Only strictly earlier verified `total fn` declarations may be called
        PTotalFn *callee = NULL;
        for (uint32_t f = 0; f < allowed_fns; f++) {
            if (pk->fns[f].name == n->sym && pk->fns[f].verified) { callee = &pk->fns[f]; break; }
        }
        if (!callee) {
            diag_error(pk->diag, pk->ast->filename, n->line, "not_structural",
                       "total fn may only call earlier verified total fns or constructors");
            return 0;
        }
        if (n->kids_len != callee->param_count) {
            diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_return",
                       "call arity mismatch in total fn");
            return 0;
        }
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t at = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                              smaller, n_smaller, locals, n_locals,
                                              pk->ast->kids[n->kids_off + i], callee->param_tys[i]);
            if (pk_unify_ty(pk, at, callee->param_tys[i]) == 0) return 0;
        }
        return callee->ret_ty;
    }
    case ND_MATCH: {
        uint32_t sty = check_total_fn_expr(pk, tf, dec_param, dec_param_ty, allowed_fns,
                                           smaller, n_smaller, locals, n_locals, n->a, 0);
        if (!sty) return 0;
        PInductive *sind = find_ind(pk, sty);
        if (sind && sind->univ_level == 0) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_universe_inconsistency",
                       "cannot eliminate Prop inductive inside computational total fn (large elimination forbidden)");
            return 0;
        }
        bool is_dec_scrut = false;
        if (dec_param != 0 && sind != NULL && sty == dec_param_ty &&
            n->a && pk->ast->nodes[n->a].kind == ND_IDENT) {
            uint32_t ss = pk->ast->nodes[n->a].sym;
            if (ss == dec_param) is_dec_scrut = true;
            for (uint32_t i = 0; i < n_smaller && !is_dec_scrut; i++) {
                if (smaller[i] == ss) is_dec_scrut = true;
            }
        }
        bool covered[64];
        memset(covered, 0, sizeof(covered));
        bool has_wild = false;
        bool has_true = false, has_false = false;
        uint32_t res_ty = 0;

        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t arm = pk->ast->kids[n->kids_off + i];
            Node *an = &pk->ast->nodes[arm];
            if (an->b != 0 || an->c != 0) {
                diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                           "match guards and or-patterns are unsupported in total fn");
                return 0;
            }
            uint32_t sub[32];
            uint32_t ns = 0;
            uint32_t dp = dec_param;
            TfnLocal loc[64];
            uint32_t nl = n_locals < 64 ? n_locals : 64;
            if (nl > 0) memcpy(loc, locals, nl * sizeof(TfnLocal));
            for (uint32_t k = 0; k < n_smaller && ns < 32; k++) {
                bool sh = false;
                for (uint32_t b = 0; b < an->kids_len; b++) {
                    if (pk->ast->nodes[pk->ast->kids[an->kids_off + b]].sym == smaller[k]) { sh = true; break; }
                }
                if (!sh) sub[ns++] = smaller[k];
            }
            uint32_t saved_pos[32];
            uint32_t saved_pos_len = pk->pos_vars_len;
            if (saved_pos_len > 0) memcpy(saved_pos, pk->pos_vars, saved_pos_len * sizeof(uint32_t));
            for (uint32_t b = 0; b < an->kids_len; b++) {
                uint32_t bsym = pk->ast->nodes[pk->ast->kids[an->kids_off + b]].sym;
                if (bsym == dp) dp = 0;
                pk_pos_remove(pk, bsym);
            }

            if (an->op == 1) {
                bool is_bp = (an->flags & ARM_FLAG_BOOL) != 0;
                if (sty == pk->sym_bool) {
                    if (!is_bp) {
                        if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                        pk->pos_vars_len = saved_pos_len;
                        diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                                   "integer literal pattern cannot match bool scrutinee in total fn");
                        return 0;
                    }
                    if (an->ival) has_true = true; else has_false = true;
                } else if (pk_is_numeric_ty(pk, sty)) {
                    if (is_bp) {
                        if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                        pk->pos_vars_len = saved_pos_len;
                        diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                                   "bool literal pattern cannot match integer scrutinee in total fn");
                        return 0;
                    }
                } else {
                    if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                    pk->pos_vars_len = saved_pos_len;
                    diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                               "literal pattern cannot match inductive scrutinee in total fn");
                    return 0;
                }
            } else if (an->op == 0 && an->sym) {
                const char *pname = strpool_get(pk->ast->sp, an->sym);
                if (strcmp(pname, "_") == 0 && an->kids_len == 0) {
                    has_wild = true;
                } else if (sind != NULL) {
                    int vidx = -1;
                    for (uint32_t v = 0; v < sind->var_count; v++) {
                        if (sind->vars[v] == an->sym) { vidx = (int)v; break; }
                    }
                    if (vidx < 0 || an->kids_len != sind->var_arity[vidx]) {
                        if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                        pk->pos_vars_len = saved_pos_len;
                        diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                                   "invalid constructor pattern or arity in total fn match");
                        return 0;
                    }
                    covered[vidx] = true;
                    for (uint32_t b = 0; b < an->kids_len; b++) {
                        uint32_t bsym = pk->ast->nodes[pk->ast->kids[an->kids_off + b]].sym;
                        const char *bname = bsym ? strpool_get(pk->ast->sp, bsym) : "";
                        if (!bsym || pk_is_internal_name(pk, bsym) || is_ctor(pk, bsym, NULL, NULL)) {
                            if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                            pk->pos_vars_len = saved_pos_len;
                            diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                                       "pattern binder cannot shadow a constructor or use reserved internal prefix");
                            return 0;
                        }
                        uint32_t fty = (b < 24) ? sind->var_field_tys[vidx][b] : 0;
                        if (fty == 0 || nl >= 64) {
                            if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                            pk->pos_vars_len = saved_pos_len;
                            return 0;
                        }
                        if (strcmp(bname, "_") != 0) {
                            if (dp == bsym) dp = 0;
                            uint32_t nsub = 0;
                            for (uint32_t si = 0; si < ns; si++) {
                                if (sub[si] != bsym) sub[nsub++] = sub[si];
                            }
                            ns = nsub;
                            uint32_t npv = 0;
                            for (uint32_t pi = 0; pi < pk->pos_vars_len; pi++) {
                                if (pk->pos_vars[pi] != bsym) pk->pos_vars[npv++] = pk->pos_vars[pi];
                            }
                            pk->pos_vars_len = npv;
                            loc[nl].sym = bsym;
                            loc[nl].ty = fty;
                            nl++;
                            if (is_dec_scrut && fty == dec_param_ty && ns < 32) {
                                sub[ns++] = bsym;
                            }
                        }
                    }
                } else {
                    if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                    pk->pos_vars_len = saved_pos_len;
                    diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                               "constructor pattern cannot match non-inductive scrutinee in total fn");
                    return 0;
                }
            } else {
                if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
                pk->pos_vars_len = saved_pos_len;
                diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_pattern",
                           "unsupported match pattern in total fn");
                return 0;
            }

            uint32_t at = check_total_fn_expr(pk, tf, dp, dec_param_ty, allowed_fns,
                                              sub, ns, loc, nl, an->a, expected_ty);
            if (saved_pos_len > 0) memcpy(pk->pos_vars, saved_pos, saved_pos_len * sizeof(uint32_t));
            pk->pos_vars_len = saved_pos_len;
            if (!at) return 0;
            if (res_ty == 0) res_ty = at;
            else {
                res_ty = pk_unify_ty(pk, res_ty, at);
                if (!res_ty) {
                    diag_error(pk->diag, pk->ast->filename, an->line, "total_fn_return",
                               "match arms have incompatible return types in total fn");
                    return 0;
                }
            }
        }

        // Exhaustiveness check
        if (sind != NULL) {
            if (!has_wild) {
                for (uint32_t v = 0; v < sind->var_count; v++) {
                    if (!covered[v]) {
                        diag_error(pk->diag, pk->ast->filename, n->line, "non_exhaustive_match",
                                   "non-exhaustive match in total fn");
                        return 0;
                    }
                }
            }
            if (sind->var_count == 0) {
                // Ex falso elimination of an empty inductive produces any expected type!
                return expected_ty ? expected_ty : tf->ret_ty;
            }
        } else if (sty == pk->sym_bool) {
            if (!has_wild && !(has_true && has_false)) {
                diag_error(pk->diag, pk->ast->filename, n->line, "non_exhaustive_match",
                           "non-exhaustive bool match in total fn");
                return 0;
            }
        } else if (pk_is_numeric_ty(pk, sty)) {
            if (!has_wild) {
                diag_error(pk->diag, pk->ast->filename, n->line, "non_exhaustive_match",
                           "integer match in total fn requires '_' catch-all arm");
                return 0;
            }
        }
        if (nd < pk->tfn_nd_cap && res_ty != 0 && res_ty != pk->sym_num_lit) pk->tfn_nd_ty[nd] = res_ty;
        return res_ty;
    }
    default:
        diag_error(pk->diag, pk->ast->filename, n->line, "total_fn_impure",
                   "unsupported expression form inside total fn");
        return 0;
    }
}

static bool is_strict_subterm_of(const ProofKernel *pk, uint32_t sym, uint32_t target_param) {
    uint32_t cur = sym;
    for (int depth = 0; depth < 16; depth++) {
        bool found = false;
        for (int i = (int)pk->ctx_len - 1; i >= 0; i--) {
            if (pk->ctx[i].var == cur) {
                if (pk->ctx[i].smaller_of == 0) return false;
                if (pk->ctx[i].smaller_of == target_param) return true;
                cur = pk->ctx[i].smaller_of;
                found = true;
                break;
            }
        }
        if (!found) break;
    }
    return false;
}

// =============================================================================
// Multivariate Integer Polynomial Ring Solver (`ring`) with Ideal Certificate
// Sound over BOTH Z (`Int`) and Z/2^64Z (wrapping `i64`)!
// =============================================================================

#define RING_MAX_VARS 16
#define RING_MAX_TERMS 128

typedef struct {
    PTerm *atoms[RING_MAX_VARS];
    uint32_t nvars;
} PolyVarMap;

typedef struct {
    __int128 coeff;
    uint8_t exp[RING_MAX_VARS];
} PolyTerm;

typedef struct {
    PolyTerm terms[RING_MAX_TERMS];
    uint32_t count;
} Poly;

typedef struct {
    int n_steps;
    uint32_t nvars;
    int hyp_idx[32];
    __int128 mult[32];
    uint8_t mult_exp[32][RING_MAX_VARS];
} RingCert;

static int poly_atom_id(PolyVarMap *vm, PTerm *t) {
    for (uint32_t i = 0; i < vm->nvars; i++) {
        if (pt_eq(vm->atoms[i], t)) return (int)i;
    }
    if (vm->nvars >= RING_MAX_VARS) return -1;
    vm->atoms[vm->nvars] = t;
    return (int)(vm->nvars++);
}

static int poly_exp_cmp(const uint8_t a[RING_MAX_VARS], const uint8_t b[RING_MAX_VARS]) {
    for (int i = 0; i < RING_MAX_VARS; i++) {
        if (a[i] != b[i]) return (int)a[i] - (int)b[i];
    }
    return 0;
}

static bool poly_add_term(Poly *p, __int128 coeff, const uint8_t exp[RING_MAX_VARS]) {
    if (coeff == 0) return true;
    uint32_t pos = 0;
    while (pos < p->count) {
        int c = poly_exp_cmp(p->terms[pos].exp, exp);
        if (c == 0) {
            __int128 sum = 0;
            if (__builtin_add_overflow(p->terms[pos].coeff, coeff, &sum)) return false;
            if (sum == 0) {
                for (uint32_t j = pos; j + 1 < p->count; j++) p->terms[j] = p->terms[j + 1];
                p->count--;
            } else {
                p->terms[pos].coeff = sum;
            }
            return true;
        }
        if (c > 0) break;
        pos++;
    }
    if (p->count >= RING_MAX_TERMS) return false;
    for (uint32_t j = p->count; j > pos; j--) p->terms[j] = p->terms[j - 1];
    p->terms[pos].coeff = coeff;
    memcpy(p->terms[pos].exp, exp, RING_MAX_VARS);
    p->count++;
    return true;
}

static bool poly_add_scaled_mono(Poly *dst, const Poly *src, __int128 scale, const uint8_t m_exp[RING_MAX_VARS]) {
    if (scale == 0) return true;
    for (uint32_t i = 0; i < src->count; i++) {
        __int128 prod = 0;
        if (__builtin_mul_overflow(src->terms[i].coeff, scale, &prod)) return false;
        uint8_t exp[RING_MAX_VARS];
        for (int v = 0; v < RING_MAX_VARS; v++) {
            int s = (int)src->terms[i].exp[v] + (int)m_exp[v];
            if (s > 255) return false;
            exp[v] = (uint8_t)s;
        }
        if (!poly_add_term(dst, prod, exp)) return false;
    }
    return true;
}

static bool poly_add_scaled(Poly *dst, const Poly *src, __int128 scale) {
    uint8_t z[RING_MAX_VARS];
    memset(z, 0, sizeof(z));
    return poly_add_scaled_mono(dst, src, scale, z);
}

static bool poly_mul(const Poly *a, const Poly *b, Poly *out) {
    out->count = 0;
    for (uint32_t i = 0; i < a->count; i++) {
        for (uint32_t j = 0; j < b->count; j++) {
            __int128 prod = 0;
            if (__builtin_mul_overflow(a->terms[i].coeff, b->terms[j].coeff, &prod)) return false;
            uint8_t exp[RING_MAX_VARS];
            for (int k = 0; k < RING_MAX_VARS; k++) {
                uint32_t e = (uint32_t)a->terms[i].exp[k] + (uint32_t)b->terms[j].exp[k];
                if (e > 255) return false;
                exp[k] = (uint8_t)e;
            }
            if (!poly_add_term(out, prod, exp)) return false;
        }
    }
    return true;
}

static bool poly_from_pt(ProofKernel *pk, PTerm *t, PolyVarMap *vm, Poly *out) {
    out->count = 0;
    if (!t) return false;
    if (t->kind == PT_INT) {
        uint8_t z[RING_MAX_VARS] = {0};
        return poly_add_term(out, (__int128)t->ival, z);
    }
    if (t->kind == PT_BINOP && t->nargs == 2 &&
        (t->op == TOK_PLUS || t->op == TOK_MINUS || t->op == TOK_STAR)) {
        Poly l, r;
        if (!poly_from_pt(pk, t->args[0], vm, &l) || !poly_from_pt(pk, t->args[1], vm, &r)) return false;
        if (t->op == TOK_PLUS) {
            *out = l;
            return poly_add_scaled(out, &r, 1);
        }
        if (t->op == TOK_MINUS) {
            *out = l;
            return poly_add_scaled(out, &r, -1);
        }
        return poly_mul(&l, &r, out);
    }
    if (t->kind == PT_VAR || t->kind == PT_APP || t->kind == PT_CTOR || t->kind == PT_HAPP) {
        if (!pk_is_numeric_ty(pk, pk_infer_term_ty(pk, t))) return false;
        int id = poly_atom_id(vm, t);
        if (id < 0) return false;
        uint8_t e[RING_MAX_VARS] = {0};
        e[id] = 1;
        return poly_add_term(out, 1, e);
    }
    return false;
}

static bool ring_prove_ex(ProofKernel *pk, PTerm *goal, RingCert *out_cert) {
    if (out_cert) memset(out_cert, 0, sizeof(*out_cert));
    goal = pt_norm(pk, goal, 64);
    if (!goal || goal->kind != PT_EQ) return false;
    uint32_t gty = pk_unify_ty(pk, pk_infer_term_ty(pk, goal->args[0]), pk_infer_term_ty(pk, goal->args[1]));
    if (!pk_is_numeric_ty(pk, gty)) return false;
    // Ground numeral goals live in mathematical Z (Int), never mixing wrapping i64 hypotheses!
    if (gty == pk->sym_num_lit) gty = pk->sym_Int;

    PolyVarMap vm;
    memset(&vm, 0, sizeof(vm));
    Poly lhs, rhs, orig_g;
    if (!poly_from_pt(pk, pt_norm(pk, goal->args[0], 64), &vm, &lhs)) return false;
    if (!poly_from_pt(pk, pt_norm(pk, goal->args[1], 64), &vm, &rhs)) return false;
    orig_g = lhs;
    if (!poly_add_scaled(&orig_g, &rhs, -1)) return false;
    if (orig_g.count == 0) return true;

    Poly hyps[32];
    int hyp_ctx_idx[32];
    uint32_t nh = 0;
    for (uint32_t i = 0; i < pk->ctx_len && nh < 32; i++) {
        PTerm *h = pk->ctx[i].hyp;
        if (!h) continue;
        h = pt_norm(pk, h, 32);
        if (h->kind != PT_EQ) continue;
        uint32_t hty = pk_unify_ty(pk, pk_infer_term_ty(pk, h->args[0]), pk_infer_term_ty(pk, h->args[1]));
        if (pk_unify_ty(pk, hty, gty) == 0) continue;
        Poly hl, hr, hp;
        if (!poly_from_pt(pk, pt_norm(pk, h->args[0], 32), &vm, &hl)) continue;
        if (!poly_from_pt(pk, pt_norm(pk, h->args[1], 32), &vm, &hr)) continue;
        hp = hl;
        if (!poly_add_scaled(&hp, &hr, -1)) continue;
        if (hp.count > 0) {
            hyp_ctx_idx[nh] = (int)i;
            hyps[nh++] = hp;
        }
    }

    Poly g = orig_g;
    RingCert cert;
    memset(&cert, 0, sizeof(cert));
    cert.nvars = vm.nvars;
    const __int128 I128_MIN = -((__int128)1 << 126) - ((__int128)1 << 126);
    for (int step = 0; step < 32 && g.count > 0; step++) {
        bool reduced = false;
        PolyTerm *lt_g = &g.terms[g.count - 1];
        for (uint32_t i = 0; i < nh; i++) {
            PolyTerm *lt_h = &hyps[i].terms[hyps[i].count - 1];
            if (lt_h->coeff == 0) continue;
            if (lt_g->coeff == I128_MIN && lt_h->coeff == -1) continue;
            bool divides = ((lt_g->coeff % lt_h->coeff) == 0);
            uint8_t q_exp[RING_MAX_VARS];
            memset(q_exp, 0, sizeof(q_exp));
            if (divides) {
                for (uint32_t v = 0; v < vm.nvars; v++) {
                    if (lt_h->exp[v] > lt_g->exp[v]) { divides = false; break; }
                    q_exp[v] = (uint8_t)(lt_g->exp[v] - lt_h->exp[v]);
                }
            }
            if (divides) {
                __int128 k = lt_g->coeff / lt_h->coeff;
                if (k == 0 || k == I128_MIN) continue;
                Poly next = g;
                if (poly_add_scaled_mono(&next, &hyps[i], -k, q_exp)) {
                    g = next;
                    cert.hyp_idx[cert.n_steps] = hyp_ctx_idx[i];
                    cert.mult[cert.n_steps] = -k;
                    memcpy(cert.mult_exp[cert.n_steps], q_exp, sizeof(q_exp));
                    cert.n_steps++;
                    reduced = true;
                    break;
                }
            }
        }
        if (!reduced) break;
    }
    if (g.count != 0) return false;

    // Self-verify ideal certificate from scratch: orig_g + sum(mult[s] * x^{mult_exp[s]} * H[s]) == 0
    Poly check = orig_g;
    for (int s = 0; s < cert.n_steps; s++) {
        uint32_t hi = 0;
        while (hi < nh && hyp_ctx_idx[hi] != cert.hyp_idx[s]) hi++;
        if (hi >= nh || !poly_add_scaled_mono(&check, &hyps[hi], cert.mult[s], cert.mult_exp[s])) return false;
    }
    if (check.count != 0) return false;
    if (out_cert) *out_cert = cert;
    return true;
}

// =============================================================================
// Bit-Exact 64-Bit Signed Two's-Complement Solver (`bv_decide`)
// =============================================================================

typedef struct {
    PTerm *atoms[32];
    int32_t bits[32][64];
    int nvars;
} BvAtomMap;

static bool bv_blast_term(ProofKernel *pk, SatCnf *cnf, BvAtomMap *bm, PTerm *t, int32_t out[64]) {
    if (!t) return false;
    if (t->kind == PT_INT) {
        if (t->ty_sym != pk->sym_i64) return false;
        bv_const64(t->ival, out);
        return true;
    }
    if (t->kind == PT_BINOP && t->nargs == 2) {
        int32_t a[64], b[64];
        if (t->op == TOK_SHL || t->op == TOK_SHR) {
            if (t->args[1]->kind != PT_INT) return false;
            if (!bv_blast_term(pk, cnf, bm, t->args[0], a)) return false;
            if (t->op == TOK_SHL) bv_shl_const64(a, t->args[1]->ival, out);
            else bv_shr_const64(a, t->args[1]->ival, out);
            return true;
        }
        if (t->op == TOK_STAR) {
            if (t->args[0]->kind == PT_INT) {
                if (!bv_blast_term(pk, cnf, bm, t->args[1], b)) return false;
                bv_mul_const64(cnf, b, t->args[0]->ival, out);
                return true;
            }
            if (t->args[1]->kind == PT_INT) {
                if (!bv_blast_term(pk, cnf, bm, t->args[0], a)) return false;
                bv_mul_const64(cnf, a, t->args[1]->ival, out);
                return true;
            }
            return false;
        }
        if (!bv_blast_term(pk, cnf, bm, t->args[0], a) || !bv_blast_term(pk, cnf, bm, t->args[1], b)) return false;
        if (t->op == TOK_PLUS)  { bv_add64(cnf, a, b, -1, out); return true; }
        if (t->op == TOK_MINUS) { bv_sub64(cnf, a, b, out); return true; }
        if (t->op == TOK_AMP)   { for (int i = 0; i < 64; i++) out[i] = sat_and(cnf, a[i], b[i]); return true; }
        if (t->op == TOK_PIPE)  { for (int i = 0; i < 64; i++) out[i] = sat_or(cnf, a[i], b[i]); return true; }
        if (t->op == TOK_CARET) { for (int i = 0; i < 64; i++) out[i] = sat_xor(cnf, a[i], b[i]); return true; }
        return false;
    }
    if (t->kind == PT_VAR || t->kind == PT_APP || t->kind == PT_CTOR || t->kind == PT_HAPP) {
        uint32_t ty = pk_infer_term_ty(pk, t);
        if (ty != pk->sym_i64) return false;
        for (int i = 0; i < bm->nvars; i++) {
            if (pt_eq(bm->atoms[i], t)) { memcpy(out, bm->bits[i], sizeof(int32_t) * 64); return true; }
        }
        if (bm->nvars >= 32) return false;
        int id = bm->nvars++;
        bm->atoms[id] = t;
        for (int i = 0; i < 64; i++) bm->bits[id][i] = sat_new_var(cnf);
        memcpy(out, bm->bits[id], sizeof(int32_t) * 64);
        return true;
    }
    return false;
}

static bool bv_blast_prop(ProofKernel *pk, SatCnf *cnf, BvAtomMap *bm, PTerm *p, int32_t *out_lit) {
    if (!p) return false;
    if (p->kind == PT_TRUE) { *out_lit = 1; return true; }
    if (p->kind == PT_FALSE) { *out_lit = -1; return true; }
    if (p->kind == PT_EQ || p->kind == PT_LE || p->kind == PT_LT) {
        // Soundness: bv_decide strictly applies to 64-bit i64 propositions (never Int or bare #num)!
        uint32_t ty = pk_unify_ty(pk, pk_infer_term_ty(pk, p->args[0]), pk_infer_term_ty(pk, p->args[1]));
        if (ty != pk->sym_i64) return false;
        int32_t a[64], b[64];
        if (!bv_blast_term(pk, cnf, bm, p->args[0], a) || !bv_blast_term(pk, cnf, bm, p->args[1], b)) return false;
        if (p->kind == PT_EQ) *out_lit = bv_eq64(cnf, a, b);
        else if (p->kind == PT_LE) *out_lit = bv_sle64(cnf, a, b);
        else *out_lit = bv_slt64(cnf, a, b);
        return true;
    }
    if (p->kind == PT_AND) {
        int32_t l = 0, r = 0;
        if (!bv_blast_prop(pk, cnf, bm, p->args[0], &l) || !bv_blast_prop(pk, cnf, bm, p->args[1], &r)) return false;
        *out_lit = sat_and(cnf, l, r);
        return true;
    }
    if (p->kind == PT_OR) {
        int32_t l = 0, r = 0;
        if (!bv_blast_prop(pk, cnf, bm, p->args[0], &l) || !bv_blast_prop(pk, cnf, bm, p->args[1], &r)) return false;
        *out_lit = sat_or(cnf, l, r);
        return true;
    }
    if (p->kind == PT_NOT) {
        int32_t l = 0;
        if (!bv_blast_prop(pk, cnf, bm, p->args[0], &l)) return false;
        *out_lit = -l;
        return true;
    }
    if (p->kind == PT_IMP) {
        int32_t l = 0, r = 0;
        if (!bv_blast_prop(pk, cnf, bm, p->args[0], &l) || !bv_blast_prop(pk, cnf, bm, p->args[1], &r)) return false;
        *out_lit = sat_or(cnf, -l, r);
        return true;
    }
    return false;
}

static bool bv_decide_prove(ProofKernel *pk, PTerm *goal, uint32_t line,
                            SatCnf *out_cnf, bool *out_used_ring, RingCert *out_ring) {
    if (out_used_ring) *out_used_ring = false;
    goal = pt_norm(pk, goal, 32);
    SatCnf cnf;
    sat_init(&cnf);
    BvAtomMap bm;
    memset(&bm, 0, sizeof(bm));

    for (uint32_t i = 0; i < pk->ctx_len; i++) {
        PTerm *h = pk->ctx[i].hyp;
        if (!h) continue;
        h = pt_norm(pk, h, 32);
        int32_t hl = 0;
        if (bv_blast_prop(pk, &cnf, &bm, h, &hl)) {
            sat_add1(&cnf, hl);
        }
    }
    int32_t gl = 0;
    if (!bv_blast_prop(pk, &cnf, &bm, goal, &gl)) {
        sat_free(&cnf);
        // Fallback: if goal is a polynomial equality strictly over i64, ring is exact mod 2^64!
        if (goal->kind == PT_EQ &&
            pk_unify_ty(pk, pk_infer_term_ty(pk, goal->args[0]), pk_infer_term_ty(pk, goal->args[1])) == pk->sym_i64 &&
            ring_prove_ex(pk, goal, out_ring)) {
            if (out_used_ring) *out_used_ring = true;
            return true;
        }
        diag_error(pk->diag, pk->ast->filename, line, "proof_bv_decide",
                   "bv_decide supports 64-bit i64 bitwise/arithmetic propositions");
        return false;
    }
    // Negate goal and prove UNSAT
    sat_add1(&cnf, -gl);
    int res = bv_cdcl_solve(&cnf);
    if (res == 1) {
        if (!bv_verify_rup(&cnf)) {
            sat_free(&cnf);
            diag_error(pk->diag, pk->ast->filename, line, "proof_bv_decide",
                       "internal error: bv_decide RUP certificate self-verification failed");
            return false;
        }
        if (out_cnf) { *out_cnf = cnf; }
        else sat_free(&cnf);
        return true;
    }
    if (res == 0 && cnf.model) {
        char msg[256];
        size_t pos = (size_t)snprintf(msg, sizeof(msg), "bv_decide refuted goal (64-bit counterexample:");
        for (int i = 0; i < bm.nvars && pos + 40 < sizeof(msg); i++) {
            if (bm.atoms[i]->kind == PT_VAR) {
                uint64_t val = 0;
                for (int b = 0; b < 64; b++) {
                    int32_t v = bm.bits[i][b];
                    if (v > 0 && cnf.model[v] > 0) val |= (1ULL << b);
                }
                pos += (size_t)snprintf(msg + pos, sizeof(msg) - pos, " %s=%lld",
                                        strpool_get(pk->ast->sp, bm.atoms[i]->sym), (long long)(int64_t)val);
            }
        }
        snprintf(msg + pos, sizeof(msg) - pos, ")");
        diag_error(pk->diag, pk->ast->filename, line, "proof_bv_decide", msg);
    } else {
        diag_error(pk->diag, pk->ast->filename, line, "proof_bv_decide",
                   "bv_decide could not prove 64-bit bitvector goal within solver limit");
    }
    sat_free(&cnf);
    return false;
}

// =============================================================================
// Certificate Serialization Helpers (`.ramacert` format for independent kernel)
// =============================================================================

static const char *tok_op_name(uint8_t op) {
    switch (op) {
    case TOK_PLUS: return "+"; case TOK_MINUS: return "-"; case TOK_STAR: return "*";
    case TOK_SLASH: return "/"; case TOK_PERCENT: return "%";
    case TOK_AMP: return "&"; case TOK_PIPE: return "|"; case TOK_CARET: return "^";
    case TOK_SHL: return "<<"; case TOK_SHR: return ">>";
    case TOK_LT: return "<"; case TOK_LE: return "<="; case TOK_GT: return ">"; case TOK_GE: return ">=";
    case TOK_EQEQ: return "=="; case TOK_NEQ: return "!=";
    case TOK_ANDAND: return "&&"; case TOK_OROR: return "||"; case TOK_BANG: return "!";
    default: return "?";
    }
}

static void emit_pterm_sexpr(ProofKernel *pk, CertBuf *b, const PTerm *t) {
    if (!b || !t) return;
    switch (t->kind) {
    case PT_VAR:
        cb_append(b, "(V "); cb_append(b, strpool_get(pk->ast->sp, t->sym)); cb_append(b, ")");
        break;
    case PT_INT:
        cb_append(b, t->ty_sym == pk->sym_i64 ? "(I64 " : "(I ");
        cb_append_i128(b, t->ival);
        cb_append(b, ")");
        break;
    case PT_BOOL:
        cb_append(b, t->ival ? "(B 1)" : "(B 0)");
        break;
    case PT_TRUE:  cb_append(b, "(TRUE)"); break;
    case PT_FALSE: cb_append(b, "(FALSE)"); break;
    case PT_CTOR:
        cb_append(b, "(C "); cb_append(b, strpool_get(pk->ast->sp, t->sym));
        for (uint32_t i = 0; i < t->nargs; i++) { cb_append(b, " "); emit_pterm_sexpr(pk, b, t->args[i]); }
        cb_append(b, ")");
        break;
    case PT_APP:
        cb_append(b, "(A "); cb_append(b, strpool_get(pk->ast->sp, t->sym));
        for (uint32_t i = 0; i < t->nargs; i++) { cb_append(b, " "); emit_pterm_sexpr(pk, b, t->args[i]); }
        cb_append(b, ")");
        break;
    case PT_BINOP:
        cb_append(b, "(OP "); cb_append(b, tok_op_name(t->op)); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_EQ:
        cb_append(b, "(EQ "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_LE:
        cb_append(b, "(LE "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_LT:
        cb_append(b, "(LT "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_AND:
        cb_append(b, "(AND "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_OR:
        cb_append(b, "(OR "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_IMP:
        cb_append(b, "(IMP "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_NOT:
        cb_append(b, "(NOT "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, ")");
        break;
    case PT_FORALL:
        cb_append(b, "(FORALL "); cb_append(b, strpool_get(pk->ast->sp, t->sym)); cb_append(b, " ");
        cb_append(b, strpool_get(pk->ast->sp, t->ty_sym)); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, ")");
        break;
    case PT_EXISTS:
        cb_append(b, "(EXISTS "); cb_append(b, strpool_get(pk->ast->sp, t->sym)); cb_append(b, " ");
        cb_append(b, strpool_get(pk->ast->sp, t->ty_sym)); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, ")");
        break;
    case PT_FAM:
        cb_append(b, "(FAM "); cb_append(b, strpool_get(pk->ast->sp, t->sym));
        for (uint32_t i = 0; i < t->nargs; i++) { cb_append(b, " "); emit_pterm_sexpr(pk, b, t->args[i]); }
        cb_append(b, ")");
        break;
    case PT_HAPP:
        cb_append(b, "(HAPP "); emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[1]); cb_append(b, ")");
        break;
    case PT_LAM:
        cb_append(b, "(LAM "); cb_append(b, strpool_get(pk->ast->sp, t->sym)); cb_append(b, " ");
        cb_append(b, strpool_get(pk->ast->sp, t->ty_sym)); cb_append(b, " ");
        emit_pterm_sexpr(pk, b, t->args[0]); cb_append(b, ")");
        break;
    }
}

static void emit_omega_cert_sexpr(CertBuf *b, const OmegaCert *oc) {
    if (!b || !oc) return;
    cb_append(b, "(OC ");
    cb_append_i128(b, oc->n_init); cb_append(b, " ");
    cb_append_i128(b, oc->n_vars); cb_append(b, " ");
    cb_append_i128(b, oc->contra_row); cb_append(b, " ");
    cb_append_i128(b, oc->n_steps);
    for (int s = 0; s < oc->n_steps; s++) {
        const OmegaStep *st = &oc->steps[s];
        if (st->kind == OM_COMB) {
            cb_append(b, " (COMB ");
            cb_append_i128(b, st->a); cb_append(b, " "); cb_append_i128(b, st->sa); cb_append(b, " ");
            cb_append_i128(b, st->b); cb_append(b, " "); cb_append_i128(b, st->sb); cb_append(b, ")");
        } else {
            cb_append(b, " (DIV ");
            cb_append_i128(b, st->a); cb_append(b, " "); cb_append_i128(b, st->sa); cb_append(b, ")");
        }
    }
    cb_append(b, ")");
}

static void emit_ast_expr_sexpr(ProofKernel *pk, CertBuf *b, uint32_t nd) {
    if (!b || !nd) { if (b) cb_append(b, "(NIL)"); return; }
    Node *n = &pk->ast->nodes[nd];
    switch (n->kind) {
    case ND_INT:
        cb_append(b, "(I "); cb_append_i128(b, n->ival); cb_append(b, ")");
        break;
    case ND_BOOL:
        cb_append(b, n->ival ? "(B 1)" : "(B 0)");
        break;
    case ND_IDENT:
        cb_append(b, "(V "); cb_append(b, strpool_get(pk->ast->sp, n->sym)); cb_append(b, ")");
        break;
    case ND_UNOP:
        cb_append(b, "(UNOP "); cb_append(b, tok_op_name(n->op)); cb_append(b, " ");
        emit_ast_expr_sexpr(pk, b, n->a); cb_append(b, ")");
        break;
    case ND_BINOP:
        cb_append(b, "(OP "); cb_append(b, tok_op_name(n->op)); cb_append(b, " ");
        emit_ast_expr_sexpr(pk, b, n->a); cb_append(b, " ");
        emit_ast_expr_sexpr(pk, b, n->b); cb_append(b, ")");
        break;
    case ND_CALL:
        cb_append(b, "(CALL "); cb_append(b, strpool_get(pk->ast->sp, n->sym));
        for (uint32_t i = 0; i < n->kids_len; i++) {
            cb_append(b, " ");
            emit_ast_expr_sexpr(pk, b, pk->ast->kids[n->kids_off + i]);
        }
        cb_append(b, ")");
        break;
    case ND_IF:
        cb_append(b, "(IF ");
        emit_ast_expr_sexpr(pk, b, n->a); cb_append(b, " ");
        emit_ast_expr_sexpr(pk, b, n->b); cb_append(b, " ");
        emit_ast_expr_sexpr(pk, b, n->c); cb_append(b, ")");
        break;
    case ND_RETURN:
    case ND_EXPR_STMT:
        emit_ast_expr_sexpr(pk, b, n->a);
        break;
    case ND_BLOCK: {
        int n_open = 0;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = pk->ast->kids[n->kids_off + i];
            Node *sn = &pk->ast->nodes[st];
            if (sn->kind == ND_LET) {
                if (sn->sym2 != 0) {
                    cb_append(b, "(ELET_TY "); cb_append(b, strpool_get(pk->ast->sp, sn->sym)); cb_append(b, " ");
                    cb_append(b, strpool_get(pk->ast->sp, sn->sym2)); cb_append(b, " ");
                } else {
                    cb_append(b, "(ELET "); cb_append(b, strpool_get(pk->ast->sp, sn->sym)); cb_append(b, " ");
                }
                emit_ast_expr_sexpr(pk, b, sn->a); cb_append(b, " ");
                n_open++;
            } else {
                emit_ast_expr_sexpr(pk, b, st);
            }
        }
        for (int k = 0; k < n_open; k++) cb_append(b, ")");
        break;
    }
    case ND_MATCH:
        cb_append(b, "(EMATCH ");
        emit_ast_expr_sexpr(pk, b, n->a);
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t arm = pk->ast->kids[n->kids_off + i];
            Node *an = &pk->ast->nodes[arm];
            cb_append(b, " (ARM ");
            if (an->op == 0 && an->sym && strcmp(strpool_get(pk->ast->sp, an->sym), "_") == 0 && an->kids_len == 0) {
                cb_append(b, "WILD ");
            } else if (an->op == 0) {
                cb_append(b, "CTOR "); cb_append(b, strpool_get(pk->ast->sp, an->sym));
                cb_append(b, " (");
                for (uint32_t k = 0; k < an->kids_len; k++) {
                    if (k > 0) cb_append(b, " ");
                    cb_append(b, strpool_get(pk->ast->sp, pk->ast->nodes[pk->ast->kids[an->kids_off + k]].sym));
                }
                cb_append(b, ") ");
            } else if (an->op == 1) {
                if (an->flags & ARM_FLAG_BOOL) {
                    cb_append(b, an->ival ? "BOOL 1 " : "BOOL 0 ");
                } else {
                    cb_append(b, "INT "); cb_append_i128(b, an->ival); cb_append(b, " ");
                }
            } else {
                cb_append(b, "WILD ");
            }
            emit_ast_expr_sexpr(pk, b, an->a);
            cb_append(b, ")");
        }
        cb_append(b, ")");
        break;
    default:
        cb_append(b, "(UNSUPPORTED)");
        break;
    }
}

static bool ctx_has_var(ProofKernel *pk, uint32_t sym) {
    for (uint32_t i = 0; i < pk->ctx_len; i++) {
        if (pk->ctx[i].var == sym) return true;
    }
    return false;
}

static PTerm *infer_proof(ProofKernel *pk, uint32_t nd, CertBuf *cb);
static bool check_proof(ProofKernel *pk, uint32_t nd, PTerm *goal, CertBuf *cb);

static PTerm *infer_proof(ProofKernel *pk, uint32_t nd, CertBuf *cb) {
    if (!nd) return NULL;
    Node *n = &pk->ast->nodes[nd];

    if (n->kind == ND_IDENT) {
        for (int i = (int)pk->ctx_len - 1; i >= 0; i--) {
            if (pk->ctx[i].var == n->sym) {
                if (cb && pk->ctx[i].hyp) {
                    cb_append(cb, "(VAR "); cb_append(cb, strpool_get(pk->ast->sp, n->sym)); cb_append(cb, ")");
                }
                return pk->ctx[i].hyp;
            }
        }
        PTheorem *th = find_thm(pk, n->sym);
        if (th && th->param_count == 0 && n->sym != pk->cur_thm_name) {
            if (cb) {
                cb_append(cb, "(THM "); cb_append(cb, strpool_get(pk->ast->sp, n->sym)); cb_append(cb, ")");
            }
            return th->goal;
        }
        // Nullary indexed inductive family constructor (e.g. `CzNil`, `CsNil`, `Ms00`, `DiscM0`)
        PInductive *find = NULL;
        uint32_t far = 0, fvidx = 0;
        if (is_ctor_ex(pk, n->sym, &find, &far, &fvidx) && find->idx_count > 0 && far == 0) {
            if (cb) {
                cb_append(cb, "(FAM_CTOR "); cb_append(cb, strpool_get(pk->ast->sp, n->sym)); cb_append(cb, ")");
            }
            PTerm *rargs[8];
            for (uint32_t r = 0; r < find->idx_count; r++) rargs[r] = find->var_ret_idxs[fvidx][r];
            return pt_norm(pk, pt_call(&pk->pa, PT_FAM, find->name, rargs, find->idx_count), 64);
        }
        return NULL;
    }
    if (n->kind == ND_P_SYM) {
        CertBuf sub = {0};
        PTerm *inner = infer_proof(pk, n->a, cb ? &sub : NULL);
        if (!inner) { free(sub.data); return NULL; }
        inner = pt_norm(pk, inner, 32);
        if (inner->kind == PT_EQ) {
            uint32_t lt = pk_infer_term_ty(pk, inner->args[1]);
            uint32_t rt = pk_infer_term_ty(pk, inner->args[0]);
            if (pk_unify_ty(pk, lt, rt) == 0) { free(sub.data); return NULL; }
            if (cb) { cb_append(cb, "(SYM "); cb_append(cb, sub.data); cb_append(cb, ")"); }
            free(sub.data);
            return pt_bin(&pk->pa, PT_EQ, 0, inner->args[1], inner->args[0]);
        }
        free(sub.data);
        return NULL;
    }
    if (n->kind == ND_P_TRANS) {
        CertBuf s1 = {0}, s2 = {0};
        PTerm *p = infer_proof(pk, n->a, cb ? &s1 : NULL);
        PTerm *q = infer_proof(pk, n->b, cb ? &s2 : NULL);
        if (!p || !q) { free(s1.data); free(s2.data); return NULL; }
        p = pt_norm(pk, p, 32);
        q = pt_norm(pk, q, 32);
        if (p->kind == PT_EQ && q->kind == PT_EQ && pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq, p->args[1], q->args[0])) {
            uint32_t lt = pk_infer_term_ty(pk, p->args[0]);
            uint32_t rt = pk_infer_term_ty(pk, q->args[1]);
            if (pk_unify_ty(pk, lt, rt) == 0) { free(s1.data); free(s2.data); return NULL; }
            if (cb) { cb_append(cb, "(TRANS "); cb_append(cb, s1.data); cb_append(cb, " "); cb_append(cb, s2.data); cb_append(cb, ")"); }
            free(s1.data); free(s2.data);
            return pt_bin(&pk->pa, PT_EQ, 0, p->args[0], q->args[1]);
        }
        free(s1.data); free(s2.data);
        return NULL;
    }
    if (n->kind == ND_P_CONG) {
        CertBuf sub = {0};
        PTerm *p = infer_proof(pk, n->b, cb ? &sub : NULL);
        if (!p) { free(sub.data); return NULL; }
        p = pt_norm(pk, p, 32);
        if (p->kind != PT_EQ || pk->ast->nodes[n->a].kind != ND_IDENT) { free(sub.data); return NULL; }
        uint32_t fsym = pk->ast->nodes[n->a].sym;
        uint32_t lty = pk_infer_term_ty(pk, p->args[0]);
        uint32_t rty = pk_infer_term_ty(pk, p->args[1]);
        if (pk_unify_ty(pk, lty, rty) == 0) { free(sub.data); return NULL; }
        // SOUNDNESS: `cong(f, p)` checks BOTH sides of `p` against `f`'s parameter type!
        PInductive *cind = NULL;
        uint32_t car = 0, cvidx = 0;
        PTermKind tk;
        uint32_t pty = 0;
        if (is_ctor_ex(pk, fsym, &cind, &car, &cvidx)) {
            if (car != 1 || cind->idx_count != 0) { free(sub.data); return NULL; }
            pty = cind->var_field_tys[cvidx][0];
            tk = PT_CTOR;
        } else {
            PTotalFn *tf = find_total_fn(pk, fsym);
            if (!tf || !tf->verified || tf->param_count != 1) { free(sub.data); return NULL; }
            pty = tf->param_tys[0];
            tk = PT_APP;
        }
        if (pk_unify_ty(pk, lty, pty) == 0 || pk_unify_ty(pk, rty, pty) == 0) { free(sub.data); return NULL; }
        PTerm *lhs = pt_call(&pk->pa, tk, fsym, &p->args[0], 1);
        PTerm *rhs = pt_call(&pk->pa, tk, fsym, &p->args[1], 1);
        if (pk_unify_ty(pk, pk_infer_term_ty(pk, lhs), pk_infer_term_ty(pk, rhs)) == 0) { free(sub.data); return NULL; }
        if (cb) {
            cb_append(cb, "(CONG "); cb_append(cb, strpool_get(pk->ast->sp, fsym)); cb_append(cb, " ");
            cb_append(cb, sub.data); cb_append(cb, ")");
        }
        free(sub.data);
        return pt_bin(&pk->pa, PT_EQ, 0, lhs, rhs);
    }
    if (n->kind == ND_CALL) {
        const char *cname = strpool_get(pk->ast->sp, n->sym);
        if (strcmp(cname, "fst") == 0 && n->kids_len == 1) {
            CertBuf sub = {0};
            PTerm *p = infer_proof(pk, pk->ast->kids[n->kids_off], cb ? &sub : NULL);
            if (p && p->kind == PT_AND) {
                if (cb) { cb_append(cb, "(FST "); cb_append(cb, sub.data); cb_append(cb, ")"); }
                free(sub.data);
                return p->args[0];
            }
            free(sub.data);
            return NULL;
        }
        if (strcmp(cname, "snd") == 0 && n->kids_len == 1) {
            CertBuf sub = {0};
            PTerm *p = infer_proof(pk, pk->ast->kids[n->kids_off], cb ? &sub : NULL);
            if (p && p->kind == PT_AND) {
                if (cb) { cb_append(cb, "(SND "); cb_append(cb, sub.data); cb_append(cb, ")"); }
                free(sub.data);
                return p->args[1];
            }
            free(sub.data);
            return NULL;
        }
        // Leibniz substitution into a hypothesis proof: `subst(eq_p, h_p)` / `subst_rev(eq_p, h_p)`
        if ((strcmp(cname, "subst") == 0 || strcmp(cname, "subst_rev") == 0) && n->kids_len == 2) {
            bool rev = (strcmp(cname, "subst_rev") == 0);
            CertBuf ecb = {0}, hcb = {0};
            PTerm *eqp = infer_proof(pk, pk->ast->kids[n->kids_off], cb ? &ecb : NULL);
            PTerm *hp  = infer_proof(pk, pk->ast->kids[n->kids_off + 1], cb ? &hcb : NULL);
            if (!eqp || !hp) { free(ecb.data); free(hcb.data); return NULL; }
            eqp = pt_norm(pk, eqp, 32);
            if (eqp->kind != PT_EQ) { free(ecb.data); free(hcb.data); return NULL; }
            PTerm *from = rev ? eqp->args[1] : eqp->args[0];
            PTerm *to   = rev ? eqp->args[0] : eqp->args[1];
            PTerm *res = pt_rewrite(&pk->pa, pk->ast->sp, hp, from, to);
            if (pt_eq(res, hp)) {
                PTerm *hn = pt_norm(pk, hp, 32);
                res = pt_rewrite(&pk->pa, pk->ast->sp, hn, from, to);
            }
            if (!pk_check_prop(pk, res, n->line)) { free(ecb.data); free(hcb.data); return NULL; }
            if (cb) {
                cb_append(cb, rev ? "(SUBST_REV " : "(SUBST ");
                cb_append(cb, ecb.data); cb_append(cb, " "); cb_append(cb, hcb.data); cb_append(cb, ")");
            }
            free(ecb.data); free(hcb.data);
            return pt_norm(pk, res, 64);
        }
        // Constructor injectivity: `inj(h)` or `inj(h, idx)` for `h: Eq(C(a0..), C(b0..))` -> `Eq(a_idx, b_idx)`
        if (strcmp(cname, "inj") == 0 && (n->kids_len == 1 || n->kids_len == 2)) {
            int64_t idx = 0;
            if (n->kids_len == 2) {
                uint32_t ind_nd = pk->ast->kids[n->kids_off + 1];
                if (pk->ast->nodes[ind_nd].kind != ND_INT) return NULL;
                idx = pk->ast->nodes[ind_nd].ival;
            }
            CertBuf sub = {0};
            PTerm *p = infer_proof(pk, pk->ast->kids[n->kids_off], cb ? &sub : NULL);
            if (!p) { free(sub.data); return NULL; }
            p = pt_norm(pk, p, 32);
            if (p->kind == PT_EQ && p->args[0]->kind == PT_CTOR && p->args[1]->kind == PT_CTOR &&
                p->args[0]->sym == p->args[1]->sym && p->args[0]->nargs == p->args[1]->nargs &&
                idx >= 0 && (uint32_t)idx < p->args[0]->nargs) {
                PTerm *il = p->args[0]->args[idx];
                PTerm *ir = p->args[1]->args[idx];
                if (pk_unify_ty(pk, pk_infer_term_ty(pk, il), pk_infer_term_ty(pk, ir)) == 0) {
                    free(sub.data);
                    return NULL;
                }
                if (cb) {
                    cb_append(cb, "(INJ "); cb_append(cb, sub.data); cb_append(cb, " ");
                    cb_append_i128(cb, idx); cb_append(cb, ")");
                }
                free(sub.data);
                return pt_bin(&pk->pa, PT_EQ, 0, il, ir);
            }
            free(sub.data);
            return NULL;
        }
        // Modus ponens / Not-elim / Forall-elim on local hypothesis `h(arg)`!
        for (int ci = (int)pk->ctx_len - 1; ci >= 0; ci--) {
            if (pk->ctx[ci].var == n->sym && pk->ctx[ci].hyp != NULL && n->kids_len == 1) {
                PTerm *fh = pt_norm(pk, pk->ctx[ci].hyp, 32);
                uint32_t a0 = pk->ast->kids[n->kids_off];
                if (fh->kind == PT_IMP) {
                    CertBuf sub = {0};
                    if (!check_proof(pk, a0, fh->args[0], cb ? &sub : NULL)) { free(sub.data); return NULL; }
                    if (cb) {
                        cb_append(cb, "(IMP_ELIM (VAR "); cb_append(cb, cname); cb_append(cb, ") ");
                        cb_append(cb, sub.data); cb_append(cb, ")");
                    }
                    free(sub.data);
                    return pt_norm(pk, fh->args[1], 64);
                }
                if (fh->kind == PT_NOT) {
                    CertBuf sub = {0};
                    if (!check_proof(pk, a0, fh->args[0], cb ? &sub : NULL)) { free(sub.data); return NULL; }
                    if (cb) {
                        cb_append(cb, "(NOT_ELIM (VAR "); cb_append(cb, cname); cb_append(cb, ") ");
                        cb_append(cb, sub.data); cb_append(cb, ")");
                    }
                    free(sub.data);
                    return pt_new(&pk->pa, PT_FALSE);
                }
                if (fh->kind == PT_FORALL) {
                    PTerm *av = ast_to_pterm(pk, a0);
                    if (!av) return NULL;
                    av = pt_elab_domain(pk, av, fh->ty_sym);
                    uint32_t aty = pk_infer_term_ty(pk, av);
                    if (pk_unify_ty(pk, aty, fh->ty_sym) == 0) {
                        diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[a0].line, "proof_type_mismatch",
                                   "forall instantiation argument type mismatch");
                        return NULL;
                    }
                    bool fh_is_ty = (pk_univ_level(pk, fh->ty_sym) >= 1);
                    PTerm *av_sub = fh_is_ty ? pt_norm(pk, av, 64) : av;
                    PTerm *inst = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, fh->args[0], fh->sym, av_sub, fh_is_ty);
                    if (!inst) {
                        diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[a0].line, "proof_type_mismatch",
                                   "forall type argument does not normalize to a concrete type symbol");
                        return NULL;
                    }
                    if (cb) {
                        cb_append(cb, "(FORALL_ELIM (VAR "); cb_append(cb, cname); cb_append(cb, ") ");
                        emit_pterm_sexpr(pk, cb, av); cb_append(cb, ")");
                    }
                    return pt_norm(pk, inst, 64);
                }
                break;
            }
        }
        // Indexed inductive family constructor introduction: `Ctor(v0, ..., h0, ...)`
        PInductive *find = NULL;
        uint32_t far = 0, fvidx = 0;
        if (is_ctor_ex(pk, n->sym, &find, &far, &fvidx) && find->idx_count > 0 && n->kids_len == far) {
            uint32_t v_vars[24];
            PTerm *v_reps[24];
            PTerm *v_orig[24];
            bool v_is_ty[24];
            uint32_t n_v = 0;
            for (uint32_t i = 0; i < far; i++) {
                if (!find->var_field_hyps[fvidx][i]) {
                    uint32_t arg_nd = pk->ast->kids[n->kids_off + i];
                    PTerm *av = ast_to_pterm(pk, arg_nd);
                    if (!av) return NULL;
                    uint32_t raw_exp = find->var_field_tys[fvidx][i];
                    uint32_t exp = ty_sym_subst_all(pk->ast->sp, raw_exp, v_vars, v_reps, v_is_ty, n_v);
                    av = pt_elab_domain(pk, av, exp);
                    uint32_t aty = pk_infer_term_ty(pk, av);
                    if (exp == 0 || pk_unify_ty(pk, aty, exp) == 0) {
                        diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[arg_nd].line, "proof_type_mismatch",
                                   "indexed family constructor argument type mismatch");
                        return NULL;
                    }
                    bool is_ty = (pk_univ_level(pk, exp) >= 1);
                    v_vars[n_v] = find->var_param_syms[fvidx][i];
                    v_orig[n_v] = av;
                    v_reps[n_v] = is_ty ? pt_norm(pk, av, 64) : av;
                    v_is_ty[n_v] = is_ty;
                    n_v++;
                }
            }
            CertBuf fcb = {0};
            if (cb) { cb_append(&fcb, "(FAM_CTOR "); cb_append(&fcb, cname); }
            uint32_t vi = 0;
            for (uint32_t i = 0; i < far; i++) {
                if (!find->var_field_hyps[fvidx][i]) {
                    if (cb) { cb_append(&fcb, " "); emit_pterm_sexpr(pk, &fcb, v_orig[vi]); }
                    vi++;
                } else {
                    uint32_t arg_nd = pk->ast->kids[n->kids_off + i];
                    PTerm *req_h = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                   find->var_field_hyps[fvidx][i], v_vars, v_reps, v_is_ty, n_v);
                    if (!req_h) { free(fcb.data); return NULL; }
                    CertBuf hcb = {0};
                    if (!check_proof(pk, arg_nd, req_h, cb ? &hcb : NULL)) {
                        free(hcb.data); free(fcb.data);
                        return NULL;
                    }
                    if (cb) { cb_append(&fcb, " "); cb_append(&fcb, hcb.data); }
                    free(hcb.data);
                }
            }
            PTerm *rargs[8];
            for (uint32_t r = 0; r < find->idx_count; r++) {
                rargs[r] = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                           find->var_ret_idxs[fvidx][r], v_vars, v_reps, v_is_ty, n_v);
                if (!rargs[r]) { free(fcb.data); return NULL; }
            }
            if (cb) { cb_append(&fcb, ")"); cb_append(cb, fcb.data); }
            free(fcb.data);
            return pt_norm(pk, pt_call(&pk->pa, PT_FAM, find->name, rargs, find->idx_count), 64);
        }
        // Theorem / inductive hypothesis instantiation
        PTheorem *th = find_thm(pk, n->sym);
        if (!th || n->kids_len != th->param_count) return NULL;

        if (n->sym == pk->cur_thm_name) {
            bool decreased = false;
            if (pk->cur_thm_dec_idx >= 0) {
                uint32_t di = (uint32_t)pk->cur_thm_dec_idx;
                if (di < n->kids_len && di < pk->cur_thm_nparams) {
                    uint32_t arg_nd = pk->ast->kids[n->kids_off + di];
                    if (pk->ast->nodes[arg_nd].kind == ND_IDENT &&
                        is_strict_subterm_of(pk, pk->ast->nodes[arg_nd].sym, pk->cur_thm_params[di])) {
                        decreased = true;
                    }
                }
            } else {
                for (uint32_t i = 0; i < n->kids_len && i < pk->cur_thm_nparams; i++) {
                    uint32_t arg_nd = pk->ast->kids[n->kids_off + i];
                    if (pk->ast->nodes[arg_nd].kind == ND_IDENT &&
                        is_strict_subterm_of(pk, pk->ast->nodes[arg_nd].sym, pk->cur_thm_params[i])) {
                        pk->cur_thm_dec_idx = (int)i;
                        decreased = true;
                        break;
                    }
                }
            }
            if (!decreased) {
                diag_error(pk->diag, pk->ast->filename, n->line, "non_structural_induction",
                           "recursive proof call does not structurally decrease a fixed inductive argument");
                return NULL;
            }
        }

        uint32_t val_vars[32];
        PTerm *val_reps[32];
        PTerm *val_orig[32];
        bool val_is_ty[32];
        uint32_t n_vals = 0;
        for (uint32_t i = 0; i < th->param_count; i++) {
            if (!th->param_hyps[i]) {
                uint32_t arg_nd = pk->ast->kids[n->kids_off + i];
                PTerm *av = ast_to_pterm(pk, arg_nd);
                if (!av) return NULL;
                uint32_t exp = ty_sym_subst_all(pk->ast->sp, th->param_tys[i], val_vars, val_reps, val_is_ty, n_vals);
                av = pt_elab_domain(pk, av, exp);
                uint32_t aty = pk_infer_term_ty(pk, av);
                if (exp == 0 || pk_unify_ty(pk, aty, exp) == 0) {
                    diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[arg_nd].line, "proof_type_mismatch",
                               "theorem argument type does not match declared parameter type");
                    return NULL;
                }
                bool is_ty = (pk_univ_level(pk, exp) >= 1);
                val_vars[n_vals] = th->param_syms[i];
                val_orig[n_vals] = av;
                val_reps[n_vals] = is_ty ? pt_norm(pk, av, 64) : av;
                val_is_ty[n_vals] = is_ty;
                n_vals++;
            }
        }
        CertBuf args_cb = {0};
        if (cb) { cb_append(&args_cb, "(THM "); cb_append(&args_cb, cname); }
        uint32_t vi = 0;
        for (uint32_t i = 0; i < th->param_count; i++) {
            if (!th->param_hyps[i]) {
                if (cb) { cb_append(&args_cb, " "); emit_pterm_sexpr(pk, &args_cb, val_orig[vi]); }
                vi++;
            } else {
                uint32_t arg_nd = pk->ast->kids[n->kids_off + i];
                PTerm *req_hyp = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                 th->param_hyps[i], val_vars, val_reps, val_is_ty, n_vals);
                if (!req_hyp) { free(args_cb.data); return NULL; }
                CertBuf hcb = {0};
                if (!check_proof(pk, arg_nd, req_hyp, cb ? &hcb : NULL)) {
                    free(hcb.data); free(args_cb.data);
                    return NULL;
                }
                if (cb) { cb_append(&args_cb, " "); cb_append(&args_cb, hcb.data); }
                free(hcb.data);
            }
        }
        PTerm *inst = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, th->goal, val_vars, val_reps, val_is_ty, n_vals);
        if (!inst) { free(args_cb.data); return NULL; }
        if (cb) { cb_append(&args_cb, ")"); cb_append(cb, args_cb.data); }
        free(args_cb.data);
        return pt_norm(pk, inst, 64);
    }
    return NULL;
}

static bool is_absurd_hyp(ProofKernel *pk, PTerm *h) {
    if (!h) return false;
    h = pt_norm(pk, h, 32);
    if (h->kind == PT_FALSE) return true;
    if (h->kind == PT_EQ) {
        PTerm *a = h->args[0], *b = h->args[1];
        if (a->kind == PT_CTOR && b->kind == PT_CTOR && a->sym != b->sym) return true;
        if (a->kind == PT_INT && b->kind == PT_INT && a->ival != b->ival) return true;
        if (a->kind == PT_BOOL && b->kind == PT_BOOL && a->ival != b->ival) return true;
    }
    if (h->kind == PT_LE && h->args[0]->kind == PT_INT && h->args[1]->kind == PT_INT &&
        h->args[0]->ival > h->args[1]->ival) return true;
    if (h->kind == PT_LT && h->args[0]->kind == PT_INT && h->args[1]->kind == PT_INT &&
        h->args[0]->ival >= h->args[1]->ival) return true;
    return false;
}

// Sound first-order syntactic constructor unifier for indexed inductive family elimination.
// Returns: -1 = provably disjoint (impossible constructor case!), 1 = unifiable/possible.
typedef struct {
    uint32_t vars[64];
    PTerm *vals[64];
    bool is_ty[64];
    uint32_t n;
    PTerm *rem_l[32];
    PTerm *rem_r[32];
    uint32_t nrem;
} IdxUnif;

static bool iu_in_list(const uint32_t *syms, uint32_t n, uint32_t s) {
    for (uint32_t i = 0; i < n; i++) if (syms[i] == s) return true;
    return false;
}

static bool iu_binder_is_ty(const uint32_t *syms, const bool *is_ty, uint32_t n, uint32_t s) {
    if (!is_ty) return false;
    for (uint32_t i = 0; i < n; i++) if (syms[i] == s && is_ty[i]) return true;
    return false;
}

// Sound rigid-constructor occurs check: returns true ONLY when there is an
// uninterrupted path of >= 1 rigid PT_CTOR applications from `t` down to `PT_VAR(var)`.
// Never descends through PT_APP / total fn calls (e.g. `S(pred(n))` is NOT rigid!).
static bool pt_is_rigid_ctor_ancestor(const PTerm *t, uint32_t var, bool under_ctor) {
    if (!t) return false;
    if (t->kind == PT_VAR) return under_ctor && t->sym == var;
    if (t->kind == PT_CTOR) {
        for (uint32_t i = 0; i < t->nargs; i++) {
            if (pt_is_rigid_ctor_ancestor(t->args[i], var, true)) return true;
        }
    }
    return false;
}

static int pk_unify_one(ProofKernel *pk, PTerm *a, PTerm *b,
                        const uint32_t *binders, const bool *binder_is_ty, uint32_t nbinders, IdxUnif *u) {
    PTerm *sa = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, a, u->vars, u->vals, u->is_ty, u->n);
    PTerm *sb = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, b, u->vars, u->vals, u->is_ty, u->n);
    if (!sa || !sb) {
        if (u->nrem < 32) { u->rem_l[u->nrem] = a; u->rem_r[u->nrem] = b; u->nrem++; }
        return 1;
    }
    a = pt_norm(pk, sa, 32);
    b = pt_norm(pk, sb, 32);
    if (pt_eq(a, b)) return 1;
    // Prefer binding fresh constructor binder variables first
    if (a->kind == PT_VAR && iu_in_list(binders, nbinders, a->sym)) {
        if (pt_is_rigid_ctor_ancestor(b, a->sym, false)) return -1;
        if (!pt_has_free_var_sp(pk->ast->sp, b, a->sym) && u->n < 64) {
            bool is_t = pk_ctx_is_ty_var(pk, a->sym) || iu_binder_is_ty(binders, binder_is_ty, nbinders, a->sym);
            u->vars[u->n] = a->sym; u->vals[u->n] = is_t ? pt_norm(pk, b, 32) : b; u->is_ty[u->n] = is_t; u->n++;
            return 1;
        }
    }
    if (b->kind == PT_VAR && iu_in_list(binders, nbinders, b->sym)) {
        if (pt_is_rigid_ctor_ancestor(a, b->sym, false)) return -1;
        if (!pt_has_free_var_sp(pk->ast->sp, a, b->sym) && u->n < 64) {
            bool is_t = pk_ctx_is_ty_var(pk, b->sym) || iu_binder_is_ty(binders, binder_is_ty, nbinders, b->sym);
            u->vars[u->n] = b->sym; u->vals[u->n] = is_t ? pt_norm(pk, a, 32) : a; u->is_ty[u->n] = is_t; u->n++;
            return 1;
        }
    }
    if (a->kind == PT_CTOR && b->kind == PT_CTOR) {
        if (a->sym != b->sym || a->nargs != b->nargs) return -1; // provably disjoint!
        for (uint32_t i = 0; i < a->nargs; i++) {
            int r = pk_unify_one(pk, a->args[i], b->args[i], binders, binder_is_ty, nbinders, u);
            if (r < 0) return -1;
        }
        return 1;
    }
    if (a->kind == PT_BOOL && b->kind == PT_BOOL) return (a->ival == b->ival) ? 1 : -1;
    if (a->kind == PT_INT && b->kind == PT_INT)   return (a->ival == b->ival) ? 1 : -1;
    // Next bind free context variables
    if (a->kind == PT_VAR) {
        if (pt_is_rigid_ctor_ancestor(b, a->sym, false)) return -1;
        if (!pt_has_free_var_sp(pk->ast->sp, b, a->sym) && u->n < 64) {
            bool is_t = pk_ctx_is_ty_var(pk, a->sym) || iu_binder_is_ty(binders, binder_is_ty, nbinders, a->sym);
            u->vars[u->n] = a->sym; u->vals[u->n] = is_t ? pt_norm(pk, b, 32) : b; u->is_ty[u->n] = is_t; u->n++;
            return 1;
        }
    }
    if (b->kind == PT_VAR) {
        if (pt_is_rigid_ctor_ancestor(a, b->sym, false)) return -1;
        if (!pt_has_free_var_sp(pk->ast->sp, a, b->sym) && u->n < 64) {
            bool is_t = pk_ctx_is_ty_var(pk, b->sym) || iu_binder_is_ty(binders, binder_is_ty, nbinders, b->sym);
            u->vars[u->n] = b->sym; u->vals[u->n] = is_t ? pt_norm(pk, a, 32) : a; u->is_ty[u->n] = is_t; u->n++;
            return 1;
        }
    }
    // Unreduced PT_APP or non-syntactic equation: keep as residual equality hypothesis (never falsely disjoint!)
    if (u->nrem < 32) { u->rem_l[u->nrem] = a; u->rem_r[u->nrem] = b; u->nrem++; }
    return 1;
}

static int pk_unify_indices(ProofKernel *pk, PTerm **lhs, PTerm **rhs, uint32_t nidx,
                            const uint32_t *binders, const bool *binder_is_ty, uint32_t nbinders, IdxUnif *u) {
    memset(u, 0, sizeof(*u));
    for (int pass = 0; pass < 4; pass++) {
        uint32_t prev_n = u->n;
        u->nrem = 0;
        for (uint32_t i = 0; i < nidx; i++) {
            if (pk_unify_one(pk, lhs[i], rhs[i], binders, binder_is_ty, nbinders, u) < 0) return -1;
        }
        if (u->n == prev_n) break;
    }
    // Normalize recorded substitution values to true fixed point using type-aware substitution
    bool converged = false;
    for (int pass = 0; pass < 64; pass++) {
        bool changed = false;
        for (uint32_t i = 0; i < u->n; i++) {
            PTerm *sv = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                        u->vals[i], u->vars, u->vals, u->is_ty, u->n);
            if (!sv) {
                // Fail closed on non-symbolic type substitution: clear substitutions and retain raw equations
                u->n = 0;
                u->nrem = 0;
                for (uint32_t r = 0; r < nidx && r < 32; r++) {
                    u->rem_l[u->nrem] = lhs[r];
                    u->rem_r[u->nrem] = rhs[r];
                    u->nrem++;
                }
                return 1;
            }
            PTerm *nv = pt_norm(pk, sv, 32);
            if (!pt_eq(nv, u->vals[i])) {
                u->vals[i] = nv;
                changed = true;
            }
        }
        if (!changed) { converged = true; break; }
    }
    if (!converged) {
        u->n = 0;
        u->nrem = 0;
        for (uint32_t r = 0; r < nidx && r < 32; r++) {
            u->rem_l[u->nrem] = lhs[r];
            u->rem_r[u->nrem] = rhs[r];
            u->nrem++;
        }
    }
    return 1;
}

// Kernel-checked `simp` elaborator: rewrites goal using explicit or context equalities
// and emits ONLY primitive `(RW ...)` / `(RW_REV ...)` / `(REFL)` / `(DECIDE)` certificates!
static bool pk_try_simp_close(ProofKernel *pk, PTerm *goal, CertBuf *cb) {
    goal = pt_norm(pk, goal, 64);
    if (goal->kind == PT_TRUE) { if (cb) cb_append(cb, "(REFL)"); return true; }
    if (goal->kind == PT_EQ && pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                           pt_norm(pk, goal->args[0], 64), pt_norm(pk, goal->args[1], 64))) {
        if (cb) cb_append(cb, "(REFL)");
        return true;
    }
    if (goal->kind == PT_LE) {
        PTerm *a = pt_norm(pk, goal->args[0], 128), *b = pt_norm(pk, goal->args[1], 128);
        if (a->kind == PT_INT && b->kind == PT_INT && a->ival <= b->ival) {
            if (cb) cb_append(cb, "(DECIDE)");
            return true;
        }
    }
    if (goal->kind == PT_LT) {
        PTerm *a = pt_norm(pk, goal->args[0], 128), *b = pt_norm(pk, goal->args[1], 128);
        if (a->kind == PT_INT && b->kind == PT_INT && a->ival < b->ival) {
            if (cb) cb_append(cb, "(DECIDE)");
            return true;
        }
    }
    return false;
}

static bool pk_prop_well_typed_silent(ProofKernel *pk, PTerm *p) {
    Diag *real = pk->diag;
    Diag trial;
    memset(&trial, 0, sizeof(trial));
    trial.count = 1;
    trial.max_errors = 1;
    pk->diag = &trial;
    bool ok = pk_check_prop(pk, p, 1) && !trial.had_error;
    pk->diag = real;
    return ok;
}

static bool pk_try_simp(ProofKernel *pk, PTerm *goal, uint32_t *lemma_nds, uint32_t n_lemmas,
                        CertBuf *cb, int depth) {
    goal = pt_norm(pk, goal, 64);
    if (pk_try_simp_close(pk, goal, cb)) return true;
    if (depth >= 12) return false;
    // Try explicit lemma proofs first
    for (uint32_t i = 0; i < n_lemmas; i++) {
        CertBuf lcb = {0};
        PTerm *eqp = infer_proof(pk, lemma_nds[i], cb ? &lcb : NULL);
        if (!eqp) { free(lcb.data); continue; }
        eqp = pt_norm(pk, eqp, 32);
        if (eqp->kind != PT_EQ) { free(lcb.data); continue; }
        for (int rev = 0; rev < 2; rev++) {
            PTerm *from = rev ? eqp->args[1] : eqp->args[0];
            PTerm *to   = rev ? eqp->args[0] : eqp->args[1];
            PTerm *ng = pt_rewrite(&pk->pa, pk->ast->sp, goal, from, to);
            if (!pt_eq(ng, goal) && pk_prop_well_typed_silent(pk, ng)) {
                CertBuf bcb = {0};
                if (pk_try_simp(pk, ng, lemma_nds, n_lemmas, cb ? &bcb : NULL, depth + 1)) {
                    if (cb) {
                        cb_append(cb, rev ? "(RW_REV " : "(RW ");
                        cb_append(cb, lcb.data); cb_append(cb, " "); cb_append(cb, bcb.data); cb_append(cb, ")");
                    }
                    free(lcb.data); free(bcb.data);
                    return true;
                }
                free(bcb.data);
            }
        }
        free(lcb.data);
    }
    // If no explicit lemmas given, try context Eq hypotheses
    if (n_lemmas == 0) {
        for (uint32_t i = 0; i < pk->ctx_len; i++) {
            if (!pk->ctx[i].hyp || pk->ctx[i].var == 0) continue;
            PTerm *eqp = pt_norm(pk, pk->ctx[i].hyp, 32);
            if (eqp->kind != PT_EQ) continue;
            PTerm *ng = pt_rewrite(&pk->pa, pk->ast->sp, goal, eqp->args[0], eqp->args[1]);
            if (!pt_eq(ng, goal) && pk_prop_well_typed_silent(pk, ng)) {
                CertBuf bcb = {0};
                if (pk_try_simp(pk, ng, NULL, 0, cb ? &bcb : NULL, depth + 1)) {
                    if (cb) {
                        cb_append(cb, "(RW (VAR "); cb_append(cb, strpool_get(pk->ast->sp, pk->ctx[i].var));
                        cb_append(cb, ") "); cb_append(cb, bcb.data); cb_append(cb, ")");
                    }
                    free(bcb.data);
                    return true;
                }
                free(bcb.data);
            }
        }
    }
    return false;
}

// Kernel-checked `grind` decision tactic: elaborates to primitive kernel proof terms!
static bool pk_try_grind(ProofKernel *pk, PTerm *goal, uint32_t line, CertBuf *cb, int depth) {
    if (depth > 8) return false;
    goal = pt_norm(pk, goal, 64);
    if (pk_try_simp_close(pk, goal, cb)) return true;
    // Direct hypothesis match
    for (int i = (int)pk->ctx_len - 1; i >= 0; i--) {
        if (pk->ctx[i].hyp && pk->ctx[i].var != 0) {
            PTerm *hn = pt_norm(pk, pk->ctx[i].hyp, 64);
            if (pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq, hn, goal)) {
                if (cb) { cb_append(cb, "(VAR "); cb_append(cb, strpool_get(pk->ast->sp, pk->ctx[i].var)); cb_append(cb, ")"); }
                return true;
            }
            if (is_absurd_hyp(pk, hn)) {
                if (cb) { cb_append(cb, "(ABSURD (VAR "); cb_append(cb, strpool_get(pk->ast->sp, pk->ctx[i].var)); cb_append(cb, "))"); }
                return true;
            }
        }
    }
    // Intro IMP / NOT / FORALL / AND
    if (goal->kind == PT_IMP && pk->ctx_len < 256) {
        char buf[32];
        uint32_t vn = 0;
        for (;;) {
            snprintf(buf, sizeof(buf), "_g%u", ++pk->alpha_seq);
            vn = strpool_intern_cstr(pk->ast->sp, buf);
            if (!ctx_has_var(pk, vn) && !pk_is_bad_binder(pk, vn) && !pt_has_free_var_sp(pk->ast->sp, goal, vn)) break;
        }
        uint32_t saved = pk->ctx_len;
        PCtxEntry *e = &pk->ctx[pk->ctx_len++]; memset(e, 0, sizeof(*e));
        e->var = vn; e->hyp = goal->args[0];
        CertBuf bcb = {0};
        bool ok = pk_try_grind(pk, goal->args[1], line, cb ? &bcb : NULL, depth + 1);
        pk->ctx_len = saved;
        if (ok && cb) { cb_append(cb, "(IMP_INTRO "); cb_append(cb, buf); cb_append(cb, " "); cb_append(cb, bcb.data); cb_append(cb, ")"); }
        free(bcb.data);
        return ok;
    }
    if (goal->kind == PT_FORALL && pk->ctx_len < 256) {
        char buf[32];
        uint32_t vn = 0;
        for (;;) {
            snprintf(buf, sizeof(buf), "_gv%u", ++pk->alpha_seq);
            vn = strpool_intern_cstr(pk->ast->sp, buf);
            if (!ctx_has_var(pk, vn) && !pk_is_bad_binder(pk, vn) && !pt_has_free_var_sp(pk->ast->sp, goal, vn)) break;
        }
        uint32_t saved = pk->ctx_len;
        PCtxEntry *e = &pk->ctx[pk->ctx_len++]; memset(e, 0, sizeof(*e));
        e->var = vn; e->ty = goal->ty_sym;
        bool g_is_ty = (pk_univ_level(pk, goal->ty_sym) >= 1);
        PTerm *sg = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, goal->args[0], goal->sym, pt_var(&pk->pa, vn), g_is_ty);
        CertBuf bcb = {0};
        bool ok = sg && pk_try_grind(pk, sg, line, cb ? &bcb : NULL, depth + 1);
        pk->ctx_len = saved;
        if (ok && cb) {
            cb_append(cb, "(FORALL_INTRO "); cb_append(cb, buf); cb_append(cb, " ");
            cb_append(cb, strpool_get(pk->ast->sp, goal->ty_sym)); cb_append(cb, " ");
            cb_append(cb, bcb.data); cb_append(cb, ")");
        }
        free(bcb.data);
        return ok;
    }
    if (goal->kind == PT_AND) {
        CertBuf c1 = {0}, c2 = {0};
        bool ok = pk_try_grind(pk, goal->args[0], line, cb ? &c1 : NULL, depth + 1) &&
                  pk_try_grind(pk, goal->args[1], line, cb ? &c2 : NULL, depth + 1);
        if (ok && cb) { cb_append(cb, "(PAIR "); cb_append(cb, c1.data); cb_append(cb, " "); cb_append(cb, c2.data); cb_append(cb, ")"); }
        free(c1.data); free(c2.data);
        return ok;
    }
    // Try omega (General LIA + Farkas/GCD-cut certificate)
    OmegaCert oc1, oc2; bool two = false;
    CertBuf ov_hyps = {0}, ov_goal = {0};
    if (omega_prove_ex(pk, goal, NULL, &oc1, &oc2, &two, cb ? &ov_hyps : NULL, cb ? &ov_goal : NULL)) {
        if (cb) {
            cb_append(cb, "(OMEGA (OV_HYPS"); if (ov_hyps.data) cb_append(cb, ov_hyps.data);
            cb_append(cb, ") (OV_GOAL"); if (ov_goal.data) cb_append(cb, ov_goal.data);
            cb_append(cb, ") "); emit_omega_cert_sexpr(cb, &oc1);
            if (two) { cb_append(cb, " "); emit_omega_cert_sexpr(cb, &oc2); }
            cb_append(cb, ")");
        }
        free(ov_hyps.data); free(ov_goal.data);
        return true;
    }
    free(ov_hyps.data); free(ov_goal.data);
    // Try ring (multivariate ideal certificate)
    RingCert rc;
    if (ring_prove_ex(pk, goal, &rc)) {
        if (cb) {
            cb_append(cb, "(RING "); cb_append_i128(cb, rc.nvars); cb_append(cb, " "); cb_append_i128(cb, rc.n_steps);
            for (int s = 0; s < rc.n_steps; s++) {
                cb_append(cb, " ("); cb_append_i128(cb, rc.hyp_idx[s]);
                cb_append(cb, " "); cb_append_i128(cb, rc.mult[s]); cb_append(cb, " (");
                for (uint32_t v = 0; v < rc.nvars; v++) {
                    if (v > 0) cb_append(cb, " ");
                    cb_append_i128(cb, rc.mult_exp[s][v]);
                }
                cb_append(cb, "))");
            }
            cb_append(cb, ")");
        }
        return true;
    }
    // Try simp with context equalities
    if (pk_try_simp(pk, goal, NULL, 0, cb, 0)) return true;
    // Try rewriting goal with one context Eq and retrying grind
    for (uint32_t i = 0; i < pk->ctx_len; i++) {
        if (!pk->ctx[i].hyp || pk->ctx[i].var == 0) continue;
        PTerm *eqp = pt_norm(pk, pk->ctx[i].hyp, 32);
        if (eqp->kind != PT_EQ) continue;
        PTerm *ng = pt_rewrite(&pk->pa, pk->ast->sp, goal, eqp->args[0], eqp->args[1]);
        if (!pt_eq(ng, goal) && pk_prop_well_typed_silent(pk, ng)) {
            CertBuf bcb = {0};
            if (pk_try_grind(pk, ng, line, cb ? &bcb : NULL, depth + 1)) {
                if (cb) {
                    cb_append(cb, "(RW (VAR "); cb_append(cb, strpool_get(pk->ast->sp, pk->ctx[i].var));
                    cb_append(cb, ") "); cb_append(cb, bcb.data); cb_append(cb, ")");
                }
                free(bcb.data);
                return true;
            }
            free(bcb.data);
        }
    }
    return false;
}

static bool check_proof(ProofKernel *pk, uint32_t nd, PTerm *goal, CertBuf *cb) {
    if (!nd || !goal) return false;
    Node *n = &pk->ast->nodes[nd];
    goal = pt_norm(pk, goal, 64);

    // Block with optional `let h = proof_term` lemmas and final proof term
    if (n->kind == ND_BLOCK) {
        if (n->kids_len == 0) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_empty",
                       "empty proof block does not establish target proposition");
            return false;
        }
        uint32_t saved_ctx = pk->ctx_len;
        uint32_t saved_unf = pk->unfolded_len;
        bool ok = false;
        CertBuf lets_open = {0};
        int n_lets = 0;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = pk->ast->kids[n->kids_off + i];
            Node *sn = &pk->ast->nodes[st];
            if (sn->kind == ND_LET) {
                const char *lnm = strpool_get(pk->ast->sp, sn->sym);
                bool is_wild = (strcmp(lnm, "_") == 0);
                if (!is_wild && (pk_is_bad_binder(pk, sn->sym) || ctx_has_var(pk, sn->sym))) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "proof_shadow_capture",
                               "local proof binding cannot shadow outer variable/type/constructor or use reserved name");
                    free(lets_open.data);
                    pk->ctx_len = saved_ctx; pk->unfolded_len = saved_unf;
                    return false;
                }
                CertBuf lcb = {0};
                PTerm *inferred = infer_proof(pk, sn->a, cb ? &lcb : NULL);
                if (!inferred) {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "proof_let",
                               "cannot infer proposition of local proof binding");
                    free(lcb.data); free(lets_open.data);
                    pk->ctx_len = saved_ctx; pk->unfolded_len = saved_unf;
                    return false;
                }
                if (pk->ctx_len >= 256) {
                    free(lcb.data); free(lets_open.data);
                    pk->ctx_len = saved_ctx; pk->unfolded_len = saved_unf;
                    return false;
                }
                PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                memset(e, 0, sizeof(*e));
                e->var = is_wild ? 0 : sn->sym;
                e->hyp = inferred;
                if (cb) {
                    cb_append(&lets_open, "(LET "); cb_append(&lets_open, strpool_get(pk->ast->sp, sn->sym));
                    cb_append(&lets_open, " "); cb_append(&lets_open, lcb.data); cb_append(&lets_open, " ");
                    n_lets++;
                }
                free(lcb.data);
            } else if (i + 1 == n->kids_len) {
                uint32_t expr = (sn->kind == ND_EXPR_STMT || sn->kind == ND_RETURN) ? sn->a : st;
                CertBuf bcb = {0};
                ok = check_proof(pk, expr, goal, cb ? &bcb : NULL);
                if (ok && cb) {
                    if (lets_open.data) cb_append(cb, lets_open.data);
                    if (bcb.data) cb_append(cb, bcb.data);
                    for (int k = 0; k < n_lets; k++) cb_append(cb, ")");
                }
                free(bcb.data);
            } else {
                // Allow `unfolding(f, g)` directive statement inside proof blocks
                uint32_t ex = (sn->kind == ND_EXPR_STMT) ? sn->a : st;
                Node *en = &pk->ast->nodes[ex];
                if (en->kind == ND_CALL && strcmp(strpool_get(pk->ast->sp, en->sym), "unfolding") == 0) {
                    if (cb) { cb_append(&lets_open, "(UNFOLD ("); }
                    for (uint32_t u = 0; u < en->kids_len; u++) {
                        uint32_t fn_nd = pk->ast->kids[en->kids_off + u];
                        if (pk->ast->nodes[fn_nd].kind == ND_IDENT && pk->unfolded_len < 64) {
                            pk->unfolded_fns[pk->unfolded_len++] = pk->ast->nodes[fn_nd].sym;
                            if (cb) {
                                if (u > 0) cb_append(&lets_open, " ");
                                cb_append(&lets_open, strpool_get(pk->ast->sp, pk->ast->nodes[fn_nd].sym));
                            }
                        }
                    }
                    if (cb) { cb_append(&lets_open, ") "); n_lets++; }
                    goal = pt_norm(pk, goal, 64);
                } else {
                    diag_error(pk->diag, pk->ast->filename, sn->line, "proof_mismatch",
                               "unexpected non-final statement inside proof block");
                    free(lets_open.data);
                    pk->ctx_len = saved_ctx; pk->unfolded_len = saved_unf;
                    return false;
                }
            }
        }
        if (!ok && n->kids_len > 0 && pk->ast->nodes[pk->ast->kids[n->kids_off + n->kids_len - 1]].kind == ND_LET) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_empty",
                       "proof block cannot end with a let binding; missing proof term");
        }
        free(lets_open.data);
        pk->ctx_len = saved_ctx;
        pk->unfolded_len = saved_unf;
        return ok;
    }

    // Implication / Not / Forall introduction via lambda `|x| body`
    if (n->kind == ND_LAMBDA && n->kids_len == 1) {
        uint32_t pn = pk->ast->kids[n->kids_off];
        uint32_t vsym = pk->ast->nodes[pn].sym;
        uint32_t vty = pk->ast->nodes[pn].sym2;
        if (goal->kind == PT_IMP || goal->kind == PT_NOT) {
            if (vty != 0 && !(goal->args[0] && goal->args[0]->kind == PT_FALSE &&
                              strcmp(strpool_get(pk->ast->sp, vty), "False") == 0)) {
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_type_mismatch",
                           "lambda parameter type annotation does not match implication antecedent");
                return false;
            }
            const char *vnm = strpool_get(pk->ast->sp, vsym);
            bool is_wild = (strcmp(vnm, "_") == 0);
            if (!is_wild && (pk_is_bad_binder(pk, vsym) || ctx_has_var(pk, vsym))) {
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_shadow_capture",
                           "lambda binder cannot shadow outer variable/type/constructor or use reserved name");
                return false;
            }
            if (pk->ctx_len >= 256) return false;
            uint32_t saved_ctx = pk->ctx_len;
            PCtxEntry *e = &pk->ctx[pk->ctx_len++];
            memset(e, 0, sizeof(*e));
            e->var = is_wild ? 0 : vsym;
            e->hyp = goal->args[0];
            PTerm *sub_goal = (goal->kind == PT_IMP) ? goal->args[1] : pt_new(&pk->pa, PT_FALSE);
            CertBuf bcb = {0};
            bool ok = check_proof(pk, n->a, sub_goal, cb ? &bcb : NULL);
            pk->ctx_len = saved_ctx;
            if (ok && cb) {
                cb_append(cb, goal->kind == PT_IMP ? "(IMP_INTRO " : "(NOT_INTRO ");
                cb_append(cb, strpool_get(pk->ast->sp, vsym)); cb_append(cb, " ");
                cb_append(cb, bcb.data); cb_append(cb, ")");
            }
            free(bcb.data);
            return ok;
        }
        if (goal->kind == PT_FORALL) {
            if (vty != 0 && vty != goal->ty_sym) {
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_type_mismatch",
                           "lambda parameter type annotation does not match forall binder type");
                return false;
            }
            const char *vnm = strpool_get(pk->ast->sp, vsym);
            if (strcmp(vnm, "_") == 0 || pk_is_bad_binder(pk, vsym) || ctx_has_var(pk, vsym)) {
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_shadow_capture",
                           "forall lambda binder shadows outer variable/type/constructor or uses reserved name");
                return false;
            }
            if (pk->ctx_len >= 256) return false;
            uint32_t saved_ctx = pk->ctx_len;
            PCtxEntry *e = &pk->ctx[pk->ctx_len++];
            memset(e, 0, sizeof(*e));
            e->var = vsym;
            e->ty = goal->ty_sym;
            bool is_ty = (pk_univ_level(pk, goal->ty_sym) >= 1);
            PTerm *sub_goal = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, goal->args[0], goal->sym, pt_var(&pk->pa, vsym), is_ty);
            CertBuf bcb = {0};
            bool ok = check_proof(pk, n->a, sub_goal, cb ? &bcb : NULL);
            pk->ctx_len = saved_ctx;
            if (ok && cb) {
                cb_append(cb, "(FORALL_INTRO "); cb_append(cb, strpool_get(pk->ast->sp, vsym));
                cb_append(cb, " "); cb_append(cb, strpool_get(pk->ast->sp, goal->ty_sym));
                cb_append(cb, " "); cb_append(cb, bcb.data); cb_append(cb, ")");
            }
            free(bcb.data);
            return ok;
        }
    }

    // Auto-introduce implication hypothesis for `omega`, `ring`, `bv_decide`
    bool is_ring_tactic = (n->kind == ND_IDENT && strcmp(strpool_get(pk->ast->sp, n->sym), "ring") == 0 && !ctx_has_var(pk, n->sym));
    bool is_bv_tactic = (n->kind == ND_IDENT && strcmp(strpool_get(pk->ast->sp, n->sym), "bv_decide") == 0 && !ctx_has_var(pk, n->sym));
    if (goal->kind == PT_IMP && (n->kind == ND_P_OMEGA || is_ring_tactic || is_bv_tactic)) {
        if (pk->ctx_len >= 256) return false;
        uint32_t saved_ctx = pk->ctx_len;
        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
        memset(e, 0, sizeof(*e));
        e->hyp = goal->args[0];
        CertBuf bcb = {0};
        bool ok = check_proof(pk, nd, goal->args[1], cb ? &bcb : NULL);
        pk->ctx_len = saved_ctx;
        if (ok && cb) {
            cb_append(cb, "(IMP_INTRO _ "); cb_append(cb, bcb.data); cb_append(cb, ")");
        }
        free(bcb.data);
        return ok;
    }

    if (is_ring_tactic) {
        RingCert rc;
        if (ring_prove_ex(pk, goal, &rc)) {
            if (cb) {
                cb_append(cb, "(RING "); cb_append_i128(cb, rc.nvars); cb_append(cb, " "); cb_append_i128(cb, rc.n_steps);
                for (int s = 0; s < rc.n_steps; s++) {
                    cb_append(cb, " ("); cb_append_i128(cb, rc.hyp_idx[s]);
                    cb_append(cb, " "); cb_append_i128(cb, rc.mult[s]); cb_append(cb, " (");
                    for (uint32_t v = 0; v < rc.nvars; v++) {
                        if (v > 0) cb_append(cb, " ");
                        cb_append_i128(cb, rc.mult_exp[s][v]);
                    }
                    cb_append(cb, "))");
                }
                cb_append(cb, ")");
            }
            return true;
        }
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_ring",
                   "ring could not prove polynomial equality from hypotheses");
        return false;
    }

    if (is_bv_tactic) {
        SatCnf sc;
        bool used_ring = false;
        RingCert rc;
        if (bv_decide_prove(pk, goal, n->line, cb ? &sc : NULL, &used_ring, cb ? &rc : NULL)) {
            if (cb) {
                if (used_ring) {
                    cb_append(cb, "(RING "); cb_append_i128(cb, rc.nvars); cb_append(cb, " "); cb_append_i128(cb, rc.n_steps);
                    for (int s = 0; s < rc.n_steps; s++) {
                        cb_append(cb, " ("); cb_append_i128(cb, rc.hyp_idx[s]);
                        cb_append(cb, " "); cb_append_i128(cb, rc.mult[s]); cb_append(cb, " (");
                        for (uint32_t v = 0; v < rc.nvars; v++) {
                            if (v > 0) cb_append(cb, " ");
                            cb_append_i128(cb, rc.mult_exp[s][v]);
                        }
                        cb_append(cb, "))");
                    }
                    cb_append(cb, ")");
                } else {
                    cb_append(cb, "(BV "); cb_append_i128(cb, sc.n_vars); cb_append(cb, " ");
                    cb_append_i128(cb, sc.n_orig_clauses); cb_append(cb, " "); cb_append_i128(cb, sc.n_rup);
                    cb_append(cb, " (RUP");
                    for (int32_t r = 0; r < sc.n_rup; r++) {
                        cb_append(cb, " (");
                        int32_t roff = sc.rup_off[r], rlen = sc.rup_len[r];
                        for (int32_t k = 0; k < rlen; k++) {
                            if (k > 0) cb_append(cb, " ");
                            cb_append_i128(cb, sc.rup_lits[roff + k]);
                        }
                        cb_append(cb, ")");
                    }
                    cb_append(cb, "))");
                    sat_free(&sc);
                }
            }
            return true;
        }
        return false;
    }

    if (n->kind == ND_P_SORRY) {
        pk->stats->holes_count++;
        if (pk->stats->strict) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_hole",
                       "'sorry' hole rejected in strict proof verification mode");
            return false;
        }
        if (cb) cb_append(cb, "(SORRY)");
        return true;
    }

    if (n->kind == ND_P_REFL) {
        if (goal->kind == PT_TRUE) { if (cb) cb_append(cb, "(REFL)"); return true; }
        if (goal->kind == PT_EQ) {
            PTerm *l = pt_norm(pk, goal->args[0], 64);
            PTerm *r = pt_norm(pk, goal->args[1], 64);
            if (pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq, l, r)) {
                if (cb) cb_append(cb, "(REFL)");
                return true;
            }
        }
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_refl",
                   "refl failed: normalized LHS and RHS are not equal");
        return false;
    }

    if (n->kind == ND_P_DECIDE) {
        if (goal->kind == PT_EQ && pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                               pt_norm(pk, goal->args[0], 128), pt_norm(pk, goal->args[1], 128))) {
            if (cb) cb_append(cb, "(DECIDE)");
            return true;
        }
        if (goal->kind == PT_LE) {
            PTerm *a = pt_norm(pk, goal->args[0], 128), *b = pt_norm(pk, goal->args[1], 128);
            if (a->kind == PT_INT && b->kind == PT_INT && a->ival <= b->ival) {
                if (cb) cb_append(cb, "(DECIDE)");
                return true;
            }
        }
        if (goal->kind == PT_LT) {
            PTerm *a = pt_norm(pk, goal->args[0], 128), *b = pt_norm(pk, goal->args[1], 128);
            if (a->kind == PT_INT && b->kind == PT_INT && a->ival < b->ival) {
                if (cb) cb_append(cb, "(DECIDE)");
                return true;
            }
        }
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_decide", "decide failed on goal");
        return false;
    }

    if (n->kind == ND_P_OMEGA) {
        bool i64_ov = false;
        OmegaCert oc1, oc2;
        bool two = false;
        CertBuf ov_hyps = {0}, ov_goal = {0};
        if (omega_prove_ex(pk, goal, &i64_ov, &oc1, &oc2, &two, cb ? &ov_hyps : NULL, cb ? &ov_goal : NULL)) {
            if (cb) {
                cb_append(cb, "(OMEGA (OV_HYPS");
                if (ov_hyps.data) cb_append(cb, ov_hyps.data);
                cb_append(cb, ") (OV_GOAL");
                if (ov_goal.data) cb_append(cb, ov_goal.data);
                cb_append(cb, ") ");
                emit_omega_cert_sexpr(cb, &oc1);
                if (two) { cb_append(cb, " "); emit_omega_cert_sexpr(cb, &oc2); }
                cb_append(cb, ")");
            }
            free(ov_hyps.data); free(ov_goal.data);
            return true;
        }
        free(ov_hyps.data); free(ov_goal.data);
        if (i64_ov) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_i64_overflow",
                       "i64 arithmetic in omega may overflow; add explicit bounds, use Int, or use bv_decide");
        } else {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_omega",
                       "omega could not prove linear arithmetic goal from hypotheses");
        }
        return false;
    }

    if (n->kind == ND_P_ABSURD) {
        CertBuf sub = {0};
        PTerm *h = infer_proof(pk, n->a, cb ? &sub : NULL);
        if (h && is_absurd_hyp(pk, h)) {
            if (cb) { cb_append(cb, "(ABSURD "); cb_append(cb, sub.data); cb_append(cb, ")"); }
            free(sub.data);
            return true;
        }
        free(sub.data);
        OmegaCert oc;
        CertBuf ov_hyps = {0};
        if (omega_prove_ex(pk, pt_new(&pk->pa, PT_FALSE), NULL, &oc, NULL, NULL, cb ? &ov_hyps : NULL, NULL)) {
            if (cb) {
                cb_append(cb, "(ABSURD_OMEGA (OV_HYPS");
                if (ov_hyps.data) cb_append(cb, ov_hyps.data);
                cb_append(cb, ") ");
                emit_omega_cert_sexpr(cb, &oc);
                cb_append(cb, ")");
            }
            free(ov_hyps.data);
            return true;
        }
        free(ov_hyps.data);
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_absurd",
                   "absurd argument is not contradictory");
        return false;
    }

    if (n->kind == ND_P_RW || n->kind == ND_P_RW_REV) {
        CertBuf eqcb = {0}, bcb = {0};
        PTerm *eqp = infer_proof(pk, n->a, cb ? &eqcb : NULL);
        if (!eqp) {
            free(eqcb.data);
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_rw", "cannot infer equality proof for rw");
            return false;
        }
        eqp = pt_norm(pk, eqp, 32);
        if (eqp->kind != PT_EQ) {
            free(eqcb.data);
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_rw", "rw requires an Eq(a, b) proof");
            return false;
        }
        PTerm *from = (n->kind == ND_P_RW) ? eqp->args[0] : eqp->args[1];
        PTerm *to   = (n->kind == ND_P_RW) ? eqp->args[1] : eqp->args[0];
        PTerm *new_goal = pt_rewrite(&pk->pa, pk->ast->sp, goal, from, to);
        if (pt_eq(new_goal, goal)) {
            PTerm *g_norm = pt_norm(pk, goal, 32);
            new_goal = pt_rewrite(&pk->pa, pk->ast->sp, g_norm, from, to);
        }
        if (!pk_check_prop(pk, new_goal, n->line)) {
            free(eqcb.data);
            return false;
        }
        bool ok = check_proof(pk, n->b, new_goal, cb ? &bcb : NULL);
        if (ok && cb) {
            cb_append(cb, (n->kind == ND_P_RW) ? "(RW " : "(RW_REV ");
            cb_append(cb, eqcb.data); cb_append(cb, " "); cb_append(cb, bcb.data); cb_append(cb, ")");
        }
        free(eqcb.data); free(bcb.data);
        return ok;
    }

    // Conjunction, Disjunction (intro + elim), Exists (intro + elim), Subst
    if (n->kind == ND_CALL) {
        const char *cname = strpool_get(pk->ast->sp, n->sym);
        if (strcmp(cname, "pair") == 0 && n->kids_len == 2 && goal->kind == PT_AND) {
            CertBuf c1 = {0}, c2 = {0};
            bool ok = check_proof(pk, pk->ast->kids[n->kids_off], goal->args[0], cb ? &c1 : NULL) &&
                      check_proof(pk, pk->ast->kids[n->kids_off + 1], goal->args[1], cb ? &c2 : NULL);
            if (ok && cb) { cb_append(cb, "(PAIR "); cb_append(cb, c1.data); cb_append(cb, " "); cb_append(cb, c2.data); cb_append(cb, ")"); }
            free(c1.data); free(c2.data);
            return ok;
        }
        if (strcmp(cname, "inl") == 0 && n->kids_len == 1 && goal->kind == PT_OR) {
            CertBuf c1 = {0};
            bool ok = check_proof(pk, pk->ast->kids[n->kids_off], goal->args[0], cb ? &c1 : NULL);
            if (ok && cb) { cb_append(cb, "(INL "); cb_append(cb, c1.data); cb_append(cb, ")"); }
            free(c1.data);
            return ok;
        }
        if (strcmp(cname, "inr") == 0 && n->kids_len == 1 && goal->kind == PT_OR) {
            CertBuf c1 = {0};
            bool ok = check_proof(pk, pk->ast->kids[n->kids_off], goal->args[1], cb ? &c1 : NULL);
            if (ok && cb) { cb_append(cb, "(INR "); cb_append(cb, c1.data); cb_append(cb, ")"); }
            free(c1.data);
            return ok;
        }
        // Disjunction elimination: `match_or(h_or, |a| body1, |b| body2)`
        if (strcmp(cname, "match_or") == 0 && n->kids_len == 3) {
            CertBuf co = {0}, c1 = {0}, c2 = {0};
            PTerm *orp = infer_proof(pk, pk->ast->kids[n->kids_off], cb ? &co : NULL);
            uint32_t l1 = pk->ast->kids[n->kids_off + 1];
            uint32_t l2 = pk->ast->kids[n->kids_off + 2];
            if (!orp || orp->kind != PT_OR ||
                pk->ast->nodes[l1].kind != ND_LAMBDA || pk->ast->nodes[l1].kids_len != 1 ||
                pk->ast->nodes[l2].kind != ND_LAMBDA || pk->ast->nodes[l2].kids_len != 1) {
                free(co.data);
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_mismatch",
                           "match_or expects (or_proof, |a| body1, |b| body2)");
                return false;
            }
            uint32_t v1 = pk->ast->nodes[pk->ast->kids[pk->ast->nodes[l1].kids_off]].sym;
            uint32_t v2 = pk->ast->nodes[pk->ast->kids[pk->ast->nodes[l2].kids_off]].sym;
            bool w1 = (strcmp(strpool_get(pk->ast->sp, v1), "_") == 0);
            bool w2 = (strcmp(strpool_get(pk->ast->sp, v2), "_") == 0);
            if ((!w1 && (pk_is_bad_binder(pk, v1) || ctx_has_var(pk, v1))) ||
                (!w2 && (pk_is_bad_binder(pk, v2) || ctx_has_var(pk, v2)))) {
                free(co.data);
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_shadow_capture",
                           "match_or binder cannot shadow outer variable/type/constructor or use reserved name");
                return false;
            }
            if (pk->ctx_len >= 256) { free(co.data); return false; }
            uint32_t saved = pk->ctx_len;
            PCtxEntry *e1 = &pk->ctx[pk->ctx_len++];
            memset(e1, 0, sizeof(*e1)); e1->var = w1 ? 0 : v1; e1->hyp = orp->args[0];
            bool ok1 = check_proof(pk, pk->ast->nodes[l1].a, goal, cb ? &c1 : NULL);
            pk->ctx_len = saved;
            PCtxEntry *e2 = &pk->ctx[pk->ctx_len++];
            memset(e2, 0, sizeof(*e2)); e2->var = w2 ? 0 : v2; e2->hyp = orp->args[1];
            bool ok2 = ok1 && check_proof(pk, pk->ast->nodes[l2].a, goal, cb ? &c2 : NULL);
            pk->ctx_len = saved;
            if (ok2 && cb) {
                cb_append(cb, "(OR_ELIM "); cb_append(cb, co.data);
                cb_append(cb, " "); cb_append(cb, strpool_get(pk->ast->sp, v1)); cb_append(cb, " "); cb_append(cb, c1.data);
                cb_append(cb, " "); cb_append(cb, strpool_get(pk->ast->sp, v2)); cb_append(cb, " "); cb_append(cb, c2.data);
                cb_append(cb, ")");
            }
            free(co.data); free(c1.data); free(c2.data);
            return ok2;
        }
        // Existential introduction: `exists(witness, proof_body)`
        if (strcmp(cname, "exists") == 0 && n->kids_len == 2 && goal->kind == PT_EXISTS) {
            uint32_t wnd = pk->ast->kids[n->kids_off];
            PTerm *w = ast_to_pterm(pk, wnd);
            if (!w) return false;
            w = pt_elab_domain(pk, w, goal->ty_sym);
            uint32_t wty = pk_infer_term_ty(pk, w);
            if (pk_unify_ty(pk, wty, goal->ty_sym) == 0) {
                diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[wnd].line, "proof_type_mismatch",
                           "exists witness type mismatch");
                return false;
            }
            bool ex_is_ty = (pk_univ_level(pk, goal->ty_sym) >= 1);
            PTerm *w_sub = ex_is_ty ? pt_norm(pk, w, 64) : w;
            PTerm *sub_g = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, goal->args[0], goal->sym, w_sub, ex_is_ty);
            if (!sub_g) {
                diag_error(pk->diag, pk->ast->filename, pk->ast->nodes[wnd].line, "proof_type_mismatch",
                           "exists type witness does not normalize to a concrete type symbol");
                return false;
            }
            CertBuf c1 = {0};
            bool ok = check_proof(pk, pk->ast->kids[n->kids_off + 1], sub_g, cb ? &c1 : NULL);
            if (ok && cb) {
                cb_append(cb, "(EXISTS_INTRO "); emit_pterm_sexpr(pk, cb, w); cb_append(cb, " ");
                cb_append(cb, c1.data); cb_append(cb, ")");
            }
            free(c1.data);
            return ok;
        }
        // Existential elimination: `elim_exists(h_ex, |w, hw| body)`
        if (strcmp(cname, "elim_exists") == 0 && n->kids_len == 2) {
            CertBuf ce = {0}, c1 = {0};
            PTerm *ep = infer_proof(pk, pk->ast->kids[n->kids_off], cb ? &ce : NULL);
            uint32_t lam = pk->ast->kids[n->kids_off + 1];
            if (!ep || ep->kind != PT_EXISTS ||
                pk->ast->nodes[lam].kind != ND_LAMBDA || pk->ast->nodes[lam].kids_len != 2) {
                free(ce.data);
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_mismatch",
                           "elim_exists expects (exists_proof, |w, hw| body)");
                return false;
            }
            uint32_t vw = pk->ast->nodes[pk->ast->kids[pk->ast->nodes[lam].kids_off]].sym;
            uint32_t vh = pk->ast->nodes[pk->ast->kids[pk->ast->nodes[lam].kids_off + 1]].sym;
            bool wh_wild = (strcmp(strpool_get(pk->ast->sp, vh), "_") == 0);
            if (vw == vh || strcmp(strpool_get(pk->ast->sp, vw), "_") == 0 ||
                pk_is_bad_binder(pk, vw) || ctx_has_var(pk, vw) ||
                (!wh_wild && (pk_is_bad_binder(pk, vh) || ctx_has_var(pk, vh))) ||
                pt_has_free_var_sp(pk->ast->sp, goal, vw)) {
                free(ce.data);
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_shadow_capture",
                           "elim_exists witness variable must be fresh, non-reserved, and not free in goal");
                return false;
            }
            if (pk->ctx_len + 2 > 256) { free(ce.data); return false; }
            uint32_t saved = pk->ctx_len;
            PCtxEntry *ew = &pk->ctx[pk->ctx_len++];
            memset(ew, 0, sizeof(*ew)); ew->var = vw; ew->ty = ep->ty_sym;
            PCtxEntry *eh = &pk->ctx[pk->ctx_len++];
            memset(eh, 0, sizeof(*eh)); eh->var = wh_wild ? 0 : vh;
            eh->hyp = pt_subst_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, ep->args[0], ep->sym, pt_var(&pk->pa, vw),
                                  pk_univ_level(pk, ep->ty_sym) >= 1);
            bool ok = check_proof(pk, pk->ast->nodes[lam].a, goal, cb ? &c1 : NULL);
            pk->ctx_len = saved;
            if (ok && cb) {
                cb_append(cb, "(EXISTS_ELIM "); cb_append(cb, ce.data); cb_append(cb, " ");
                cb_append(cb, strpool_get(pk->ast->sp, vw)); cb_append(cb, " ");
                cb_append(cb, strpool_get(pk->ast->sp, vh)); cb_append(cb, " ");
                cb_append(cb, c1.data); cb_append(cb, ")");
            }
            free(ce.data); free(c1.data);
            return ok;
        }
    }

    // Kernel-checked `simp` and `grind` tactics (elaborate to primitive kernel certs!)
    if (n->kind == ND_IDENT && strcmp(strpool_get(pk->ast->sp, n->sym), "simp") == 0 && !ctx_has_var(pk, n->sym)) {
        if (pk_try_simp(pk, goal, NULL, 0, cb, 0)) return true;
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_simp", "simp could not close goal");
        return false;
    }
    if (n->kind == ND_IDENT && strcmp(strpool_get(pk->ast->sp, n->sym), "grind") == 0 && !ctx_has_var(pk, n->sym)) {
        if (pk_try_grind(pk, goal, n->line, cb, 0)) return true;
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_grind", "grind could not prove goal");
        return false;
    }
    if (n->kind == ND_CALL && strcmp(strpool_get(pk->ast->sp, n->sym), "simp") == 0) {
        uint32_t lnds[32];
        uint32_t nl = n->kids_len < 32 ? n->kids_len : 32;
        for (uint32_t i = 0; i < nl; i++) lnds[i] = pk->ast->kids[n->kids_off + i];
        if (pk_try_simp(pk, goal, lnds, nl, cb, 0)) return true;
        diag_error(pk->diag, pk->ast->filename, n->line, "proof_simp", "simp(...) could not close goal");
        return false;
    }

    // Structural induction via `match x { C(a, b) => proof_body, ... }`
    // Supports BOTH plain data inductives (`MATCH`) AND indexed inductive families (`IMATCH` with dependent inversion)!
    if (n->kind == ND_MATCH && n->a && pk->ast->nodes[n->a].kind == ND_IDENT) {
        uint32_t scrut_sym = pk->ast->nodes[n->a].sym;
        uint32_t scrut_ty = 0;
        PTerm *scrut_hyp = NULL;
        bool scrut_found = false;
        for (int i = (int)pk->ctx_len - 1; i >= 0; i--) {
            if (pk->ctx[i].var == scrut_sym) {
                scrut_ty = pk->ctx[i].ty;
                scrut_hyp = pk->ctx[i].hyp;
                scrut_found = true;
                break;
            }
        }
        if (!scrut_found) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_match",
                       "unbound match scrutinee in proof");
            return false;
        }
        // Indexed inductive family elimination & dependent inversion (`match h { ... }` where `h: F(a0..ak)`)
        if (scrut_hyp) {
            PTerm *sh = pt_norm(pk, scrut_hyp, 64);
            PInductive *fam = (sh->kind == PT_FAM) ? find_ind(pk, sh->sym) : NULL;
            if (!fam || fam->idx_count == 0 || sh->nargs != fam->idx_count) {
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_match",
                           "match scrutinee hypothesis is not an indexed inductive family");
                return false;
            }
            bool covered[64];
            memset(covered, 0, sizeof(covered));
            CertBuf mcb = {0};
            if (cb) { cb_append(&mcb, "(IMATCH "); cb_append(&mcb, strpool_get(pk->ast->sp, scrut_sym)); }

            for (uint32_t i = 0; i < n->kids_len; i++) {
                uint32_t arm = pk->ast->kids[n->kids_off + i];
                Node *an = &pk->ast->nodes[arm];
                if (an->op != 0 || an->b != 0 || an->c != 0) {
                    free(mcb.data);
                    diag_error(pk->diag, pk->ast->filename, an->line, "proof_pattern",
                               "indexed family match arm must be a constructor pattern");
                    return false;
                }
                int vidx = -1;
                for (uint32_t v = 0; v < fam->var_count; v++) {
                    if (fam->vars[v] == an->sym) { vidx = (int)v; break; }
                }
                if (vidx < 0) {
                    free(mcb.data);
                    diag_error(pk->diag, pk->ast->filename, an->line, "proof_pattern",
                               "unknown constructor in indexed family match");
                    return false;
                }
                uint32_t ar = fam->var_arity[vidx];
                if (an->kids_len != ar || ar > 24) {
                    free(mcb.data);
                    diag_error(pk->diag, pk->ast->filename, an->line, "proof_pattern_arity",
                               "indexed family constructor pattern arity mismatch");
                    return false;
                }
                covered[vidx] = true;
                uint32_t saved_ctx = pk->ctx_len;
                PTerm *saved_hyps[256];
                uint32_t saved_tys[256];
                for (uint32_t c = 0; c < saved_ctx; c++) {
                    saved_hyps[c] = pk->ctx[c].hyp;
                    saved_tys[c] = pk->ctx[c].ty;
                }

                uint32_t bsyms[24];
                uint32_t val_p[24];
                PTerm *val_b[24];
                bool val_is_ty[24];
                uint32_t n_val = 0;
                uint32_t fresh_val_binders[24];
                uint32_t n_fb = 0;
                if (cb) {
                    cb_append(&mcb, " (ARM "); cb_append(&mcb, strpool_get(pk->ast->sp, an->sym));
                    cb_append(&mcb, " (");
                }
                for (uint32_t b = 0; b < ar; b++) {
                    uint32_t bsym = pk->ast->nodes[pk->ast->kids[an->kids_off + b]].sym;
                    if (strcmp(strpool_get(pk->ast->sp, bsym), "_") == 0 ||
                        pk_is_bad_binder(pk, bsym) || ctx_has_var(pk, bsym)) {
                        free(mcb.data); pk->ctx_len = saved_ctx;
                        diag_error(pk->diag, pk->ast->filename, an->line, "proof_shadow_capture",
                                   "pattern binder shadows outer variable/type/constructor or uses reserved name");
                        return false;
                    }
                    for (uint32_t prev = 0; prev < b; prev++) {
                        if (bsyms[prev] == bsym) {
                            free(mcb.data); pk->ctx_len = saved_ctx;
                            diag_error(pk->diag, pk->ast->filename, an->line, "proof_dup_binder",
                                       "duplicate binder in indexed family match arm");
                            return false;
                        }
                    }
                    bsyms[b] = bsym;
                    if (cb) {
                        if (b > 0) cb_append(&mcb, " ");
                        cb_append(&mcb, strpool_get(pk->ast->sp, bsym));
                    }
                    if (!fam->var_field_hyps[vidx][b]) {
                        val_p[n_val] = fam->var_param_syms[vidx][b];
                        val_b[n_val] = pt_var(&pk->pa, bsym);
                        val_is_ty[n_val] = (pk_univ_level(pk, fam->var_field_tys[vidx][b]) >= 1);
                        n_val++;
                        fresh_val_binders[n_fb++] = bsym;
                    }
                }
                if (cb) cb_append(&mcb, ") ");

                // Instantiate constructor return indices with the arm's value binders & unify with scrutinee indices
                PTerm *ret_inst[8];
                for (uint32_t r = 0; r < fam->idx_count; r++) {
                    ret_inst[r] = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                  fam->var_ret_idxs[vidx][r], val_p, val_b, val_is_ty, n_val);
                }
                // Push arm value binders onto pk->ctx BEFORE unifying indices so normalization sees exact static types!
                for (uint32_t b = 0; b < ar; b++) {
                    if (!fam->var_field_hyps[vidx][b]) {
                        if (pk->ctx_len >= 256) { free(mcb.data); pk->ctx_len = saved_ctx; return false; }
                        uint32_t fty_u = ty_sym_subst_all(pk->ast->sp, fam->var_field_tys[vidx][b],
                                                          val_p, val_b, val_is_ty, n_val);
                        if (fty_u == 0) { free(mcb.data); pk->ctx_len = saved_ctx; return false; }
                        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                        memset(e, 0, sizeof(*e));
                        e->var = bsyms[b];
                        e->ty = fty_u;
                    }
                }
                IdxUnif iu;
                int ures = pk_unify_indices(pk, sh->args, ret_inst, fam->idx_count,
                                            fresh_val_binders, val_is_ty, n_fb, &iu);
                bool iu_is_ty[64];
                for (uint32_t k = 0; k < iu.n && k < 64; k++) {
                    iu_is_ty[k] = pk_ctx_is_ty_var(pk, iu.vars[k]);
                    for (uint32_t v = 0; v < n_val && !iu_is_ty[k]; v++) {
                        if (val_is_ty[v] && val_b[v]->sym == iu.vars[k]) iu_is_ty[k] = true;
                    }
                    if (iu_is_ty[k]) iu.vals[k] = pt_norm(pk, iu.vals[k], 64);
                }
                pk->ctx_len = saved_ctx;
                // Bind arm value & sub-derivation parameters (applying dependent type & index refinement!)
                for (uint32_t b = 0; b < ar; b++) {
                    if (pk->ctx_len >= 256) { free(mcb.data); pk->ctx_len = saved_ctx; return false; }
                    PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                    memset(e, 0, sizeof(*e));
                    e->var = bsyms[b];
                    if (!fam->var_field_hyps[vidx][b]) {
                        uint32_t fty = ty_sym_subst_all(pk->ast->sp, fam->var_field_tys[vidx][b],
                                                        val_p, val_b, val_is_ty, n_val);
                        if (fty != 0 && ures > 0 && iu.n > 0) {
                            fty = ty_sym_subst_all(pk->ast->sp, fty, iu.vars, iu.vals, iu_is_ty, iu.n);
                        }
                        if (fty == 0) { free(mcb.data); pk->ctx_len = saved_ctx; return false; }
                        e->ty = fty;
                    } else {
                        PTerm *fh = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                    fam->var_field_hyps[vidx][b], val_p, val_b, val_is_ty, n_val);
                        if (fh && ures > 0 && iu.n > 0) {
                            fh = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq, fh, iu.vars, iu.vals, iu_is_ty, iu.n);
                        }
                        if (!fh) { free(mcb.data); pk->ctx_len = saved_ctx; return false; }
                        fh = pt_norm(pk, fh, 64);
                        e->hyp = fh;
                        if (fh->kind == PT_FAM && fh->sym == fam->name) {
                            e->smaller_of = scrut_sym;
                        }
                    }
                }
                PTerm *branch_goal = goal;
                if (ures > 0) {
                    if (iu.n > 0) {
                        for (uint32_t c = 0; c < saved_ctx; c++) {
                            if (pk->ctx[c].ty != 0) {
                                uint32_t nt = ty_sym_subst_all(pk->ast->sp, pk->ctx[c].ty,
                                                               iu.vars, iu.vals, iu_is_ty, iu.n);
                                if (nt == 0) {
                                    for (uint32_t r2 = 0; r2 < saved_ctx; r2++) {
                                        pk->ctx[r2].hyp = saved_hyps[r2];
                                        pk->ctx[r2].ty = saved_tys[r2];
                                    }
                                    free(mcb.data); pk->ctx_len = saved_ctx; return false;
                                }
                                pk->ctx[c].ty = nt;
                            }
                            if (pk->ctx[c].hyp) {
                                PTerm *sh = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                            pk->ctx[c].hyp, iu.vars, iu.vals, iu_is_ty, iu.n);
                                if (!sh) {
                                    for (uint32_t r2 = 0; r2 < saved_ctx; r2++) {
                                        pk->ctx[r2].hyp = saved_hyps[r2];
                                        pk->ctx[r2].ty = saved_tys[r2];
                                    }
                                    free(mcb.data); pk->ctx_len = saved_ctx; return false;
                                }
                                pk->ctx[c].hyp = pt_norm(pk, sh, 64);
                            }
                        }
                        PTerm *sg = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                    goal, iu.vars, iu.vals, iu_is_ty, iu.n);
                        if (!sg) {
                            for (uint32_t r2 = 0; r2 < saved_ctx; r2++) {
                                pk->ctx[r2].hyp = saved_hyps[r2];
                                pk->ctx[r2].ty = saved_tys[r2];
                            }
                            free(mcb.data); pk->ctx_len = saved_ctx; return false;
                        }
                        branch_goal = pt_norm(pk, sg, 64);
                    }
                    // Expose any residual index equalities as anonymous hypotheses in context
                    for (uint32_t r = 0; r < iu.nrem && pk->ctx_len < 256; r++) {
                        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                        memset(e, 0, sizeof(*e));
                        e->hyp = pt_bin(&pk->pa, PT_EQ, 0, iu.rem_l[r], iu.rem_r[r]);
                    }
                } else {
                    // User explicitly wrote an impossible arm: add contradictory False hyp so `absurd` works
                    if (pk->ctx_len < 256) {
                        PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                        memset(e, 0, sizeof(*e));
                        e->hyp = pt_new(&pk->pa, PT_FALSE);
                    }
                }
                CertBuf acb = {0};
                bool ok = check_proof(pk, an->a, branch_goal, cb ? &acb : NULL);
                for (uint32_t c = 0; c < saved_ctx; c++) {
                    pk->ctx[c].hyp = saved_hyps[c];
                    pk->ctx[c].ty = saved_tys[c];
                }
                pk->ctx_len = saved_ctx;
                if (!ok) { free(acb.data); free(mcb.data); return false; }
                if (cb) { cb_append(&mcb, acb.data); cb_append(&mcb, ")"); }
                free(acb.data);
            }
            // Check exhaustiveness: EVERY uncovered constructor MUST be provably disjoint!
            for (uint32_t v = 0; v < fam->var_count; v++) {
                if (covered[v]) continue;
                uint32_t vp[24], fb[24], vft[24];
                PTerm *vb[24];
                bool vp_is_ty[24];
                uint32_t nv = 0;
                for (uint32_t b = 0; b < fam->var_arity[v]; b++) {
                    if (!fam->var_field_hyps[v][b]) {
                        char fbuf[32]; snprintf(fbuf, sizeof(fbuf), "#u%u", ++pk->alpha_seq);
                        uint32_t fsym = strpool_intern_cstr(pk->ast->sp, fbuf);
                        vp[nv] = fam->var_param_syms[v][b];
                        vb[nv] = pt_var(&pk->pa, fsym);
                        vft[nv] = fam->var_field_tys[v][b];
                        vp_is_ty[nv] = (pk_univ_level(pk, fam->var_field_tys[v][b]) >= 1);
                        fb[nv] = fsym;
                        nv++;
                    }
                }
                PTerm *ret_inst[8];
                for (uint32_t r = 0; r < fam->idx_count; r++) {
                    ret_inst[r] = pt_subst_all_ex(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                  fam->var_ret_idxs[v][r], vp, vb, vp_is_ty, nv);
                }
                uint32_t saved_u_ctx = pk->ctx_len;
                bool u_ctx_ok = true;
                for (uint32_t k = 0; k < nv; k++) {
                    if (pk->ctx_len >= 256) { u_ctx_ok = false; break; }
                    uint32_t fty_u = ty_sym_subst_all(pk->ast->sp, vft[k], vp, vb, vp_is_ty, nv);
                    if (fty_u == 0) { u_ctx_ok = false; break; }
                    PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                    memset(e, 0, sizeof(*e));
                    e->var = fb[k];
                    e->ty = fty_u;
                }
                IdxUnif iu;
                int miss_res = u_ctx_ok ? pk_unify_indices(pk, sh->args, ret_inst, fam->idx_count, fb, vp_is_ty, nv, &iu) : 0;
                pk->ctx_len = saved_u_ctx;
                if (miss_res >= 0) {
                    free(mcb.data);
                    char msg[180];
                    snprintf(msg, sizeof(msg),
                             "non-exhaustive indexed family elimination on '%s': missing possible case '%s'",
                             strpool_get(pk->ast->sp, fam->name), strpool_get(pk->ast->sp, fam->vars[v]));
                    diag_error(pk->diag, pk->ast->filename, n->line, "proof_match_nonexhaustive", msg);
                    return false;
                }
            }
            if (cb) { cb_append(&mcb, ")"); cb_append(cb, mcb.data); }
            free(mcb.data);
            return true;
        }
        PInductive *ind = pk_ctx_is_ty_var(pk, scrut_ty) ? NULL : find_ind(pk, scrut_ty);
        if (!ind) {
            diag_error(pk->diag, pk->ast->filename, n->line, "proof_match",
                       "match scrutinee in proof is not a known inductive type");
            return false;
        }
        bool covered[64];
        memset(covered, 0, sizeof(covered));
        CertBuf mcb = {0};
        if (cb) { cb_append(&mcb, "(MATCH "); cb_append(&mcb, strpool_get(pk->ast->sp, scrut_sym)); }

        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t arm = pk->ast->kids[n->kids_off + i];
            Node *an = &pk->ast->nodes[arm];
            if (an->op != 0 || an->b != 0 || an->c != 0) {
                free(mcb.data);
                diag_error(pk->diag, pk->ast->filename, an->line, "proof_pattern",
                           "proof match arm must be a plain constructor pattern");
                return false;
            }
            int vidx = -1;
            for (uint32_t v = 0; v < ind->var_count; v++) {
                if (ind->vars[v] == an->sym) { vidx = (int)v; break; }
            }
            if (vidx < 0) {
                free(mcb.data);
                diag_error(pk->diag, pk->ast->filename, an->line, "proof_pattern",
                           "unknown constructor in proof match");
                return false;
            }
            if (an->kids_len != ind->var_arity[vidx] || an->kids_len > 24) {
                free(mcb.data);
                diag_error(pk->diag, pk->ast->filename, an->line, "proof_pattern_arity",
                           "constructor pattern arity mismatch");
                return false;
            }
            covered[vidx] = true;

            PTerm *bargs[24];
            uint32_t saved_ctx = pk->ctx_len;
            PTerm *saved_hyps[256];
            for (uint32_t c = 0; c < saved_ctx; c++) saved_hyps[c] = pk->ctx[c].hyp;

            if (cb) {
                cb_append(&mcb, " (ARM "); cb_append(&mcb, strpool_get(pk->ast->sp, an->sym));
                cb_append(&mcb, " (");
            }
            for (uint32_t b = 0; b < an->kids_len; b++) {
                uint32_t bsym = pk->ast->nodes[pk->ast->kids[an->kids_off + b]].sym;
                if (strcmp(strpool_get(pk->ast->sp, bsym), "_") == 0 ||
                    pk_is_bad_binder(pk, bsym)) {
                    free(mcb.data);
                    diag_error(pk->diag, pk->ast->filename, an->line, "proof_ctor_shadow",
                               "pattern binder cannot shadow a type/constructor or use reserved name");
                    pk->ctx_len = saved_ctx;
                    return false;
                }
                for (uint32_t c = 0; c < saved_ctx; c++) {
                    if (pk->ctx[c].var == bsym) {
                        free(mcb.data);
                        diag_error(pk->diag, pk->ast->filename, an->line, "proof_shadow_capture",
                                   "pattern binder shadows an outer variable in proof context; use a fresh name");
                        pk->ctx_len = saved_ctx;
                        return false;
                    }
                }
                for (uint32_t prev = 0; prev < b; prev++) {
                    if (pk->ast->nodes[pk->ast->kids[an->kids_off + prev]].sym == bsym) {
                        free(mcb.data);
                        diag_error(pk->diag, pk->ast->filename, an->line, "proof_dup_binder",
                                   "duplicate pattern binder name in proof match arm");
                        pk->ctx_len = saved_ctx;
                        return false;
                    }
                }
                bargs[b] = pt_var(&pk->pa, bsym);
                if (pk->ctx_len >= 256) {
                    free(mcb.data);
                    diag_error(pk->diag, pk->ast->filename, an->line, "proof_ctx_overflow",
                               "proof context capacity exceeded");
                    pk->ctx_len = saved_ctx;
                    return false;
                }
                uint32_t fty = ind->var_field_tys[vidx][b];
                if (fty == 0) {
                    free(mcb.data);
                    pk->ctx_len = saved_ctx;
                    return false;
                }
                PCtxEntry *e = &pk->ctx[pk->ctx_len++];
                memset(e, 0, sizeof(*e));
                e->var = bsym;
                e->ty = fty;
                e->smaller_of = (fty == scrut_ty) ? scrut_sym : 0;
                if (cb) {
                    if (b > 0) cb_append(&mcb, " ");
                    cb_append(&mcb, strpool_get(pk->ast->sp, bsym));
                }
            }
            if (cb) cb_append(&mcb, ") ");
            PTerm *pat = pt_call(&pk->pa, PT_CTOR, an->sym, bargs, an->kids_len);
            for (uint32_t c = 0; c < saved_ctx; c++) {
                if (pk->ctx[c].hyp) {
                    pk->ctx[c].hyp = pt_norm(pk, pt_subst(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                          pk->ctx[c].hyp, scrut_sym, pat), 64);
                }
            }
            PTerm *branch_goal = pt_norm(pk, pt_subst(&pk->pa, pk->ast->sp, &pk->alpha_seq,
                                                      goal, scrut_sym, pat), 64);
            CertBuf acb = {0};
            bool ok = check_proof(pk, an->a, branch_goal, cb ? &acb : NULL);

            for (uint32_t c = 0; c < saved_ctx; c++) pk->ctx[c].hyp = saved_hyps[c];
            pk->ctx_len = saved_ctx;
            if (!ok) { free(acb.data); free(mcb.data); return false; }
            if (cb) { cb_append(&mcb, acb.data); cb_append(&mcb, ")"); }
            free(acb.data);
        }
        for (uint32_t v = 0; v < ind->var_count; v++) {
            if (!covered[v]) {
                free(mcb.data);
                char msg[160];
                snprintf(msg, sizeof(msg), "non-exhaustive proof induction on '%s': missing case '%s'",
                         strpool_get(pk->ast->sp, ind->name),
                         strpool_get(pk->ast->sp, ind->vars[v]));
                diag_error(pk->diag, pk->ast->filename, n->line, "proof_non_exhaustive", msg);
                return false;
            }
        }
        if (cb) { cb_append(&mcb, ")"); cb_append(cb, mcb.data); }
        free(mcb.data);
        return true;
    }

    // Fall back to inference + definitional alpha-equality check
    CertBuf icb = {0};
    PTerm *inferred = infer_proof(pk, nd, cb ? &icb : NULL);
    if (inferred) {
        inferred = pt_norm(pk, inferred, 64);
        if (pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq, inferred, goal)) {
            if (cb && icb.data) cb_append(cb, icb.data);
            free(icb.data);
            return true;
        }
        if (inferred->kind == PT_EQ && goal->kind == PT_EQ &&
            pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq, pt_norm(pk, inferred->args[0], 64), pt_norm(pk, goal->args[0], 64)) &&
            pt_alpha_eq(&pk->pa, pk->ast->sp, &pk->alpha_seq, pt_norm(pk, inferred->args[1], 64), pt_norm(pk, goal->args[1], 64))) {
            if (cb && icb.data) cb_append(cb, icb.data);
            free(icb.data);
            return true;
        }
    }
    free(icb.data);
    diag_error(pk->diag, pk->ast->filename, n->line, "proof_mismatch",
               "proof term does not match target proposition");
    return false;
}

bool proof_check_program(Ast *ast, uint32_t root, ProofStats *stats, Diag *diag) {
    ProofKernel pk;
    memset(&pk, 0, sizeof(pk));
    pk.ast = ast;
    pk.diag = diag;
    pk.stats = stats;
    pk.sym_i64 = strpool_intern(ast->sp, "i64", 3);
    pk.sym_Int = strpool_intern(ast->sp, "Int", 3);
    pk.sym_bool = strpool_intern(ast->sp, "bool", 4);
    pk.sym_num_lit = strpool_intern(ast->sp, "#num", 4);
    pk.ind_cap = 64;
    pk.inds = (PInductive *)calloc(pk.ind_cap, sizeof(PInductive));
    pk.fn_cap = 256;
    pk.fns = (PTotalFn *)calloc(pk.fn_cap, sizeof(PTotalFn));
    pk.thm_cap = 256;
    pk.thms = (PTheorem *)calloc(pk.thm_cap, sizeof(PTheorem));
    pk.tfn_nd_cap = ast->count + 1;
    pk.tfn_nd_ty = (uint32_t *)calloc(pk.tfn_nd_cap, sizeof(uint32_t));
    pk.tfn_nd_dom = (uint32_t *)calloc(pk.tfn_nd_cap, sizeof(uint32_t));
    pk.emit_cert = (stats && stats->emit_cert_path != NULL && stats->emit_cert_path[0] != '\0');
    parena_init(&pk.pa);

    if (pk.emit_cert) cb_append(&pk.cert, "RAMACERT 1\n");

    uint32_t off = ast->nodes[root].kids_off;
    uint32_t len = ast->nodes[root].kids_len;

    // Pass 1A: Collect inductive/enum headers, universe levels, index params, and plain data constructors
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = ast->kids[off + i];
        Node *n = &ast->nodes[nd];
        if (n->kind == ND_INDUCTIVE || n->kind == ND_ENUM) {
            if (pk_is_reserved_type_name(&pk, n->sym)) {
                if (n->kind == ND_ENUM) continue;
                diag_error(diag, ast->filename, n->line, "proof_reserved_name",
                           "cannot declare inductive with reserved built-in type or internal name");
                continue;
            }
            if (find_ind(&pk, n->sym) != NULL || is_ctor(&pk, n->sym, NULL, NULL)) {
                char msg[160];
                snprintf(msg, sizeof(msg), "duplicate or colliding inductive/enum declaration '%s'",
                         strpool_get(ast->sp, n->sym));
                diag_error(diag, ast->filename, n->line, "proof_dup_inductive", msg);
                continue;
            }
            if (pk.ind_count >= pk.ind_cap) {
                pk.ind_cap *= 2;
                pk.inds = (PInductive *)realloc(pk.inds, pk.ind_cap * sizeof(PInductive));
            }
            if (n->kids_len > 64) {
                if (n->kind == ND_ENUM) continue; // large runtime enums stay outside proof kernel
                diag_error(diag, ast->filename, n->line, "proof_limit",
                           "inductive supports at most 64 constructors");
                continue;
            }
            PInductive *ind = &pk.inds[pk.ind_count];
            memset(ind, 0, sizeof(*ind));
            ind->name = n->sym;
            ind->node = nd;
            ind->univ_level = (n->sym2 != 0) ? pk_univ_level(&pk, n->sym2) : 1; // default Type0
            if (ind->univ_level < 0) {
                diag_error(diag, ast->filename, n->line, "proof_universe_inconsistency",
                           "inductive sort must be Prop, Type0, Type1, or Type2");
                continue;
            }
            if (n->a != 0) {
                if (ind->univ_level != 0) {
                    diag_error(diag, ast->filename, n->line, "proof_universe_inconsistency",
                               "indexed inductive families must live in Prop (annotate ': Prop')");
                    continue;
                }
                Node *idxn = &ast->nodes[n->a];
                if (idxn->kids_len > 8) {
                    diag_error(diag, ast->filename, n->line, "proof_limit",
                               "indexed inductive family supports at most 8 index parameters");
                    continue;
                }
                ind->idx_count = idxn->kids_len;
                for (uint32_t k = 0; k < ind->idx_count; k++) {
                    uint32_t pnd = ast->kids[idxn->kids_off + k];
                    ind->idx_syms[k] = ast->nodes[pnd].sym;
                    ind->idx_tys[k] = ast->nodes[pnd].sym2;
                }
            }
            ind->var_count = n->kids_len;
            bool ctors_ok = true;
            for (uint32_t v = 0; v < ind->var_count; v++) {
                uint32_t vnd = ast->kids[n->kids_off + v];
                uint32_t csym = ast->nodes[vnd].sym;
                if (pk_is_reserved_type_name(&pk, csym)) {
                    if (n->kind == ND_ENUM) { ctors_ok = false; break; }
                    diag_error(diag, ast->filename, ast->nodes[vnd].line, "proof_reserved_name",
                               "constructor cannot use a reserved built-in type or internal name");
                    ctors_ok = false;
                }
                if (is_ctor(&pk, csym, NULL, NULL) || find_ind(&pk, csym) != NULL || csym == n->sym) {
                    if (n->kind == ND_ENUM) { ctors_ok = false; break; }
                    diag_error(diag, ast->filename, ast->nodes[vnd].line, "proof_dup_ctor",
                               "duplicate or colliding constructor name across inductive/enum declarations");
                    ctors_ok = false;
                }
                for (uint32_t pv = 0; pv < v; pv++) {
                    if (ind->vars[pv] == csym) {
                        diag_error(diag, ast->filename, ast->nodes[vnd].line, "proof_dup_ctor",
                                   "duplicate constructor name inside inductive/enum declaration");
                        ctors_ok = false;
                    }
                }
                ind->vars[v] = csym;
                if (ast->nodes[vnd].kids_len > 24) {
                    if (n->kind == ND_ENUM) { ctors_ok = false; break; }
                    diag_error(diag, ast->filename, ast->nodes[vnd].line, "proof_limit",
                               "inductive constructor supports at most 24 fields");
                    ctors_ok = false;
                }
                ind->var_arity[v] = ast->nodes[vnd].kids_len;
                for (uint32_t f = 0; f < ast->nodes[vnd].kids_len && f < 24; f++) {
                    uint32_t fnd = ast->kids[ast->nodes[vnd].kids_off + f];
                    ind->var_param_syms[v][f] = ast->nodes[fnd].sym;
                    ind->var_field_tys[v][f] = ast->nodes[fnd].sym2;
                }
            }
            if (ctors_ok) pk.ind_count++;
        }
    }

    // Pass 1B: Strict positivity, no forward refs, valid types & universe stratification for plain data inductives
    for (uint32_t ii = 0; ii < pk.ind_count; ii++) {
        PInductive *ind = &pk.inds[ii];
        if (ind->idx_count > 0) continue; // checked & emitted in Pass 2B after total fns
        Node *in = &ast->nodes[ind->node];
        uint32_t ln = in->line;
        bool enum_valid = true;
        bool ind_ok = true;
        for (uint32_t v = 0; v < ind->var_count && enum_valid; v++) {
            for (uint32_t f = 0; f < ind->var_arity[v] && f < 24; f++) {
                uint32_t fty = ind->var_field_tys[v][f];
                if (!pk_is_valid_value_ty(&pk, fty)) {
                    if (in->kind == ND_ENUM) { enum_valid = false; break; }
                    diag_error(diag, ast->filename, ln, "proof_unknown_type",
                               "inductive constructor field has unknown or invalid type");
                    ind_ok = false;
                }
                if (!pk_check_no_forward_ty(&pk, ii, fty)) {
                    if (in->kind == ND_ENUM) { enum_valid = false; break; }
                    diag_error(diag, ast->filename, ln, "proof_neg_positivity",
                               "inductive constructor cannot reference a later-declared inductive (mutual cycle forbidden)");
                    ind_ok = false;
                }
                if (!pk_check_strict_pos_ty(&pk, ind->name, fty, false)) {
                    if (in->kind == ND_ENUM) { enum_valid = false; break; }
                    diag_error(diag, ast->filename, ln, "proof_neg_positivity",
                               "non-strictly-positive recursive occurrence in inductive constructor (forbidden)");
                    ind_ok = false;
                }
                if (ind->univ_level > 0 && !pk_check_univ_ty(&pk, ind->univ_level, fty)) {
                    if (in->kind == ND_ENUM) { enum_valid = false; break; }
                    diag_error(diag, ast->filename, ln, "proof_universe_inconsistency",
                               "universe level violation: constructor field exceeds inductive universe level");
                    ind_ok = false;
                }
            }
        }
        if (!enum_valid || !ind_ok) {
            ind->name = 0;
            ind->var_count = 0;
            continue;
        }
        if (pk.emit_cert) {
            cb_append(&pk.cert, "IND ");
            cb_append(&pk.cert, strpool_get(ast->sp, ind->name));
            cb_append(&pk.cert, " ");
            cb_append_i128(&pk.cert, ind->univ_level);
            cb_append(&pk.cert, " ");
            cb_append_i128(&pk.cert, ind->var_count);
            cb_append(&pk.cert, "\n");
            for (uint32_t v = 0; v < ind->var_count; v++) {
                cb_append(&pk.cert, "  CTOR ");
                cb_append(&pk.cert, strpool_get(ast->sp, ind->vars[v]));
                cb_append(&pk.cert, " ");
                cb_append_i128(&pk.cert, ind->var_arity[v]);
                for (uint32_t f = 0; f < ind->var_arity[v] && f < 24; f++) {
                    cb_append(&pk.cert, " ");
                    cb_append(&pk.cert, strpool_get(ast->sp, ind->var_field_tys[v][f]));
                }
                cb_append(&pk.cert, "\n");
            }
        }
    }

    // Pass 2: Collect `total fn` definitions and strictly verify purity, totality, typing & multi-param termination
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = ast->kids[off + i];
        Node *n = &ast->nodes[nd];
        if (n->kind == ND_FN && (n->flags & FN_FLAG_TOTAL)) {
            if (find_total_fn(&pk, n->sym) != NULL || is_ctor(&pk, n->sym, NULL, NULL) ||
                find_ind(&pk, n->sym) != NULL || pk_is_reserved_type_name(&pk, n->sym)) {
                char msg[160];
                snprintf(msg, sizeof(msg), "duplicate or colliding total fn declaration '%s'",
                         strpool_get(ast->sp, n->sym));
                diag_error(diag, ast->filename, n->line, "proof_dup_total_fn", msg);
                continue;
            }
            if (n->kids_len > 16) {
                diag_error(diag, ast->filename, n->line, "proof_limit",
                           "total fn supports at most 16 parameters");
                continue;
            }
            if (pk.fn_count >= pk.fn_cap) {
                pk.fn_cap *= 2;
                pk.fns = (PTotalFn *)realloc(pk.fns, pk.fn_cap * sizeof(PTotalFn));
            }
            uint32_t allowed_fns = pk.fn_count;
            PTotalFn *tf = &pk.fns[pk.fn_count++];
            memset(tf, 0, sizeof(*tf));
            tf->name = n->sym;
            tf->node = nd;
            tf->body = n->a;
            tf->ret_ty = n->sym2;
            tf->dec_idx = -1;
            tf->is_opaque = (n->flags & FN_FLAG_OPAQUE) != 0;
            tf->param_count = n->kids_len;

            TfnLocal init_locs[16];
            bool sig_ok = pk_is_valid_value_ty(&pk, tf->ret_ty);
            if (!sig_ok) {
                diag_error(diag, ast->filename, n->line, "proof_unknown_type",
                           "total fn has unknown or invalid return type");
            }
            for (uint32_t p = 0; p < tf->param_count; p++) {
                uint32_t pnd = ast->kids[n->kids_off + p];
                tf->params[p] = ast->nodes[pnd].sym;
                tf->param_tys[p] = ast->nodes[pnd].sym2;
                if (strcmp(strpool_get(ast->sp, tf->params[p]), "_") == 0 || pk_is_bad_binder(&pk, tf->params[p])) {
                    diag_error(diag, ast->filename, ast->nodes[pnd].line, "proof_reserved_name",
                               "total fn parameter cannot be '_' or shadow reserved type/constructor or use internal prefix");
                    sig_ok = false;
                }
                for (uint32_t prev = 0; prev < p; prev++) {
                    if (tf->params[prev] == tf->params[p]) {
                        diag_error(diag, ast->filename, ast->nodes[pnd].line, "proof_dup_param",
                                   "duplicate parameter name in total fn signature");
                        sig_ok = false;
                    }
                }
                if ((ast->nodes[pnd].flags & VAR_FLAG_MUT) != 0) {
                    diag_error(diag, ast->filename, ast->nodes[pnd].line, "total_fn_impure",
                               "mutable parameter forbidden in total fn");
                    sig_ok = false;
                }
                if (!pk_is_valid_value_ty(&pk, tf->param_tys[p])) {
                    diag_error(diag, ast->filename, ast->nodes[pnd].line, "proof_unknown_type",
                               "total fn parameter has unknown or invalid type");
                    sig_ok = false;
                }
                init_locs[p].sym = tf->params[p];
                init_locs[p].ty = tf->param_tys[p];
            }
            pk.pos_vars_len = 0;
            if (sig_ok) {
                // Find any fixed inductive decreasing parameter (or non-recursive if none needed)
                int cands[17];
                int ncands = 0;
                for (uint32_t p = 0; p < tf->param_count; p++) {
                    PInductive *pi = find_ind(&pk, tf->param_tys[p]);
                    if (pi && pi->idx_count == 0) cands[ncands++] = (int)p;
                }
                if (ncands == 0) cands[ncands++] = (tf->param_count > 0) ? 0 : -1;

                uint32_t body_ty = 0;
                int chosen_dec = -1;
                if (ncands == 1) {
                    tf->dec_idx = cands[0];
                    uint32_t dp = (cands[0] >= 0) ? tf->params[cands[0]] : 0;
                    uint32_t dp_ty = (cands[0] >= 0) ? tf->param_tys[cands[0]] : 0;
                    body_ty = check_total_fn_expr(&pk, tf, dp, dp_ty, allowed_fns,
                                                  NULL, 0, init_locs, tf->param_count,
                                                  tf->body, tf->ret_ty);
                    chosen_dec = cands[0];
                } else {
                    Diag *real_diag = pk.diag;
                    for (int ci = 0; ci < ncands; ci++) {
                        Diag trial;
                        memset(&trial, 0, sizeof(trial));
                        trial.count = 1;
                        trial.max_errors = 1;
                        pk.diag = &trial;
                        tf->dec_idx = cands[ci];
                        uint32_t dp = tf->params[cands[ci]];
                        uint32_t dp_ty = tf->param_tys[cands[ci]];
                        uint32_t bt = check_total_fn_expr(&pk, tf, dp, dp_ty, allowed_fns,
                                                          NULL, 0, init_locs, tf->param_count,
                                                          tf->body, tf->ret_ty);
                        if (!trial.had_error && bt != 0 && pk_unify_ty(&pk, bt, tf->ret_ty) != 0) {
                            body_ty = bt;
                            chosen_dec = cands[ci];
                            break;
                        }
                    }
                    pk.diag = real_diag;
                    if (body_ty == 0) {
                        // Re-run on first candidate with real diagnostics so user gets exact error!
                        tf->dec_idx = cands[0];
                        body_ty = check_total_fn_expr(&pk, tf, tf->params[cands[0]], tf->param_tys[cands[0]],
                                                      allowed_fns, NULL, 0, init_locs, tf->param_count,
                                                      tf->body, tf->ret_ty);
                    }
                }
                tf->dec_idx = chosen_dec;
                if (body_ty != 0 && pk_unify_ty(&pk, body_ty, tf->ret_ty) != 0) {
                    tf->verified = true;
                    if (pk.emit_cert) {
                        cb_append(&pk.cert, "TFN ");
                        cb_append(&pk.cert, strpool_get(ast->sp, tf->name));
                        cb_append(&pk.cert, tf->is_opaque ? " 1 " : " 0 ");
                        cb_append(&pk.cert, strpool_get(ast->sp, tf->ret_ty));
                        cb_append(&pk.cert, " ");
                        cb_append_i128(&pk.cert, tf->param_count);
                        cb_append(&pk.cert, "\n");
                        for (uint32_t p = 0; p < tf->param_count; p++) {
                            cb_append(&pk.cert, "  PARAM ");
                            cb_append(&pk.cert, strpool_get(ast->sp, tf->params[p]));
                            cb_append(&pk.cert, " ");
                            cb_append(&pk.cert, strpool_get(ast->sp, tf->param_tys[p]));
                            cb_append(&pk.cert, "\n");
                        }
                        cb_append(&pk.cert, "  BODY ");
                        emit_ast_expr_sexpr(&pk, &pk.cert, tf->body);
                        cb_append(&pk.cert, "\n");
                    }
                } else if (!diag->had_error) {
                    diag_error(diag, ast->filename, n->line, "total_fn_return",
                               "total fn body type does not match declared return type");
                }
            }
        }
    }

    // Pass 2B: Populate & validate indexed inductive family constructors (after total fns are verified!)
    for (uint32_t ii = 0; ii < pk.ind_count; ii++) {
        PInductive *ind = &pk.inds[ii];
        if (ind->idx_count == 0) continue;
        Node *n = &ast->nodes[ind->node];
        bool fam_ok = true;
        for (uint32_t k = 0; k < ind->idx_count; k++) {
            if (!pk_is_valid_value_ty(&pk, ind->idx_tys[k]) || !pk_check_no_forward_ty(&pk, ii, ind->idx_tys[k])) {
                diag_error(diag, ast->filename, n->line, "proof_unknown_type",
                           "indexed inductive family index has unknown, forward, or invalid value type");
                fam_ok = false;
            }
        }
        for (uint32_t v = 0; v < ind->var_count; v++) {
            uint32_t vnd = ast->kids[n->kids_off + v];
            Node *vn = &ast->nodes[vnd];
            pk.ctx_len = 0;
            for (uint32_t f = 0; f < vn->kids_len && f < 24; f++) {
                uint32_t fnd = ast->kids[vn->kids_off + f];
                Node *fn = &ast->nodes[fnd];
                if (strcmp(strpool_get(ast->sp, fn->sym), "_") == 0 || pk_is_bad_binder(&pk, fn->sym)) {
                    diag_error(diag, ast->filename, fn->line, "proof_reserved_name",
                               "indexed family constructor parameter cannot use reserved, type, constructor, or wildcard name");
                    fam_ok = false;
                }
                for (uint32_t pf = 0; pf < f; pf++) {
                    if (ind->var_param_syms[v][pf] == fn->sym) {
                        diag_error(diag, ast->filename, fn->line, "proof_dup_param",
                                   "duplicate parameter name in indexed family constructor");
                        fam_ok = false;
                    }
                }
                if (fn->a != 0) {
                    PTerm *hp = ast_to_pterm(&pk, fn->a);
                    if (hp) hp = pt_elab_domain(&pk, hp, 0);
                    ind->var_field_hyps[v][f] = hp;
                    if (!hp) {
                        diag_error(diag, ast->filename, fn->line, "proof_invalid_family",
                                   "invalid proposition hypothesis in indexed family constructor");
                        fam_ok = false;
                    } else {
                        if (!pk_check_prop(&pk, hp, fn->line)) fam_ok = false;
                        if (!pk_check_no_forward_prop(&pk, ii, hp) || !pk_check_strict_pos_prop(&pk, ind->name, hp, false)) {
                            diag_error(diag, ast->filename, fn->line, "proof_neg_positivity",
                                       "non-strictly-positive or forward-referencing occurrence in indexed inductive family");
                            fam_ok = false;
                        }
                    }
                } else {
                    uint32_t fty = fn->sym2;
                    if (!pk_is_valid_value_ty(&pk, fty)) {
                        diag_error(diag, ast->filename, fn->line, "proof_unknown_type",
                                   "indexed family constructor parameter has invalid type");
                        fam_ok = false;
                    }
                    if (!pk_check_no_forward_ty(&pk, ii, fty) || !pk_check_strict_pos_ty(&pk, ind->name, fty, false)) {
                        diag_error(diag, ast->filename, fn->line, "proof_neg_positivity",
                                   "non-strictly-positive or forward-referencing occurrence in indexed family parameter");
                        fam_ok = false;
                    }
                    if (ind->univ_level > 0 && !pk_check_univ_ty(&pk, ind->univ_level, fty)) {
                        diag_error(diag, ast->filename, fn->line, "proof_universe_inconsistency",
                                   "universe level violation in indexed family constructor");
                        fam_ok = false;
                    }
                    if (pk.ctx_len < 256) {
                        PCtxEntry *e = &pk.ctx[pk.ctx_len++];
                        memset(e, 0, sizeof(*e));
                        e->var = fn->sym;
                        e->ty = fty;
                    }
                }
            }
            if (!vn->a) {
                diag_error(diag, ast->filename, vn->line, "proof_family_return",
                           "indexed inductive family constructor requires ': Family(idx0, ...)' return type");
                fam_ok = false;
            } else {
                PTerm *rt = ast_to_pterm(&pk, vn->a);
                if (rt) rt = pt_elab_domain(&pk, rt, 0);
                if (!rt || rt->kind != PT_FAM || rt->sym != ind->name || rt->nargs != ind->idx_count ||
                    !pk_check_prop(&pk, rt, vn->line)) {
                    diag_error(diag, ast->filename, vn->line, "proof_family_return",
                               "indexed family constructor return type must match declared family & index types");
                    fam_ok = false;
                } else {
                    for (uint32_t r = 0; r < ind->idx_count; r++) ind->var_ret_idxs[v][r] = rt->args[r];
                }
            }
        }
        pk.ctx_len = 0;
        if (!fam_ok) {
            if (!diag->had_error) {
                diag_error(diag, ast->filename, n->line, "proof_invalid_family",
                           "indexed inductive family declaration is invalid");
            }
            ind->name = 0;
            ind->var_count = 0;
            ind->idx_count = 0;
            continue;
        }
        if (pk.emit_cert) {
            cb_append(&pk.cert, "FAM ");
            cb_append(&pk.cert, strpool_get(ast->sp, ind->name));
            cb_append(&pk.cert, " ");
            cb_append_i128(&pk.cert, ind->univ_level);
            cb_append(&pk.cert, " ");
            cb_append_i128(&pk.cert, ind->idx_count);
            for (uint32_t k = 0; k < ind->idx_count; k++) {
                cb_append(&pk.cert, " ");
                cb_append(&pk.cert, strpool_get(ast->sp, ind->idx_tys[k]));
            }
            cb_append(&pk.cert, " ");
            cb_append_i128(&pk.cert, ind->var_count);
            cb_append(&pk.cert, "\n");
            for (uint32_t v = 0; v < ind->var_count; v++) {
                cb_append(&pk.cert, "  FCTOR ");
                cb_append(&pk.cert, strpool_get(ast->sp, ind->vars[v]));
                cb_append(&pk.cert, " ");
                cb_append_i128(&pk.cert, ind->var_arity[v]);
                cb_append(&pk.cert, "\n");
                for (uint32_t f = 0; f < ind->var_arity[v] && f < 24; f++) {
                    if (ind->var_field_hyps[v][f]) {
                        cb_append(&pk.cert, "    HYP ");
                        cb_append(&pk.cert, strpool_get(ast->sp, ind->var_param_syms[v][f]));
                        cb_append(&pk.cert, " ");
                        emit_pterm_sexpr(&pk, &pk.cert, ind->var_field_hyps[v][f]);
                        cb_append(&pk.cert, "\n");
                    } else {
                        cb_append(&pk.cert, "    PARAM ");
                        cb_append(&pk.cert, strpool_get(ast->sp, ind->var_param_syms[v][f]));
                        cb_append(&pk.cert, " ");
                        cb_append(&pk.cert, strpool_get(ast->sp, ind->var_field_tys[v][f]));
                        cb_append(&pk.cert, "\n");
                    }
                }
                cb_append(&pk.cert, "    RET");
                for (uint32_t r = 0; r < ind->idx_count; r++) {
                    cb_append(&pk.cert, " ");
                    emit_pterm_sexpr(&pk, &pk.cert, ind->var_ret_idxs[v][r]);
                }
                cb_append(&pk.cert, "\n");
            }
        }
    }

    // Pass 3: Check every `proof` and `axiom` in declaration order
    uint32_t declared_proofs = 0;
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = ast->kids[off + i];
        Node *n = &ast->nodes[nd];
        if (n->kind != ND_PROOF) continue;
        declared_proofs++;

        if (!n->sym || strcmp(strpool_get(ast->sp, n->sym), "_") == 0 ||
            pk_is_reserved_type_name(&pk, n->sym) || pk_is_internal_name(&pk, n->sym)) {
            diag_error(diag, ast->filename, n->line, "proof_reserved_name",
                       "theorem or axiom cannot use wildcard '_', a reserved type name, or internal prefix");
            continue;
        }
        if (find_thm(&pk, n->sym) != NULL) {
            char msg[160];
            snprintf(msg, sizeof(msg), "duplicate theorem declaration '%s'",
                     strpool_get(ast->sp, n->sym));
            diag_error(diag, ast->filename, n->line, "proof_dup_theorem", msg);
            continue;
        }
        if (n->flags & FN_FLAG_AXIOM) {
            stats->axioms_count++;
            if (stats->strict) {
                char msg[160];
                snprintf(msg, sizeof(msg), "axiom '%s' forbidden in strict proof mode",
                         strpool_get(ast->sp, n->sym));
                diag_error(diag, ast->filename, n->line, "axiom_forbidden", msg);
            }
        }

        if (pk.thm_count >= pk.thm_cap) {
            pk.thm_cap *= 2;
            pk.thms = (PTheorem *)realloc(pk.thms, pk.thm_cap * sizeof(PTheorem));
        }
        PTheorem *th = &pk.thms[pk.thm_count];
        memset(th, 0, sizeof(*th));
        th->name = n->sym;
        th->node = nd;
        if (n->kids_len > 32) {
            diag_error(diag, ast->filename, n->line, "proof_too_many_params",
                       "proof theorem supports at most 32 parameters");
            continue;
        }
        th->param_count = n->kids_len;

        pk.ctx_len = 0;
        pk.unfolded_len = 0;
        pk.cur_thm_name = n->sym;
        pk.cur_thm_nparams = th->param_count;
        pk.cur_thm_dec_idx = -1;
        bool had_sig_err = diag->had_error;
        bool sig_ok = true;
        for (uint32_t p = 0; p < th->param_count; p++) {
            uint32_t pnd = ast->kids[n->kids_off + p];
            Node *pn = &ast->nodes[pnd];
            if (strcmp(strpool_get(ast->sp, pn->sym), "_") == 0 || pk_is_bad_binder(&pk, pn->sym)) {
                diag_error(diag, ast->filename, pn->line, "proof_ctor_shadow",
                           "proof parameter cannot use wildcard, reserved type, inductive, constructor, or internal name");
                sig_ok = false;
            }
            for (uint32_t prev = 0; prev < p; prev++) {
                if (th->param_syms[prev] == pn->sym) {
                    diag_error(diag, ast->filename, pn->line, "proof_dup_param",
                               "duplicate parameter name in proof signature");
                    sig_ok = false;
                }
            }
            th->param_syms[p] = pn->sym;
            th->param_tys[p] = pn->sym2;
            if (pn->a) {
                th->param_hyps[p] = ast_to_pterm(&pk, pn->a);
                if (!th->param_hyps[p]) sig_ok = false;
            } else if (pn->sym2 && strcmp(strpool_get(ast->sp, pn->sym2), "False") == 0) {
                th->param_hyps[p] = pt_new(&pk.pa, PT_FALSE);
            } else {
                th->param_hyps[p] = NULL;
                if (!pk_is_valid_value_ty(&pk, pn->sym2)) {
                    diag_error(diag, ast->filename, pn->line, "proof_unknown_type",
                               "proof parameter has unknown or invalid value type");
                    sig_ok = false;
                }
            }
            pk.cur_thm_params[p] = pn->sym;
            PCtxEntry *e = &pk.ctx[pk.ctx_len++];
            memset(e, 0, sizeof(*e));
            e->var = pn->sym;
            e->ty = th->param_hyps[p] ? 0 : pn->sym2;
            e->hyp = th->param_hyps[p];
        }
        // Elaborate numeric domains & validate all parameter hypotheses now that all value parameters are in scope
        if (sig_ok) {
            for (uint32_t p = 0; p < th->param_count; p++) {
                if (th->param_hyps[p]) {
                    th->param_hyps[p] = pt_elab_domain(&pk, th->param_hyps[p], 0);
                    pk.ctx[p].hyp = th->param_hyps[p];
                    uint32_t pnd = ast->kids[n->kids_off + p];
                    if (!pk_check_prop(&pk, th->param_hyps[p], ast->nodes[pnd].line)) sig_ok = false;
                }
            }
        }
        th->goal = ast_to_pterm(&pk, n->a);
        if (th->goal) th->goal = pt_elab_domain(&pk, th->goal, 0);
        if (!th->goal) sig_ok = false;
        if (sig_ok && !pk_check_prop(&pk, th->goal, n->line)) sig_ok = false;
        if (!sig_ok) {
            if (!had_sig_err && !diag->had_error) {
                diag_error(diag, ast->filename, n->line, "proof_invalid_sig",
                           "proof signature or goal proposition is invalid");
            }
            continue;
        }

        pk.thm_count++;

        if (n->flags & FN_FLAG_AXIOM) {
            if (pk.emit_cert) {
                cb_append(&pk.cert, "AXIOM ");
                cb_append(&pk.cert, strpool_get(ast->sp, th->name));
                cb_append(&pk.cert, " ");
                cb_append_i128(&pk.cert, th->param_count);
                cb_append(&pk.cert, "\n");
                for (uint32_t p = 0; p < th->param_count; p++) {
                    if (th->param_hyps[p]) {
                        cb_append(&pk.cert, "  HYP ");
                        cb_append(&pk.cert, strpool_get(ast->sp, th->param_syms[p]));
                        cb_append(&pk.cert, " ");
                        emit_pterm_sexpr(&pk, &pk.cert, th->param_hyps[p]);
                        cb_append(&pk.cert, "\n");
                    } else {
                        cb_append(&pk.cert, "  PARAM ");
                        cb_append(&pk.cert, strpool_get(ast->sp, th->param_syms[p]));
                        cb_append(&pk.cert, " ");
                        cb_append(&pk.cert, strpool_get(ast->sp, th->param_tys[p]));
                        cb_append(&pk.cert, "\n");
                    }
                }
                cb_append(&pk.cert, "  GOAL ");
                emit_pterm_sexpr(&pk, &pk.cert, th->goal);
                cb_append(&pk.cert, "\n");
            }
        } else {
            CertBuf pcb = {0};
            bool had_err_before = diag->had_error;
            if (check_proof(&pk, n->b, th->goal, pk.emit_cert ? &pcb : NULL)) {
                stats->theorems_checked++;
                if (pk.emit_cert) {
                    cb_append(&pk.cert, "THM ");
                    cb_append(&pk.cert, strpool_get(ast->sp, th->name));
                    cb_append(&pk.cert, " ");
                    cb_append_i128(&pk.cert, th->param_count);
                    cb_append(&pk.cert, "\n");
                    for (uint32_t p = 0; p < th->param_count; p++) {
                        if (th->param_hyps[p]) {
                            cb_append(&pk.cert, "  HYP ");
                            cb_append(&pk.cert, strpool_get(ast->sp, th->param_syms[p]));
                            cb_append(&pk.cert, " ");
                            emit_pterm_sexpr(&pk, &pk.cert, th->param_hyps[p]);
                            cb_append(&pk.cert, "\n");
                        } else {
                            cb_append(&pk.cert, "  PARAM ");
                            cb_append(&pk.cert, strpool_get(ast->sp, th->param_syms[p]));
                            cb_append(&pk.cert, " ");
                            cb_append(&pk.cert, strpool_get(ast->sp, th->param_tys[p]));
                            cb_append(&pk.cert, "\n");
                        }
                    }
                    cb_append(&pk.cert, "  GOAL ");
                    emit_pterm_sexpr(&pk, &pk.cert, th->goal);
                    cb_append(&pk.cert, "\n  PROOF ");
                    cb_append(&pk.cert, pcb.data ? pcb.data : "(NONE)");
                    cb_append(&pk.cert, "\n");
                }
            } else {
                // Failed theorem MUST NOT remain available to subsequent proofs!
                pk.thm_count--;
                if (!had_err_before && !diag->had_error) {
                    diag_error(diag, ast->filename, n->line, "proof_failed",
                               "proof failed to establish target proposition");
                }
            }
            free(pcb.data);
        }
    }

    if (!diag->had_error && (stats->theorems_checked + stats->axioms_count < declared_proofs)) {
        diag_error(diag, ast->filename, 1, "proof_incomplete",
                   "one or more declared proofs were not verified");
    }

    if (pk.emit_cert && !diag->had_error) {
        cb_append(&pk.cert, "END\n");
        FILE *fp = fopen(stats->emit_cert_path, "wb");
        if (fp) {
            fwrite(pk.cert.data, 1, pk.cert.len, fp);
            fclose(fp);
        } else {
            diag_error(diag, ast->filename, 1, "cert_io", "failed to write proof certificate file");
        }
    }

    free(pk.tfn_nd_ty);
    free(pk.tfn_nd_dom);
    free(pk.cert.data);
    free(pk.inds);
    free(pk.fns);
    free(pk.thms);
    parena_free(&pk.pa);
    return !diag->had_error;
}
