#ifndef RAMA_PROOF_BV_H
#define RAMA_PROOF_BV_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// =============================================================================
// Bit-Exact 64-Bit Signed Two's-Complement Bitvector Solver (`bv_decide`)
//   - Tseitin bit-blasting of 64-bit `+`, `-`, const `*`, `&`, `|`, `^`,
//     const `<<`, const logical `>>`, signed `<`, signed `<=`, `==`
//   - CDCL SAT solver with 1-UIP conflict clause learning & counterexample model
//   - Independent 35-line RUP (Reverse Unit Propagation) certificate verifier:
//     zero trust in the CDCL solver!
// =============================================================================

#define BV_MAX_VARS     16384
#define BV_MAX_CLAUSES  65536
#define BV_MAX_LITS     262144
#define BV_MAX_RUP      8192
#define BV_MAX_CONFL    40000

typedef struct {
    int32_t off;
    int32_t len;
} SatClause;

typedef struct {
    int32_t n_vars; // 1-based; var 1 is constant TRUE
    SatClause *clauses;
    int32_t n_clauses;
    int32_t cap_clauses;
    int32_t n_orig_clauses;
    int32_t *lits;
    int32_t n_lits;
    int32_t cap_lits;
    // RUP proof trace (clause indices of learned clauses in order, plus empty clause)
    int32_t *rup_off;
    int32_t *rup_len;
    int32_t *rup_lits;
    int32_t n_rup;
    int32_t cap_rup;
    int32_t n_rup_lits;
    int32_t cap_rup_lits;
    // Satisfying model (1 = true, -1 = false) on SAT
    int8_t *model;
    bool oom;
} SatCnf;

static void sat_init(SatCnf *s) {
    memset(s, 0, sizeof(*s));
    s->cap_clauses = 4096;
    s->clauses = (SatClause *)malloc((size_t)s->cap_clauses * sizeof(SatClause));
    s->cap_lits = 16384;
    s->lits = (int32_t *)malloc((size_t)s->cap_lits * sizeof(int32_t));
    s->cap_rup = 1024;
    s->rup_off = (int32_t *)malloc((size_t)s->cap_rup * sizeof(int32_t));
    s->rup_len = (int32_t *)malloc((size_t)s->cap_rup * sizeof(int32_t));
    s->cap_rup_lits = 4096;
    s->rup_lits = (int32_t *)malloc((size_t)s->cap_rup_lits * sizeof(int32_t));
    s->n_vars = 1; // var 1 = TRUE
    // Add unit clause [+1]
    s->clauses[0] = (SatClause){ 0, 1 };
    s->lits[0] = 1;
    s->n_clauses = 1;
    s->n_lits = 1;
}

static void sat_free(SatCnf *s) {
    free(s->clauses);
    free(s->lits);
    free(s->rup_off);
    free(s->rup_len);
    free(s->rup_lits);
    free(s->model);
    memset(s, 0, sizeof(*s));
}

static int32_t sat_new_var(SatCnf *s) {
    if (s->n_vars + 1 >= BV_MAX_VARS) { s->oom = true; return 1; }
    return ++s->n_vars;
}

static void sat_add_clause_arr(SatCnf *s, const int32_t *ls, int32_t len) {
    if (s->oom) return;
    if (s->n_clauses >= BV_MAX_CLAUSES || s->n_lits + len >= BV_MAX_LITS) { s->oom = true; return; }
    if (s->n_clauses >= s->cap_clauses) {
        s->cap_clauses *= 2;
        s->clauses = (SatClause *)realloc(s->clauses, (size_t)s->cap_clauses * sizeof(SatClause));
    }
    if (s->n_lits + len > s->cap_lits) {
        while (s->n_lits + len > s->cap_lits) s->cap_lits *= 2;
        s->lits = (int32_t *)realloc(s->lits, (size_t)s->cap_lits * sizeof(int32_t));
    }
    s->clauses[s->n_clauses++] = (SatClause){ s->n_lits, len };
    for (int32_t i = 0; i < len; i++) s->lits[s->n_lits++] = ls[i];
}

static void sat_add1(SatCnf *s, int32_t a) { int32_t c[1] = { a }; sat_add_clause_arr(s, c, 1); }
static void sat_add2(SatCnf *s, int32_t a, int32_t b) { int32_t c[2] = { a, b }; sat_add_clause_arr(s, c, 2); }
static void sat_add3(SatCnf *s, int32_t a, int32_t b, int32_t d) { int32_t c[3] = { a, b, d }; sat_add_clause_arr(s, c, 3); }

static void sat_record_rup(SatCnf *s, const int32_t *ls, int32_t len) {
    if (s->oom || s->n_rup >= BV_MAX_RUP) { s->oom = true; return; }
    if (s->n_rup >= s->cap_rup) {
        s->cap_rup *= 2;
        s->rup_off = (int32_t *)realloc(s->rup_off, (size_t)s->cap_rup * sizeof(int32_t));
        s->rup_len = (int32_t *)realloc(s->rup_len, (size_t)s->cap_rup * sizeof(int32_t));
    }
    if (s->n_rup_lits + len > s->cap_rup_lits) {
        while (s->n_rup_lits + len > s->cap_rup_lits) s->cap_rup_lits *= 2;
        s->rup_lits = (int32_t *)realloc(s->rup_lits, (size_t)s->cap_rup_lits * sizeof(int32_t));
    }
    s->rup_off[s->n_rup] = s->n_rup_lits;
    s->rup_len[s->n_rup] = len;
    s->n_rup++;
    for (int32_t i = 0; i < len; i++) s->rup_lits[s->n_rup_lits++] = ls[i];
}

// --- Tseitin Gate Builders (lit 1 = TRUE, lit -1 = FALSE) ---

static int32_t sat_and(SatCnf *s, int32_t a, int32_t b) {
    if (a == -1 || b == -1) return -1;
    if (a == 1) return b;
    if (b == 1) return a;
    if (a == b) return a;
    if (a == -b) return -1;
    int32_t z = sat_new_var(s);
    sat_add2(s, -z, a);
    sat_add2(s, -z, b);
    sat_add3(s, z, -a, -b);
    return z;
}

static int32_t sat_or(SatCnf *s, int32_t a, int32_t b) {
    return -sat_and(s, -a, -b);
}

static int32_t sat_xor(SatCnf *s, int32_t a, int32_t b) {
    if (a == -1) return b;
    if (b == -1) return a;
    if (a == 1) return -b;
    if (b == 1) return -a;
    if (a == b) return -1;
    if (a == -b) return 1;
    int32_t z = sat_new_var(s);
    sat_add3(s, -z, a, b);
    sat_add3(s, -z, -a, -b);
    sat_add3(s, z, -a, b);
    sat_add3(s, z, a, -b);
    return z;
}

static int32_t sat_eq(SatCnf *s, int32_t a, int32_t b) {
    return -sat_xor(s, a, b);
}

static void bv_const64(int64_t v, int32_t out[64]) {
    uint64_t u = (uint64_t)v;
    for (int i = 0; i < 64; i++) out[i] = ((u >> i) & 1ULL) ? 1 : -1;
}

static void bv_add64(SatCnf *s, const int32_t a[64], const int32_t b[64], int32_t cin, int32_t out[64]) {
    int32_t c = cin;
    for (int i = 0; i < 64; i++) {
        int32_t x = sat_xor(s, a[i], b[i]);
        out[i] = sat_xor(s, x, c);
        if (i < 63) {
            int32_t ab = sat_and(s, a[i], b[i]);
            int32_t xc = sat_and(s, x, c);
            c = sat_or(s, ab, xc);
        }
    }
}

static void bv_sub64(SatCnf *s, const int32_t a[64], const int32_t b[64], int32_t out[64]) {
    int32_t nb[64];
    for (int i = 0; i < 64; i++) nb[i] = -b[i];
    bv_add64(s, a, nb, 1, out);
}

static void bv_shl_const64(const int32_t a[64], int64_t k, int32_t out[64]) {
    int sh = (int)((uint64_t)k & 63ULL);
    for (int i = 0; i < 64; i++) out[i] = (i < sh) ? -1 : a[i - sh];
}

static void bv_shr_const64(const int32_t a[64], int64_t k, int32_t out[64]) {
    int sh = (int)((uint64_t)k & 63ULL);
    for (int i = 0; i < 64; i++) out[i] = (i + sh < 64) ? a[i + sh] : -1;
}

static void bv_mul_const64(SatCnf *s, const int32_t a[64], int64_t k, int32_t out[64]) {
    uint64_t u = (uint64_t)k;
    int32_t acc[64];
    bv_const64(0, acc);
    for (int i = 0; i < 64; i++) {
        if ((u >> i) & 1ULL) {
            int32_t shifted[64], next[64];
            bv_shl_const64(a, i, shifted);
            bv_add64(s, acc, shifted, -1, next);
            memcpy(acc, next, sizeof(acc));
        }
    }
    memcpy(out, acc, sizeof(acc));
}

static int32_t bv_eq64(SatCnf *s, const int32_t a[64], const int32_t b[64]) {
    int32_t cur = 1;
    for (int i = 0; i < 64; i++) {
        int32_t e = sat_eq(s, a[i], b[i]);
        cur = sat_and(s, cur, e);
    }
    return cur;
}

static int32_t bv_slt64(SatCnf *s, const int32_t a[64], const int32_t b[64]) {
    int32_t lt = -1;
    for (int i = 0; i < 64; i++) {
        int32_t ai = (i == 63) ? -a[63] : a[i];
        int32_t bi = (i == 63) ? -b[63] : b[i];
        int32_t strict = sat_and(s, -ai, bi);
        int32_t eqb = sat_eq(s, ai, bi);
        int32_t eq_lt = sat_and(s, eqb, lt);
        lt = sat_or(s, strict, eq_lt);
    }
    return lt;
}

static int32_t bv_sle64(SatCnf *s, const int32_t a[64], const int32_t b[64]) {
    return -bv_slt64(s, b, a);
}

// =============================================================================
// Independent Minimal RUP Certificate Verifier (~40 lines, zero solver trust!)
// =============================================================================
static bool bv_verify_rup(const SatCnf *s) {
    if (s->oom || s->n_rup <= 0) return false;
    int nv = s->n_vars;
    int8_t *val = (int8_t *)calloc((size_t)(nv + 1), sizeof(int8_t));
    int32_t *trail = (int32_t *)malloc((size_t)(nv + 1) * sizeof(int32_t));
    if (!val || !trail) { free(val); free(trail); return false; }

    // Build combined clause table: orig [0..n_orig-1] + checked RUP clauses
    int32_t max_c = s->n_orig_clauses + s->n_rup;
    const int32_t **cptr = (const int32_t **)malloc((size_t)max_c * sizeof(const int32_t *));
    int32_t *clen = (int32_t *)malloc((size_t)max_c * sizeof(int32_t));
    int32_t nc = 0;
    for (int32_t i = 0; i < s->n_orig_clauses; i++) {
        cptr[nc] = s->lits + s->clauses[i].off;
        clen[nc] = s->clauses[i].len;
        nc++;
    }

    bool ok = false;
    for (int32_t r = 0; r < s->n_rup; r++) {
        int32_t rlen = s->rup_len[r];
        const int32_t *rl = s->rup_lits + s->rup_off[r];
        int32_t tsz = 0;
        bool conflict = false;
        // Negate every literal in the candidate RUP clause
        for (int32_t k = 0; k < rlen; k++) {
            int32_t lit = -rl[k];
            int32_t v = lit > 0 ? lit : -lit;
            int8_t sgn = lit > 0 ? 1 : -1;
            if (v <= 0 || v > nv) { conflict = false; goto done; }
            if (val[v] == -sgn) { conflict = true; break; }
            if (val[v] == 0) { val[v] = sgn; trail[tsz++] = v; }
        }
        // Pure unit propagation until fixpoint or conflict
        bool changed = !conflict;
        while (changed && !conflict) {
            changed = false;
            for (int32_t ci = 0; ci < nc; ci++) {
                int32_t u_lit = 0, u_cnt = 0;
                bool sat = false;
                for (int32_t j = 0; j < clen[ci]; j++) {
                    int32_t lit = cptr[ci][j];
                    int32_t v = lit > 0 ? lit : -lit;
                    int8_t sgn = lit > 0 ? 1 : -1;
                    if (val[v] == sgn) { sat = true; break; }
                    if (val[v] == 0) { u_lit = lit; u_cnt++; }
                }
                if (sat) continue;
                if (u_cnt == 0) { conflict = true; break; }
                if (u_cnt == 1) {
                    int32_t v = u_lit > 0 ? u_lit : -u_lit;
                    val[v] = u_lit > 0 ? 1 : -1;
                    trail[tsz++] = v;
                    changed = true;
                }
            }
        }
        for (int32_t t = 0; t < tsz; t++) val[trail[t]] = 0;
        if (!conflict) goto done;
        if (rlen == 0) { ok = true; break; }
        cptr[nc] = rl;
        clen[nc] = rlen;
        nc++;
    }
done:
    free(cptr);
    free(clen);
    free(val);
    free(trail);
    return ok;
}

// =============================================================================
// CDCL SAT Solver (2-Watched-Literals + 1-UIP Conflict Learning + RUP Emission)
// Returns: 1 = UNSAT (verified via RUP!), 0 = SAT (model populated), -1 = unknown/limit
// =============================================================================
typedef struct {
    int32_t *data;
    int32_t len;
    int32_t cap;
} IntVec;

static void iv_push(IntVec *v, int32_t x) {
    if (v->len >= v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int32_t *)realloc(v->data, (size_t)v->cap * sizeof(int32_t));
    }
    v->data[v->len++] = x;
}

static inline int32_t lit_idx(int32_t lit) {
    return (lit > 0) ? (lit * 2) : ((-lit) * 2 + 1);
}

static int32_t bv_luby(int32_t i) {
    int32_t size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        if (i >= size) i -= size;
    }
    return 1 << seq;
}

static int bv_cdcl_solve(SatCnf *s) {
    if (s->oom) return -1;
    s->n_orig_clauses = s->n_clauses;
    int32_t nv = s->n_vars;
    int32_t n_wl = (nv + 1) * 2;
    IntVec *watches = (IntVec *)calloc((size_t)n_wl, sizeof(IntVec));
    int8_t *val = (int8_t *)calloc((size_t)(nv + 1), sizeof(int8_t));
    int8_t *phase = (int8_t *)calloc((size_t)(nv + 1), sizeof(int8_t));
    int32_t *level = (int32_t *)calloc((size_t)(nv + 1), sizeof(int32_t));
    int32_t *reason = (int32_t *)malloc((size_t)(nv + 1) * sizeof(int32_t));
    int32_t *trail = (int32_t *)malloc((size_t)(nv + 1) * sizeof(int32_t));
    int32_t *trail_lim = (int32_t *)malloc((size_t)(nv + 2) * sizeof(int32_t));
    double *activity = (double *)calloc((size_t)(nv + 1), sizeof(double));
    uint8_t *seen = (uint8_t *)calloc((size_t)(nv + 1), sizeof(uint8_t));
    int32_t *learnt = (int32_t *)malloc((size_t)(nv + 2) * sizeof(int32_t));
    for (int32_t i = 0; i <= nv; i++) reason[i] = -1;

    double act_inc = 1.0;
    int32_t trail_sz = 0, qhead = 0, dlevel = 0;
    int result = -1;

    // Initialize watches & enqueue unit clauses
    for (int32_t ci = 0; ci < s->n_clauses; ci++) {
        int32_t len = s->clauses[ci].len;
        int32_t *ls = s->lits + s->clauses[ci].off;
        if (len == 0) {
            sat_record_rup(s, NULL, 0);
            result = 1;
            goto cleanup;
        }
        if (len == 1) {
            int32_t lit = ls[0];
            int32_t v = lit > 0 ? lit : -lit;
            int8_t sgn = lit > 0 ? 1 : -1;
            if (val[v] == -sgn) {
                sat_record_rup(s, NULL, 0);
                result = 1;
                goto cleanup;
            }
            if (val[v] == 0) {
                val[v] = sgn; level[v] = 0; reason[v] = ci; trail[trail_sz++] = lit;
            }
        } else {
            iv_push(&watches[lit_idx(-ls[0])], ci);
            iv_push(&watches[lit_idx(-ls[1])], ci);
        }
    }

    int32_t conflicts = 0;
    int32_t restart_idx = 0;
    int32_t next_restart = 32;
    for (;;) {
        // Unit propagation (2-watched literals)
        int32_t confl = -1;
        while (qhead < trail_sz && confl < 0) {
            int32_t p = trail[qhead++];
            IntVec *ws = &watches[lit_idx(p)];
            int32_t w = 0;
            for (int32_t i = 0; i < ws->len; i++) {
                int32_t ci = ws->data[i];
                int32_t *ls = s->lits + s->clauses[ci].off;
                int32_t len = s->clauses[ci].len;
                int32_t false_lit = -p;
                if (ls[0] == false_lit) { ls[0] = ls[1]; ls[1] = false_lit; }
                int32_t first = ls[0];
                int32_t fv = first > 0 ? first : -first;
                if (val[fv] == (first > 0 ? 1 : -1)) {
                    ws->data[w++] = ci;
                    continue;
                }
                bool found = false;
                for (int32_t k = 2; k < len; k++) {
                    int32_t lk = ls[k];
                    int32_t kv = lk > 0 ? lk : -lk;
                    if (val[kv] != (lk > 0 ? -1 : 1)) {
                        ls[1] = lk; ls[k] = false_lit;
                        iv_push(&watches[lit_idx(-lk)], ci);
                        found = true;
                        break;
                    }
                }
                if (found) continue;
                ws->data[w++] = ci;
                if (val[fv] == (first > 0 ? -1 : 1)) {
                    confl = ci;
                    for (int32_t j = i + 1; j < ws->len; j++) ws->data[w++] = ws->data[j];
                    break;
                } else {
                    val[fv] = first > 0 ? 1 : -1;
                    level[fv] = dlevel;
                    reason[fv] = ci;
                    trail[trail_sz++] = first;
                }
            }
            ws->len = w;
        }

        if (confl >= 0) {
            conflicts++;
            if (conflicts > BV_MAX_CONFL) { result = -1; goto cleanup; }
            if (dlevel == 0) {
                sat_record_rup(s, NULL, 0);
                result = 1;
                goto cleanup;
            }
            // 1-UIP conflict analysis
            int32_t l_len = 1; // slot 0 reserved for asserting UIP literal
            int32_t path_c = 0;
            int32_t p_lit = 0;
            int32_t idx = trail_sz - 1;
            int32_t cur_c = confl;
            do {
                int32_t *ls = s->lits + s->clauses[cur_c].off;
                int32_t len = s->clauses[cur_c].len;
                int32_t start = (p_lit == 0) ? 0 : 1;
                for (int32_t j = start; j < len; j++) {
                    int32_t q = ls[j];
                    int32_t qv = q > 0 ? q : -q;
                    if (!seen[qv] && level[qv] > 0) {
                        seen[qv] = 1;
                        activity[qv] += act_inc;
                        if (activity[qv] > 1e100) {
                            for (int32_t av = 1; av <= nv; av++) activity[av] *= 1e-100;
                            act_inc *= 1e-100;
                        }
                        if (level[qv] == dlevel) path_c++;
                        else learnt[l_len++] = q;
                    }
                }
                while (!seen[trail[idx] > 0 ? trail[idx] : -trail[idx]]) idx--;
                p_lit = trail[idx--];
                int32_t pv = p_lit > 0 ? p_lit : -p_lit;
                seen[pv] = 0;
                path_c--;
                cur_c = reason[pv];
            } while (path_c > 0);
            learnt[0] = -p_lit;
            for (int32_t j = 1; j < l_len; j++) {
                int32_t qv = learnt[j] > 0 ? learnt[j] : -learnt[j];
                seen[qv] = 0;
            }

            // Compute backtrack level & place highest-level literal at learnt[1]
            int32_t bt_lvl = 0;
            if (l_len > 1) {
                int32_t max_i = 1;
                for (int32_t j = 1; j < l_len; j++) {
                    int32_t qv = learnt[j] > 0 ? learnt[j] : -learnt[j];
                    if (level[qv] > bt_lvl) { bt_lvl = level[qv]; max_i = j; }
                }
                int32_t tmp = learnt[1]; learnt[1] = learnt[max_i]; learnt[max_i] = tmp;
            }

            // Backtrack to bt_lvl (with phase saving)
            while (trail_sz > trail_lim[bt_lvl]) {
                int32_t tl = trail[--trail_sz];
                int32_t tv = tl > 0 ? tl : -tl;
                phase[tv] = val[tv];
                val[tv] = 0; reason[tv] = -1;
            }
            dlevel = bt_lvl;
            qhead = trail_sz;
            act_inc *= 1.0526315789473684; // 1 / 0.95 VSIDS decay

            // Record learned clause in RUP trace & clause DB
            sat_record_rup(s, learnt, l_len);
            if (s->oom) { result = -1; goto cleanup; }
            int32_t new_ci = s->n_clauses;
            sat_add_clause_arr(s, learnt, l_len);
            if (s->oom) { result = -1; goto cleanup; }
            if (l_len > 1) {
                int32_t *nls = s->lits + s->clauses[new_ci].off;
                iv_push(&watches[lit_idx(-nls[0])], new_ci);
                iv_push(&watches[lit_idx(-nls[1])], new_ci);
            }
            int32_t u = learnt[0];
            int32_t uv = u > 0 ? u : -u;
            val[uv] = u > 0 ? 1 : -1;
            level[uv] = dlevel;
            reason[uv] = new_ci;
            trail[trail_sz++] = u;
        } else {
            if (dlevel > 0 && conflicts >= next_restart) {
                while (trail_sz > trail_lim[0]) {
                    int32_t tl = trail[--trail_sz];
                    int32_t tv = tl > 0 ? tl : -tl;
                    phase[tv] = val[tv];
                    val[tv] = 0; reason[tv] = -1;
                }
                dlevel = 0;
                qhead = trail_sz;
                restart_idx++;
                next_restart = conflicts + 32 * bv_luby(restart_idx);
            }
            // Pick unassigned variable with highest VSIDS activity
            int32_t pick = -1;
            double best_act = -1.0;
            for (int32_t v = 1; v <= nv; v++) {
                if (val[v] == 0) {
                    if (pick < 0 || activity[v] > best_act) {
                        pick = v;
                        best_act = activity[v];
                    }
                }
            }
            if (pick < 0) {
                // SAT! Save model
                s->model = (int8_t *)malloc((size_t)(nv + 1) * sizeof(int8_t));
                memcpy(s->model, val, (size_t)(nv + 1) * sizeof(int8_t));
                result = 0;
                goto cleanup;
            }
            trail_lim[dlevel] = trail_sz;
            dlevel++;
            int8_t pol = phase[pick] ? phase[pick] : -1;
            val[pick] = pol;
            level[pick] = dlevel;
            reason[pick] = -1;
            trail[trail_sz++] = (pol > 0) ? pick : -pick;
        }
    }

cleanup:
    for (int32_t i = 0; i < n_wl; i++) free(watches[i].data);
    free(watches);
    free(val);
    free(phase);
    free(level);
    free(reason);
    free(trail);
    free(trail_lim);
    free(activity);
    free(seen);
    free(learnt);
    if (result == 1) {
        // Zero-trust verification: accept UNSAT ONLY if independent RUP verifier confirms!
        if (!bv_verify_rup(s)) return -1;
    }
    return result;
}

#endif // RAMA_PROOF_BV_H
