#ifndef RAMA_PROOF_LIA_H
#define RAMA_PROOF_LIA_H

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

// =============================================================================
// General Linear Integer Arithmetic (LIA) Solver & Checkable Farkas/Cut Kernel
// Algorithm: Fourier-Motzkin elimination + exact GCD integer cutting planes
//            (Omega Test) over overflow-checked 128-bit integers.
// Soundness: Every UNSAT result produces a compact derivation DAG of
//            (OM_COMB: positive linear combination, OM_DIV: exact GCD floor cut)
//            verified from scratch by `lia_verify_cert()` before acceptance.
// =============================================================================

#define LIA_MAX_VARS 48
#define LIA_MAX_ROWS 640
#define LIA_MAX_CERT 256

typedef enum {
    OM_COMB = 1, // row = sa * row[a] + sb * row[b], sa > 0, sb > 0
    OM_DIV  = 2, // row = floor(row[a] / g), g > 1, g | coeff[k] for all k
} OmegaStepKind;

typedef struct {
    uint8_t kind;
    int32_t a;
    int32_t b;
    __int128 sa; // scale for a (or divisor g for OM_DIV)
    __int128 sb; // scale for b
} OmegaStep;

typedef struct {
    __int128 c[LIA_MAX_VARS];
    __int128 rhs; // represents sum_k c[k] * x_k <= rhs
} LiaRow;

typedef struct {
    int32_t n_init;
    int32_t n_vars;
    int32_t n_steps;
    int32_t contra_row; // row index in [0 .. n_init + n_steps - 1]
    OmegaStep steps[LIA_MAX_CERT];
} OmegaCert;

static inline __int128 lia_i128_abs(__int128 v) {
    return v < 0 ? -v : v;
}

static inline bool lia_i128_is_min(__int128 v) {
    const __int128 I128_MIN = -((__int128)1 << 126) - ((__int128)1 << 126);
    return v == I128_MIN;
}

static __int128 lia_i128_gcd(__int128 a, __int128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        __int128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static __int128 lia_i128_floor_div(__int128 a, __int128 g) {
    __int128 q = a / g;
    __int128 r = a % g;
    if (r < 0) q -= 1;
    return q;
}

static bool lia_row_is_zero(const LiaRow *r, int nvars) {
    for (int k = 0; k < nvars; k++) {
        if (r->c[k] != 0) return false;
    }
    return true;
}

static __int128 lia_row_gcd(const LiaRow *r, int nvars) {
    __int128 g = 0;
    for (int k = 0; k < nvars; k++) {
        if (r->c[k] == 0) continue;
        if (lia_i128_is_min(r->c[k])) return 1;
        __int128 av = lia_i128_abs(r->c[k]);
        g = (g == 0) ? av : lia_i128_gcd(g, av);
        if (g == 1) return 1;
    }
    return g;
}

static bool lia_row_comb(const LiaRow *ra, __int128 sa, const LiaRow *rb, __int128 sb,
                         int nvars, LiaRow *out) {
    if (sa <= 0 || sb <= 0) return false;
    memset(out, 0, sizeof(*out));
    for (int k = 0; k < nvars; k++) {
        __int128 p1 = 0, p2 = 0, sum = 0;
        if (__builtin_mul_overflow(ra->c[k], sa, &p1)) return false;
        if (__builtin_mul_overflow(rb->c[k], sb, &p2)) return false;
        if (__builtin_add_overflow(p1, p2, &sum)) return false;
        out->c[k] = sum;
    }
    __int128 r1 = 0, r2 = 0, rsum = 0;
    if (__builtin_mul_overflow(ra->rhs, sa, &r1)) return false;
    if (__builtin_mul_overflow(rb->rhs, sb, &r2)) return false;
    if (__builtin_add_overflow(r1, r2, &rsum)) return false;
    out->rhs = rsum;
    return true;
}

static bool lia_row_div(const LiaRow *ra, __int128 g, int nvars, LiaRow *out) {
    if (g <= 1) return false;
    memset(out, 0, sizeof(*out));
    for (int k = 0; k < nvars; k++) {
        if (ra->c[k] % g != 0) return false;
        out->c[k] = ra->c[k] / g;
    }
    out->rhs = lia_i128_floor_div(ra->rhs, g);
    return true;
}

// =============================================================================
// Minimal Zero-Trust Kernel Verifier for OmegaCert (~35 lines)
// =============================================================================
static bool lia_verify_cert(const LiaRow *init_rows, int n_init, int n_vars, const OmegaCert *cert) {
    if (!cert || n_init < 0 || n_vars < 0 || n_vars > LIA_MAX_VARS) return false;
    if (cert->n_init != n_init || cert->n_vars != n_vars) return false;
    if (cert->n_steps < 0 || cert->n_steps > LIA_MAX_CERT) return false;
    int total = n_init + cert->n_steps;
    if (total <= 0 || total > LIA_MAX_ROWS) return false;
    if (cert->contra_row < 0 || cert->contra_row >= total) return false;

    LiaRow rows[LIA_MAX_ROWS];
    for (int i = 0; i < n_init; i++) rows[i] = init_rows[i];

    for (int s = 0; s < cert->n_steps; s++) {
        const OmegaStep *st = &cert->steps[s];
        int cur = n_init + s;
        if (st->kind == OM_COMB) {
            if (st->a < 0 || st->a >= cur || st->b < 0 || st->b >= cur) return false;
            if (!lia_row_comb(&rows[st->a], st->sa, &rows[st->b], st->sb, n_vars, &rows[cur])) return false;
        } else if (st->kind == OM_DIV) {
            if (st->a < 0 || st->a >= cur) return false;
            if (!lia_row_div(&rows[st->a], st->sa, n_vars, &rows[cur])) return false;
        } else {
            return false;
        }
    }
    const LiaRow *fin = &rows[cert->contra_row];
    return lia_row_is_zero(fin, n_vars) && fin->rhs < 0;
}

static bool lia_extract_and_verify(const LiaRow *init_rows, int n_init, int n_vars,
                                   const OmegaStep *all_steps, int n_all_steps,
                                   int contra_id, OmegaCert *out_cert) {
    int total = n_init + n_all_steps;
    if (contra_id < 0 || contra_id >= total) return false;

    bool used[LIA_MAX_ROWS];
    memset(used, 0, sizeof(used));
    used[contra_id] = true;
    for (int r = contra_id; r >= n_init; r--) {
        if (!used[r]) continue;
        const OmegaStep *st = &all_steps[r - n_init];
        if (st->a >= 0 && st->a < r) used[st->a] = true;
        if (st->kind == OM_COMB && st->b >= 0 && st->b < r) used[st->b] = true;
    }

    int remap[LIA_MAX_ROWS];
    for (int i = 0; i < n_init; i++) remap[i] = i;
    OmegaCert cert;
    memset(&cert, 0, sizeof(cert));
    cert.n_init = n_init;
    cert.n_vars = n_vars;
    for (int r = n_init; r <= contra_id; r++) {
        if (!used[r]) continue;
        if (cert.n_steps >= LIA_MAX_CERT) return false;
        OmegaStep st = all_steps[r - n_init];
        st.a = remap[st.a];
        if (st.kind == OM_COMB) st.b = remap[st.b];
        remap[r] = n_init + cert.n_steps;
        cert.steps[cert.n_steps++] = st;
    }
    cert.contra_row = remap[contra_id];
    if (!lia_verify_cert(init_rows, n_init, n_vars, &cert)) return false;
    if (out_cert) *out_cert = cert;
    return true;
}

static bool lia_same_coeffs(const LiaRow *a, const LiaRow *b, int nvars) {
    for (int k = 0; k < nvars; k++) if (a->c[k] != b->c[k]) return false;
    return true;
}

static bool lia_opp_coeffs(const LiaRow *a, const LiaRow *b, int nvars) {
    for (int k = 0; k < nvars; k++) {
        __int128 s = 0;
        if (__builtin_add_overflow(a->c[k], b->c[k], &s) || s != 0) return false;
    }
    return true;
}

static bool lia_solve_unsat(const LiaRow *init_rows, int n_init, int n_vars, OmegaCert *out_cert) {
    if (n_init <= 0 || n_init > LIA_MAX_ROWS || n_vars < 0 || n_vars > LIA_MAX_VARS) return false;

    LiaRow rows[LIA_MAX_ROWS];
    bool active[LIA_MAX_ROWS];
    OmegaStep steps[LIA_MAX_ROWS];
    int n_rows = n_init;
    int n_steps = 0;

    for (int i = 0; i < n_init; i++) {
        rows[i] = init_rows[i];
        active[i] = true;
        if (lia_row_is_zero(&rows[i], n_vars)) {
            if (rows[i].rhs < 0) {
                return lia_extract_and_verify(init_rows, n_init, n_vars, steps, n_steps, i, out_cert);
            }
            active[i] = false;
        }
    }

    for (int i = 0; i < n_init; i++) {
        if (!active[i]) continue;
        __int128 g = lia_row_gcd(&rows[i], n_vars);
        int cur = i;
        if (g > 1 && n_rows < LIA_MAX_ROWS) {
            LiaRow nr;
            if (lia_row_div(&rows[i], g, n_vars, &nr)) {
                steps[n_steps++] = (OmegaStep){ OM_DIV, i, -1, g, 0 };
                rows[n_rows] = nr;
                active[i] = false;
                active[n_rows] = true;
                cur = n_rows++;
            }
        }
        for (int j = 0; j < n_rows; j++) {
            if (j == cur || !active[j]) continue;
            if (lia_opp_coeffs(&rows[cur], &rows[j], n_vars)) {
                __int128 rsum = 0;
                if (!__builtin_add_overflow(rows[cur].rhs, rows[j].rhs, &rsum) && rsum < 0) {
                    if (n_rows < LIA_MAX_ROWS) {
                        LiaRow fin;
                        if (lia_row_comb(&rows[cur], 1, &rows[j], 1, n_vars, &fin)) {
                            steps[n_steps++] = (OmegaStep){ OM_COMB, cur, j, 1, 1 };
                            rows[n_rows] = fin;
                            int cid = n_rows++;
                            return lia_extract_and_verify(init_rows, n_init, n_vars, steps, n_steps, cid, out_cert);
                        }
                    }
                }
            }
        }
    }

    for (int i = 0; i < n_rows; i++) {
        if (!active[i]) continue;
        for (int j = i + 1; j < n_rows; j++) {
            if (!active[j]) continue;
            if (lia_same_coeffs(&rows[i], &rows[j], n_vars)) {
                if (rows[i].rhs <= rows[j].rhs) active[j] = false;
                else { active[i] = false; break; }
            }
        }
    }

    bool eliminated[LIA_MAX_VARS];
    memset(eliminated, 0, sizeof(eliminated));

    for (int round = 0; round < n_vars; round++) {
        bool dropped_any = true;
        while (dropped_any) {
            dropped_any = false;
            for (int v = 0; v < n_vars; v++) {
                if (eliminated[v]) continue;
                int pc = 0, nc = 0;
                for (int r = 0; r < n_rows; r++) {
                    if (!active[r]) continue;
                    if (rows[r].c[v] > 0) pc++;
                    else if (rows[r].c[v] < 0) nc++;
                }
                if (pc == 0 && nc == 0) {
                    eliminated[v] = true;
                } else if (pc == 0 || nc == 0) {
                    for (int r = 0; r < n_rows; r++) {
                        if (active[r] && rows[r].c[v] != 0) active[r] = false;
                    }
                    eliminated[v] = true;
                    dropped_any = true;
                }
            }
        }

        int best_v = -1;
        int best_score = 1000000000;
        for (int v = 0; v < n_vars; v++) {
            if (eliminated[v]) continue;
            int pc = 0, nc = 0;
            bool unit = true;
            for (int r = 0; r < n_rows; r++) {
                if (!active[r]) continue;
                if (rows[r].c[v] > 0) { pc++; if (rows[r].c[v] != 1) unit = false; }
                else if (rows[r].c[v] < 0) { nc++; if (rows[r].c[v] != -1) unit = false; }
            }
            if (pc > 0 && nc > 0) {
                int score = pc * nc - (unit ? 1000 : 0);
                if (score < best_score) {
                    best_score = score;
                    best_v = v;
                }
            }
        }
        if (best_v < 0) break;

        int pos_list[LIA_MAX_ROWS], neg_list[LIA_MAX_ROWS];
        int np = 0, nn = 0;
        for (int r = 0; r < n_rows; r++) {
            if (!active[r]) continue;
            if (rows[r].c[best_v] > 0) pos_list[np++] = r;
            else if (rows[r].c[best_v] < 0) neg_list[nn++] = r;
        }

        for (int i = 0; i < np; i++) active[pos_list[i]] = false;
        for (int i = 0; i < nn; i++) active[neg_list[i]] = false;
        eliminated[best_v] = true;

        for (int i = 0; i < np; i++) {
            int pi = pos_list[i];
            for (int j = 0; j < nn; j++) {
                int ni = neg_list[j];
                if (n_rows + 2 >= LIA_MAX_ROWS) return false;
                __int128 a = rows[pi].c[best_v];
                if (lia_i128_is_min(rows[ni].c[best_v])) continue;
                __int128 b = -rows[ni].c[best_v];
                if (a <= 0 || b <= 0) continue;
                __int128 g = lia_i128_gcd(a, b);
                __int128 sp = b / g;
                __int128 sq = a / g;
                LiaRow nr;
                if (!lia_row_comb(&rows[pi], sp, &rows[ni], sq, n_vars, &nr)) continue;
                if (lia_row_is_zero(&nr, n_vars)) {
                    if (nr.rhs < 0) {
                        steps[n_steps++] = (OmegaStep){ OM_COMB, pi, ni, sp, sq };
                        rows[n_rows] = nr;
                        int cid = n_rows++;
                        return lia_extract_and_verify(init_rows, n_init, n_vars, steps, n_steps, cid, out_cert);
                    }
                    continue;
                }
                steps[n_steps++] = (OmegaStep){ OM_COMB, pi, ni, sp, sq };
                rows[n_rows] = nr;
                int cur = n_rows++;
                active[cur] = true;

                __int128 rg = lia_row_gcd(&rows[cur], n_vars);
                if (rg > 1 && n_rows < LIA_MAX_ROWS) {
                    LiaRow divr;
                    if (lia_row_div(&rows[cur], rg, n_vars, &divr)) {
                        steps[n_steps++] = (OmegaStep){ OM_DIV, cur, -1, rg, 0 };
                        rows[n_rows] = divr;
                        active[cur] = false;
                        cur = n_rows++;
                        active[cur] = true;
                    }
                }

                for (int e = 0; e < n_rows; e++) {
                    if (e == cur || !active[e]) continue;
                    if (lia_opp_coeffs(&rows[cur], &rows[e], n_vars)) {
                        __int128 rsum = 0;
                        if (!__builtin_add_overflow(rows[cur].rhs, rows[e].rhs, &rsum) && rsum < 0) {
                            if (n_rows < LIA_MAX_ROWS) {
                                LiaRow fin;
                                if (lia_row_comb(&rows[cur], 1, &rows[e], 1, n_vars, &fin)) {
                                    steps[n_steps++] = (OmegaStep){ OM_COMB, cur, e, 1, 1 };
                                    rows[n_rows] = fin;
                                    int cid = n_rows++;
                                    return lia_extract_and_verify(init_rows, n_init, n_vars, steps, n_steps, cid, out_cert);
                                }
                            }
                        }
                    } else if (lia_same_coeffs(&rows[cur], &rows[e], n_vars)) {
                        if (rows[e].rhs <= rows[cur].rhs) {
                            active[cur] = false;
                            break;
                        } else {
                            active[e] = false;
                        }
                    }
                }
            }
        }
    }
    return false;
}

#endif // RAMA_PROOF_LIA_H
