// =============================================================================
// Rama v0.46 Flat-Array 3-Address IR + Linear-Scan Register Allocator (`ir_x64`)
// Compiles eligible hot functions at -O2 across 11 allocatable x86-64 GPRs
// (7 caller-saved + 4 callee-saved, RAX/RCX scratch) with multi-vector LICM,
// cold slow-path push/alloc preservation, direct SIB indexing, and magic div/mod.
// =============================================================================

typedef enum {
    IR_NOP = 0,
    IR_LABEL,      // imm = label_id
    IR_MOV,        // dst = a
    IR_IMM,        // dst = imm64
    IR_ADD,        // dst = a + b
    IR_SUB,        // dst = a - b
    IR_MUL,        // dst = a * b
    IR_SDIV,       // dst = a / b
    IR_SMOD,       // dst = a % b
    IR_AND,        // dst = a & b
    IR_OR,         // dst = a | b
    IR_XOR,        // dst = a ^ b
    IR_SHL,        // dst = a << b
    IR_SHR,        // dst = (u64)a >> b
    IR_ADD_IMM,    // dst = a + imm32
    IR_SUB_IMM,    // dst = a - imm32
    IR_MUL_IMM,    // dst = a * imm32
    IR_AND_IMM,    // dst = a & imm32
    IR_OR_IMM,     // dst = a | imm32
    IR_XOR_IMM,    // dst = a ^ imm32
    IR_SHL_IMM,    // dst = a << imm
    IR_SHR_IMM,    // dst = (u64)a >> imm
    IR_DIV_CONST,  // dst = a / imm (2 <= imm <= 1e9, magic mul)
    IR_MOD_CONST,  // dst = a % imm (2 <= imm <= 1e9, magic mul)
    IR_UMOD_CONST, // dst = (u64)a % imm (2 <= imm <= 1e9, 1-mul unsigned magic)
    IR_STR_LIT,    // dst = lea [rip + str_sym(imm)]
    IR_AVX2_SUM,   // dst += sum_{i=0..b-1} (a[i] ^ c)   (aux: bit0=is32, bit1=has_xor)
    IR_AVX2_TILED, // dst += sum_{p=0..c-1} sum_{i=0..b-1} (a[i] ^ p) in L1-resident tiles! (aux: bit0=is32)
    IR_NEG,        // dst = -a
    IR_NOT,        // dst = !a
    IR_ZEXT32,     // dst = (u32)a  (single `mov r32, r32` for `a & 0xFFFFFFFF`)
    IR_CMP_SET,    // dst = (a <cc> b) ? 1 : 0   (aux = cc 0x94..0x9F)
    IR_LOAD64,     // dst = [a + imm32]
    IR_STORE64,    // [a + imm32] = b
    IR_IDX_LD32,   // dst = movsxd [a + b*4]
    IR_IDX_ST32,   // [a + b*4] = c
    IR_IDX_LD64,   // dst = [a + b*8]
    IR_IDX_ST64,   // [a + b*8] = c
    IR_IDX_CHK,    // trap 104 if (u64)b >= (u64)[a + 8]
    IR_RANGE_CHK,  // trap 104 if b > 0 && (u64)b > (u64)[a + 8]
    IR_JMP,        // goto label imm
    IR_JCC,        // if (a <cc> b) goto label imm   (aux = cc 0x84..0x8F)
    IR_JCC_IMM,    // if (a <cc> imm32) goto label b (aux = cc 0x84..0x8F)
    IR_JZ,         // if (a == 0) goto label imm
    IR_JNZ,        // if (a != 0) goto label imm
    IR_CALL,       // dst = call calls[imm]
    IR_DS_ALLOC_C, // dst = inline ds_alloc(imm32)
    IR_ALLOC_C,    // dst = inline alloc(imm32)
    IR_VEC32_PUSH, // inline Vec<i32>.push(a=vec, b=val) -> dst=vec (imm = sym)
    IR_VEC64_PUSH, // inline Vec<i64>.push(a=vec, b=val) -> dst=vec (imm = sym)
    IR_RET,        // return a
} IrOp;

typedef struct {
    uint8_t op;
    uint8_t aux;
    int16_t dst; // -1 if none
    int16_t a;   // -1 if none
    int16_t b;   // -1 if none
    int16_t c;   // -1 if none
    int64_t imm;
} IrInst;

typedef struct {
    uint32_t target_sym;
    uint8_t nargs;
    int16_t args[6];
} IrCallInfo;

#define IR_MAX_INSTS  2048
#define IR_MAX_VREGS  512
#define IR_MAX_LABELS 256
#define IR_MAX_CALLS  128

typedef struct {
    Cg *cg;
    IrInst insts[IR_MAX_INSTS];
    uint32_t n_insts;
    IrCallInfo calls[IR_MAX_CALLS];
    uint32_t n_calls;
    int16_t n_vregs;
    int32_t n_labels;
    bool overflow;
    // Symbol -> vreg binding stack
    uint32_t var_syms[128];
    int16_t var_vregs[128];
    uint32_t n_vars;
    // Hoisted vector .data cache (sym -> data_ptr vreg)
    uint32_t licm_syms[16];
    int16_t licm_vregs[16];
    uint32_t n_licm;
    // Fresh with_cap vectors (len == 0, known cap >= cap_c or cap_sym)
    uint32_t fvec_syms[16];
    int64_t fvec_cap_c[16];
    uint32_t fvec_cap_sym[16];
    bool fvec_is32[16];
    uint32_t n_fvec;
    // Active loop-invariant push-hoist (sym -> dp vreg, len vreg)
    uint32_t ph_syms[8];
    int16_t ph_vec[8];
    int16_t ph_dp[8];
    int16_t ph_len[8];
    bool ph_is32[8];
    bool ph_fused[8];
    int32_t ph_disp[8];
    uint32_t n_ph;
    // Known non-negative loop induction variables (for unsigned % K -> IR_UMOD_CONST)
    uint32_t nonneg_syms[16];
    uint32_t n_nonneg;
    // Loop break/continue labels
    int32_t loop_cont[16];
    int32_t loop_brk[16];
    int loop_depth;
    // Linear-scan allocation results
    int8_t v_reg[IR_MAX_VREGS];   // physical reg 0..15 or -1 if spilled
    int32_t v_spill[IR_MAX_VREGS]; // RBP-relative negative offset if spilled
    bool has_call;
    bool rdx_used;
    bool used_cs[4]; // RBX, R12, R13, R14
    int32_t n_spills;
} IrCtx;

static int16_t ir_new_vreg(IrCtx *ir) {
    if (ir->n_vregs >= IR_MAX_VREGS - 2) { ir->overflow = true; return 0; }
    return ir->n_vregs++;
}

static int32_t ir_new_label(IrCtx *ir) {
    if (ir->n_labels >= IR_MAX_LABELS - 2) { ir->overflow = true; return 0; }
    return ir->n_labels++;
}

static void ir_emit(IrCtx *ir, IrOp op, int16_t dst, int16_t a, int16_t b, int16_t c, int64_t imm, uint8_t aux) {
    if (ir->n_insts >= IR_MAX_INSTS - 2) { ir->overflow = true; return; }
    ir->insts[ir->n_insts++] = (IrInst){ (uint8_t)op, aux, dst, a, b, c, imm };
}

static int16_t ir_find_var(IrCtx *ir, uint32_t sym) {
    for (int i = (int)ir->n_vars - 1; i >= 0; i--) {
        if (ir->var_syms[i] == sym) return ir->var_vregs[i];
    }
    return -1;
}

static int16_t ir_find_licm(IrCtx *ir, uint32_t sym) {
    for (int i = (int)ir->n_licm - 1; i >= 0; i--) {
        if (ir->licm_syms[i] == sym) return ir->licm_vregs[i];
    }
    return -1;
}

// Fast eligibility check: only run IR backend on pure integer/pointer/Vec functions without exotic constructs
static bool ir_node_eligible(Cg *cg, uint32_t nd) {
    if (!nd) return true;
    const Node *n = &cg->ast->nodes[nd];
    switch (n->kind) {
    case ND_INT:
    case ND_BOOL:
    case ND_STR:
    case ND_IDENT:
    case ND_BREAK:
    case ND_CONTINUE:
        return true;
    case ND_UNOP:
        if (n->flags & 1) return false;
        return (n->op == TOK_MINUS || n->op == TOK_BANG) && ir_node_eligible(cg, n->a);
    case ND_BINOP:
        if (n->flags & 1) return false;
        return ir_node_eligible(cg, n->a) && ir_node_eligible(cg, n->b);
    case ND_BLOCK:
        for (uint32_t i = 0; i < n->kids_len; i++) {
            if (!ir_node_eligible(cg, cg->ast->kids[n->kids_off + i])) return false;
        }
        return true;
    case ND_EXPR_STMT:
    case ND_LET:
    case ND_RETURN:
    case ND_MOVE:
        return ir_node_eligible(cg, n->a);
    case ND_ASSIGN:
        if (n->flags & 1) return false;
        if (n->op != TOK_ASSIGN && n->op != TOK_PLUS_EQ && n->op != TOK_MINUS_EQ) return false;
        if (!n->a || !n->b) return false;
        if (cg->ast->nodes[n->a].kind == ND_IDENT) return ir_node_eligible(cg, n->b);
        if (cg->ast->nodes[n->a].kind == ND_INDEX && n->op == TOK_ASSIGN) {
            const Node *ix = &cg->ast->nodes[n->a];
            if (ix->op != 0 && ix->op != 4) return false;
            return ir_node_eligible(cg, ix->a) && ir_node_eligible(cg, ix->b) && ir_node_eligible(cg, n->b);
        }
        return false;
    case ND_INDEX:
        if (n->op != 0 && n->op != 4) return false;
        return ir_node_eligible(cg, n->a) && ir_node_eligible(cg, n->b);
    case ND_IF:
        return ir_node_eligible(cg, n->a) && ir_node_eligible(cg, n->b) && ir_node_eligible(cg, n->c);
    case ND_WHILE:
        return ir_node_eligible(cg, n->a) && ir_node_eligible(cg, n->b);
    case ND_FOR:
        if (n->op != 0) return false;
        if (n->flags & 1) return false; // let existing AVX2 simd-for handle explicit simd for
        return ir_node_eligible(cg, n->a) && ir_node_eligible(cg, n->b) && ir_node_eligible(cg, n->c);
    case ND_CALL: {
        if (n->op != 0 && n->op != 2) return false;
        if (!n->sym) return false;
        uint32_t st_i = (n->op == 2) ? 1 : 0;
        uint32_t na = (n->kids_len > st_i) ? (n->kids_len - st_i) : 0;
        if (na > 6) return false;
        for (uint32_t i = st_i; i < n->kids_len; i++) {
            if (!ir_node_eligible(cg, cg->ast->kids[n->kids_off + i])) return false;
        }
        const char *nm = strpool_get(cg->ast->sp, n->sym);
        if (strcmp(nm, "load64") == 0 && na == 2) return true;
        if (strcmp(nm, "store64") == 0 && na == 3) return true;
        if (strcmp(nm, "ds_alloc") == 0 && na == 1) {
            int64_t imm = 0;
            return cg_eval_const_cg(cg, cg->ast->kids[n->kids_off + st_i], 0, &imm) && imm > 0 && imm <= 4096;
        }
        if (strcmp(nm, "alloc") == 0 && na == 1) {
            int64_t imm = 0;
            return cg_eval_const_cg(cg, cg->ast->kids[n->kids_off + st_i], 0, &imm) && imm > 0 && imm <= 4096;
        }
        if ((strcmp(nm, "Vec__len") == 0 || strcmp(nm, "Vec32__len") == 0 ||
             strcmp(nm, "vec_len") == 0 || strcmp(nm, "vec32_len") == 0 ||
             strcmp(nm, "Vec__clear") == 0 || strcmp(nm, "Vec32__clear") == 0) && na == 1) return true;
        if ((strcmp(nm, "Vec32__push") == 0 || strcmp(nm, "Vec__push") == 0) && na == 2 && cg_find_fn(cg, n->sym)) return true;
        // Extern or enum constructor calls -> fall back to AST codegen
        for (uint32_t ei = 0; ei < cg->extern_count; ei++) {
            if (cg->externs[ei].fn_sym == n->sym) return false;
        }
        if (cg_find_variant(cg, n->sym)) return false;
        return cg_find_fn(cg, n->sym) != NULL;
    }
    default:
        return false;
    }
}

// Collect all Vec/Vec<i32> local symbols indexed inside `nd` that are NOT mutated (pushed/assigned) in `nd`
static void ir_collect_hoist_vecs(Cg *cg, uint32_t nd, uint32_t *out_syms, uint32_t *out_n) {
    if (!nd || *out_n >= 8) return;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_INDEX && (n->op == 0 || n->op == 4) &&
        n->a && cg->ast->nodes[n->a].kind == ND_IDENT) {
        uint32_t sm = cg->ast->nodes[n->a].sym;
        bool seen = false;
        for (uint32_t i = 0; i < *out_n; i++) if (out_syms[i] == sm) { seen = true; break; }
        if (!seen) out_syms[(*out_n)++] = sm;
    }
    ir_collect_hoist_vecs(cg, n->a, out_syms, out_n);
    ir_collect_hoist_vecs(cg, n->b, out_syms, out_n);
    ir_collect_hoist_vecs(cg, n->c, out_syms, out_n);
    for (uint32_t i = 0; i < n->kids_len; i++) {
        ir_collect_hoist_vecs(cg, cg->ast->kids[n->kids_off + i], out_syms, out_n);
    }
}

static bool ir_is_readonly_call(const char *nm) {
    return strcmp(nm, "vec_len") == 0 || strcmp(nm, "Vec__len") == 0 ||
           strcmp(nm, "vec32_len") == 0 || strcmp(nm, "Vec32__len") == 0 ||
           strcmp(nm, "bytes_len") == 0 || strcmp(nm, "Bytes__len") == 0 ||
           strcmp(nm, "stack_vec_len") == 0 || strcmp(nm, "vec_get") == 0 ||
           strcmp(nm, "Vec__get") == 0 || strcmp(nm, "load8") == 0 ||
           strcmp(nm, "load16") == 0 || strcmp(nm, "load32") == 0 ||
           strcmp(nm, "load64") == 0 || strcmp(nm, "popcnt64") == 0 ||
           strcmp(nm, "clz64") == 0 || strcmp(nm, "ctz64") == 0;
}

static bool ir_vec_mutated_in(Cg *cg, uint32_t nd, uint32_t sym) {
    if (!nd) return false;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_LET && n->sym == sym) return true;
    if (n->kind == ND_ASSIGN && n->a) {
        const Node *lhs = &cg->ast->nodes[n->a];
        if (lhs->kind == ND_IDENT && lhs->sym == sym) return true;
        if (lhs->kind == ND_FIELD_GET) return true;
    }
    if (n->kind == ND_CALL && n->sym) {
        const char *nm = strpool_get(cg->ast->sp, n->sym);
        if (!ir_is_readonly_call(nm)) return true;
    }
    if (ir_vec_mutated_in(cg, n->a, sym) || ir_vec_mutated_in(cg, n->b, sym) || ir_vec_mutated_in(cg, n->c, sym)) return true;
    for (uint32_t i = 0; i < n->kids_len; i++) {
        if (ir_vec_mutated_in(cg, cg->ast->kids[n->kids_off + i], sym)) return true;
    }
    return false;
}

static bool ir_has_early_exit(Cg *cg, uint32_t nd) {
    if (!nd) return false;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_BREAK || n->kind == ND_CONTINUE || n->kind == ND_RETURN) return true;
    if (ir_has_early_exit(cg, n->a) || ir_has_early_exit(cg, n->b) || ir_has_early_exit(cg, n->c)) return true;
    for (uint32_t i = 0; i < n->kids_len; i++) {
        if (ir_has_early_exit(cg, cg->ast->kids[n->kids_off + i])) return true;
    }
    return false;
}

static bool ir_stmt_has_cf(Cg *cg, uint32_t nd) {
    if (!nd) return false;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_IF || n->kind == ND_MATCH || n->kind == ND_WHILE ||
        n->kind == ND_FOR || n->kind == ND_LOOP || n->kind == ND_BREAK ||
        n->kind == ND_CONTINUE || n->kind == ND_RETURN || n->kind == ND_LET) return true;
    if (ir_stmt_has_cf(cg, n->a) || ir_stmt_has_cf(cg, n->b) || ir_stmt_has_cf(cg, n->c)) return true;
    for (uint32_t i = 0; i < n->kids_len; i++) {
        if (ir_stmt_has_cf(cg, cg->ast->kids[n->kids_off + i])) return true;
    }
    return false;
}

static int16_t ir_lower_expr(IrCtx *ir, uint32_t nd);
static void ir_lower_stmt(IrCtx *ir, uint32_t nd);

static void ir_lower_branch(IrCtx *ir, uint32_t cond, int32_t target_lbl, bool jump_if_true) {
    const Node *n = &ir->cg->ast->nodes[cond];
    if (n->kind == ND_BINOP && (n->op == TOK_EQEQ || n->op == TOK_NEQ || n->op == TOK_LT ||
                                n->op == TOK_LE || n->op == TOK_GT || n->op == TOK_GE)) {
        uint8_t cc_t = (n->op == TOK_EQEQ) ? 0x84 : (n->op == TOK_NEQ) ? 0x85 :
                       (n->op == TOK_LT)   ? 0x8C : (n->op == TOK_LE)  ? 0x8E :
                       (n->op == TOK_GT)   ? 0x8F : 0x8D;
        uint8_t cc = jump_if_true ? cc_t : (cc_t ^ 1);
        int64_t imm = 0;
        if (cg_eval_const_cg(ir->cg, n->b, 0, &imm) && x_is_i32(imm)) {
            int16_t va = ir_lower_expr(ir, n->a);
            ir_emit(ir, IR_JCC_IMM, -1, va, (int16_t)target_lbl, -1, imm, cc);
            return;
        }
        int16_t va = ir_lower_expr(ir, n->a);
        int16_t vb = ir_lower_expr(ir, n->b);
        ir_emit(ir, IR_JCC, -1, va, vb, -1, target_lbl, cc);
        return;
    }
    if (n->kind == ND_BINOP && n->op == TOK_ANDAND) {
        if (!jump_if_true) {
            ir_lower_branch(ir, n->a, target_lbl, false);
            ir_lower_branch(ir, n->b, target_lbl, false);
        } else {
            int32_t skip = ir_new_label(ir);
            ir_lower_branch(ir, n->a, skip, false);
            ir_lower_branch(ir, n->b, target_lbl, true);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, skip, 0);
        }
        return;
    }
    if (n->kind == ND_BINOP && n->op == TOK_OROR) {
        if (jump_if_true) {
            ir_lower_branch(ir, n->a, target_lbl, true);
            ir_lower_branch(ir, n->b, target_lbl, true);
        } else {
            int32_t skip = ir_new_label(ir);
            ir_lower_branch(ir, n->a, skip, true);
            ir_lower_branch(ir, n->b, target_lbl, false);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, skip, 0);
        }
        return;
    }
    int16_t vc = ir_lower_expr(ir, cond);
    ir_emit(ir, jump_if_true ? IR_JNZ : IR_JZ, -1, vc, -1, -1, target_lbl, 0);
}

// The data pointer of a Vec, read before a loop. The loop may never use the Vec because it is null, so null must not trap here.
static int16_t ir_load_ahead(IrCtx *ir, int16_t vec) {
    int16_t dp = ir_new_vreg(ir);
    int32_t skip = ir_new_label(ir);
    ir_emit(ir, IR_IMM, dp, -1, -1, -1, 0, 0);
    ir_emit(ir, IR_JZ, -1, vec, -1, -1, skip, 0);
    ir_emit(ir, IR_LOAD64, dp, vec, -1, -1, 0, 0);
    ir_emit(ir, IR_LABEL, -1, -1, -1, -1, skip, 0);
    return dp;
}

static int16_t ir_vec_data_ahead(IrCtx *ir, uint32_t vec_nd) {
    int16_t cached = ir_find_licm(ir, ir->cg->ast->nodes[vec_nd].sym);
    return cached >= 0 ? cached : ir_load_ahead(ir, ir_lower_expr(ir, vec_nd));
}

static int16_t ir_lower_vec_data(IrCtx *ir, uint32_t vec_nd) {
    if (ir->cg->ast->nodes[vec_nd].kind == ND_IDENT) {
        int16_t cached = ir_find_licm(ir, ir->cg->ast->nodes[vec_nd].sym);
        if (cached >= 0) return cached;
    }
    int16_t vv = ir_lower_expr(ir, vec_nd);
    int16_t dp = ir_new_vreg(ir);
    ir_emit(ir, IR_LOAD64, dp, vv, -1, -1, 0, 0);
    return dp;
}

// Exact 64-bit unsigned division magic (Hacker's Delight Ch. 10) with even pre-shift:
// For d >= 2 (non-power-of-2), returns (tz, M, s, add) such that for ALL u in [0, 2^64-1]:
//   u0 = u >> tz;  t = ((__uint128_t)u0 * M) >> 64;
//   if !add: q = t >> s
//   if  add: q = (((u0 - t) >> 1) + t) >> (s - 1)
static void cg_magic_u64(uint64_t d, int *out_tz, uint64_t *out_m, int *out_s, bool *out_add) {
    int tz = __builtin_ctzll(d);
    uint64_t d0 = d >> tz;
    *out_tz = tz;
    __uint128_t two64 = (__uint128_t)1 << 64;
    __uint128_t max_u = (tz > 0) ? (((__uint128_t)1 << (64 - tz)) - 1) : (two64 - 1);
    __uint128_t nc = max_u - ((max_u + 1) % d0);
    for (int p = 64; p < 128; p++) {
        __uint128_t two_p = (__uint128_t)1 << p;
        __uint128_t rem = d0 - 1 - ((two_p - 1) % d0);
        if (two_p > nc * (rem + 1)) {
            __uint128_t m = (two_p + rem) / d0;
            if (m < two64) {
                *out_m = (uint64_t)m;
                *out_s = p - 64;
                *out_add = false;
            } else {
                *out_m = (uint64_t)(m - two64);
                *out_s = p - 64;
                *out_add = true;
            }
            return;
        }
    }
}

// Match `(((x >> 1) % K) * 2 + (x & 1)) % K` -> returns x node if matched, else 0
static uint32_t ir_match_umod_pattern(Cg *cg, const Node *n, int64_t k) {
    if (n->kind != ND_BINOP || n->op != TOK_PERCENT) return 0;
    const Node *add = &cg->ast->nodes[n->a];
    if (add->kind != ND_BINOP || add->op != TOK_PLUS) return 0;
    const Node *mul = &cg->ast->nodes[add->a];
    const Node *lsb = &cg->ast->nodes[add->b];
    if (mul->kind != ND_BINOP || mul->op != TOK_STAR) return 0;
    if (lsb->kind != ND_BINOP || lsb->op != TOK_AMP) return 0;
    int64_t c2 = 0, c1 = 0, ck = 0, cs = 0;
    if (!cg_eval_const_cg(cg, mul->b, 0, &c2) || c2 != 2) return 0;
    if (!cg_eval_const_cg(cg, lsb->b, 0, &c1) || c1 != 1) return 0;
    const Node *m1 = &cg->ast->nodes[mul->a];
    if (m1->kind != ND_BINOP || m1->op != TOK_PERCENT) return 0;
    if (!cg_eval_const_cg(cg, m1->b, 0, &ck) || ck != k) return 0;
    const Node *sh = &cg->ast->nodes[m1->a];
    if (sh->kind != ND_BINOP || sh->op != TOK_SHR) return 0;
    if (!cg_eval_const_cg(cg, sh->b, 0, &cs) || cs != 1) return 0;
    // Check both x's are the same identifier (e.g. parameter `x` inside inlined `xs_mod`)
    if (cg->ast->nodes[sh->a].kind == ND_IDENT && cg->ast->nodes[lsb->a].kind == ND_IDENT &&
        cg->ast->nodes[sh->a].sym == cg->ast->nodes[lsb->a].sym) {
        return sh->a;
    }
    return 0;
}

static int16_t ir_lower_expr(IrCtx *ir, uint32_t nd) {
    if (!nd || ir->overflow) {
        int16_t d = ir_new_vreg(ir);
        ir_emit(ir, IR_IMM, d, -1, -1, -1, 0, 0);
        return d;
    }
    Cg *cg = ir->cg;
    const Node *n = &cg->ast->nodes[nd];

    int64_t cval = 0;
    if (cg_eval_const_cg(cg, nd, 0, &cval)) {
        int16_t d = ir_new_vreg(ir);
        ir_emit(ir, IR_IMM, d, -1, -1, -1, cval, 0);
        return d;
    }

    switch (n->kind) {
    case ND_STR: {
        int16_t d = ir_new_vreg(ir);
        ir_emit(ir, IR_STR_LIT, d, -1, -1, -1, (int64_t)n->sym, 0);
        return d;
    }
    case ND_IDENT: {
        // Any non-hoisted reference to a fresh vec (aliasing, helper call, read) invalidates push-hoisting
        for (uint32_t fi = 0; fi < ir->n_fvec; fi++) {
            if (ir->fvec_syms[fi] == n->sym) ir->fvec_syms[fi] = 0;
        }
        int16_t v = ir_find_var(ir, n->sym);
        if (v >= 0) return v;
        ir->overflow = true;
        return 0;
    }
    case ND_MOVE:
        return ir_lower_expr(ir, n->a);
    case ND_UNOP: {
        int16_t va = ir_lower_expr(ir, n->a);
        int16_t d = ir_new_vreg(ir);
        ir_emit(ir, (n->op == TOK_MINUS) ? IR_NEG : IR_NOT, d, va, -1, -1, 0, 0);
        return d;
    }
    case ND_BINOP: {
        if (n->op == TOK_ANDAND || n->op == TOK_OROR) {
            int16_t d = ir_new_vreg(ir);
            int32_t l_false = ir_new_label(ir), l_end = ir_new_label(ir);
            ir_lower_branch(ir, nd, l_false, false);
            ir_emit(ir, IR_IMM, d, -1, -1, -1, 1, 0);
            ir_emit(ir, IR_JMP, -1, -1, -1, -1, l_end, 0);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_false, 0);
            ir_emit(ir, IR_IMM, d, -1, -1, -1, 0, 0);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_end, 0);
            return d;
        }
        int64_t imm = 0;
        // Constant-LHS folding/commutation (`1 + check(l)`, `M - eval(...)`): avoids live constant across calls!
        if (cg_eval_const_cg(cg, n->a, 0, &imm) && x_is_i32(imm)) {
            if (n->op == TOK_PLUS) {
                int16_t vb = ir_lower_expr(ir, n->b);
                if (imm == 0) return vb;
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_ADD_IMM, d, vb, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_MINUS) {
                int16_t vb = ir_lower_expr(ir, n->b);
                int16_t neg = ir_new_vreg(ir); ir_emit(ir, IR_NEG, neg, vb, -1, -1, 0, 0);
                if (imm == 0) return neg;
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_ADD_IMM, d, neg, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_AMP || n->op == TOK_PIPE || n->op == TOK_CARET) {
                int16_t vb = ir_lower_expr(ir, n->b);
                int16_t d = ir_new_vreg(ir);
                IrOp op = (n->op == TOK_AMP) ? IR_AND_IMM : (n->op == TOK_PIPE) ? IR_OR_IMM : IR_XOR_IMM;
                ir_emit(ir, op, d, vb, -1, -1, imm, 0);
                return d;
            }
        }
        if (cg_eval_const_cg(cg, n->b, 0, &imm)) {
            if (n->op == TOK_PERCENT && imm >= 2 && imm <= 1000000000) {
                uint32_t ux = ir_match_umod_pattern(cg, n, imm);
                if (ux) {
                    int16_t vx = ir_lower_expr(ir, ux);
                    int16_t d = ir_new_vreg(ir);
                    if ((imm & (imm - 1)) == 0) {
                        ir_emit(ir, IR_AND_IMM, d, vx, -1, -1, imm - 1, 0);
                    } else {
                        ir_emit(ir, IR_UMOD_CONST, d, vx, -1, -1, imm, 0);
                    }
                    return d;
                }
            }
            int16_t va = ir_lower_expr(ir, n->a);
            if (n->op == TOK_PLUS && x_is_i32(imm)) {
                if (imm == 0) return va;
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_ADD_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_MINUS && x_is_i32(imm)) {
                if (imm == 0) return va;
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_SUB_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_STAR) {
                if (imm == 0) { int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_IMM, d, -1, -1, -1, 0, 0); return d; }
                if (imm == 1) return va;
                int p2 = cg_log2_pow2(imm);
                if (p2 > 0) { int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_SHL_IMM, d, va, -1, -1, p2, 0); return d; }
                if (x_is_i32(imm)) { int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_MUL_IMM, d, va, -1, -1, imm, 0); return d; }
            }
            if (n->op == TOK_AMP && imm == 0xFFFFFFFFLL) {
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_ZEXT32, d, va, -1, -1, 0, 0); return d;
            }
            if (n->op == TOK_AMP && x_is_i32(imm)) {
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_AND_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_PIPE && x_is_i32(imm)) {
                if (imm == 0) return va;
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_OR_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_CARET && x_is_i32(imm)) {
                if (imm == 0) return va;
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_XOR_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_SHL && imm >= 0 && imm < 64) {
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_SHL_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if (n->op == TOK_SHR && imm >= 0 && imm < 64) {
                int16_t d = ir_new_vreg(ir); ir_emit(ir, IR_SHR_IMM, d, va, -1, -1, imm, 0); return d;
            }
            if ((n->op == TOK_SLASH || n->op == TOK_PERCENT) && imm >= 2 && imm <= 1000000000) {
                int16_t d = ir_new_vreg(ir);
                uint8_t nn = 0;
                if (cg->ast->nodes[n->a].kind == ND_IDENT) {
                    uint32_t asym = cg->ast->nodes[n->a].sym;
                    for (uint32_t ni = 0; ni < ir->n_nonneg; ni++) {
                        if (ir->nonneg_syms[ni] == asym) { nn = 1; break; }
                    }
                }
                if (nn && n->op == TOK_PERCENT && (imm & (imm - 1)) == 0) {
                    ir_emit(ir, IR_AND_IMM, d, va, -1, -1, imm - 1, 0);
                    return d;
                }
                ir_emit(ir, (n->op == TOK_SLASH) ? IR_DIV_CONST : IR_MOD_CONST, d, va, -1, -1, imm, nn);
                return d;
            }
        }
        int16_t va = ir_lower_expr(ir, n->a);
        int16_t vb = ir_lower_expr(ir, n->b);
        int16_t d = ir_new_vreg(ir);
        switch (n->op) {
        case TOK_PLUS:    ir_emit(ir, IR_ADD, d, va, vb, -1, 0, 0); break;
        case TOK_MINUS:   ir_emit(ir, IR_SUB, d, va, vb, -1, 0, 0); break;
        case TOK_STAR:    ir_emit(ir, IR_MUL, d, va, vb, -1, 0, 0); break;
        case TOK_SLASH:   ir_emit(ir, IR_SDIV, d, va, vb, -1, 0, 0); break;
        case TOK_PERCENT: ir_emit(ir, IR_SMOD, d, va, vb, -1, 0, 0); break;
        case TOK_AMP:     ir_emit(ir, IR_AND, d, va, vb, -1, 0, 0); break;
        case TOK_PIPE:    ir_emit(ir, IR_OR, d, va, vb, -1, 0, 0); break;
        case TOK_CARET:   ir_emit(ir, IR_XOR, d, va, vb, -1, 0, 0); break;
        case TOK_SHL:     ir_emit(ir, IR_SHL, d, va, vb, -1, 0, 0); break;
        case TOK_SHR:     ir_emit(ir, IR_SHR, d, va, vb, -1, 0, 0); break;
        case TOK_EQEQ:    ir_emit(ir, IR_CMP_SET, d, va, vb, -1, 0, 0x94); break;
        case TOK_NEQ:     ir_emit(ir, IR_CMP_SET, d, va, vb, -1, 0, 0x95); break;
        case TOK_LT:      ir_emit(ir, IR_CMP_SET, d, va, vb, -1, 0, 0x9C); break;
        case TOK_LE:      ir_emit(ir, IR_CMP_SET, d, va, vb, -1, 0, 0x9E); break;
        case TOK_GT:      ir_emit(ir, IR_CMP_SET, d, va, vb, -1, 0, 0x9F); break;
        case TOK_GE:      ir_emit(ir, IR_CMP_SET, d, va, vb, -1, 0, 0x9D); break;
        default:          ir_emit(ir, IR_IMM, d, -1, -1, -1, 0, 0); break;
        }
        return d;
    }
    case ND_INDEX: {
        int16_t dp;
        int16_t iv;
        if (!(n->flags & 1)) {
            int16_t vv = ir_lower_expr(ir, n->a);
            iv = ir_lower_expr(ir, n->b);
            ir_emit(ir, IR_IDX_CHK, -1, vv, iv, -1, 0, 0);
            dp = ir_new_vreg(ir);
            ir_emit(ir, IR_LOAD64, dp, vv, -1, -1, 0, 0);
        } else {
            dp = ir_lower_vec_data(ir, n->a);
            iv = ir_lower_expr(ir, n->b);
        }
        int16_t d = ir_new_vreg(ir);
        ir_emit(ir, (n->op == 4) ? IR_IDX_LD32 : IR_IDX_LD64, d, dp, iv, -1, 0, 0);
        return d;
    }
    case ND_IF: {
        int16_t d = ir_new_vreg(ir);
        int32_t l_else = ir_new_label(ir), l_end = ir_new_label(ir);
        ir_lower_branch(ir, n->a, l_else, false);
        int16_t vt = ir_lower_expr(ir, n->b);
        ir_emit(ir, IR_MOV, d, vt, -1, -1, 0, 0);
        if (n->c) {
            ir_emit(ir, IR_JMP, -1, -1, -1, -1, l_end, 0);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_else, 0);
            int16_t ve = ir_lower_expr(ir, n->c);
            ir_emit(ir, IR_MOV, d, ve, -1, -1, 0, 0);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_end, 0);
        } else {
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_else, 0);
        }
        return d;
    }
    case ND_BLOCK: {
        uint32_t saved_v = ir->n_vars;
        int16_t last_v = -1;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = cg->ast->kids[n->kids_off + i];
            if (i + 1 == n->kids_len && cg->ast->nodes[st].kind == ND_EXPR_STMT) {
                last_v = ir_lower_expr(ir, cg->ast->nodes[st].a);
            } else {
                ir_lower_stmt(ir, st);
            }
        }
        ir->n_vars = saved_v;
        if (last_v >= 0) return last_v;
        int16_t z = ir_new_vreg(ir);
        ir_emit(ir, IR_IMM, z, -1, -1, -1, 0, 0);
        return z;
    }
    case ND_CALL: {
        uint32_t st_i = (n->op == 2) ? 1 : 0;
        uint32_t na = (n->kids_len > st_i) ? (n->kids_len - st_i) : 0;
        const char *nm = strpool_get(cg->ast->sp, n->sym);
        if (strcmp(nm, "load64") == 0 && na == 2) {
            uint32_t off_nd = cg->ast->kids[n->kids_off + st_i + 1];
            int64_t off = 0;
            if (cg_eval_const_cg(cg, off_nd, 0, &off) && x_is_i32(off)) {
                int16_t vp = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i]);
                int16_t d = ir_new_vreg(ir);
                ir_emit(ir, IR_LOAD64, d, vp, -1, -1, off, 0);
                return d;
            }
            // Match `load64(base, idx << 3)` or `load64(base, idx * 8)` -> single SIB `mov dst, [base + idx*8]`
            const Node *on = &cg->ast->nodes[off_nd];
            int64_t sc = 0;
            if (on->kind == ND_BINOP &&
                ((on->op == TOK_SHL && cg_eval_const_cg(cg, on->b, 0, &sc) && sc == 3) ||
                 (on->op == TOK_STAR && cg_eval_const_cg(cg, on->b, 0, &sc) && sc == 8))) {
                int16_t vp = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i]);
                int16_t vi = ir_lower_expr(ir, on->a);
                int16_t d = ir_new_vreg(ir);
                ir_emit(ir, IR_IDX_LD64, d, vp, vi, -1, 0, 0);
                return d;
            }
            int16_t vp = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i]);
            int16_t vo = ir_lower_expr(ir, off_nd);
            int16_t addr = ir_new_vreg(ir);
            ir_emit(ir, IR_ADD, addr, vp, vo, -1, 0, 0);
            int16_t d = ir_new_vreg(ir);
            ir_emit(ir, IR_LOAD64, d, addr, -1, -1, 0, 0);
            return d;
        }
        if (strcmp(nm, "store64") == 0 && na == 3) {
            int64_t off = 0;
            int16_t vp = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i]);
            if (cg_eval_const_cg(cg, cg->ast->kids[n->kids_off + st_i + 1], 0, &off) && x_is_i32(off)) {
                int16_t vv = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i + 2]);
                ir_emit(ir, IR_STORE64, -1, vp, vv, -1, off, 0);
                return vv;
            }
            int16_t vo = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i + 1]);
            int16_t vv = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i + 2]);
            int16_t addr = ir_new_vreg(ir);
            ir_emit(ir, IR_ADD, addr, vp, vo, -1, 0, 0);
            ir_emit(ir, IR_STORE64, -1, addr, vv, -1, 0, 0);
            return vv;
        }
        if (strcmp(nm, "ds_alloc") == 0 && na == 1) {
            int64_t imm = 16;
            cg_eval_const_cg(cg, cg->ast->kids[n->kids_off + st_i], 0, &imm);
            int16_t d = ir_new_vreg(ir);
            ir_emit(ir, IR_DS_ALLOC_C, d, -1, -1, -1, (imm + 7) & ~7LL, 0);
            return d;
        }
        if (strcmp(nm, "alloc") == 0 && na == 1) {
            int64_t imm = 16;
            cg_eval_const_cg(cg, cg->ast->kids[n->kids_off + st_i], 0, &imm);
            int16_t d = ir_new_vreg(ir);
            ir_emit(ir, IR_ALLOC_C, d, -1, -1, -1, (imm + 7) & ~7LL, 0);
            return d;
        }
        if ((strcmp(nm, "Vec__len") == 0 || strcmp(nm, "Vec32__len") == 0 ||
             strcmp(nm, "vec_len") == 0 || strcmp(nm, "vec32_len") == 0) && na == 1) {
            int16_t vv = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i]);
            int16_t d = ir_new_vreg(ir);
            ir_emit(ir, IR_LOAD64, d, vv, -1, -1, 8, 0);
            return d;
        }
        if ((strcmp(nm, "Vec__clear") == 0 || strcmp(nm, "Vec32__clear") == 0) && na == 1) {
            int16_t vv = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i]);
            int16_t z = ir_new_vreg(ir);
            ir_emit(ir, IR_IMM, z, -1, -1, -1, 0, 0);
            ir_emit(ir, IR_STORE64, -1, vv, z, -1, 8, 0);
            return vv;
        }
        if ((strcmp(nm, "Vec32__push") == 0 || strcmp(nm, "Vec__push") == 0) && na == 2) {
            uint32_t vn = cg->ast->kids[n->kids_off + st_i];
            int16_t val = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i + 1]);
            if (cg->ast->nodes[vn].kind == ND_IDENT) {
                uint32_t vsym = cg->ast->nodes[vn].sym;
                for (int pi = (int)ir->n_ph - 1; pi >= 0; pi--) {
                    if (ir->ph_syms[pi] == vsym) {
                        ir_emit(ir, ir->ph_is32[pi] ? IR_IDX_ST32 : IR_IDX_ST64, -1, ir->ph_dp[pi], ir->ph_len[pi], val, ir->ph_disp[pi], 0);
                        if (!ir->ph_fused[pi]) {
                            ir_emit(ir, IR_ADD_IMM, ir->ph_len[pi], ir->ph_len[pi], -1, -1, 1, 0);
                        }
                        return ir->ph_vec[pi];
                    }
                }
                // Invalidate freshness on any non-hoisted push
                for (uint32_t fi = 0; fi < ir->n_fvec; fi++) {
                    if (ir->fvec_syms[fi] == vsym) ir->fvec_syms[fi] = 0;
                }
            }
            int16_t vv = ir_lower_expr(ir, vn);
            int16_t d = ir_new_vreg(ir);
            ir_emit(ir, (nm[3] == '3') ? IR_VEC32_PUSH : IR_VEC64_PUSH, d, vv, val, -1, n->sym, 0);
            return d;
        }
        // Inline small pure leaf helpers directly into IR (e.g. xs_next, xs_mod) with constant-arg propagation!
        CgFn *fn = cg_find_fn(cg, n->sym);
        if (fn && fn->inline_ok && cg->inline_depth < 3) {
            const Node *fnd = &cg->ast->nodes[fn->node];
            if (na == fnd->kids_len && ir_node_eligible(cg, fnd->a)) {
                const Node *body = &cg->ast->nodes[fnd->a];
                bool has_mut = false;
                for (uint32_t s = 0; s + 1 < body->kids_len; s++) {
                    if (cg->ast->nodes[cg->ast->kids[body->kids_off + s]].kind == ND_ASSIGN) { has_mut = true; break; }
                }
                int16_t a_vregs[6];
                bool a_ic[6] = {false};
                int64_t a_cv[6] = {0};
                for (uint32_t i = 0; i < na; i++) {
                    uint32_t arg = cg->ast->kids[n->kids_off + st_i + i];
                    if (!has_mut && cg_eval_const_cg(cg, arg, 0, &a_cv[i])) a_ic[i] = true;
                    a_vregs[i] = ir_lower_expr(ir, arg);
                }
                uint32_t saved_v = ir->n_vars;
                uint32_t prev_ic = cg->inl_const_count;
                for (uint32_t i = 0; i < na && ir->n_vars < 128; i++) {
                    uint32_t ps = cg->ast->nodes[cg->ast->kids[fnd->kids_off + i]].sym;
                    int16_t pv = a_vregs[i];
                    if (has_mut) {
                        pv = ir_new_vreg(ir);
                        ir_emit(ir, IR_MOV, pv, a_vregs[i], -1, -1, 0, 0);
                    }
                    ir->var_syms[ir->n_vars] = ps;
                    ir->var_vregs[ir->n_vars++] = pv;
                    if (a_ic[i] && cg->inl_const_count < 8) {
                        cg->inl_const_syms[cg->inl_const_count] = ps;
                        cg->inl_const_vals[cg->inl_const_count++] = a_cv[i];
                    }
                }
                cg->inline_depth++;
                for (uint32_t s = 0; s + 1 < body->kids_len; s++) {
                    ir_lower_stmt(ir, cg->ast->kids[body->kids_off + s]);
                }
                int16_t res = ir_lower_expr(ir, cg->ast->nodes[cg->ast->kids[body->kids_off + body->kids_len - 1]].a);
                cg->inline_depth--;
                cg->inl_const_count = prev_ic;
                ir->n_vars = saved_v;
                return res;
            }
        }
        // Regular direct call
        if (ir->n_calls >= IR_MAX_CALLS - 1) { ir->overflow = true; return 0; }
        uint32_t cid = ir->n_calls++;
        ir->calls[cid].target_sym = n->sym;
        ir->calls[cid].nargs = (uint8_t)na;
        for (uint32_t i = 0; i < na; i++) {
            ir->calls[cid].args[i] = ir_lower_expr(ir, cg->ast->kids[n->kids_off + st_i + i]);
        }
        int16_t d = ir_new_vreg(ir);
        ir_emit(ir, IR_CALL, d, -1, -1, -1, cid, 0);
        return d;
    }
    default: {
        ir->overflow = true;
        return 0;
    }
    }
}

// Count pushes vs other uses of `sym` in `nd` (for safe loop-invariant push hoisting)
static void ir_scan_vec_push_uses(Cg *cg, uint32_t nd, uint32_t sym, int *pushes, int *other) {
    if (!nd) return;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_IDENT && n->sym == sym) { (*other)++; return; }
    if (n->kind == ND_CALL && n->sym) {
        const char *nm = strpool_get(cg->ast->sp, n->sym);
        uint32_t st_i = (n->op == 2) ? 1 : 0;
        uint32_t na = (n->kids_len > st_i) ? (n->kids_len - st_i) : 0;
        if ((strcmp(nm, "Vec32__push") == 0 || strcmp(nm, "Vec__push") == 0) && na == 2) {
            uint32_t vn = cg->ast->kids[n->kids_off + st_i];
            if (cg->ast->nodes[vn].kind == ND_IDENT && cg->ast->nodes[vn].sym == sym) {
                (*pushes)++;
                ir_scan_vec_push_uses(cg, cg->ast->kids[n->kids_off + st_i + 1], sym, pushes, other);
                return;
            }
        }
    }
    if (n->kind == ND_WHILE || n->kind == ND_FOR) {
        // Don't hoist pushes that happen inside a nested loop
        int p2 = 0, o2 = 0;
        ir_scan_vec_push_uses(cg, n->a, sym, &p2, &o2);
        ir_scan_vec_push_uses(cg, n->b, sym, &p2, &o2);
        ir_scan_vec_push_uses(cg, n->c, sym, &p2, &o2);
        if (p2 > 0 || o2 > 0) *other += 2;
        return;
    }
    ir_scan_vec_push_uses(cg, n->a, sym, pushes, other);
    ir_scan_vec_push_uses(cg, n->b, sym, pushes, other);
    ir_scan_vec_push_uses(cg, n->c, sym, pushes, other);
    for (uint32_t i = 0; i < n->kids_len; i++) {
        ir_scan_vec_push_uses(cg, cg->ast->kids[n->kids_off + i], sym, pushes, other);
    }
}

static void ir_lower_stmt(IrCtx *ir, uint32_t nd) {
    if (!nd || ir->overflow) return;
    Cg *cg = ir->cg;
    const Node *n = &cg->ast->nodes[nd];
    switch (n->kind) {
    case ND_EXPR_STMT:
        ir_lower_expr(ir, n->a);
        return;
    case ND_LET: {
        int16_t val = ir_lower_expr(ir, n->a);
        int16_t v = ir_new_vreg(ir);
        ir_emit(ir, IR_MOV, v, val, -1, -1, 0, 0);
        if (ir->n_vars < 128) {
            ir->var_syms[ir->n_vars] = n->sym;
            ir->var_vregs[ir->n_vars++] = v;
        } else ir->overflow = true;
        // Invalidate any fresh vec shadowed or whose capacity var is shadowed
        for (uint32_t fi = 0; fi < ir->n_fvec; fi++) {
            if (ir->fvec_syms[fi] == n->sym || ir->fvec_cap_sym[fi] == n->sym) ir->fvec_syms[fi] = 0;
        }
        // Track fresh `Vec32.with_cap(cap)` / `Vec.with_cap(cap)` for loop-invariant push hoisting (only at top level)
        if (ir->loop_depth == 0 && n->a && cg->ast->nodes[n->a].kind == ND_CALL && cg->ast->nodes[n->a].sym && ir->n_fvec < 16) {
            const Node *cn = &cg->ast->nodes[n->a];
            const char *cnm = strpool_get(cg->ast->sp, cn->sym);
            bool is32 = (strcmp(cnm, "Vec32__with_cap") == 0 || strcmp(cnm, "vec32_with_cap") == 0);
            bool is64 = (strcmp(cnm, "Vec__with_cap") == 0 || strcmp(cnm, "vec_with_cap") == 0);
            uint32_t st_i = (cn->op == 2) ? 1 : 0;
            if ((is32 || is64) && cn->kids_len == st_i + 1) {
                uint32_t carg = cg->ast->kids[cn->kids_off + st_i];
                int64_t cc = -1;
                uint32_t csym = 0;
                if (cg_eval_const_cg(cg, carg, 0, &cc) && cc >= 0) {
                    ir->fvec_syms[ir->n_fvec] = n->sym;
                    ir->fvec_cap_c[ir->n_fvec] = cc;
                    ir->fvec_cap_sym[ir->n_fvec] = 0;
                    ir->fvec_is32[ir->n_fvec] = is32;
                    ir->n_fvec++;
                } else if (cg->ast->nodes[carg].kind == ND_IDENT) {
                    csym = cg->ast->nodes[carg].sym;
                    ir->fvec_syms[ir->n_fvec] = n->sym;
                    ir->fvec_cap_c[ir->n_fvec] = -1;
                    ir->fvec_cap_sym[ir->n_fvec] = csym;
                    ir->fvec_is32[ir->n_fvec] = is32;
                    ir->n_fvec++;
                }
            }
        }
        return;
    }
    case ND_ASSIGN: {
        if (cg->ast->nodes[n->a].kind == ND_IDENT) {
            uint32_t asym = cg->ast->nodes[n->a].sym;
            for (uint32_t fi = 0; fi < ir->n_fvec; fi++) {
                if (ir->fvec_syms[fi] == asym || ir->fvec_cap_sym[fi] == asym) ir->fvec_syms[fi] = 0;
            }
            int16_t dst = ir_find_var(ir, asym);
            if (dst < 0) { ir->overflow = true; return; }
            if (n->op == TOK_ASSIGN) {
                int16_t val = ir_lower_expr(ir, n->b);
                ir_emit(ir, IR_MOV, dst, val, -1, -1, 0, 0);
            } else {
                int64_t imm = 0;
                if (cg_eval_const_cg(cg, n->b, 0, &imm) && x_is_i32(imm)) {
                    ir_emit(ir, (n->op == TOK_PLUS_EQ) ? IR_ADD_IMM : IR_SUB_IMM, dst, dst, -1, -1, imm, 0);
                } else {
                    int16_t val = ir_lower_expr(ir, n->b);
                    ir_emit(ir, (n->op == TOK_PLUS_EQ) ? IR_ADD : IR_SUB, dst, dst, val, -1, 0, 0);
                }
            }
            return;
        }
        if (cg->ast->nodes[n->a].kind == ND_INDEX) {
            const Node *ix = &cg->ast->nodes[n->a];
            int16_t dp;
            int16_t iv;
            if (!(ix->flags & 1)) {
                int16_t vv = ir_lower_expr(ir, ix->a);
                iv = ir_lower_expr(ir, ix->b);
                ir_emit(ir, IR_IDX_CHK, -1, vv, iv, -1, 0, 0);
                dp = ir_new_vreg(ir);
                ir_emit(ir, IR_LOAD64, dp, vv, -1, -1, 0, 0);
            } else {
                dp = ir_lower_vec_data(ir, ix->a);
                iv = ir_lower_expr(ir, ix->b);
            }
            int16_t val = ir_lower_expr(ir, n->b);
            ir_emit(ir, (ix->op == 4) ? IR_IDX_ST32 : IR_IDX_ST64, -1, dp, iv, val, 0, 0);
            return;
        }
        return;
    }
    case ND_IF: {
        int32_t l_else = ir_new_label(ir), l_end = ir_new_label(ir);
        ir_lower_branch(ir, n->a, l_else, false);
        ir_lower_stmt(ir, n->b);
        if (n->c) {
            ir_emit(ir, IR_JMP, -1, -1, -1, -1, l_end, 0);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_else, 0);
            ir_lower_stmt(ir, n->c);
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_end, 0);
        } else {
            ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_else, 0);
        }
        return;
    }
    case ND_WHILE: {
        // Multi-vector LICM: hoist `.data` pointers of all unmutated Vec/Vec<i32> indexed in this loop!
        uint32_t saved_licm = ir->n_licm;
        uint32_t hsyms[8]; uint32_t nh = 0;
        ir_collect_hoist_vecs(cg, n->b, hsyms, &nh);
        for (uint32_t hi = 0; hi < nh && ir->n_licm < 16; hi++) {
            if (ir_find_licm(ir, hsyms[hi]) >= 0) continue;
            if (ir_vec_mutated_in(cg, n->b, hsyms[hi]) || ir_vec_mutated_in(cg, n->a, hsyms[hi])) continue;
            int16_t vv = ir_find_var(ir, hsyms[hi]);
            if (vv < 0) continue;
            int16_t dp = ir_load_ahead(ir, vv);
            ir->licm_syms[ir->n_licm] = hsyms[hi];
            ir->licm_vregs[ir->n_licm++] = dp;
        }
        int32_t l_top = ir_new_label(ir), l_end = ir_new_label(ir);
        ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_top, 1); // aux=1 -> align loop header
        ir_lower_branch(ir, n->a, l_end, false);
        int d = ir->loop_depth++;
        ir->loop_cont[d] = l_top;
        ir->loop_brk[d] = l_end;
        ir_lower_stmt(ir, n->b);
        ir->loop_depth--;
        ir_emit(ir, IR_JMP, -1, -1, -1, -1, l_top, 0);
        ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_end, 0);
        ir->n_licm = saved_licm;
        return;
    }
    case ND_FOR: {
        uint32_t saved_v = ir->n_vars;
        uint32_t saved_licm = ir->n_licm;
        int16_t v_init = ir_lower_expr(ir, n->a);
        int16_t vend = ir_lower_expr(ir, n->b);
        // Auto-AVX2 L1-tiled loop interchange: `for p in 0..P { for i in 0..N { acc += v[i] ^ p } }`
        int64_t lo_c = -1;
        if (cg_eval_const_cg(cg, n->a, 0, &lo_c) && lo_c == 0 &&
            cg->ast->nodes[n->c].kind == ND_BLOCK && cg->ast->nodes[n->c].kids_len == 1) {
            const Node *in_for = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[n->c].kids_off]];
            int64_t in_lo = -1;
            if (in_for->kind == ND_FOR && in_for->op == 0 && !(in_for->flags & 1) &&
                cg_eval_const_cg(cg, in_for->a, 0, &in_lo) && in_lo == 0 &&
                cg->ast->nodes[in_for->c].kind == ND_BLOCK && cg->ast->nodes[in_for->c].kids_len == 1) {
                const Node *st = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[in_for->c].kids_off]];
                if (st->kind == ND_ASSIGN && st->op == TOK_PLUS_EQ && !(st->flags & 1) &&
                    st->a && cg->ast->nodes[st->a].kind == ND_IDENT && st->b &&
                    cg->ast->nodes[st->b].kind == ND_BINOP && cg->ast->nodes[st->b].op == TOK_CARET) {
                    uint32_t acc_sym = cg->ast->nodes[st->a].sym;
                    int16_t acc_v = ir_find_var(ir, acc_sym);
                    uint32_t ba = cg->ast->nodes[st->b].a, bb = cg->ast->nodes[st->b].b;
                    uint32_t idx_nd = 0, xor_nd = 0;
                    if (cg->ast->nodes[ba].kind == ND_INDEX && cg->ast->nodes[bb].kind == ND_IDENT && cg->ast->nodes[bb].sym == n->sym) {
                        idx_nd = ba; xor_nd = bb;
                    } else if (cg->ast->nodes[bb].kind == ND_INDEX && cg->ast->nodes[ba].kind == ND_IDENT && cg->ast->nodes[ba].sym == n->sym) {
                        idx_nd = bb; xor_nd = ba;
                    }
                    if (acc_v >= 0 && idx_nd && xor_nd && acc_sym != n->sym && acc_sym != in_for->sym) {
                        const Node *ix = &cg->ast->nodes[idx_nd];
                        int64_t dummy_n = 0;
                        bool n_invar = cg_eval_const_cg(cg, in_for->b, 0, &dummy_n) ||
                                       (cg->ast->nodes[in_for->b].kind == ND_IDENT && cg->ast->nodes[in_for->b].sym != n->sym);
                        if (n_invar && (ix->op == 4 || ix->op == 0) && (ix->flags & 1) &&
                            ix->a && cg->ast->nodes[ix->a].kind == ND_IDENT &&
                            ix->b && cg->ast->nodes[ix->b].kind == ND_IDENT && cg->ast->nodes[ix->b].sym == in_for->sym) {
                            int16_t dp = ir_vec_data_ahead(ir, ix->a);
                            int16_t nv = ir_lower_expr(ir, in_for->b);
                            ir_emit(ir, IR_AVX2_TILED, acc_v, dp, nv, vend, 0, (uint8_t)(ix->op == 4 ? 1 : 0));
                            return;
                        }
                    }
                }
            }
        }
        // Auto-AVX2 vectorize `for i in 0..end { acc += v[i] }` and `for i in 0..end { acc += v[i] ^ k }`
        if (lo_c == 0 &&
            cg->ast->nodes[n->c].kind == ND_BLOCK && cg->ast->nodes[n->c].kids_len == 1) {
            const Node *st = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[n->c].kids_off]];
            if (st->kind == ND_ASSIGN && st->op == TOK_PLUS_EQ && !(st->flags & 1) &&
                st->a && cg->ast->nodes[st->a].kind == ND_IDENT && st->b) {
                uint32_t acc_sym = cg->ast->nodes[st->a].sym;
                int16_t acc_v = ir_find_var(ir, acc_sym);
                uint32_t idx_nd = st->b;
                uint32_t xor_nd = 0;
                if (cg->ast->nodes[idx_nd].kind == ND_BINOP && cg->ast->nodes[idx_nd].op == TOK_CARET) {
                    uint32_t ba = cg->ast->nodes[idx_nd].a;
                    uint32_t bb = cg->ast->nodes[idx_nd].b;
                    if (cg->ast->nodes[ba].kind == ND_INDEX) { idx_nd = ba; xor_nd = bb; }
                    else if (cg->ast->nodes[bb].kind == ND_INDEX) { idx_nd = bb; xor_nd = ba; }
                }
                const Node *ix = &cg->ast->nodes[idx_nd];
                bool xor_ok = true;
                if (xor_nd && cg->ast->nodes[xor_nd].kind == ND_IDENT) {
                    uint32_t xs = cg->ast->nodes[xor_nd].sym;
                    if (xs == n->sym || xs == acc_sym) xor_ok = false;
                } else if (xor_nd && cg->ast->nodes[xor_nd].kind != ND_INT) {
                    xor_ok = false;
                }
                if (acc_v >= 0 && acc_sym != n->sym && xor_ok &&
                    ix->kind == ND_INDEX && (ix->op == 4 || ix->op == 0) &&
                    ix->a && cg->ast->nodes[ix->a].kind == ND_IDENT &&
                    ix->b && cg->ast->nodes[ix->b].kind == ND_IDENT && cg->ast->nodes[ix->b].sym == n->sym) {
                    if (!(ix->flags & 1)) {
                        int16_t vv = ir_lower_expr(ir, ix->a);
                        ir_emit(ir, IR_RANGE_CHK, -1, vv, vend, -1, 0, 0);
                    }
                    int16_t dp = ir_vec_data_ahead(ir, ix->a);
                    int16_t xv = xor_nd ? ir_lower_expr(ir, xor_nd) : -1;
                    uint8_t aux = (uint8_t)((ix->op == 4 ? 1 : 0) | (xor_nd ? 2 : 0));
                    ir_emit(ir, IR_AVX2_SUM, acc_v, dp, vend, xv, 0, aux);
                    return;
                }
            }
        }
        int16_t iv = ir_new_vreg(ir);
        ir_emit(ir, IR_MOV, iv, v_init, -1, -1, 0, 0);
        int16_t end_v = ir_new_vreg(ir);
        ir_emit(ir, IR_MOV, end_v, vend, -1, -1, 0, 0);
        if (ir->n_vars < 128) { ir->var_syms[ir->n_vars] = n->sym; ir->var_vregs[ir->n_vars++] = iv; }
        uint32_t hsyms[8]; uint32_t nh = 0;
        ir_collect_hoist_vecs(cg, n->c, hsyms, &nh);
        for (uint32_t hi = 0; hi < nh && ir->n_licm < 16; hi++) {
            if (ir_find_licm(ir, hsyms[hi]) >= 0) continue;
            if (ir_vec_mutated_in(cg, n->c, hsyms[hi])) continue;
            int16_t vv = ir_find_var(ir, hsyms[hi]);
            if (vv < 0) continue;
            int16_t dp = ir_load_ahead(ir, vv);
            ir->licm_syms[ir->n_licm] = hsyms[hi];
            ir->licm_vregs[ir->n_licm++] = dp;
        }
        // Hoist fresh with_cap vector pushes (top-level loop only, len==0, cap>=end, <=1 push/iter, no early exits)
        uint32_t saved_ph = ir->n_ph;
        if (lo_c == 0 && ir->loop_depth == 0 && !ir_has_early_exit(cg, n->c)) {
            int64_t hi_c = -1;
            bool has_hi_c = cg_eval_const_cg(cg, n->b, 0, &hi_c);
            uint32_t hi_sym = (cg->ast->nodes[n->b].kind == ND_IDENT) ? cg->ast->nodes[n->b].sym : 0;
            for (uint32_t fi = 0; fi < ir->n_fvec && ir->n_ph < 8; fi++) {
                uint32_t fsym = ir->fvec_syms[fi];
                if (!fsym) continue;
                bool cap_ok = (has_hi_c && ir->fvec_cap_c[fi] >= 0 && ir->fvec_cap_c[fi] >= hi_c) ||
                              (hi_sym && ir->fvec_cap_sym[fi] == hi_sym);
                if (!cap_ok) continue;
                int pushes = 0, other = 0;
                ir_scan_vec_push_uses(cg, n->c, fsym, &pushes, &other);
                if (pushes == 1 && other == 0) {
                    int16_t vv = ir_find_var(ir, fsym);
                    if (vv < 0) continue;
                    int16_t dp = ir_new_vreg(ir);
                    ir_emit(ir, IR_LOAD64, dp, vv, -1, -1, 0, 0);
                    // Check if the single push is unconditional at top-level of loop body (no break/continue/return)
                    bool uncond = false;
                    if (cg->ast->nodes[n->c].kind == ND_BLOCK) {
                        const Node *blk = &cg->ast->nodes[n->c];
                        bool has_cf = false;
                        for (uint32_t bi = 0; bi < blk->kids_len; bi++) {
                            const Node *bs = &cg->ast->nodes[cg->ast->kids[blk->kids_off + bi]];
                            if (bs->kind == ND_BREAK || bs->kind == ND_CONTINUE || bs->kind == ND_RETURN) has_cf = true;
                            uint32_t ex = (bs->kind == ND_EXPR_STMT) ? bs->a : cg->ast->kids[blk->kids_off + bi];
                            const Node *en = &cg->ast->nodes[ex];
                            if (en->kind == ND_CALL && en->sym) {
                                uint32_t sti = (en->op == 2) ? 1 : 0;
                                if (en->kids_len == sti + 2) {
                                    uint32_t vn = cg->ast->kids[en->kids_off + sti];
                                    if (cg->ast->nodes[vn].kind == ND_IDENT && cg->ast->nodes[vn].sym == fsym) uncond = true;
                                }
                            }
                        }
                        if (has_cf) uncond = false;
                    }
                    int16_t lv = iv;
                    if (!uncond) {
                        lv = ir_new_vreg(ir);
                        ir_emit(ir, IR_IMM, lv, -1, -1, -1, 0, 0);
                    }
                    ir->ph_syms[ir->n_ph] = fsym;
                    ir->ph_vec[ir->n_ph] = vv;
                    ir->ph_dp[ir->n_ph] = dp;
                    ir->ph_len[ir->n_ph] = lv;
                    ir->ph_is32[ir->n_ph] = ir->fvec_is32[fi];
                    ir->ph_fused[ir->n_ph] = uncond;
                    ir->ph_disp[ir->n_ph] = 0;
                    ir->n_ph++;
                    ir->fvec_syms[fi] = 0; // consumed
                }
            }
        }
        int32_t l_body = ir_new_label(ir), l_cont = ir_new_label(ir), l_end = ir_new_label(ir);
        ir_emit(ir, IR_JCC, -1, iv, end_v, -1, l_end, 0x8D); // jge end
        ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_body, 1);
        uint32_t saved_nonneg = ir->n_nonneg;
        if (lo_c >= 0 && ir->n_nonneg < 16) ir->nonneg_syms[ir->n_nonneg++] = n->sym;
        // 4x/8x unroll small straight-line counted loops when (hi_c - lo_c) is a multiple of 8/4 (e.g. fill loops)
        int64_t hi_c_u = -1;
        int unroll_k = 1;
        if (lo_c == 0 && cg_eval_const_cg(cg, n->b, 0, &hi_c_u) && hi_c_u >= 4 && (hi_c_u & 3) == 0 &&
            cg->ast->nodes[n->c].kind == ND_BLOCK && cg->ast->nodes[n->c].kids_len <= 3) {
            const Node *blk = &cg->ast->nodes[n->c];
            bool ok_u = true;
            for (uint32_t bi = 0; bi < blk->kids_len; bi++) {
                uint32_t bs = cg->ast->kids[blk->kids_off + bi];
                uint8_t bk = cg->ast->nodes[bs].kind;
                if ((bk != ND_ASSIGN && bk != ND_EXPR_STMT) || ir_stmt_has_cf(cg, bs)) { ok_u = false; break; }
            }
            if (ok_u) unroll_k = ((hi_c_u & 7) == 0 && blk->kids_len <= 2) ? 8 : 4;
        }
        // Check if loop variable n->sym is unused in n->c (e.g. `for _ in 0..N`) so unrolled pushes use disp8!
        int iv_pushes = 0, iv_uses = 0;
        if (unroll_k > 1 && n->sym) ir_scan_vec_push_uses(cg, n->c, n->sym, &iv_pushes, &iv_uses);
        bool disp_unroll = (unroll_k > 1 && iv_pushes == 0 && iv_uses == 0);
        if (disp_unroll) {
            for (uint32_t pi = saved_ph; pi < ir->n_ph; pi++) {
                if (!ir->ph_fused[pi] || !ir->ph_is32[pi]) { disp_unroll = false; break; }
            }
        }
        int d = ir->loop_depth++;
        ir->loop_cont[d] = l_cont;
        ir->loop_brk[d] = l_end;
        if (unroll_k > 1) {
            for (int u = 0; u < unroll_k; u++) {
                if (disp_unroll) {
                    for (uint32_t pi = saved_ph; pi < ir->n_ph; pi++) ir->ph_disp[pi] = u * 4;
                }
                ir_lower_stmt(ir, n->c);
                if (!disp_unroll && u + 1 < unroll_k) ir_emit(ir, IR_ADD_IMM, iv, iv, -1, -1, 1, 0);
            }
            if (disp_unroll) {
                for (uint32_t pi = saved_ph; pi < ir->n_ph; pi++) ir->ph_disp[pi] = 0;
            }
        } else {
            ir_lower_stmt(ir, n->c);
        }
        ir->loop_depth--;
        ir->n_nonneg = saved_nonneg;
        ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_cont, 0);
        ir_emit(ir, IR_ADD_IMM, iv, iv, -1, -1, disp_unroll ? unroll_k : 1, 0);
        ir_emit(ir, IR_JCC, -1, iv, end_v, -1, l_body, 0x8C); // jl body
        ir_emit(ir, IR_LABEL, -1, -1, -1, -1, l_end, 0);
        // Write back hoisted vector lengths once after the loop!
        for (uint32_t pi = saved_ph; pi < ir->n_ph; pi++) {
            ir_emit(ir, IR_STORE64, -1, ir->ph_vec[pi], ir->ph_len[pi], -1, 8, 0);
        }
        ir->n_ph = saved_ph;
        ir->n_licm = saved_licm;
        ir->n_vars = saved_v;
        return;
    }
    case ND_BREAK:
        if (ir->loop_depth > 0) ir_emit(ir, IR_JMP, -1, -1, -1, -1, ir->loop_brk[ir->loop_depth - 1], 0);
        return;
    case ND_CONTINUE:
        if (ir->loop_depth > 0) ir_emit(ir, IR_JMP, -1, -1, -1, -1, ir->loop_cont[ir->loop_depth - 1], 0);
        return;
    case ND_RETURN: {
        int16_t rv = n->a ? ir_lower_expr(ir, n->a) : -1;
        if (rv < 0) { rv = ir_new_vreg(ir); ir_emit(ir, IR_IMM, rv, -1, -1, -1, 0, 0); }
        ir_emit(ir, IR_RET, -1, rv, -1, -1, 0, 0);
        return;
    }
    case ND_BLOCK: {
        uint32_t saved_bv = ir->n_vars;
        for (uint32_t i = 0; i < n->kids_len; i++) ir_lower_stmt(ir, cg->ast->kids[n->kids_off + i]);
        if (n->op != 1) ir->n_vars = saved_bv;
        return;
    }
    default:
        ir_lower_expr(ir, nd);
        return;
    }
}

// Fast 2-pass SSA-like copy propagation + dead pure instruction elimination
static void ir_opt_copy_dce(IrCtx *ir, uint32_t nparams) {
    for (int pass = 0; pass < 2; pass++) {
        uint16_t defs[IR_MAX_VREGS];
        uint16_t uses[IR_MAX_VREGS];
        memset(defs, 0, sizeof(uint16_t) * (size_t)ir->n_vregs);
        memset(uses, 0, sizeof(uint16_t) * (size_t)ir->n_vregs);
        for (uint32_t p = 0; p < nparams && (int)p < ir->n_vregs; p++) defs[p] = 1;
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            IrInst *in = &ir->insts[i];
            if (in->op == IR_NOP) continue;
            if (in->dst >= 0) {
                defs[in->dst]++;
                if (in->op == IR_AVX2_SUM || in->op == IR_AVX2_TILED) uses[in->dst]++;
            }
            if (in->a >= 0) uses[in->a]++;
            if (in->b >= 0 && in->op != IR_JCC_IMM) uses[in->b]++;
            if (in->c >= 0) uses[in->c]++;
            if (in->op == IR_CALL) {
                IrCallInfo *ci = &ir->calls[in->imm];
                for (uint8_t k = 0; k < ci->nargs; k++) if (ci->args[k] >= 0) uses[ci->args[k]]++;
            }
        }
        int16_t repl[IR_MAX_VREGS];
        for (int v = 0; v < ir->n_vregs; v++) repl[v] = (int16_t)v;
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            IrInst *in = &ir->insts[i];
            if (in->op == IR_MOV && in->dst >= (int16_t)nparams && in->a >= 0 &&
                defs[in->dst] == 1 && defs[in->a] == 1) {
                int16_t root = in->a;
                while (repl[root] != root) root = repl[root];
                repl[in->dst] = root;
                in->op = IR_NOP;
            }
        }
        // Rewrite all uses through repl[] and eliminate dead pure ops
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            IrInst *in = &ir->insts[i];
            if (in->op == IR_NOP) continue;
            if (in->a >= 0) { int16_t r = in->a; while (repl[r] != r) r = repl[r]; in->a = r; }
            if (in->b >= 0 && in->op != IR_JCC_IMM) { int16_t r = in->b; while (repl[r] != r) r = repl[r]; in->b = r; }
            if (in->c >= 0) { int16_t r = in->c; while (repl[r] != r) r = repl[r]; in->c = r; }
            if (in->op == IR_CALL) {
                IrCallInfo *ci = &ir->calls[in->imm];
                for (uint8_t k = 0; k < ci->nargs; k++) {
                    if (ci->args[k] >= 0) { int16_t r = ci->args[k]; while (repl[r] != r) r = repl[r]; ci->args[k] = r; }
                }
            }
            if (in->dst >= 0 && uses[in->dst] == 0) {
                switch ((IrOp)in->op) {
                case IR_MOV: case IR_IMM: case IR_STR_LIT:
                case IR_ADD: case IR_SUB: case IR_MUL: case IR_AND: case IR_OR: case IR_XOR:
                case IR_SHL: case IR_SHR: case IR_ADD_IMM: case IR_SUB_IMM: case IR_MUL_IMM:
                case IR_AND_IMM: case IR_OR_IMM: case IR_XOR_IMM: case IR_SHL_IMM: case IR_SHR_IMM:
                case IR_NEG: case IR_NOT: case IR_ZEXT32: case IR_CMP_SET:
                    in->op = IR_NOP;
                    break;
                default: break;
                }
            }
        }
    }
}

// Tail-Recursive Accumulation Elimination (TRE-Add) on flat IR:
// Converts `...; r_c = call self(args); r_s = other + r_c; ret r_s` into an in-function loop!
static bool ir_opt_tre_add(IrCtx *ir, uint32_t fn_sym, uint32_t nparams, int16_t *out_acc_v) {
    *out_acc_v = -1;
    if (nparams == 0 || ir->n_insts < 4 || ir->n_insts + 40 >= IR_MAX_INSTS || ir->n_vregs + 8 >= IR_MAX_VREGS) return false;
    // Find last non-NOP instruction: must be IR_RET
    int i_ret = (int)ir->n_insts - 1;
    while (i_ret >= 0 && ir->insts[i_ret].op == IR_NOP) i_ret--;
    if (i_ret < 2 || ir->insts[i_ret].op != IR_RET) return false;
    int16_t ret_v = ir->insts[i_ret].a;

    // Previous non-NOP: must be IR_ADD dst == ret_v
    int i_add = i_ret - 1;
    while (i_add >= 0 && ir->insts[i_add].op == IR_NOP) i_add--;
    if (i_add < 1 || ir->insts[i_add].op != IR_ADD || ir->insts[i_add].dst != ret_v) return false;

    // Previous non-NOP: must be self IR_CALL whose dst is one of IR_ADD's operands
    int i_call = i_add - 1;
    while (i_call >= 0 && ir->insts[i_call].op == IR_NOP) i_call--;
    if (i_call < 0 || ir->insts[i_call].op != IR_CALL) return false;
    IrCallInfo *ci = &ir->calls[ir->insts[i_call].imm];
    if (ci->target_sym != fn_sym || ci->nargs != nparams) return false;
    int16_t call_v = ir->insts[i_call].dst;
    int16_t other_v = -1;
    if (ir->insts[i_add].a == call_v && ir->insts[i_add].b != call_v) other_v = ir->insts[i_add].b;
    else if (ir->insts[i_add].b == call_v && ir->insts[i_add].a != call_v) other_v = ir->insts[i_add].a;
    else return false;

    uint32_t n_rets = 0;
    for (int i = 0; i < i_call; i++) {
        if (ir->insts[i].op == IR_RET) n_rets++;
    }
    if ((uint32_t)i_call + n_rets + nparams * 2 + 8 >= IR_MAX_INSTS) return false;

    int16_t acc_v = ir_new_vreg(ir);
    int32_t l_tre = ir_new_label(ir);
    if (ir->overflow) return false;

    IrInst buf[IR_MAX_INSTS];
    uint32_t nb = 0;
    buf[nb++] = (IrInst){ IR_IMM, 0, acc_v, -1, -1, -1, 0 };
    buf[nb++] = (IrInst){ IR_LABEL, 1, -1, -1, -1, -1, l_tre };
    for (int i = 0; i < i_call; i++) {
        IrInst in = ir->insts[i];
        if (in.op == IR_RET) {
            buf[nb++] = (IrInst){ IR_ADD, 0, acc_v, acc_v, in.a, -1, 0 };
            buf[nb++] = (IrInst){ IR_RET, 0, -1, acc_v, -1, -1, 0 };
        } else {
            buf[nb++] = in;
        }
    }
    // Accumulate `other_v`, update changed params via temps to avoid clobbering, and jump to l_tre!
    buf[nb++] = (IrInst){ IR_ADD, 0, acc_v, acc_v, other_v, -1, 0 };
    int16_t tmp_args[6];
    for (uint32_t k = 0; k < nparams; k++) {
        if (ci->args[k] != (int16_t)k) {
            tmp_args[k] = ir_new_vreg(ir);
            buf[nb++] = (IrInst){ IR_MOV, 0, tmp_args[k], ci->args[k], -1, -1, 0 };
        } else {
            tmp_args[k] = (int16_t)k;
        }
    }
    for (uint32_t k = 0; k < nparams; k++) {
        if (tmp_args[k] != (int16_t)k) {
            buf[nb++] = (IrInst){ IR_MOV, 0, (int16_t)k, tmp_args[k], -1, -1, 0 };
        }
    }
    buf[nb++] = (IrInst){ IR_JMP, 0, -1, -1, -1, -1, l_tre };
    memcpy(ir->insts, buf, nb * sizeof(IrInst));
    ir->n_insts = nb;
    *out_acc_v = acc_v;
    return true;
}

// Linear-Scan Register Allocator over 11 GPRs (7 caller-saved + 4 callee-saved; RAX/RCX dedicated scratch)
static void ir_regalloc(IrCtx *ir, uint32_t nparams) {
    static const int8_t CALLER_REGS[7] = { RDI, RSI, R8, R9, R10, R11, RDX };
    static const int8_t CALLEE_REGS[4] = { RBX, R12, R13, R14 };

    int32_t v_start[IR_MAX_VREGS];
    int32_t v_end[IR_MAX_VREGS];
    bool v_call[IR_MAX_VREGS];
    int32_t lbl_pos[IR_MAX_LABELS];

    for (int i = 0; i < ir->n_vregs; i++) {
        v_start[i] = (i < (int)nparams) ? -1 : 1000000;
        v_end[i] = (i < (int)nparams) ? 0 : -1;
        v_call[i] = false;
        ir->v_reg[i] = -1;
        ir->v_spill[i] = 0;
    }
    for (int i = 0; i < ir->n_labels; i++) lbl_pos[i] = -1;
    ir->has_call = false;

    for (uint32_t i = 0; i < ir->n_insts; i++) {
        IrInst *in = &ir->insts[i];
        int32_t p = (int32_t)i;
        if (in->op == IR_LABEL && in->imm >= 0 && in->imm < ir->n_labels) lbl_pos[in->imm] = p;
        if (in->dst >= 0) { if (p < v_start[in->dst]) v_start[in->dst] = p; if (p > v_end[in->dst]) v_end[in->dst] = p; }
        if (in->a >= 0)   { if (p < v_start[in->a])   v_start[in->a] = p;   if (p > v_end[in->a])   v_end[in->a] = p; }
        if (in->b >= 0 && in->op != IR_JCC_IMM) {
            if (p < v_start[in->b]) v_start[in->b] = p; if (p > v_end[in->b]) v_end[in->b] = p;
        }
        if (in->c >= 0)   { if (p < v_start[in->c])   v_start[in->c] = p;   if (p > v_end[in->c])   v_end[in->c] = p; }
        if (in->op == IR_CALL) {
            ir->has_call = true;
            IrCallInfo *ci = &ir->calls[in->imm];
            for (uint8_t k = 0; k < ci->nargs; k++) {
                int16_t av = ci->args[k];
                if (av >= 0) { if (p < v_start[av]) v_start[av] = p; if (p > v_end[av]) v_end[av] = p; }
            }
        }
    }

    // Extend live intervals across backward loop branches (fixpoint)
    for (int pass = 0; pass < 4; pass++) {
        bool ch = false;
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            IrInst *in = &ir->insts[i];
            int32_t tgt = -1;
            if (in->op == IR_JMP || in->op == IR_JCC || in->op == IR_JZ || in->op == IR_JNZ) tgt = (int32_t)in->imm;
            else if (in->op == IR_JCC_IMM) tgt = (int32_t)in->b;
            if (tgt >= 0 && tgt < ir->n_labels && lbl_pos[tgt] >= 0 && lbl_pos[tgt] < (int32_t)i) {
                int32_t lp = lbl_pos[tgt];
                for (int v = 0; v < ir->n_vregs; v++) {
                    if (v_start[v] <= lp && v_end[v] >= lp && v_end[v] < (int32_t)i) {
                        v_end[v] = (int32_t)i;
                        ch = true;
                    }
                }
            }
        }
        if (!ch) break;
    }

    // Mark vregs live across any IR_CALL (skipping vregs unconditionally overwritten before next use/branch)
    for (uint32_t i = 0; i < ir->n_insts; i++) {
        if (ir->insts[i].op == IR_CALL) {
            int32_t p = (int32_t)i;
            for (int v = 0; v < ir->n_vregs; v++) {
                if (v_start[v] < p && v_end[v] > p) {
                    bool live = true;
                    for (uint32_t q = i + 1; q < ir->n_insts; q++) {
                        IrInst *qi = &ir->insts[q];
                        if (qi->op == IR_NOP) continue;
                        if (qi->op == IR_LABEL || qi->op == IR_JMP || qi->op == IR_JCC ||
                            qi->op == IR_JCC_IMM || qi->op == IR_JZ || qi->op == IR_JNZ || qi->op == IR_RET) break;
                        bool used = (qi->a == v) || (qi->b == v && qi->op != IR_JCC_IMM) || (qi->c == v) ||
                                    ((qi->op == IR_AVX2_SUM || qi->op == IR_AVX2_TILED) && qi->dst == v);
                        if (!used && qi->op == IR_CALL) {
                            IrCallInfo *ci = &ir->calls[qi->imm];
                            for (uint8_t k = 0; k < ci->nargs; k++) if (ci->args[k] == v) used = true;
                        }
                        if (used) break;
                        if (qi->dst == v) { live = false; break; }
                    }
                    if (live) v_call[v] = true;
                }
            }
        }
    }

    // Sort vregs by v_start ascending
    int16_t order[IR_MAX_VREGS];
    int n_ord = 0;
    for (int v = 0; v < ir->n_vregs; v++) {
        if (v_end[v] >= v_start[v]) order[n_ord++] = (int16_t)v;
    }
    for (int i = 1; i < n_ord; i++) {
        int16_t key = order[i];
        int j = i - 1;
        while (j >= 0 && v_start[order[j]] > v_start[key]) { order[j + 1] = order[j]; j--; }
        order[j + 1] = key;
    }

    // Check if any div/mod instruction uses RDX implicitly; if so, avoid RDX until all other 10 regs are busy!
    bool has_rdx_op = false;
    for (uint32_t i = 0; i < ir->n_insts; i++) {
        uint8_t op = ir->insts[i].op;
        if (op == IR_UMOD_CONST || op == IR_MOD_CONST || op == IR_DIV_CONST || op == IR_SDIV || op == IR_SMOD) {
            has_rdx_op = true; break;
        }
    }

    // Linear scan allocation
    int16_t active[16];
    int n_act = 0;
    bool reg_busy[16] = {false};
    for (int k = 0; k < 4; k++) ir->used_cs[k] = false;
    ir->n_spills = 0;

    for (int oi = 0; oi < n_ord; oi++) {
        int16_t v = order[oi];
        // Expire intervals ending strictly before v_start[v] (or <= if not same inst)
        int w = 0;
        for (int a = 0; a < n_act; a++) {
            int16_t av = active[a];
            if (v_end[av] < v_start[v]) {
                reg_busy[ir->v_reg[av]] = false;
            } else {
                active[w++] = av;
            }
        }
        n_act = w;

        int8_t chosen = -1;
        // Dead-operand coalescing: if v is defined by a 2-op ALU and operand `a` dies right at v_start[v], reuse a's reg!
        if (v_start[v] >= 0 && v_start[v] < (int32_t)ir->n_insts) {
            IrInst *di = &ir->insts[v_start[v]];
            if (di->dst == v && di->a >= 0 && di->a != di->b && v_end[di->a] == v_start[v]) {
                int8_t ar = ir->v_reg[di->a];
                bool is_cs = (ar == RBX || ar == R12 || ar == R13 || ar == R14);
                if (ar >= 0 && (!v_call[v] || is_cs) && (!has_rdx_op || ar != RDX)) {
                    switch ((IrOp)di->op) {
                    case IR_MOV: case IR_ADD: case IR_SUB: case IR_AND: case IR_OR: case IR_XOR:
                    case IR_ADD_IMM: case IR_SUB_IMM: case IR_AND_IMM: case IR_OR_IMM: case IR_XOR_IMM:
                    case IR_SHL_IMM: case IR_SHR_IMM: case IR_NEG: case IR_ZEXT32:
                        chosen = ar;
                        // Remove di->a from active[] since it's handed off to v
                        for (int a = 0; a < n_act; a++) {
                            if (active[a] == di->a) { active[a] = active[--n_act]; break; }
                        }
                        break;
                    default: break;
                    }
                }
            }
        }
        if (chosen < 0 && !v_call[v]) {
            int n_try = has_rdx_op ? 6 : 7; // skip RDX when div/mod present
            for (int r = 0; r < n_try; r++) {
                if (!reg_busy[CALLER_REGS[r]]) { chosen = CALLER_REGS[r]; break; }
            }
        }
        if (chosen < 0) {
            for (int r = 0; r < 4; r++) {
                if (!reg_busy[CALLEE_REGS[r]]) { chosen = CALLEE_REGS[r]; ir->used_cs[r] = true; break; }
            }
        }
        if (chosen < 0 && !v_call[v] && has_rdx_op && !reg_busy[RDX]) {
            chosen = RDX;
        }
        if (chosen >= 0) {
            ir->v_reg[v] = chosen;
            if (chosen == RDX) ir->rdx_used = true;
            reg_busy[chosen] = true;
            active[n_act++] = v;
        } else {
            // Spill furthest-ending active interval if it ends later than v (and matches call-crossing constraint)
            int best_a = -1;
            int32_t best_end = v_end[v];
            for (int a = 0; a < n_act; a++) {
                int16_t av = active[a];
                int8_t ar = ir->v_reg[av];
                bool is_cs = (ar == RBX || ar == R12 || ar == R13 || ar == R14);
                if (v_call[v] && !is_cs) continue;
                if (v_end[av] > best_end) { best_end = v_end[av]; best_a = a; }
            }
            if (best_a >= 0) {
                int16_t sv = active[best_a];
                ir->v_reg[v] = ir->v_reg[sv];
                ir->v_reg[sv] = -1;
                ir->n_spills++;
                ir->v_spill[sv] = -(ir->n_spills * 8);
                active[best_a] = v;
            } else {
                ir->n_spills++;
                ir->v_spill[v] = -(ir->n_spills * 8);
            }
        }
    }
}

// Helpers to load/store any vreg into/from a physical register (RAX/RCX scratch)
static int ir_load_v(IrCtx *ir, CodeBuf *cb, int16_t v, int scratch) {
    if (ir->v_reg[v] >= 0) return ir->v_reg[v];
    x_load64(cb, scratch, RBP, ir->v_spill[v]);
    return scratch;
}

static void ir_store_v(IrCtx *ir, CodeBuf *cb, int16_t v, int src) {
    if (ir->v_reg[v] >= 0) {
        if (ir->v_reg[v] != src) x_mov_rr(cb, ir->v_reg[v], src);
    } else {
        x_store64(cb, RBP, ir->v_spill[v], src);
    }
}

static void ir_emit_epilogue(IrCtx *ir, CodeBuf *cb, bool frameless, const int32_t cs_offs[4]) {
    static const int8_t CALLEE_REGS[4] = { RBX, R12, R13, R14 };
    if (!frameless) {
        for (int k = 0; k < 4; k++) {
            if (ir->used_cs[k]) x_load64(cb, CALLEE_REGS[k], RBP, cs_offs[k]);
        }
        x_mov_rr(cb, RSP, RBP);
        x_pop(cb, RBP);
    }
    x_ret(cb);
}

// Compile one function via flat 3-address IR + 11-GPR Linear-Scan Register Allocation!
static bool cg_try_compile_fn_ir(Cg *cg, CgFn *fn, bool pad_slot) {
    if (cg->opt_level < 2 || pad_slot) return false;
    const Node *n = &cg->ast->nodes[fn->node];
    if (n->b != 0 || n->c != 0 || n->kids_len > 6 || !n->a) return false;
    if (!ir_node_eligible(cg, n->a)) return false;

    IrCtx *ir = (IrCtx *)calloc(1, sizeof(IrCtx));
    ir->cg = cg;
    for (uint32_t i = 0; i < n->kids_len; i++) {
        uint32_t ps = cg->ast->nodes[cg->ast->kids[n->kids_off + i]].sym;
        int16_t pv = ir_new_vreg(ir);
        ir->var_syms[ir->n_vars] = ps;
        ir->var_vregs[ir->n_vars++] = pv;
    }
    ir_lower_stmt(ir, n->a);
    if (ir->overflow || ir->n_insts == 0) { free(ir); return false; }

    ir_opt_copy_dce(ir, n->kids_len);
    int16_t tre_acc_v = -1;
    bool tre_active = ir_opt_tre_add(ir, fn->name, n->kids_len, &tre_acc_v);
    if (tre_active) ir_opt_copy_dce(ir, n->kids_len);
    ir_regalloc(ir, n->kids_len);

    CodeBuf *cb = &cg->code;
    fn->code_off = cb->len;
    static const int8_t CALLEE_REGS[4] = { RBX, R12, R13, R14 };
    int n_cs = 0;
    for (int k = 0; k < 4; k++) if (ir->used_cs[k]) n_cs++;
    bool frameless = (!ir->has_call && ir->n_spills == 0 && n_cs == 0);

    // Adjust spill offsets to sit below callee-saved save slots
    int32_t cs_offs[4] = {0, 0, 0, 0};
    int32_t cur_slot = 0;
    for (int k = 0; k < 4; k++) {
        if (ir->used_cs[k]) { cur_slot++; cs_offs[k] = -(cur_slot * 8); }
    }
    for (int v = 0; v < ir->n_vregs; v++) {
        if (ir->v_reg[v] < 0 && ir->v_spill[v] != 0) ir->v_spill[v] -= cur_slot * 8;
    }
    int32_t total_slots = cur_slot + ir->n_spills;
    int32_t frame_bytes = ((total_slots * 8) + 15) & ~15;

    // Frameless Leaf Shrink-Wrap: emit pure leaf early-return guard BEFORE prologue/callee-saved saves!
    uint32_t body_start_idx = 0;
    if (!frameless && n->kids_len <= 5) {
        uint32_t sw_s = tre_active ? 2 : 0;
        while (sw_s < ir->n_insts && ir->insts[sw_s].op == IR_NOP) sw_s++;
        int i_ret = -1, i_lbl = -1, i_jmp = -1;
        int32_t l_slow = -1;
        for (uint32_t k = sw_s; k < ir->n_insts && k < sw_s + 16; k++) {
            if (ir->insts[k].op == IR_RET) { i_ret = (int)k; break; }
        }
        if (i_ret > (int)sw_s) {
            uint32_t k2 = (uint32_t)i_ret + 1;
            while (k2 < ir->n_insts && ir->insts[k2].op == IR_NOP) k2++;
            if (k2 < ir->n_insts && ir->insts[k2].op == IR_LABEL) {
                i_lbl = (int)k2;
                l_slow = (int32_t)ir->insts[k2].imm;
            }
        }
        if (i_lbl > 0) {
            // Build free scratch register pool excluding incoming ARG_REGS[0..nparams-1]
            static const int8_t POOL[7] = { R10, R11, R9, R8, RDX, RSI, RDI };
            int8_t free_r[7]; int n_free = 0;
            for (int pi = 0; pi < 7; pi++) {
                bool in_arg = false;
                for (uint32_t a = 0; a < n->kids_len; a++) if (POOL[pi] == ARG_REGS[a]) in_arg = true;
                if (!in_arg) free_r[n_free++] = POOL[pi];
            }
            // Compute last use of each vreg inside sw_s..i_ret so dead temps can reuse free scratch regs!
            int sw_last[IR_MAX_VREGS];
            for (int v = 0; v < ir->n_vregs; v++) sw_last[v] = -1;
            for (int k = (int)sw_s; k <= i_ret; k++) {
                IrInst *in = &ir->insts[k];
                if (in->op == IR_NOP) continue;
                if (tre_active && in->op == IR_ADD && in->dst == tre_acc_v && in->a == tre_acc_v) {
                    if (in->b >= 0) sw_last[in->b] = i_ret;
                    continue;
                }
                if (tre_active && in->op == IR_RET && in->a == tre_acc_v) continue;
                if (in->a >= 0) sw_last[in->a] = k;
                if (in->b >= 0 && in->op != IR_JCC_IMM) sw_last[in->b] = k;
                if (in->c >= 0) sw_last[in->c] = k;
            }
            int8_t sw_reg[IR_MAX_VREGS];
            for (int v = 0; v < ir->n_vregs; v++) sw_reg[v] = -1;
            for (uint32_t a = 0; a < n->kids_len; a++) sw_reg[a] = (int8_t)ARG_REGS[a];
            bool free_busy[7] = {false};
            int16_t free_owner[7] = {-1,-1,-1,-1,-1,-1,-1};
            bool sw_ok = true;
            for (int k = (int)sw_s; k <= i_ret && sw_ok; k++) {
                IrInst *in = &ir->insts[k];
                if (in->op == IR_NOP) continue;
                // Expire any scratch temp whose last use was strictly before k
                for (int fi = 0; fi < n_free; fi++) {
                    if (free_busy[fi] && free_owner[fi] >= 0 && sw_last[free_owner[fi]] < k) {
                        free_busy[fi] = false;
                        free_owner[fi] = -1;
                    }
                }
                if (in->op == IR_CALL || in->op == IR_AVX2_SUM || in->op == IR_AVX2_TILED || in->op == IR_LABEL ||
                    in->op == IR_JMP || in->op == IR_VEC32_PUSH || in->op == IR_VEC64_PUSH ||
                    in->op == IR_IDX_ST32 || in->op == IR_IDX_ST64 ||
                    in->op == IR_IDX_CHK || in->op == IR_RANGE_CHK) { sw_ok = false; break; }
                bool is_jcc = (in->op == IR_JCC || in->op == IR_JCC_IMM || in->op == IR_JZ || in->op == IR_JNZ);
                if (is_jcc) {
                    int32_t tgt = (in->op == IR_JCC_IMM) ? (int32_t)in->b : (int32_t)in->imm;
                    if (tgt != l_slow) { sw_ok = false; break; }
                    if (i_jmp < 0) i_jmp = k;
                }
                if (i_jmp < 0 && (in->op == IR_STORE64 ||
                                  in->op == IR_DS_ALLOC_C || in->op == IR_ALLOC_C)) { sw_ok = false; break; }
                // Skip TRE-Add `acc_v = acc_v + v` right before `ret acc_v` (on entry acc_v == 0)
                if (tre_active && in->op == IR_ADD && in->dst == tre_acc_v && in->a == tre_acc_v) continue;
                if (tre_active && in->op == IR_RET && in->a == tre_acc_v) continue;
                if (in->a >= 0 && sw_reg[in->a] < 0) { sw_ok = false; break; }
                if (in->op == IR_MOD_CONST) {
                    if (n->kids_len >= 3 || sw_reg[in->a] == RDX) { sw_ok = false; break; }
                    for (int fi = 0; fi < n_free; fi++) {
                        if (free_busy[fi] && free_r[fi] == RDX) { sw_ok = false; break; }
                    }
                    if (!sw_ok) break;
                }
                if (in->op == IR_DIV_CONST || in->op == IR_UMOD_CONST || in->op == IR_SDIV || in->op == IR_SMOD ||
                    in->op == IR_MUL || in->op == IR_MUL_IMM || in->op == IR_SHL || in->op == IR_SHR ||
                    in->op == IR_NEG || in->op == IR_NOT || in->op == IR_CMP_SET || in->op == IR_STR_LIT) { sw_ok = false; break; }
                if (in->b >= 0 && in->op != IR_JCC_IMM && sw_reg[in->b] < 0) { sw_ok = false; break; }
                if (in->c >= 0 && sw_reg[in->c] < 0) { sw_ok = false; break; }
                // Also allow reusing operand `a`'s scratch reg if k is its last use (safe: read a -> write dst before reading b)!
                for (int fi = 0; fi < n_free; fi++) {
                    if (free_busy[fi] && free_owner[fi] >= 0 && sw_last[free_owner[fi]] == k) {
                        if (free_owner[fi] == in->a && in->a != in->b && in->a != in->c && in->op != IR_MOD_CONST) {
                            free_busy[fi] = false;
                            free_owner[fi] = -1;
                        }
                    }
                }
                if (in->dst >= 0) {
                    if (in->dst < (int16_t)n->kids_len) { sw_ok = false; break; }
                    if (sw_reg[in->dst] < 0) {
                        int pick = -1;
                        for (int fi = 0; fi < n_free; fi++) { if (!free_busy[fi]) { pick = fi; break; } }
                        if (pick < 0) { sw_ok = false; break; }
                        sw_reg[in->dst] = free_r[pick];
                        free_busy[pick] = true;
                        free_owner[pick] = in->dst;
                    }
                }
            }
            if (sw_ok && i_jmp >= 0) {
                int8_t saved_vreg[IR_MAX_VREGS];
                memcpy(saved_vreg, ir->v_reg, (size_t)ir->n_vregs);
                bool saved_rdx = ir->rdx_used;
                memcpy(ir->v_reg, sw_reg, (size_t)ir->n_vregs);
                ir->rdx_used = (n->kids_len >= 3); // preserve RDX if param2 is in RDX
                uint32_t sw_jp[16]; int n_sw_jp = 0;
                int16_t tre_ret_v = -1;
                for (int k = (int)sw_s; k <= i_ret; k++) {
                    IrInst *in = &ir->insts[k];
                    if (in->op == IR_NOP) continue;
                    if (tre_active && in->op == IR_ADD && in->dst == tre_acc_v && in->a == tre_acc_v) {
                        tre_ret_v = in->b;
                        continue;
                    }
                    switch ((IrOp)in->op) {
                    case IR_MOV: { int ra = sw_reg[in->a]; ir_store_v(ir, cb, in->dst, ra); break; }
                    case IR_IMM: { x_mov_ri64(cb, sw_reg[in->dst], in->imm); break; }
                    case IR_ADD: case IR_SUB: case IR_AND: case IR_OR: case IR_XOR: {
                        int dr = sw_reg[in->dst], ra = sw_reg[in->a], rb = sw_reg[in->b];
                        if (dr == rb && dr != ra) {
                            if (in->op == IR_SUB) { x_mov_rr(cb, RAX, rb); rb = RAX; x_mov_rr(cb, dr, ra); }
                            else { int tmp = ra; ra = rb; rb = tmp; }
                        } else if (dr != ra) {
                            x_mov_rr(cb, dr, ra);
                        }
                        if (in->op == IR_ADD) x_add_rr(cb, dr, rb);
                        else if (in->op == IR_SUB) x_sub_rr(cb, dr, rb);
                        else if (in->op == IR_AND) x_and_rr(cb, dr, rb);
                        else if (in->op == IR_OR)  x_or_rr(cb, dr, rb);
                        else                       x_xor_rr(cb, dr, rb);
                        break;
                    }
                    case IR_ADD_IMM: case IR_SUB_IMM: case IR_AND_IMM: case IR_OR_IMM: case IR_XOR_IMM: {
                        int dr = sw_reg[in->dst], ra = sw_reg[in->a];
                        if (dr != ra) x_mov_rr(cb, dr, ra);
                        int alu = (in->op == IR_ADD_IMM) ? 0 : (in->op == IR_SUB_IMM) ? 5 :
                                  (in->op == IR_AND_IMM) ? 4 : (in->op == IR_OR_IMM) ? 1 : 6;
                        x_alu_ri(cb, alu, dr, (int32_t)in->imm);
                        break;
                    }
                    case IR_SHL_IMM: case IR_SHR_IMM: {
                        int dr = sw_reg[in->dst], ra = sw_reg[in->a];
                        if (dr != ra) x_mov_rr(cb, dr, ra);
                        x_shift_ri(cb, (in->op == IR_SHL_IMM) ? 4 : 5, dr, (int)in->imm);
                        break;
                    }
                    case IR_ZEXT32: {
                        int dr = sw_reg[in->dst], ra = sw_reg[in->a];
                        uint8_t rx = (uint8_t)(((ra >= 8) ? 4 : 0) | ((dr >= 8) ? 1 : 0));
                        if (rx) emit1(cb, (uint8_t)(0x40 | rx));
                        emit2(cb, 0x89, (uint8_t)(0xC0 | ((ra & 7) << 3) | (dr & 7)));
                        break;
                    }
                    case IR_LOAD64: { x_load64(cb, sw_reg[in->dst], sw_reg[in->a], (int32_t)in->imm); break; }
                    case IR_STORE64: { x_store64(cb, sw_reg[in->a], (int32_t)in->imm, sw_reg[in->b]); break; }
                    case IR_IDX_LD32: { x_load32s_sib(cb, sw_reg[in->dst], sw_reg[in->a], sw_reg[in->b]); break; }
                    case IR_IDX_LD64: { x_load64_sib(cb, sw_reg[in->dst], sw_reg[in->a], sw_reg[in->b], 3); break; }
                    case IR_MOD_CONST: {
                        int ra = sw_reg[in->a];
                        int64_t mm = 0; int ms = 0;
                        cg_magic_s64(in->imm, &mm, &ms);
                        x_mov_rr(cb, RAX, ra);
                        x_mov_ri64(cb, RCX, mm);
                        emit3(cb, 0x48, 0xF7, 0xE9); // imul rcx -> rdx:rax
                        if (mm < 0) x_add_rr(cb, RDX, ra);
                        if (ms > 0) x_shift_ri(cb, 7, RDX, ms);
                        x_mov_rr(cb, RCX, ra);
                        x_shift_ri(cb, 5, RCX, 63);
                        x_add_rr(cb, RDX, RCX);
                        x_imul_ri(cb, RDX, RDX, (int32_t)in->imm);
                        x_mov_rr(cb, RAX, ra);
                        x_sub_rr(cb, RAX, RDX);
                        ir_store_v(ir, cb, in->dst, RAX);
                        break;
                    }
                    case IR_DS_ALLOC_C: case IR_ALLOC_C: {
                        int32_t ptr_off = (in->op == IR_DS_ALLOC_C) ? BSS_DS_PTR : BSS_ARENA_PTR;
                        int32_t end_off = (in->op == IR_DS_ALLOC_C) ? BSS_DS_END : BSS_ARENA_END;
                        uint32_t rt_sym = (in->op == IR_DS_ALLOC_C) ? SYM_RT_DS_ALLOC : SYM_RT_ALLOC;
                        x_load64(cb, RAX, R15, ptr_off);
                        x_mov_rr(cb, RCX, RAX);
                        x_add_ri(cb, RCX, (int32_t)in->imm);
                        emit3(cb, 0x49, 0x3B, 0x4F); emit1(cb, (uint8_t)end_off);
                        uint32_t j_slow = x_jcc_placeholder(cb, 0x87);
                        x_store64(cb, R15, ptr_off, RCX);
                        uint32_t j_done = x_jmp_placeholder(cb);
                        x_patch_rel32(cb, j_slow, cb->len);
                        static const int8_t CS7[7] = { RDI, RSI, RDX, R8, R9, R10, R11 };
                        for (int ci = 0; ci < 7; ci++) x_push(cb, CS7[ci]);
                        x_mov_ri64(cb, RDI, in->imm);
                        uint32_t pos = x_call_placeholder(cb);
                        cg_add_call_reloc(cg, pos, rt_sym);
                        for (int ci = 6; ci >= 0; ci--) x_pop_reg(cb, CS7[ci]);
                        x_patch_rel32(cb, j_done, cb->len);
                        ir_store_v(ir, cb, in->dst, RAX);
                        break;
                    }
                    case IR_JCC: {
                        x_cmp_rr(cb, sw_reg[in->a], sw_reg[in->b]);
                        sw_jp[n_sw_jp++] = x_jcc_placeholder(cb, in->aux);
                        break;
                    }
                    case IR_JCC_IMM: {
                        int ra = sw_reg[in->a];
                        if (in->imm == 0) x_test_rr(cb, ra, ra);
                        else x_alu_ri(cb, 7, ra, (int32_t)in->imm);
                        sw_jp[n_sw_jp++] = x_jcc_placeholder(cb, in->aux);
                        break;
                    }
                    case IR_JZ: case IR_JNZ: {
                        x_test_rr(cb, sw_reg[in->a], sw_reg[in->a]);
                        sw_jp[n_sw_jp++] = x_jcc_placeholder(cb, (in->op == IR_JZ) ? 0x84 : 0x85);
                        break;
                    }
                    case IR_RET: {
                        int16_t rv = (tre_active && in->a == tre_acc_v && tre_ret_v >= 0) ? tre_ret_v : in->a;
                        if (sw_reg[rv] != RAX) x_mov_rr(cb, RAX, sw_reg[rv]);
                        x_ret(cb);
                        break;
                    }
                    default: break;
                    }
                }
                memcpy(ir->v_reg, saved_vreg, (size_t)ir->n_vregs);
                ir->rdx_used = saved_rdx;
                for (int pi = 0; pi < n_sw_jp; pi++) x_patch_rel32(cb, sw_jp[pi], cb->len);
                // If not TRE and no vreg defined in sw_s..i_ret is used after i_lbl, skip re-testing guard!
                if (!tre_active) {
                    bool reused = false;
                    for (uint32_t k = (uint32_t)i_lbl + 1; k < ir->n_insts && !reused; k++) {
                        IrInst *in = &ir->insts[k];
                        if (in->op == IR_NOP) continue;
                        if (in->a >= (int16_t)n->kids_len && sw_reg[in->a] >= 0) reused = true;
                        if (in->b >= (int16_t)n->kids_len && in->op != IR_JCC_IMM && sw_reg[in->b] >= 0) reused = true;
                        if (in->c >= (int16_t)n->kids_len && sw_reg[in->c] >= 0) reused = true;
                        if (in->op == IR_CALL) {
                            IrCallInfo *ci = &ir->calls[in->imm];
                            for (uint8_t a = 0; a < ci->nargs; a++) {
                                if (ci->args[a] >= (int16_t)n->kids_len && sw_reg[ci->args[a]] >= 0) reused = true;
                            }
                        }
                    }
                    if (!reused) body_start_idx = (uint32_t)i_lbl + 1;
                }
            }
        }
    }

    if (!frameless) {
        x_push(cb, RBP);
        x_mov_rr(cb, RBP, RSP);
        if (frame_bytes > 0) {
            if (frame_bytes <= 127) { emit4(cb, 0x48, 0x83, 0xEC, (uint8_t)frame_bytes); }
            else { emit3(cb, 0x48, 0x81, 0xEC); emit_u32(cb, (uint32_t)frame_bytes); }
        }
        for (int k = 0; k < 4; k++) {
            if (ir->used_cs[k]) x_store64(cb, RBP, cs_offs[k], CALLEE_REGS[k]);
        }
    }

    // Move incoming ABI parameters (RDI, RSI, RDX, RCX, R8, R9) into allocated vregs without clobbering!
    if (n->kids_len > 0) {
        // First copy any param coming from a reg that is also a destination of another param via stack/scratch
        bool conflict = false;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            int8_t dr = ir->v_reg[i];
            if (dr < 0 || dr == ARG_REGS[i]) continue;
            for (uint32_t j = i + 1; j < n->kids_len; j++) {
                if (dr == ARG_REGS[j]) { conflict = true; break; }
            }
        }
        if (conflict) {
            for (uint32_t i = 0; i < n->kids_len; i++) x_push(cb, ARG_REGS[i]);
            for (int i = (int)n->kids_len - 1; i >= 0; i--) {
                x_pop_reg(cb, RAX);
                ir_store_v(ir, cb, (int16_t)i, RAX);
            }
        } else {
            for (uint32_t i = 0; i < n->kids_len; i++) {
                ir_store_v(ir, cb, (int16_t)i, ARG_REGS[i]);
            }
        }
    }

    // Label resolution table
    uint32_t lbl_off[IR_MAX_LABELS];
    for (int i = 0; i < ir->n_labels; i++) lbl_off[i] = UINT32_MAX;
    struct { uint32_t disp_pos; int32_t lbl; } jpatches[IR_MAX_INSTS];
    uint32_t n_jp = 0;
    uint64_t cached_rcx_magic = 0;

    for (uint32_t i = body_start_idx; i < ir->n_insts; i++) {
        IrInst *in = &ir->insts[i];
        // Invalidate cached RCX magic constant on any op that can modify RCX or any branch target
        if (in->op != IR_UMOD_CONST && in->op != IR_NOP) {
            if (in->op == IR_LABEL || in->op == IR_CALL || in->op == IR_SHL || in->op == IR_SHR ||
                in->op == IR_SDIV || in->op == IR_SMOD || in->op == IR_DIV_CONST || in->op == IR_MOD_CONST ||
                in->op == IR_DS_ALLOC_C || in->op == IR_ALLOC_C || in->op == IR_VEC32_PUSH || in->op == IR_VEC64_PUSH ||
                in->op == IR_AVX2_SUM || in->op == IR_AVX2_TILED ||
                (in->b >= 0 && in->op != IR_JCC_IMM && ir->v_reg[in->b] < 0)) {
                cached_rcx_magic = 0;
            }
        }
        switch ((IrOp)in->op) {
        case IR_NOP: break;
        case IR_LABEL:
            if (in->aux) { while (cb->len & 15) emit1(cb, 0x90); }
            lbl_off[in->imm] = cb->len;
            break;
        case IR_MOV: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            ir_store_v(ir, cb, in->dst, ra);
            break;
        }
        case IR_IMM: {
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            x_mov_ri64(cb, dr, in->imm);
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], RAX);
            break;
        }
        case IR_ADD: case IR_SUB: case IR_MUL: case IR_AND: case IR_OR: case IR_XOR: {
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            if (dr == rb && dr != ra) {
                // Commutative ops can swap; non-commutative SUB saves rb into RCX (invalidate cached magic)
                if (in->op == IR_SUB) { cached_rcx_magic = 0; x_mov_rr(cb, RCX, rb); rb = RCX; x_mov_rr(cb, dr, ra); }
                else { int tmp = ra; ra = rb; rb = tmp; }
            } else if (dr != ra) {
                x_mov_rr(cb, dr, ra);
            }
            if (in->op == IR_ADD)      x_add_rr(cb, dr, rb);
            else if (in->op == IR_SUB) x_sub_rr(cb, dr, rb);
            else if (in->op == IR_MUL) x_imul_rr(cb, dr, rb);
            else if (in->op == IR_AND) x_and_rr(cb, dr, rb);
            else if (in->op == IR_OR)  x_or_rr(cb, dr, rb);
            else                       x_xor_rr(cb, dr, rb);
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_ADD_IMM: case IR_SUB_IMM: case IR_MUL_IMM: case IR_AND_IMM: case IR_OR_IMM: case IR_XOR_IMM:
        case IR_SHL_IMM: case IR_SHR_IMM: {
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            int ra = ir_load_v(ir, cb, in->a, RAX);
            if (in->op == IR_MUL_IMM) {
                x_imul_ri(cb, dr, ra, (int32_t)in->imm);
            } else {
                if (dr != ra) x_mov_rr(cb, dr, ra);
                if (in->op == IR_ADD_IMM)      x_add_ri(cb, dr, (int32_t)in->imm);
                else if (in->op == IR_SUB_IMM) x_sub_ri(cb, dr, (int32_t)in->imm);
                else if (in->op == IR_AND_IMM) x_alu_ri(cb, 4, dr, (int32_t)in->imm);
                else if (in->op == IR_OR_IMM)  x_alu_ri(cb, 1, dr, (int32_t)in->imm);
                else if (in->op == IR_XOR_IMM) x_alu_ri(cb, 6, dr, (int32_t)in->imm);
                else if (in->op == IR_SHL_IMM) x_shift_ri(cb, 4, dr, (int)in->imm);
                else                           x_shift_ri(cb, 5, dr, (int)in->imm);
            }
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_SHL: case IR_SHR: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            if (rb != RCX) x_mov_rr(cb, RCX, rb);
            if (ra != RAX) x_mov_rr(cb, RAX, ra);
            if (in->op == IR_SHL) x_shl_cl(cb, RAX); else x_shr_cl(cb, RAX);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_SDIV: case IR_SMOD: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            x_push(cb, RDX); // preserve RDX if allocated to another live vreg!
            if (rb != RCX) x_mov_rr(cb, RCX, rb);
            if (ra != RAX) x_mov_rr(cb, RAX, ra);
            emit2(cb, 0x48, 0x99);       // cqo
            emit3(cb, 0x48, 0xF7, 0xF9); // idiv rcx
            if (in->op == IR_SMOD) x_mov_rr(cb, RAX, RDX);
            x_pop_reg(cb, RDX);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_DIV_CONST: case IR_MOD_CONST: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int64_t mm = 0; int ms = 0;
            cg_magic_s64(in->imm, &mm, &ms);
            bool save_n = (ra == RAX || ra == RCX || ra == RDX);
            if (ra != RAX) x_mov_rr(cb, RAX, ra);
            if (ir->rdx_used) x_push(cb, RDX);
            if (save_n) x_push(cb, RAX);
            x_mov_ri64(cb, RCX, mm);
            emit3(cb, 0x48, 0xF7, 0xE9); // imul rcx -> rdx:rax
            if (save_n) x_pop_reg(cb, RAX); else x_mov_rr(cb, RAX, ra);
            if (mm < 0) x_add_rr(cb, RDX, RAX);
            if (ms > 0) x_shift_ri(cb, 7, RDX, ms);
            if (!in->aux) {
                x_mov_rr(cb, RCX, RAX);
                x_shift_ri(cb, 5, RCX, 63);
                x_add_rr(cb, RDX, RCX); // rdx = exact quotient
            }
            if (in->op == IR_DIV_CONST) {
                x_mov_rr(cb, RAX, RDX);
            } else {
                x_imul_ri(cb, RDX, RDX, (int32_t)in->imm);
                x_sub_rr(cb, RAX, RDX);
            }
            if (ir->rdx_used) x_pop_reg(cb, RDX);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_UMOD_CONST: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int tz = 0, ms = 0;
            uint64_t mm = 0;
            bool add_flag = false;
            cg_magic_u64((uint64_t)in->imm, &tz, &mm, &ms, &add_flag);
            bool save_n = (ra == RAX || ra == RCX || ra == RDX);
            if (ra != RAX) x_mov_rr(cb, RAX, ra);
            if (ir->rdx_used) x_push(cb, RDX);
            if (save_n) x_push(cb, RAX);
            if (tz > 0) x_shift_ri(cb, 5, RAX, tz); // u0 = u >> tz
            if (cached_rcx_magic != mm) {
                x_mov_ri64(cb, RCX, (int64_t)mm);
                cached_rcx_magic = mm;
            }
            emit3(cb, 0x48, 0xF7, 0xE1); // unsigned mul rcx -> rdx:rax
            if (!add_flag) {
                if (ms > 0) x_shift_ri(cb, 5, RDX, ms); // q = rdx >> ms
            } else {
                // q = (((u0 - rdx) >> 1) + rdx) >> (ms - 1)
                if (save_n) x_load64(cb, RAX, RSP, 0); else x_mov_rr(cb, RAX, ra);
                if (tz > 0) x_shift_ri(cb, 5, RAX, tz);
                x_sub_rr(cb, RAX, RDX);
                x_shift_ri(cb, 5, RAX, 1);
                x_add_rr(cb, RDX, RAX);
                if (ms > 1) x_shift_ri(cb, 5, RDX, ms - 1);
            }
            x_imul_ri(cb, RDX, RDX, (int32_t)in->imm);
            if (save_n) x_pop_reg(cb, RAX); else x_mov_rr(cb, RAX, ra);
            x_sub_rr(cb, RAX, RDX);
            if (ir->rdx_used) x_pop_reg(cb, RDX);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_STR_LIT: {
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            uint32_t sidx = cg_add_string(cg, (uint32_t)in->imm);
            x_lea_rip(cb, dr, 0);
            cg_add_str_reloc(cg, cb->len - 4, sidx);
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_AVX2_SUM: {
            bool is32 = (in->aux & 1) != 0;
            bool has_xor = (in->aux & 2) != 0;
            // Snapshot inputs onto stack, save scratch regs RDI, RDX, R8, R9, R10
            int r_dp = ir_load_v(ir, cb, in->a, RAX);
            x_push(cb, r_dp);
            int r_end = ir_load_v(ir, cb, in->b, RAX);
            x_push(cb, r_end);
            if (has_xor) { int r_x = ir_load_v(ir, cb, in->c, RAX); x_push(cb, r_x); }
            else { emit2(cb, 0x6A, 0x00); } // push 0
            x_push(cb, RDI); x_push(cb, RDX); x_push(cb, R8); x_push(cb, R9); x_push(cb, R10);
            x_load64(cb, R9,  RSP, 5 * 8); // xor_val
            x_load64(cb, R10, RSP, 6 * 8); // end
            x_load64(cb, RDI, RSP, 7 * 8); // dp
            emit3(cb, 0x48, 0x31, 0xC0); // xor rax, rax
            x_test_rr(cb, R10, R10);
            uint32_t j_skip_n = x_jcc_placeholder(cb, 0x8E); // jle done (avoid signed N-16 underflow & empty loads)
            if (has_xor) {
                x_movq_xmm_r(cb, 2, R9);
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x59); emit1(cb, 0xD2); // vpbroadcastq ymm2, xmm2
            }
            // 4x unrolled AVX2 loop: 16 elements per iter (64B = 1 cache line for i32, 128B for i64)
            emit4(cb, 0xC5, 0xFD, 0xEF, 0xC0); // vpxor ymm0, ymm0, ymm0
            emit4(cb, 0xC5, 0xE5, 0xEF, 0xDB); // vpxor ymm3, ymm3, ymm3
            emit4(cb, 0xC5, 0xD5, 0xEF, 0xED); // vpxor ymm5, ymm5, ymm5
            emit4(cb, 0xC5, 0xCD, 0xEF, 0xF6); // vpxor ymm6, ymm6, ymm6
            emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
            x_mov_rr(cb, RDX, R10);
            emit4(cb, 0x48, 0x83, 0xEA, 0x10); // sub rdx, 16
            while (cb->len & 15) emit1(cb, 0x90);
            uint32_t l_vec16 = cb->len;
            x_cmp_rr(cb, RCX, RDX);
            uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
            if (is32) {
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit1(cb, 0x0F);                   // vpmovsxdq ymm1, [rdi]
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit2(cb, 0x67, 0x10);             // vpmovsxdq ymm4, [rdi+16]
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit2(cb, 0x7F, 0x20);             // vpmovsxdq ymm7, [rdi+32]
            } else {
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x0F);                                     // vmovdqu ymm1, [rdi]
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x67); emit1(cb, 0x20);                    // vmovdqu ymm4, [rdi+32]
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x7F); emit1(cb, 0x40);                    // vmovdqu ymm7, [rdi+64]
            }
            if (has_xor) {
                emit4(cb, 0xC5, 0xF5, 0xEF, 0xCA); // vpxor ymm1, ymm1, ymm2
                emit4(cb, 0xC5, 0xDD, 0xEF, 0xE2); // vpxor ymm4, ymm4, ymm2
                emit4(cb, 0xC5, 0xC5, 0xEF, 0xFA); // vpxor ymm7, ymm7, ymm2
            }
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC1); // vpaddq ymm0, ymm0, ymm1
            emit4(cb, 0xC5, 0xE5, 0xD4, 0xDC); // vpaddq ymm3, ymm3, ymm4
            emit4(cb, 0xC5, 0xD5, 0xD4, 0xEF); // vpaddq ymm5, ymm5, ymm7
            if (is32) {
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit2(cb, 0x4F, 0x30);             // vpmovsxdq ymm1, [rdi+48]
            } else {
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x4F); emit1(cb, 0x60);                    // vmovdqu ymm1, [rdi+96]
            }
            if (has_xor) {
                emit4(cb, 0xC5, 0xF5, 0xEF, 0xCA); // vpxor ymm1, ymm1, ymm2
            }
            emit4(cb, 0xC5, 0xCD, 0xD4, 0xF1); // vpaddq ymm6, ymm6, ymm1
            if (is32) { emit4(cb, 0x48, 0x83, 0xC7, 0x40); }
            else      { emit3(cb, 0x48, 0x81, 0xC7); emit_u32(cb, 128); }
            emit4(cb, 0x48, 0x83, 0xC1, 0x10);
            uint32_t j_v16b = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_v16b, l_vec16);
            x_patch_rel32(cb, j_tail, cb->len);
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC3); // vpaddq ymm0, ymm0, ymm3
            emit4(cb, 0xC5, 0xD5, 0xD4, 0xEE); // vpaddq ymm5, ymm5, ymm6
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC5); // vpaddq ymm0, ymm0, ymm5
            // Horizontal sum of ymm0 -> rax
            emit4(cb, 0xC4, 0xE3, 0x7D, 0x39); emit2(cb, 0xC1, 0x01); // vextracti128 xmm1, ymm0, 1
            emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1); // vpaddq xmm0, xmm0, xmm1
            emit4(cb, 0xC5, 0xF1, 0x73, 0xD8); emit1(cb, 0x08); // vpsrldq xmm1, xmm0, 8
            emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1); // vpaddq xmm0, xmm0, xmm1
            x_movq_r_xmm(cb, RAX, 0);
            emit3(cb, 0xC5, 0xF8, 0x77); // vzeroupper
            // Scalar tail
            uint32_t l_sc = cb->len;
            x_cmp_rr(cb, RCX, R10);
            uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
            if (is32) emit3(cb, 0x4C, 0x63, 0x07); // movsxd r8, [rdi]
            else      emit3(cb, 0x4C, 0x8B, 0x07); // mov r8, [rdi]
            if (has_xor) x_xor_rr(cb, R8, R9);
            x_add_rr(cb, RAX, R8);
            emit4(cb, 0x48, 0x83, 0xC7, is32 ? 0x04 : 0x08);
            emit4(cb, 0x48, 0x83, 0xC1, 0x01);
            uint32_t j_scb = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_scb, l_sc);
            x_patch_rel32(cb, j_done, cb->len);
            x_patch_rel32(cb, j_skip_n, cb->len);
            x_pop_reg(cb, R10); x_pop_reg(cb, R9); x_pop_reg(cb, R8); x_pop_reg(cb, RDX); x_pop_reg(cb, RDI);
            x_add_ri(cb, RSP, 24);
            // dst += rax
            if (ir->v_reg[in->dst] >= 0) {
                x_add_rr(cb, ir->v_reg[in->dst], RAX);
            } else {
                x_load64(cb, RCX, RBP, ir->v_spill[in->dst]);
                x_add_rr(cb, RCX, RAX);
                x_store64(cb, RBP, ir->v_spill[in->dst], RCX);
            }
            break;
        }
        case IR_AVX2_TILED: {
            bool is32 = (in->aux & 1) != 0;
            // Single-memory-pass register-fused AVX2 with 8x unrolled P-loop:
            // Loads each 8-elem chunk ONCE via vpmovsxdq (8x fewer Port-5 shuffles) and executes 8 p-steps branchlessly!
            int r_dp = ir_load_v(ir, cb, in->a, RAX);
            x_push(cb, r_dp);
            int r_n = ir_load_v(ir, cb, in->b, RAX);
            x_push(cb, r_n);
            int r_p = ir_load_v(ir, cb, in->c, RAX);
            x_push(cb, r_p);
            x_push(cb, RDI); x_push(cb, RDX); x_push(cb, R8); x_push(cb, R9); x_push(cb, R10); x_push(cb, R11);
            x_load64(cb, R9,  RSP, 6 * 8); // P
            x_load64(cb, R10, RSP, 7 * 8); // N
            x_load64(cb, RDI, RSP, 8 * 8); // dp
            emit3(cb, 0x48, 0x31, 0xC0); // xor rax, rax
            x_test_rr(cb, R9, R9);
            uint32_t j_skip_p = x_jcc_placeholder(cb, 0x8E); // jle done (P <= 0: never dereference dp)
            x_test_rr(cb, R10, R10);
            uint32_t j_skip_tn = x_jcc_placeholder(cb, 0x8E); // jle done (N <= 0: avoid signed N-8 wrap)
            // Preload ymm8..ymm15 with broadcast(0..7) ONCE before loop -> zero serial dependency chain!
            emit4(cb, 0xC5, 0xFD, 0xEF, 0xC0); // vpxor ymm0, ymm0, ymm0
            emit4(cb, 0xC5, 0xED, 0xEF, 0xD2); // vpxor ymm2, ymm2, ymm2
            emit4(cb, 0xC5, 0xE5, 0xEF, 0xDB); // vpxor ymm3, ymm3, ymm3
            emit4(cb, 0xC5, 0xC5, 0xEF, 0xFF); // vpxor ymm7, ymm7, ymm7
            emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx (i = 0)
            x_mov_rr(cb, RDX, R10);
            emit4(cb, 0x48, 0x83, 0xEA, 0x08); // rdx = N - 8
            // Check P == 8 ONCE outside the hot loop!
            emit4(cb, 0x49, 0x83, 0xF9, 0x08); // cmp r9, 8
            uint32_t j_gen = x_jcc_placeholder(cb, 0x85); // jne general_p
            for (int k = 0; k < 8; k++) {
                x_mov_ri64(cb, RAX, k);
                x_movq_xmm_r(cb, 5, RAX);
                // vpbroadcastq ymm(8+k), xmm5: C4 62 7D 59 (C5 | (k << 3))
                emit4(cb, 0xC4, 0x62, 0x7D, 0x59);
                emit1(cb, (uint8_t)(0xC5 | (k << 3)));
            }
            while (cb->len & 15) emit1(cb, 0x90);
            uint32_t l_outer8 = cb->len;
            x_cmp_rr(cb, RCX, RDX);
            uint32_t j_tail8 = x_jcc_placeholder(cb, 0x8F);
            if (is32) {
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit1(cb, 0x0F);       // vpmovsxdq ymm1, [rdi]
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit2(cb, 0x67, 0x10); // vpmovsxdq ymm4, [rdi+16]
            } else {
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x0F);                         // vmovdqu ymm1, [rdi]
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x67); emit1(cb, 0x20);        // vmovdqu ymm4, [rdi+32]
            }
            // 4 independent accumulators (ymm0, ymm2, ymm3, ymm7) -> full 3-wide AVX2 throughput!
            // u == 0: x ^ 0 == x -> skip vpxor!
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC1); // vpaddq ymm0, ymm0, ymm1
            emit4(cb, 0xC5, 0xE5, 0xD4, 0xDC); // vpaddq ymm3, ymm3, ymm4
            for (int u = 1; u < 8; u++) {
                emit4(cb, 0xC4, 0xC1, 0x75, 0xEF); emit1(cb, (uint8_t)(0xE8 + u)); // vpxor ymm5, ymm1, ymm(8+u)
                emit4(cb, 0xC4, 0xC1, 0x5D, 0xEF); emit1(cb, (uint8_t)(0xF0 + u)); // vpxor ymm6, ymm4, ymm(8+u)
                if ((u & 1) == 0) {
                    emit4(cb, 0xC5, 0xFD, 0xD4, 0xC5); // vpaddq ymm0, ymm0, ymm5
                    emit4(cb, 0xC5, 0xE5, 0xD4, 0xDE); // vpaddq ymm3, ymm3, ymm6
                } else {
                    emit4(cb, 0xC5, 0xED, 0xD4, 0xD5); // vpaddq ymm2, ymm2, ymm5
                    emit4(cb, 0xC5, 0xC5, 0xD4, 0xFE); // vpaddq ymm7, ymm7, ymm6
                }
            }
            emit4(cb, 0x48, 0x83, 0xC7, is32 ? 0x20 : 0x40);
            emit4(cb, 0x48, 0x83, 0xC1, 0x08);
            uint32_t j_out8 = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_out8, l_outer8);
            x_patch_rel32(cb, j_tail8, cb->len);
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC2); // vpaddq ymm0, ymm0, ymm2
            emit4(cb, 0xC5, 0xE5, 0xD4, 0xDF); // vpaddq ymm3, ymm3, ymm7
            uint32_t j_hsum = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_gen, cb->len);
            // General P != 8 fallback
            x_mov_ri64(cb, RAX, 1);
            x_movq_xmm_r(cb, 7, RAX);
            emit4(cb, 0xC4, 0xE2, 0x7D, 0x59); emit1(cb, 0xFF); // vpbroadcastq ymm7, xmm7
            while (cb->len & 15) emit1(cb, 0x90);
            uint32_t l_outer = cb->len;
            x_cmp_rr(cb, RCX, RDX);
            uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
            if (is32) {
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit1(cb, 0x0F);
                emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit2(cb, 0x67, 0x10);
            } else {
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x0F);
                emit4(cb, 0xC5, 0xFE, 0x6F, 0x67); emit1(cb, 0x20);
            }
            emit4(cb, 0xC5, 0xED, 0xEF, 0xD2); // vpxor ymm2, ymm2, ymm2
            x_mov_rr(cb, R11, R9);
            uint32_t l_p1 = cb->len;
            x_test_rr(cb, R11, R11);
            uint32_t j_pdone = x_jcc_placeholder(cb, 0x8E);
            emit4(cb, 0xC5, 0xF5, 0xEF, 0xEA);
            emit4(cb, 0xC5, 0xDD, 0xEF, 0xF2);
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC5);
            emit4(cb, 0xC5, 0xE5, 0xD4, 0xDE);
            emit4(cb, 0xC5, 0xED, 0xD4, 0xD7);
            emit4(cb, 0x49, 0x83, 0xEB, 0x01);
            uint32_t j_p1b = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_p1b, l_p1);
            x_patch_rel32(cb, j_pdone, cb->len);
            emit4(cb, 0x48, 0x83, 0xC7, is32 ? 0x20 : 0x40);
            emit4(cb, 0x48, 0x83, 0xC1, 0x08);
            uint32_t j_out = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_out, l_outer);
            x_patch_rel32(cb, j_tail, cb->len);
            x_patch_rel32(cb, j_hsum, cb->len);
            emit4(cb, 0xC5, 0xFD, 0xD4, 0xC3);
            emit4(cb, 0xC4, 0xE3, 0x7D, 0x39); emit2(cb, 0xC1, 0x01);
            emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1);
            emit4(cb, 0xC5, 0xF1, 0x73, 0xD8); emit1(cb, 0x08);
            emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1);
            x_movq_r_xmm(cb, RAX, 0);
            emit3(cb, 0xC5, 0xF8, 0x77); // vzeroupper
            // Scalar tail for remaining < 8 elements
            uint32_t l_sc = cb->len;
            x_cmp_rr(cb, RCX, R10);
            uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
            if (is32) emit3(cb, 0x4C, 0x63, 0x07);
            else      emit3(cb, 0x4C, 0x8B, 0x07);
            emit3(cb, 0x4D, 0x31, 0xDB);
            uint32_t l_scp = cb->len;
            x_cmp_rr(cb, R11, R9);
            uint32_t j_scpd = x_jcc_placeholder(cb, 0x8D);
            x_mov_rr(cb, RDX, R8);
            x_xor_rr(cb, RDX, R11);
            x_add_rr(cb, RAX, RDX);
            emit4(cb, 0x49, 0x83, 0xC3, 0x01);
            uint32_t j_scpb = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_scpb, l_scp);
            x_patch_rel32(cb, j_scpd, cb->len);
            emit4(cb, 0x48, 0x83, 0xC7, is32 ? 0x04 : 0x08);
            emit4(cb, 0x48, 0x83, 0xC1, 0x01);
            uint32_t j_scb = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_scb, l_sc);
            x_patch_rel32(cb, j_done, cb->len);
            x_patch_rel32(cb, j_skip_p, cb->len);
            x_patch_rel32(cb, j_skip_tn, cb->len);
            x_pop_reg(cb, R11); x_pop_reg(cb, R10); x_pop_reg(cb, R9); x_pop_reg(cb, R8); x_pop_reg(cb, RDX); x_pop_reg(cb, RDI);
            x_add_ri(cb, RSP, 24);
            if (ir->v_reg[in->dst] >= 0) {
                x_add_rr(cb, ir->v_reg[in->dst], RAX);
            } else {
                x_load64(cb, RCX, RBP, ir->v_spill[in->dst]);
                x_add_rr(cb, RCX, RAX);
                x_store64(cb, RBP, ir->v_spill[in->dst], RCX);
            }
            break;
        }
        case IR_NEG: {
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            int ra = ir_load_v(ir, cb, in->a, RAX);
            if (dr != ra) x_mov_rr(cb, dr, ra);
            emit3(cb, rex(1, 0, 0, dr), 0xF7, (uint8_t)(0xD8 | (dr & 7)));
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_NOT: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            x_test_rr(cb, ra, ra);
            x_setcc_al(cb, 0x94);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_ZEXT32: {
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            int ra = ir_load_v(ir, cb, in->a, RAX);
            // 32-bit `mov dr32, ra32` zero-extends to 64-bit!
            uint8_t rx = (uint8_t)(((ra >= 8) ? 4 : 0) | ((dr >= 8) ? 1 : 0));
            if (rx) emit1(cb, (uint8_t)(0x40 | rx));
            emit2(cb, 0x89, (uint8_t)(0xC0 | ((ra & 7) << 3) | (dr & 7)));
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_CMP_SET: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            x_cmp_rr(cb, ra, rb);
            x_setcc_al(cb, in->aux);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_LOAD64: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            x_load64(cb, dr, ra, (int32_t)in->imm);
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_STORE64: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            x_store64(cb, ra, (int32_t)in->imm, rb);
            break;
        }
        case IR_IDX_LD32: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            x_load32s_sib(cb, dr, ra, rb);
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_IDX_ST32: case IR_IDX_ST64: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            int8_t d8 = (int8_t)in->imm;
            if (ir->v_reg[in->c] >= 0) {
                int rc = ir->v_reg[in->c];
                if (in->op == IR_IDX_ST32) {
                    if (d8 == 0) x_store32_sib(cb, ra, rb, rc);
                    else {
                        if (rc >= 8 || rb >= 8 || ra >= 8) emit1(cb, rex(0, rc, rb, ra));
                        emit1(cb, 0x89);
                        emit1(cb, (uint8_t)((1 << 6) | ((rc & 7) << 3) | 4));
                        emit1(cb, (uint8_t)((2 << 6) | ((rb & 7) << 3) | (ra & 7)));
                        emit1(cb, (uint8_t)d8);
                    }
                } else x_store64_sib(cb, ra, rb, 3, rc);
            } else {
                x_push(cb, RDX);
                x_load64(cb, RDX, RBP, ir->v_spill[in->c]);
                if (in->op == IR_IDX_ST32) {
                    if (d8 == 0) x_store32_sib(cb, ra, rb, RDX);
                    else {
                        if (rb >= 8 || ra >= 8) emit1(cb, rex(0, RDX, rb, ra));
                        emit1(cb, 0x89);
                        emit1(cb, (uint8_t)((1 << 6) | ((RDX & 7) << 3) | 4));
                        emit1(cb, (uint8_t)((2 << 6) | ((rb & 7) << 3) | (ra & 7)));
                        emit1(cb, (uint8_t)d8);
                    }
                } else x_store64_sib(cb, ra, rb, 3, RDX);
                x_pop_reg(cb, RDX);
            }
            break;
        }
        case IR_IDX_LD64: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : RAX;
            x_load64_sib(cb, dr, ra, rb, 3);
            if (ir->v_reg[in->dst] < 0) x_store64(cb, RBP, ir->v_spill[in->dst], dr);
            break;
        }
        case IR_IDX_CHK: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            emit1(cb, rex(1, rb, 0, ra));
            emit1(cb, 0x3B);
            if ((ra & 7) == 4) {
                emit1(cb, (uint8_t)(0x44 | ((rb & 7) << 3)));
                emit1(cb, 0x24);
            } else {
                emit1(cb, (uint8_t)(0x40 | ((rb & 7) << 3) | (ra & 7)));
            }
            emit1(cb, 8);
            emit2(cb, 0x72, 0x0C);
            emit1(cb, 0xBF); emit_u32(cb, 104);
            emit1(cb, 0xB8); emit_u32(cb, 231);
            emit2(cb, 0x0F, 0x05);
            break;
        }
        case IR_RANGE_CHK: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            // test rb, rb; jle ok; cmp rb, [ra + 8]; jbe ok; exit(104)
            emit1(cb, rex(1, rb, 0, rb));
            emit1(cb, 0x85);
            emit1(cb, (uint8_t)(0xC0 | ((rb & 7) << 3) | (rb & 7)));
            uint32_t jle_off = cb->len;
            emit2(cb, 0x7E, 0x00);
            emit1(cb, rex(1, rb, 0, ra));
            emit1(cb, 0x3B);
            if ((ra & 7) == 4) {
                emit1(cb, (uint8_t)(0x44 | ((rb & 7) << 3)));
                emit1(cb, 0x24);
            } else {
                emit1(cb, (uint8_t)(0x40 | ((rb & 7) << 3) | (ra & 7)));
            }
            emit1(cb, 8);
            emit2(cb, 0x76, 0x0C); // jbe +12
            emit1(cb, 0xBF); emit_u32(cb, 104);
            emit1(cb, 0xB8); emit_u32(cb, 231);
            emit2(cb, 0x0F, 0x05);
            cb->buf[jle_off + 1] = (uint8_t)(cb->len - (jle_off + 2));
            break;
        }
        case IR_JMP: {
            uint32_t jp = x_jmp_placeholder(cb);
            jpatches[n_jp++] = (typeof(jpatches[0])){ jp, (int32_t)in->imm };
            break;
        }
        case IR_JCC: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            int rb = ir_load_v(ir, cb, in->b, RCX);
            x_cmp_rr(cb, ra, rb);
            uint32_t jp = x_jcc_placeholder(cb, in->aux);
            jpatches[n_jp++] = (typeof(jpatches[0])){ jp, (int32_t)in->imm };
            break;
        }
        case IR_JCC_IMM: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            if (in->imm == 0) x_test_rr(cb, ra, ra);
            else x_alu_ri(cb, 7, ra, (int32_t)in->imm);
            uint32_t jp = x_jcc_placeholder(cb, in->aux);
            jpatches[n_jp++] = (typeof(jpatches[0])){ jp, (int32_t)in->b };
            break;
        }
        case IR_JZ: case IR_JNZ: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            x_test_rr(cb, ra, ra);
            uint32_t jp = x_jcc_placeholder(cb, (in->op == IR_JZ) ? 0x84 : 0x85);
            jpatches[n_jp++] = (typeof(jpatches[0])){ jp, (int32_t)in->imm };
            break;
        }
        case IR_CALL: {
            IrCallInfo *ci = &ir->calls[in->imm];
            bool conflict = false;
            for (uint8_t k = 0; k < ci->nargs; k++) {
                int sr = ir->v_reg[ci->args[k]];
                if (sr < 0) continue;
                for (uint8_t j = 0; j < k; j++) {
                    if (sr == ARG_REGS[j]) { conflict = true; break; }
                }
            }
            if (conflict) {
                for (uint8_t k = 0; k < ci->nargs; k++) {
                    int r = ir_load_v(ir, cb, ci->args[k], RAX);
                    x_push(cb, r);
                }
                for (int k = (int)ci->nargs - 1; k >= 0; k--) x_pop_reg(cb, ARG_REGS[k]);
            } else {
                for (uint8_t k = 0; k < ci->nargs; k++) {
                    int sr = ir->v_reg[ci->args[k]];
                    if (sr >= 0) {
                        if (sr != ARG_REGS[k]) x_mov_rr(cb, ARG_REGS[k], sr);
                    } else {
                        x_load64(cb, ARG_REGS[k], RBP, ir->v_spill[ci->args[k]]);
                    }
                }
            }
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, ci->target_sym);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_DS_ALLOC_C: case IR_ALLOC_C: {
            int32_t ptr_off = (in->op == IR_DS_ALLOC_C) ? BSS_DS_PTR : BSS_ARENA_PTR;
            int32_t end_off = (in->op == IR_DS_ALLOC_C) ? BSS_DS_END : BSS_ARENA_END;
            uint32_t rt_sym = (in->op == IR_DS_ALLOC_C) ? SYM_RT_DS_ALLOC : SYM_RT_ALLOC;
            x_load64(cb, RAX, R15, ptr_off);
            x_mov_rr(cb, RCX, RAX);
            x_add_ri(cb, RCX, (int32_t)in->imm);
            emit3(cb, 0x49, 0x3B, 0x4F); emit1(cb, (uint8_t)end_off); // cmp rcx, [r15 + end_off]
            uint32_t j_slow = x_jcc_placeholder(cb, 0x87);
            x_store64(cb, R15, ptr_off, RCX);
            uint32_t j_done = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_slow, cb->len);
            // Cold slow path: preserve all 7 caller-saved GPRs!
            static const int8_t CS7[7] = { RDI, RSI, RDX, R8, R9, R10, R11 };
            for (int k = 0; k < 7; k++) x_push(cb, CS7[k]);
            if (!frameless) x_sub_ri(cb, RSP, 8); // maintain 16-byte SysV call alignment
            x_mov_ri64(cb, RDI, in->imm);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, rt_sym);
            if (!frameless) x_add_ri(cb, RSP, 8);
            for (int k = 6; k >= 0; k--) x_pop_reg(cb, CS7[k]);
            x_patch_rel32(cb, j_done, cb->len);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_VEC32_PUSH: case IR_VEC64_PUSH: {
            // Fast path uses ONLY RAX and RCX (zero stack pushes when vec & val are in regs!)
            int rv = ir_load_v(ir, cb, in->a, RAX);
            x_load64(cb, RCX, rv, 8);             // rcx = len
            emit2(cb, rex(1, RCX, 0, rv), 0x3B);  // cmp rcx, [rv + 16] (cap)
            x_mem_disp(cb, RCX & 7, rv, 16);
            uint32_t j_slow = x_jcc_placeholder(cb, 0x8D); // jge slow
            if (rv == RAX) x_push(cb, RAX);
            x_load64(cb, RAX, rv, 0);             // rax = data ptr
            if (ir->v_reg[in->b] >= 0) {
                int rval = ir->v_reg[in->b];
                if (in->op == IR_VEC32_PUSH) x_store32_sib(cb, RAX, RCX, rval);
                else                         x_store64_sib(cb, RAX, RCX, 3, rval);
            } else {
                x_push(cb, RDX);
                x_load64(cb, RDX, RBP, ir->v_spill[in->b]);
                if (in->op == IR_VEC32_PUSH) x_store32_sib(cb, RAX, RCX, RDX);
                else                         x_store64_sib(cb, RAX, RCX, 3, RDX);
                x_pop_reg(cb, RDX);
            }
            if (rv == RAX) x_pop_reg(cb, RAX);
            x_add_ri(cb, RCX, 1);
            x_store64(cb, rv, 8, RCX);
            if (rv != RAX) x_mov_rr(cb, RAX, rv);
            uint32_t j_done = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_slow, cb->len);
            // Cold slow path: preserve all 7 caller-saved GPRs!
            static const int8_t CS7[7] = { RDI, RSI, RDX, R8, R9, R10, R11 };
            int rval2 = ir_load_v(ir, cb, in->b, RCX);
            x_push(cb, rval2);
            x_push(cb, rv); // vec
            for (int k = 0; k < 7; k++) x_push(cb, CS7[k]);
            x_load64(cb, RDI, RSP, 7 * 8); // vec
            x_load64(cb, RSI, RSP, 8 * 8); // val
            if (!frameless) x_sub_ri(cb, RSP, 8); // maintain 16-byte SysV call alignment
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, (uint32_t)in->imm);
            if (!frameless) x_add_ri(cb, RSP, 8);
            for (int k = 6; k >= 0; k--) x_pop_reg(cb, CS7[k]);
            x_add_ri(cb, RSP, 16);
            x_patch_rel32(cb, j_done, cb->len);
            ir_store_v(ir, cb, in->dst, RAX);
            break;
        }
        case IR_RET: {
            int ra = ir_load_v(ir, cb, in->a, RAX);
            if (ra != RAX) x_mov_rr(cb, RAX, ra);
            ir_emit_epilogue(ir, cb, frameless, cs_offs);
            break;
        }
        }
    }

    // Patch all local label jumps
    for (uint32_t j = 0; j < n_jp; j++) {
        if (lbl_off[jpatches[j].lbl] != UINT32_MAX) {
            x_patch_rel32(cb, jpatches[j].disp_pos, lbl_off[jpatches[j].lbl]);
        }
    }

    // Fallback epilogue if function falls off end without explicit return
    x_mov_ri64(cb, RAX, 0);
    ir_emit_epilogue(ir, cb, frameless, cs_offs);

    fn->code_len = cb->len - fn->code_off;
    fn->slot_cap = fn->code_len;
    free(ir);
    return true;
}
