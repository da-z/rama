// =============================================================================
// Rama v0.47 Target-Independent 3-Address IR + Linear-Scan Register Allocator
// Drives native multi-function `aarch64-linux` (ARM64) and `riscv64-linux`
// (RV64IM) ELF64 backends from one shared IR + copy/DCE + TRE-Add + regalloc.
// =============================================================================

typedef enum {
    MIR_NOP = 0,
    MIR_LABEL,    // imm = label_id
    MIR_MOV,      // dst = a
    MIR_IMM,      // dst = imm64
    MIR_ADD,      // dst = a + b
    MIR_SUB,      // dst = a - b
    MIR_MUL,      // dst = a * b
    MIR_SDIV,     // dst = a / b
    MIR_SMOD,     // dst = a % b
    MIR_AND,      // dst = a & b
    MIR_OR,       // dst = a | b
    MIR_XOR,      // dst = a ^ b
    MIR_SHL,      // dst = a << b
    MIR_SHR,      // dst = (u64)a >> b
    MIR_NEG,      // dst = -a
    MIR_NOT,      // dst = !a
    MIR_CMP_SET,  // dst = (a <cc> b) ? 1 : 0  (aux: 0=eq,1=ne,2=lt,3=le,4=gt,5=ge)
    MIR_LOAD64,   // dst = [a + imm]
    MIR_STORE64,  // [a + imm] = b
    MIR_JMP,      // goto label imm
    MIR_JCC,      // if (a <cc> b) goto label imm (aux: 0..5)
    MIR_JZ,       // if (a == 0) goto label imm
    MIR_JNZ,      // if (a != 0) goto label imm
    MIR_CALL,     // dst = call calls[imm]
    MIR_RET,      // return a
    MIR_SYSCALL,  // dst = syscall calls[imm] (args[0]=nr, args[1..k]=a0..a(k-1))
    MIR_VEC_ADD4, // [calls[imm].args[0]] = [calls[imm].args[1]] + [calls[imm].args[2]] (4xi32 SIMD)
} MIrOp;

typedef struct {
    uint8_t op;
    uint8_t aux;
    int16_t dst;
    int16_t a;
    int16_t b;
    int64_t imm;
} MIrInst;

typedef struct {
    uint32_t target_sym;
    uint8_t nargs;
    int16_t args[8];
} MIrCall;

#define MIR_MAX_INSTS  2048
#define MIR_MAX_VREGS  512
#define MIR_MAX_LABELS 256
#define MIR_MAX_CALLS  128
#define MIR_MAX_FNS    4096

typedef struct {
    Ast *ast;
    MIrInst insts[MIR_MAX_INSTS];
    uint32_t n_insts;
    MIrCall calls[MIR_MAX_CALLS];
    uint32_t n_calls;
    int16_t n_vregs;
    int32_t n_labels;
    bool overflow;
    uint32_t root;        // module node, to resolve call targets
    uint32_t bad_line;    // first construct this backend cannot compile (0 = none)
    const char *bad_what;
    uint32_t var_syms[128];
    int16_t var_vregs[128];
    uint32_t n_vars;
    int32_t loop_cont[16];
    int32_t loop_brk[16];
    int loop_depth;
    // Register allocation results
    int8_t v_reg[MIR_MAX_VREGS];
    int32_t v_spill[MIR_MAX_VREGS]; // positive offset from sp/fp
    bool has_call;
    bool used_cs[12];
    int32_t n_spills;
} MIr;

static int16_t mir_new_vreg(MIr *ir) {
    if (ir->n_vregs >= MIR_MAX_VREGS - 2) { ir->overflow = true; return 0; }
    return ir->n_vregs++;
}

static int32_t mir_new_label(MIr *ir) {
    if (ir->n_labels >= MIR_MAX_LABELS - 2) { ir->overflow = true; return 0; }
    return ir->n_labels++;
}

static void mir_emit(MIr *ir, MIrOp op, int16_t dst, int16_t a, int16_t b, int64_t imm, uint8_t aux) {
    if (ir->n_insts >= MIR_MAX_INSTS - 2) { ir->overflow = true; return; }
    ir->insts[ir->n_insts++] = (MIrInst){ (uint8_t)op, aux, dst, a, b, imm };
}

static int16_t mir_find_var(MIr *ir, uint32_t sym) {
    for (int i = (int)ir->n_vars - 1; i >= 0; i--) {
        if (ir->var_syms[i] == sym) return ir->var_vregs[i];
    }
    return -1;
}

static uint8_t mir_cc_for_op(int op, bool jump_if_true) {
    // 0=eq, 1=ne, 2=lt, 3=le, 4=gt, 5=ge
    switch (op) {
    case TOK_EQEQ: return jump_if_true ? 0 : 1;
    case TOK_NEQ:  return jump_if_true ? 1 : 0;
    case TOK_LT:   return jump_if_true ? 2 : 5;
    case TOK_LE:   return jump_if_true ? 3 : 4;
    case TOK_GT:   return jump_if_true ? 4 : 3;
    case TOK_GE:   return jump_if_true ? 5 : 2;
    default: return 255;
    }
}

static inline bool mir_uses_call_table(uint8_t op) {
    return op == MIR_CALL || op == MIR_SYSCALL || op == MIR_VEC_ADD4;
}

static bool mir_is_syscall(const char *nm, uint32_t na) {
    return (strcmp(nm, "syscall0") == 0 && na == 1) ||
           (strcmp(nm, "syscall1") == 0 && na == 2) ||
           (strcmp(nm, "syscall2") == 0 && na == 3) ||
           (strcmp(nm, "syscall3") == 0 && na == 4) ||
           (strcmp(nm, "syscall4") == 0 && na == 5) ||
           (strcmp(nm, "syscall5") == 0 && na == 6) ||
           (strcmp(nm, "syscall6") == 0 && na == 7);
}

static int16_t mir_lower_expr(MIr *ir, uint32_t nd);
static void mir_lower_stmt(MIr *ir, uint32_t nd);
static int16_t mir_unsupported(MIr *ir, uint32_t line, const char *what);

static void mir_lower_branch(MIr *ir, uint32_t cond, int32_t target_lbl, bool jump_if_true) {
    if (!cond || ir->overflow) return;
    const Node *n = &ir->ast->nodes[cond];
    if (n->kind == ND_UNOP && n->op == TOK_BANG) {
        mir_lower_branch(ir, n->a, target_lbl, !jump_if_true);
        return;
    }
    if (n->kind == ND_BINOP) {
        if (n->op == TOK_ANDAND) {
            if (!jump_if_true) {
                mir_lower_branch(ir, n->a, target_lbl, false);
                mir_lower_branch(ir, n->b, target_lbl, false);
            } else {
                int32_t l_skip = mir_new_label(ir);
                mir_lower_branch(ir, n->a, l_skip, false);
                mir_lower_branch(ir, n->b, target_lbl, true);
                mir_emit(ir, MIR_LABEL, -1, -1, -1, l_skip, 0);
            }
            return;
        }
        if (n->op == TOK_OROR) {
            if (jump_if_true) {
                mir_lower_branch(ir, n->a, target_lbl, true);
                mir_lower_branch(ir, n->b, target_lbl, true);
            } else {
                int32_t l_ok = mir_new_label(ir);
                mir_lower_branch(ir, n->a, l_ok, true);
                mir_lower_branch(ir, n->b, target_lbl, false);
                mir_emit(ir, MIR_LABEL, -1, -1, -1, l_ok, 0);
            }
            return;
        }
        uint8_t cc = mir_cc_for_op(n->op, jump_if_true);
        if (cc != 255) {
            if (n->flags & 1) { mir_unsupported(ir, n->line, "floating point"); return; }
            int16_t va = mir_lower_expr(ir, n->a);
            int16_t vb = mir_lower_expr(ir, n->b);
            mir_emit(ir, MIR_JCC, -1, va, vb, target_lbl, cc);
            return;
        }
    }
    int16_t vc = mir_lower_expr(ir, cond);
    mir_emit(ir, jump_if_true ? MIR_JNZ : MIR_JZ, -1, vc, -1, target_lbl, 0);
}

// Records the first construct the backend cannot compile. The emitter reports it and stops.
static int16_t mir_unsupported(MIr *ir, uint32_t line, const char *what) {
    if (!ir->bad_line) { ir->bad_line = line ? line : 1; ir->bad_what = what; }
    int16_t z = mir_new_vreg(ir);
    mir_emit(ir, MIR_IMM, z, -1, -1, 0, 0);
    return z;
}

static bool mir_fn_exists(MIr *ir, uint32_t sym) {
    const Node *r = &ir->ast->nodes[ir->root];
    for (uint32_t i = 0; i < r->kids_len; i++) {
        const Node *f = &ir->ast->nodes[ir->ast->kids[r->kids_off + i]];
        if (f->kind == ND_FN && f->sym == sym) return true;
    }
    return false;
}

static int16_t mir_lower_expr(MIr *ir, uint32_t nd) {
    if (!nd || ir->overflow) {
        int16_t z = mir_new_vreg(ir);
        mir_emit(ir, MIR_IMM, z, -1, -1, 0, 0);
        return z;
    }
    const Node *n = &ir->ast->nodes[nd];
    switch (n->kind) {
    case ND_INT:
    case ND_BOOL: {
        int16_t d = mir_new_vreg(ir);
        mir_emit(ir, MIR_IMM, d, -1, -1, n->ival, 0);
        return d;
    }
    case ND_IDENT: {
        int16_t v = mir_find_var(ir, n->sym);
        if (v >= 0) return v;
        return mir_unsupported(ir, n->line, "this name");
    }
    case ND_MOVE:
        return mir_lower_expr(ir, n->a);
    case ND_UNOP: {
        if (n->flags & 1) return mir_unsupported(ir, n->line, "floating point");
        if (n->op != TOK_MINUS && n->op != TOK_BANG) return mir_unsupported(ir, n->line, "this operator");
        int16_t va = mir_lower_expr(ir, n->a);
        int16_t d = mir_new_vreg(ir);
        mir_emit(ir, (n->op == TOK_MINUS) ? MIR_NEG : MIR_NOT, d, va, -1, 0, 0);
        return d;
    }
    case ND_BINOP: {
        if (n->flags & 1) return mir_unsupported(ir, n->line, "floating point");
        if (n->op == TOK_ANDAND || n->op == TOK_OROR) {
            int16_t d = mir_new_vreg(ir);
            int32_t l_false = mir_new_label(ir), l_end = mir_new_label(ir);
            mir_lower_branch(ir, nd, l_false, false);
            mir_emit(ir, MIR_IMM, d, -1, -1, 1, 0);
            mir_emit(ir, MIR_JMP, -1, -1, -1, l_end, 0);
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_false, 0);
            mir_emit(ir, MIR_IMM, d, -1, -1, 0, 0);
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_end, 0);
            return d;
        }
        int16_t va = mir_lower_expr(ir, n->a);
        int16_t vb = mir_lower_expr(ir, n->b);
        int16_t d = mir_new_vreg(ir);
        switch (n->op) {
        case TOK_PLUS:    mir_emit(ir, MIR_ADD, d, va, vb, 0, 0); break;
        case TOK_MINUS:   mir_emit(ir, MIR_SUB, d, va, vb, 0, 0); break;
        case TOK_STAR:    mir_emit(ir, MIR_MUL, d, va, vb, 0, 0); break;
        case TOK_SLASH:   mir_emit(ir, MIR_SDIV, d, va, vb, 0, 0); break;
        case TOK_PERCENT: mir_emit(ir, MIR_SMOD, d, va, vb, 0, 0); break;
        case TOK_AMP:     mir_emit(ir, MIR_AND, d, va, vb, 0, 0); break;
        case TOK_PIPE:    mir_emit(ir, MIR_OR, d, va, vb, 0, 0); break;
        case TOK_CARET:   mir_emit(ir, MIR_XOR, d, va, vb, 0, 0); break;
        case TOK_SHL:     mir_emit(ir, MIR_SHL, d, va, vb, 0, 0); break;
        case TOK_SHR:     mir_emit(ir, MIR_SHR, d, va, vb, 0, 0); break;
        default: {
            uint8_t cc = mir_cc_for_op(n->op, true);
            if (cc != 255) mir_emit(ir, MIR_CMP_SET, d, va, vb, 0, cc);
            else return mir_unsupported(ir, n->line, "this operator");
            break;
        }
        }
        return d;
    }
    case ND_IF: {
        int16_t d = mir_new_vreg(ir);
        int32_t l_else = mir_new_label(ir), l_end = mir_new_label(ir);
        mir_lower_branch(ir, n->a, l_else, false);
        int16_t vt = mir_lower_expr(ir, n->b);
        mir_emit(ir, MIR_MOV, d, vt, -1, 0, 0);
        if (n->c) {
            mir_emit(ir, MIR_JMP, -1, -1, -1, l_end, 0);
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_else, 0);
            int16_t ve = mir_lower_expr(ir, n->c);
            mir_emit(ir, MIR_MOV, d, ve, -1, 0, 0);
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_end, 0);
        } else {
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_else, 0);
        }
        return d;
    }
    case ND_BLOCK: {
        int16_t last_v = -1;
        uint32_t outer = ir->n_vars; // names bound in the block end with it
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = ir->ast->kids[n->kids_off + i];
            if (i + 1 == n->kids_len && ir->ast->nodes[st].kind == ND_EXPR_STMT) {
                last_v = mir_lower_expr(ir, ir->ast->nodes[st].a);
            } else {
                mir_lower_stmt(ir, st);
            }
        }
        ir->n_vars = outer;
        if (last_v >= 0) return last_v;
        int16_t z = mir_new_vreg(ir);
        mir_emit(ir, MIR_IMM, z, -1, -1, 0, 0);
        return z;
    }
    case ND_CALL: {
        uint32_t st_i = (n->op == 2) ? 1 : 0;
        uint32_t na = (n->kids_len > st_i) ? (n->kids_len - st_i) : 0;
        const char *nm = n->sym ? strpool_get(ir->ast->sp, n->sym) : "";
        if (strcmp(nm, "load64") == 0 && na == 2) {
            int16_t vp = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i]);
            int16_t vo = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i + 1]);
            int16_t addr = mir_new_vreg(ir);
            mir_emit(ir, MIR_ADD, addr, vp, vo, 0, 0);
            int16_t d = mir_new_vreg(ir);
            mir_emit(ir, MIR_LOAD64, d, addr, -1, 0, 0);
            return d;
        }
        if (strcmp(nm, "store64") == 0 && na == 3) {
            int16_t vp = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i]);
            int16_t vo = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i + 1]);
            int16_t vv = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i + 2]);
            int16_t addr = mir_new_vreg(ir);
            mir_emit(ir, MIR_ADD, addr, vp, vo, 0, 0);
            mir_emit(ir, MIR_STORE64, -1, addr, vv, 0, 0);
            return vv;
        }
        if (strcmp(nm, "vec_add4") == 0 && na == 3) {
            if (ir->n_calls >= MIR_MAX_CALLS - 1) { ir->overflow = true; return 0; }
            uint32_t cid = ir->n_calls++;
            ir->calls[cid].target_sym = 0;
            ir->calls[cid].nargs = 3;
            for (uint32_t i = 0; i < 3; i++) {
                ir->calls[cid].args[i] = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i + i]);
            }
            mir_emit(ir, MIR_VEC_ADD4, -1, -1, -1, cid, 0);
            int16_t d = mir_new_vreg(ir);
            mir_emit(ir, MIR_MOV, d, ir->calls[cid].args[0], -1, 0, 0);
            return d;
        }
        if (mir_is_syscall(nm, na)) {
            if (ir->n_calls >= MIR_MAX_CALLS - 1) { ir->overflow = true; return 0; }
            uint32_t cid = ir->n_calls++;
            ir->calls[cid].target_sym = 0;
            ir->calls[cid].nargs = (uint8_t)na;
            for (uint32_t i = 0; i < na; i++) {
                ir->calls[cid].args[i] = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i + i]);
            }
            int16_t d = mir_new_vreg(ir);
            mir_emit(ir, MIR_SYSCALL, d, -1, -1, cid, 0);
            return d;
        }
        if (n->op == 1 || n->op == 3 || !mir_fn_exists(ir, n->sym)) {
            return mir_unsupported(ir, n->line, n->sym ? nm : "this call");
        }
        if (na > 8) return mir_unsupported(ir, n->line, "a call with more than 8 arguments");
        if (ir->n_calls >= MIR_MAX_CALLS - 1) { ir->overflow = true; return 0; }
        uint32_t cid = ir->n_calls++;
        ir->calls[cid].target_sym = n->sym;
        ir->calls[cid].nargs = (uint8_t)na;
        for (uint32_t i = 0; i < na; i++) {
            ir->calls[cid].args[i] = mir_lower_expr(ir, ir->ast->kids[n->kids_off + st_i + i]);
        }
        int16_t d = mir_new_vreg(ir);
        mir_emit(ir, MIR_CALL, d, -1, -1, cid, 0);
        return d;
    }
    case ND_EXPR_STMT: case ND_LET: case ND_ASSIGN: case ND_WHILE: case ND_FOR:
    case ND_BREAK: case ND_CONTINUE: case ND_RETURN:
        mir_lower_stmt(ir, nd);
        return mir_lower_expr(ir, 0);
    default:
        return mir_unsupported(ir, n->line, n->kind == ND_STR ? "a string" : n->kind == ND_FLOAT ? "floating point" : "this expression");
    }
}

static void mir_lower_stmt(MIr *ir, uint32_t nd) {
    if (!nd || ir->overflow) return;
    const Node *n = &ir->ast->nodes[nd];
    switch (n->kind) {
    case ND_EXPR_STMT:
        mir_lower_expr(ir, n->a);
        return;
    case ND_LET: {
        int16_t val = mir_lower_expr(ir, n->a);
        int16_t v = mir_new_vreg(ir);
        mir_emit(ir, MIR_MOV, v, val, -1, 0, 0);
        if (ir->n_vars < 128) {
            ir->var_syms[ir->n_vars] = n->sym;
            ir->var_vregs[ir->n_vars++] = v;
        } else ir->overflow = true;
        return;
    }
    case ND_ASSIGN: {
        if (ir->ast->nodes[n->a].kind == ND_IDENT) {
            int16_t dst = mir_find_var(ir, ir->ast->nodes[n->a].sym);
            if (dst < 0) { mir_unsupported(ir, n->line, "this assignment"); return; }
            int16_t val = mir_lower_expr(ir, n->b);
            if (n->op == TOK_ASSIGN) mir_emit(ir, MIR_MOV, dst, val, -1, 0, 0);
            else if (n->op == TOK_PLUS_EQ) mir_emit(ir, MIR_ADD, dst, dst, val, 0, 0);
            else if (n->op == TOK_MINUS_EQ) mir_emit(ir, MIR_SUB, dst, dst, val, 0, 0);
            else mir_unsupported(ir, n->line, "this assignment operator");
            if (n->flags & 1) mir_unsupported(ir, n->line, "floating point");
        } else {
            mir_unsupported(ir, n->line, "assignment to an element or field");
        }
        return;
    }
    case ND_IF: {
        int32_t l_else = mir_new_label(ir), l_end = mir_new_label(ir);
        mir_lower_branch(ir, n->a, l_else, false);
        mir_lower_stmt(ir, n->b);
        if (n->c) {
            mir_emit(ir, MIR_JMP, -1, -1, -1, l_end, 0);
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_else, 0);
            mir_lower_stmt(ir, n->c);
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_end, 0);
        } else {
            mir_emit(ir, MIR_LABEL, -1, -1, -1, l_else, 0);
        }
        return;
    }
    case ND_WHILE: {
        int32_t l_top = mir_new_label(ir), l_end = mir_new_label(ir);
        mir_emit(ir, MIR_LABEL, -1, -1, -1, l_top, 0);
        mir_lower_branch(ir, n->a, l_end, false);
        int d = ir->loop_depth++;
        ir->loop_cont[d] = l_top;
        ir->loop_brk[d] = l_end;
        mir_lower_stmt(ir, n->b);
        ir->loop_depth--;
        mir_emit(ir, MIR_JMP, -1, -1, -1, l_top, 0);
        mir_emit(ir, MIR_LABEL, -1, -1, -1, l_end, 0);
        return;
    }
    case ND_FOR: {
        if (n->op != 0) { mir_unsupported(ir, n->line, "a loop over a collection"); return; }
        uint32_t saved_v = ir->n_vars;
        int16_t v_init = mir_lower_expr(ir, n->a);
        int16_t iv = mir_new_vreg(ir);
        mir_emit(ir, MIR_MOV, iv, v_init, -1, 0, 0);
        int16_t v_end = mir_lower_expr(ir, n->b);
        int16_t ev = mir_new_vreg(ir);
        mir_emit(ir, MIR_MOV, ev, v_end, -1, 0, 0);
        if (ir->n_vars < 128) {
            ir->var_syms[ir->n_vars] = n->sym;
            ir->var_vregs[ir->n_vars++] = iv;
        }
        int32_t l_body = mir_new_label(ir), l_cont = mir_new_label(ir), l_end = mir_new_label(ir);
        mir_emit(ir, MIR_JCC, -1, iv, ev, l_end, 5); // jge end
        mir_emit(ir, MIR_LABEL, -1, -1, -1, l_body, 0);
        int d = ir->loop_depth++;
        ir->loop_cont[d] = l_cont;
        ir->loop_brk[d] = l_end;
        mir_lower_stmt(ir, n->c);
        ir->loop_depth--;
        mir_emit(ir, MIR_LABEL, -1, -1, -1, l_cont, 0);
        int16_t one = mir_new_vreg(ir);
        mir_emit(ir, MIR_IMM, one, -1, -1, 1, 0);
        mir_emit(ir, MIR_ADD, iv, iv, one, 0, 0);
        mir_emit(ir, MIR_JCC, -1, iv, ev, l_body, 2); // jlt body
        mir_emit(ir, MIR_LABEL, -1, -1, -1, l_end, 0);
        ir->n_vars = saved_v;
        return;
    }
    case ND_BREAK:
        if (ir->loop_depth > 0) mir_emit(ir, MIR_JMP, -1, -1, -1, ir->loop_brk[ir->loop_depth - 1], 0);
        return;
    case ND_CONTINUE:
        if (ir->loop_depth > 0) mir_emit(ir, MIR_JMP, -1, -1, -1, ir->loop_cont[ir->loop_depth - 1], 0);
        return;
    case ND_RETURN: {
        int16_t rv = n->a ? mir_lower_expr(ir, n->a) : -1;
        if (rv < 0) { rv = mir_new_vreg(ir); mir_emit(ir, MIR_IMM, rv, -1, -1, 0, 0); }
        mir_emit(ir, MIR_RET, -1, rv, -1, 0, 0);
        return;
    }
    case ND_BLOCK: {
        uint32_t outer = ir->n_vars;
        for (uint32_t i = 0; i < n->kids_len; i++) mir_lower_stmt(ir, ir->ast->kids[n->kids_off + i]);
        ir->n_vars = outer;
        return;
    }
    default:
        mir_lower_expr(ir, nd);
        return;
    }
}

// Target-independent 2-pass SSA copy propagation + dead pure instruction elimination
static void mir_opt_copy_dce(MIr *ir, uint32_t nparams) {
    for (int pass = 0; pass < 2; pass++) {
        uint16_t defs[MIR_MAX_VREGS], uses[MIR_MAX_VREGS];
        memset(defs, 0, sizeof(uint16_t) * (size_t)ir->n_vregs);
        memset(uses, 0, sizeof(uint16_t) * (size_t)ir->n_vregs);
        for (uint32_t p = 0; p < nparams && (int)p < ir->n_vregs; p++) defs[p] = 1;
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            MIrInst *in = &ir->insts[i];
            if (in->op == MIR_NOP) continue;
            if (in->dst >= 0) defs[in->dst]++;
            if (in->a >= 0) uses[in->a]++;
            if (in->b >= 0) uses[in->b]++;
            if (mir_uses_call_table(in->op)) {
                MIrCall *ci = &ir->calls[in->imm];
                for (uint8_t k = 0; k < ci->nargs; k++) if (ci->args[k] >= 0) uses[ci->args[k]]++;
            }
        }
        int16_t repl[MIR_MAX_VREGS];
        for (int v = 0; v < ir->n_vregs; v++) repl[v] = (int16_t)v;
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            MIrInst *in = &ir->insts[i];
            if (in->op == MIR_MOV && in->dst >= (int16_t)nparams && in->a >= 0 &&
                defs[in->dst] == 1 && defs[in->a] == 1) {
                int16_t r = in->a;
                while (repl[r] != r) r = repl[r];
                repl[in->dst] = r;
                in->op = MIR_NOP;
            }
        }
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            MIrInst *in = &ir->insts[i];
            if (in->op == MIR_NOP) continue;
            if (in->a >= 0) { int16_t r = in->a; while (repl[r] != r) r = repl[r]; in->a = r; }
            if (in->b >= 0) { int16_t r = in->b; while (repl[r] != r) r = repl[r]; in->b = r; }
            if (mir_uses_call_table(in->op)) {
                MIrCall *ci = &ir->calls[in->imm];
                for (uint8_t k = 0; k < ci->nargs; k++) {
                    if (ci->args[k] >= 0) { int16_t r = ci->args[k]; while (repl[r] != r) r = repl[r]; ci->args[k] = r; }
                }
            }
            if (in->dst >= 0 && uses[in->dst] == 0 && in->op >= MIR_MOV && in->op <= MIR_CMP_SET &&
                in->op != MIR_SDIV && in->op != MIR_SMOD) {
                in->op = MIR_NOP;
            }
        }
    }
}

// Target-independent parameterized Linear-Scan Register Allocator
static void mir_regalloc(MIr *ir, uint32_t nparams,
                         const int8_t *caller_regs, int n_caller,
                         const int8_t *callee_regs, int n_callee) {
    int32_t v_start[MIR_MAX_VREGS], v_end[MIR_MAX_VREGS], lbl_pos[MIR_MAX_LABELS];
    bool v_call[MIR_MAX_VREGS];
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
        MIrInst *in = &ir->insts[i];
        int32_t p = (int32_t)i;
        if (in->op == MIR_LABEL && in->imm >= 0 && in->imm < ir->n_labels) lbl_pos[in->imm] = p;
        if (in->dst >= 0) { if (p < v_start[in->dst]) v_start[in->dst] = p; if (p > v_end[in->dst]) v_end[in->dst] = p; }
        if (in->a >= 0)   { if (p < v_start[in->a])   v_start[in->a] = p;   if (p > v_end[in->a])   v_end[in->a] = p; }
        if (in->b >= 0)   { if (p < v_start[in->b])   v_start[in->b] = p;   if (p > v_end[in->b])   v_end[in->b] = p; }
        if (mir_uses_call_table(in->op)) {
            if (in->op != MIR_VEC_ADD4) ir->has_call = true;
            MIrCall *ci = &ir->calls[in->imm];
            for (uint8_t k = 0; k < ci->nargs; k++) {
                int16_t av = ci->args[k];
                if (av >= 0) { if (p < v_start[av]) v_start[av] = p; if (p > v_end[av]) v_end[av] = p; }
            }
        }
    }
    for (int pass = 0; pass < 4; pass++) {
        bool ch = false;
        for (uint32_t i = 0; i < ir->n_insts; i++) {
            MIrInst *in = &ir->insts[i];
            if (in->op == MIR_JMP || in->op == MIR_JCC || in->op == MIR_JZ || in->op == MIR_JNZ) {
                int32_t tgt = (int32_t)in->imm;
                if (tgt >= 0 && tgt < ir->n_labels && lbl_pos[tgt] >= 0 && lbl_pos[tgt] < (int32_t)i) {
                    int32_t lp = lbl_pos[tgt];
                    for (int v = 0; v < ir->n_vregs; v++) {
                        if (v_start[v] <= lp && v_end[v] >= lp && v_end[v] < (int32_t)i) {
                            v_end[v] = (int32_t)i; ch = true;
                        }
                    }
                }
            }
        }
        if (!ch) break;
    }
    for (uint32_t i = 0; i < ir->n_insts; i++) {
        if (ir->insts[i].op == MIR_CALL || ir->insts[i].op == MIR_SYSCALL) {
            int32_t p = (int32_t)i;
            for (int v = 0; v < ir->n_vregs; v++) {
                if (v_start[v] < p && v_end[v] > p) v_call[v] = true;
            }
        }
    }
    int16_t order[MIR_MAX_VREGS]; int n_ord = 0;
    for (int v = 0; v < ir->n_vregs; v++) if (v_end[v] >= v_start[v]) order[n_ord++] = (int16_t)v;
    for (int i = 1; i < n_ord; i++) {
        int16_t key = order[i]; int j = i - 1;
        while (j >= 0 && v_start[order[j]] > v_start[key]) { order[j + 1] = order[j]; j--; }
        order[j + 1] = key;
    }
    int16_t active[32]; int n_act = 0;
    bool reg_busy[32] = {false};
    memset(ir->used_cs, 0, sizeof(ir->used_cs));
    ir->n_spills = 0;
    for (int oi = 0; oi < n_ord; oi++) {
        int16_t v = order[oi];
        int w = 0;
        for (int a = 0; a < n_act; a++) {
            int16_t av = active[a];
            if (v_end[av] < v_start[v]) reg_busy[ir->v_reg[av]] = false;
            else active[w++] = av;
        }
        n_act = w;
        int8_t chosen = -1;
        if (!v_call[v]) {
            for (int r = 0; r < n_caller; r++) {
                if (!reg_busy[caller_regs[r]]) { chosen = caller_regs[r]; break; }
            }
        }
        if (chosen < 0) {
            for (int r = 0; r < n_callee; r++) {
                if (!reg_busy[callee_regs[r]]) { chosen = callee_regs[r]; ir->used_cs[r] = true; break; }
            }
        }
        if (chosen >= 0) {
            ir->v_reg[v] = chosen;
            reg_busy[chosen] = true;
            active[n_act++] = v;
        } else {
            ir->n_spills++;
            ir->v_spill[v] = ir->n_spills * 8;
        }
    }
}

// =============================================================================
// Target 1: AArch64 (ARM64) Linear-Scan Native Emitter (AAPCS64)
// Scratch: x16, x17; Frame: x29(fp), x30(lr); Caller: x0..x7, x9..x15; Callee: x19..x26
// =============================================================================

static inline uint32_t a64_mov_rr(int rd, int rm) {
    return 0xAA0003E0U | ((uint32_t)rm << 16) | (uint32_t)rd; // orr rd, xzr, rm
}
static inline void a64_mov_imm64(TBuf *cb, int rd, int64_t val) {
    uint64_t u = (uint64_t)val;
    if (val < 0 && val >= -65536) {
        uint32_t inv = (uint32_t)((~u) & 0xFFFFU);
        tb_u32(cb, 0x92800000U | (inv << 5) | (uint32_t)rd); // movn rd, #~u
        return;
    }
    tb_u32(cb, 0xD2800000U | ((uint32_t)(u & 0xFFFFU) << 5) | (uint32_t)rd); // movz rd, #u0
    if ((u >> 16) & 0xFFFFU) tb_u32(cb, 0xF2A00000U | ((uint32_t)((u >> 16) & 0xFFFFU) << 5) | (uint32_t)rd);
    if ((u >> 32) & 0xFFFFU) tb_u32(cb, 0xF2C00000U | ((uint32_t)((u >> 32) & 0xFFFFU) << 5) | (uint32_t)rd);
    if ((u >> 48) & 0xFFFFU) tb_u32(cb, 0xF2E00000U | ((uint32_t)((u >> 48) & 0xFFFFU) << 5) | (uint32_t)rd);
}
static inline void a64_ldr_sp(TBuf *cb, int rt, uint32_t off) {
    tb_u32(cb, 0xF94003E0U | ((off / 8U) << 10) | (uint32_t)rt); // ldr rt, [sp, #off]
}
static inline void a64_str_sp(TBuf *cb, int rt, uint32_t off) {
    tb_u32(cb, 0xF90003E0U | ((off / 8U) << 10) | (uint32_t)rt); // str rt, [sp, #off]
}
static int a64_load_v(MIr *ir, TBuf *cb, int16_t v, int scratch) {
    if (ir->v_reg[v] >= 0) return ir->v_reg[v];
    a64_ldr_sp(cb, scratch, (uint32_t)ir->v_spill[v]);
    return scratch;
}
static void a64_store_v(MIr *ir, TBuf *cb, int16_t v, int src) {
    if (ir->v_reg[v] >= 0) {
        if (ir->v_reg[v] != src) tb_u32(cb, a64_mov_rr(ir->v_reg[v], src));
    } else {
        a64_str_sp(cb, src, (uint32_t)ir->v_spill[v]);
    }
}
static uint32_t a64_cond(uint8_t cc) {
    // 0=eq, 1=ne, 2=lt, 3=le, 4=gt, 5=ge -> ARM64 cond codes
    static const uint32_t C[6] = { 0x0, 0x1, 0xB, 0xD, 0xC, 0xA };
    return C[cc < 6 ? cc : 0];
}
static void a64_emit_syscall(MIr *ir, TBuf *cb, int64_t cid, int16_t dst) {
    MIrCall *ci = &ir->calls[cid];
    bool cconf = false;
    for (uint8_t k = 0; k < ci->nargs; k++) {
        int sr = ir->v_reg[ci->args[k]];
        if (sr < 0) continue;
        for (uint8_t j = 0; j < k; j++) {
            int dr = (j == 0) ? 8 : (int)(j - 1);
            if (sr == dr) cconf = true;
        }
    }
    if (cconf) {
        uint32_t tsz = ((ci->nargs * 8U) + 15U) & ~15U;
        tb_u32(cb, 0xD10003FFU | (tsz << 10));
        for (uint8_t k = 0; k < ci->nargs; k++) {
            int r = (ir->v_reg[ci->args[k]] >= 0) ? ir->v_reg[ci->args[k]] : 16;
            if (ir->v_reg[ci->args[k]] < 0) a64_ldr_sp(cb, 16, (uint32_t)ir->v_spill[ci->args[k]] + tsz);
            a64_str_sp(cb, r, k * 8U);
        }
        for (uint8_t k = 0; k < ci->nargs; k++) {
            int dr = (k == 0) ? 8 : (int)(k - 1);
            a64_ldr_sp(cb, dr, k * 8U);
        }
        tb_u32(cb, 0x910003FFU | (tsz << 10));
    } else {
        for (uint8_t k = 0; k < ci->nargs; k++) {
            int dr = (k == 0) ? 8 : (int)(k - 1);
            int sr = ir->v_reg[ci->args[k]];
            if (sr >= 0) { if (sr != dr) tb_u32(cb, a64_mov_rr(dr, sr)); }
            else a64_ldr_sp(cb, dr, (uint32_t)ir->v_spill[ci->args[k]]);
        }
    }
    tb_u32(cb, 0xD4000001U); // svc #0
    a64_store_v(ir, cb, dst, 0);
}
static void a64_emit_vec_add4(MIr *ir, TBuf *cb, int64_t cid) {
    MIrCall *ci = &ir->calls[cid];
    int ra = a64_load_v(ir, cb, ci->args[1], 16);
    tb_u32(cb, 0x3DC00000U | ((uint32_t)ra << 5)); // ldr q0, [ra]
    int rb = a64_load_v(ir, cb, ci->args[2], 17);
    tb_u32(cb, 0x3DC00001U | ((uint32_t)rb << 5)); // ldr q1, [rb]
    tb_u32(cb, 0x4EA18400U);                       // add v0.4s, v0.4s, v1.4s
    int rd = a64_load_v(ir, cb, ci->args[0], 16);
    tb_u32(cb, 0x3D800000U | ((uint32_t)rd << 5)); // str q0, [rd]
}

typedef struct { uint32_t sym; uint32_t node; uint32_t code_off; bool used; } MFn;
typedef struct { uint32_t pos; uint32_t target_sym; } MCallFix;

static void mir_add_call_fix(MCallFix **fixes, uint32_t *count, uint32_t pos, uint32_t sym) {
    if ((*count & (*count - 1)) == 0) *fixes = realloc(*fixes, (*count ? *count * 2 : 1) * sizeof **fixes);
    (*fixes)[(*count)++] = (MCallFix){ pos, sym };
}

static void mir_dce_walk(Ast *ast, uint32_t nd, MFn *fns, uint32_t n_fns, uint32_t *q, uint32_t *qlen) {
    if (!nd) return;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_CALL && n->sym) {
        for (uint32_t i = 0; i < n_fns; i++) {
            if (fns[i].sym == n->sym && !fns[i].used) {
                fns[i].used = true;
                q[(*qlen)++] = i;
            }
        }
    }
    mir_dce_walk(ast, n->a, fns, n_fns, q, qlen);
    mir_dce_walk(ast, n->b, fns, n_fns, q, qlen);
    mir_dce_walk(ast, n->c, fns, n_fns, q, qlen);
    for (uint32_t i = 0; i < n->kids_len; i++) {
        mir_dce_walk(ast, ast->kids[n->kids_off + i], fns, n_fns, q, qlen);
    }
}

static void mir_mark_reachable(Ast *ast, MFn *fns, uint32_t n_fns, int main_idx) {
    uint32_t q[MIR_MAX_FNS]; uint32_t qlen = 0, qh = 0;
    fns[main_idx].used = true;
    q[qlen++] = (uint32_t)main_idx;
    while (qh < qlen) {
        uint32_t fi = q[qh++];
        mir_dce_walk(ast, ast->nodes[fns[fi].node].a, fns, n_fns, q, &qlen);
    }
}

static bool emit_aarch64_ir(Ast *ast, uint32_t root, const char *out_path, Diag *diag) {
    MFn fns[MIR_MAX_FNS]; uint32_t n_fns = 0;
    uint32_t main_sym = strpool_intern_cstr(ast->sp, "main");
    int main_idx = -1;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len && n_fns < MIR_MAX_FNS; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_FN) {
            if (ast->nodes[nd].sym == main_sym) main_idx = (int)n_fns;
            fns[n_fns++] = (MFn){ ast->nodes[nd].sym, nd, 0, false };
        }
    }
    if (main_idx < 0) { diag_error(diag, ast->filename, 1, "missing_main", "no main function"); return false; }
    mir_mark_reachable(ast, fns, n_fns, main_idx);

    TBuf cb; tb_init(&cb);
    MCallFix *cfix = NULL; uint32_t n_cfix = 0;

    // _start: bl main; movz x8, #94 (SYS_exit_group); svc #0
    uint32_t start_bl = cb.len;
    tb_u32(&cb, 0x94000000U); // bl main (patched below)
    tb_u32(&cb, 0xD2800BC8U); // movz x8, #94
    tb_u32(&cb, 0xD4000001U); // svc #0

    static const int8_t A64_CALLER[15] = { 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15 };
    static const int8_t A64_CALLEE[8]  = { 19, 20, 21, 22, 23, 24, 25, 26 };

    for (uint32_t fi = 0; fi < n_fns; fi++) {
        if (!fns[fi].used) continue;
        const Node *fn = &ast->nodes[fns[fi].node];
        fns[fi].code_off = cb.len;
        MIr *ir = (MIr *)calloc(1, sizeof(MIr));
        ir->ast = ast;
        ir->root = root;
        uint32_t nparams = fn->kids_len <= 8 ? fn->kids_len : 8;
        for (uint32_t p = 0; p < nparams; p++) {
            int16_t pv = mir_new_vreg(ir);
            ir->var_syms[ir->n_vars] = ast->nodes[ast->kids[fn->kids_off + p]].sym;
            ir->var_vregs[ir->n_vars++] = pv;
        }
        if (fn->kids_len > 8) mir_unsupported(ir, fn->line, "a function with more than 8 parameters");
        if (fn->b || fn->c) mir_unsupported(ir, fn->line, "'requires' and 'ensures'");
        mir_lower_stmt(ir, fn->a);
        if (ir->bad_line) {
            char msg[256];
            snprintf(msg, sizeof(msg), "%s is not supported on aarch64-linux yet (in function '%s')", ir->bad_what, strpool_get(ast->sp, fn->sym));
            diag_error(diag, ast->filename, ir->bad_line, "unsupported_on_target", msg);
            free(ir);
            tb_free(&cb);
            return false;
        }
        if (ir->overflow) {
            diag_error(diag, ast->filename, fn->line, "ir_overflow", "IR capacity exceeded");
            free(ir);
            tb_free(&cb);
            return false;
        }
        mir_opt_copy_dce(ir, nparams);
        mir_regalloc(ir, nparams, A64_CALLER, 15, A64_CALLEE, 8);

        int n_cs = 0;
        for (int k = 0; k < 8; k++) if (ir->used_cs[k]) n_cs++;
        bool frameless = (!ir->has_call && ir->n_spills == 0 && n_cs == 0);
        uint32_t frame = 0;
        uint32_t cs_off[8] = {0};
        if (!frameless) {
            uint32_t slot = 16; // [sp+0]=x29, [sp+8]=x30
            for (int k = 0; k < 8; k++) if (ir->used_cs[k]) { cs_off[k] = slot; slot += 8; }
            for (int v = 0; v < ir->n_vregs; v++) if (ir->v_reg[v] < 0 && ir->v_spill[v] > 0) ir->v_spill[v] += (int32_t)slot - 8;
            slot += (uint32_t)(ir->n_spills * 8);
            frame = (slot + 15U) & ~15U;
            tb_u32(&cb, 0xD10003FFU | (frame << 10)); // sub sp, sp, #frame
            tb_u32(&cb, 0xA9007BFDU);                 // stp x29, x30, [sp]
            tb_u32(&cb, 0x910003FDU);                 // mov x29, sp
            for (int k = 0; k < 8; k++) if (ir->used_cs[k]) a64_str_sp(&cb, A64_CALLEE[k], cs_off[k]);
        }
        // Move incoming x0..x(nparams-1) into allocated vregs
        bool conflict = false;
        for (uint32_t p = 0; p < nparams; p++) {
            int8_t dr = ir->v_reg[p];
            if (dr < 0 || dr == (int8_t)p) continue;
            for (uint32_t q = p + 1; q < nparams; q++) if (dr == (int8_t)q) conflict = true;
        }
        if (conflict) {
            uint32_t tmp_sz = ((nparams * 8U) + 15U) & ~15U;
            tb_u32(&cb, 0xD10003FFU | (tmp_sz << 10));
            for (uint32_t p = 0; p < nparams; p++) a64_str_sp(&cb, (int)p, p * 8U);
            for (uint32_t p = 0; p < nparams; p++) {
                a64_ldr_sp(&cb, 16, p * 8U);
                if (ir->v_reg[p] >= 0) tb_u32(&cb, a64_mov_rr(ir->v_reg[p], 16));
                else a64_str_sp(&cb, 16, (uint32_t)ir->v_spill[p] + tmp_sz);
            }
            tb_u32(&cb, 0x910003FFU | (tmp_sz << 10));
        } else {
            for (uint32_t p = 0; p < nparams; p++) a64_store_v(ir, &cb, (int16_t)p, (int)p);
        }

        uint32_t lbl_off[MIR_MAX_LABELS];
        for (int l = 0; l < ir->n_labels; l++) lbl_off[l] = UINT32_MAX;
        struct { uint32_t pos; int32_t lbl; uint8_t kind; uint8_t aux; } jp[MIR_MAX_INSTS];
        uint32_t n_jp = 0;

        for (uint32_t i = 0; i < ir->n_insts; i++) {
            MIrInst *in = &ir->insts[i];
            switch ((MIrOp)in->op) {
            case MIR_NOP: break;
            case MIR_LABEL: lbl_off[in->imm] = cb.len; break;
            case MIR_MOV: {
                int ra = a64_load_v(ir, &cb, in->a, 16);
                a64_store_v(ir, &cb, in->dst, ra);
                break;
            }
            case MIR_IMM: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 16;
                a64_mov_imm64(&cb, dr, in->imm);
                if (ir->v_reg[in->dst] < 0) a64_str_sp(&cb, dr, (uint32_t)ir->v_spill[in->dst]);
                break;
            }
            case MIR_ADD: case MIR_SUB: case MIR_MUL: case MIR_SDIV: case MIR_SMOD:
            case MIR_AND: case MIR_OR: case MIR_XOR: case MIR_SHL: case MIR_SHR: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 16;
                int ra = a64_load_v(ir, &cb, in->a, 16);
                int rb = a64_load_v(ir, &cb, in->b, 17);
                uint32_t rn = (uint32_t)ra, rm = (uint32_t)rb, rd = (uint32_t)dr;
                if (in->op == MIR_ADD)       tb_u32(&cb, 0x8B000000U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_SUB)  tb_u32(&cb, 0xCB000000U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_MUL)  tb_u32(&cb, 0x9B007C00U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_SDIV) tb_u32(&cb, 0x9AC00C00U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_SMOD) {
                    // Use unallocated x8 for quotient so spilled dividend in x16 (rn) is never clobbered
                    // sdiv x8, rn, rm; msub rd, x8, rm, rn
                    tb_u32(&cb, 0x9AC00C00U | (rm << 16) | (rn << 5) | 8U);
                    tb_u32(&cb, 0x9B008000U | (rm << 16) | (rn << 10) | (8U << 5) | rd);
                }
                else if (in->op == MIR_AND)  tb_u32(&cb, 0x8A000000U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_OR)   tb_u32(&cb, 0xAA000000U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_XOR)  tb_u32(&cb, 0xCA000000U | (rm << 16) | (rn << 5) | rd);
                else if (in->op == MIR_SHL)  tb_u32(&cb, 0x9AC02000U | (rm << 16) | (rn << 5) | rd);
                else                         tb_u32(&cb, 0x9AC02400U | (rm << 16) | (rn << 5) | rd);
                if (ir->v_reg[in->dst] < 0) a64_str_sp(&cb, dr, (uint32_t)ir->v_spill[in->dst]);
                break;
            }
            case MIR_NEG: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 16;
                int ra = a64_load_v(ir, &cb, in->a, 16);
                tb_u32(&cb, 0xCB0003E0U | ((uint32_t)ra << 16) | (uint32_t)dr); // sub dr, xzr, ra
                if (ir->v_reg[in->dst] < 0) a64_str_sp(&cb, dr, (uint32_t)ir->v_spill[in->dst]);
                break;
            }
            case MIR_NOT: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 16;
                int ra = a64_load_v(ir, &cb, in->a, 16);
                tb_u32(&cb, 0xF100001FU | ((uint32_t)ra << 5)); // cmp ra, #0
                tb_u32(&cb, 0x9A9F17E0U | (uint32_t)dr);        // cset dr, eq
                if (ir->v_reg[in->dst] < 0) a64_str_sp(&cb, dr, (uint32_t)ir->v_spill[in->dst]);
                break;
            }
            case MIR_CMP_SET: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 16;
                int ra = a64_load_v(ir, &cb, in->a, 16);
                int rb = a64_load_v(ir, &cb, in->b, 17);
                tb_u32(&cb, 0xEB00001FU | ((uint32_t)rb << 16) | ((uint32_t)ra << 5)); // cmp ra, rb
                uint32_t inv_c = a64_cond(in->aux) ^ 1U;
                tb_u32(&cb, 0x9A9F07E0U | (inv_c << 12) | (uint32_t)dr); // cset dr, cond
                if (ir->v_reg[in->dst] < 0) a64_str_sp(&cb, dr, (uint32_t)ir->v_spill[in->dst]);
                break;
            }
            case MIR_LOAD64: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 16;
                int ra = a64_load_v(ir, &cb, in->a, 16);
                tb_u32(&cb, 0xF9400000U | ((uint32_t)ra << 5) | (uint32_t)dr); // ldr dr, [ra]
                if (ir->v_reg[in->dst] < 0) a64_str_sp(&cb, dr, (uint32_t)ir->v_spill[in->dst]);
                break;
            }
            case MIR_STORE64: {
                int ra = a64_load_v(ir, &cb, in->a, 16);
                int rb = a64_load_v(ir, &cb, in->b, 17);
                tb_u32(&cb, 0xF9000000U | ((uint32_t)ra << 5) | (uint32_t)rb); // str rb, [ra]
                break;
            }
            case MIR_JMP:
                jp[n_jp++] = (typeof(jp[0])){ cb.len, (int32_t)in->imm, 0, 0 };
                tb_u32(&cb, 0x14000000U); // b #imm26
                break;
            case MIR_JCC: {
                int ra = a64_load_v(ir, &cb, in->a, 16);
                int rb = a64_load_v(ir, &cb, in->b, 17);
                tb_u32(&cb, 0xEB00001FU | ((uint32_t)rb << 16) | ((uint32_t)ra << 5));
                jp[n_jp++] = (typeof(jp[0])){ cb.len, (int32_t)in->imm, 1, (uint8_t)a64_cond(in->aux) };
                tb_u32(&cb, 0x54000000U | a64_cond(in->aux)); // b.cc #imm19
                break;
            }
            case MIR_JZ: case MIR_JNZ: {
                int ra = a64_load_v(ir, &cb, in->a, 16);
                jp[n_jp++] = (typeof(jp[0])){ cb.len, (int32_t)in->imm, (uint8_t)(in->op == MIR_JZ ? 2 : 3), (uint8_t)ra };
                tb_u32(&cb, (in->op == MIR_JZ ? 0xB4000000U : 0xB5000000U) | (uint32_t)ra);
                break;
            }
            case MIR_CALL: {
                MIrCall *ci = &ir->calls[in->imm];
                bool cconf = false;
                for (uint8_t k = 0; k < ci->nargs; k++) {
                    int sr = ir->v_reg[ci->args[k]];
                    if (sr >= 0 && sr < (int)k) cconf = true;
                }
                if (cconf) {
                    uint32_t tsz = ((ci->nargs * 8U) + 15U) & ~15U;
                    tb_u32(&cb, 0xD10003FFU | (tsz << 10));
                    for (uint8_t k = 0; k < ci->nargs; k++) {
                        int r = (ir->v_reg[ci->args[k]] >= 0) ? ir->v_reg[ci->args[k]] : 16;
                        if (ir->v_reg[ci->args[k]] < 0) a64_ldr_sp(&cb, 16, (uint32_t)ir->v_spill[ci->args[k]] + tsz);
                        a64_str_sp(&cb, r, k * 8U);
                    }
                    for (uint8_t k = 0; k < ci->nargs; k++) a64_ldr_sp(&cb, k, k * 8U);
                    tb_u32(&cb, 0x910003FFU | (tsz << 10));
                } else {
                    for (uint8_t k = 0; k < ci->nargs; k++) {
                        int sr = ir->v_reg[ci->args[k]];
                        if (sr >= 0) { if (sr != (int)k) tb_u32(&cb, a64_mov_rr(k, sr)); }
                        else a64_ldr_sp(&cb, k, (uint32_t)ir->v_spill[ci->args[k]]);
                    }
                }
                mir_add_call_fix(&cfix, &n_cfix, cb.len, ci->target_sym);
                tb_u32(&cb, 0x94000000U); // bl target
                a64_store_v(ir, &cb, in->dst, 0);
                break;
            }
            case MIR_SYSCALL:
                a64_emit_syscall(ir, &cb, in->imm, in->dst);
                break;
            case MIR_VEC_ADD4:
                a64_emit_vec_add4(ir, &cb, in->imm);
                break;
            case MIR_RET: {
                int ra = a64_load_v(ir, &cb, in->a, 0);
                if (ra != 0) tb_u32(&cb, a64_mov_rr(0, ra));
                if (!frameless) {
                    for (int k = 0; k < 8; k++) if (ir->used_cs[k]) a64_ldr_sp(&cb, A64_CALLEE[k], cs_off[k]);
                    tb_u32(&cb, 0xA9407BFDU);                 // ldp x29, x30, [sp]
                    tb_u32(&cb, 0x910003FFU | (frame << 10)); // add sp, sp, #frame
                }
                tb_u32(&cb, 0xD65F03C0U); // ret
                break;
            }
            }
        }
        // Default return 0
        tb_u32(&cb, 0xD2800000U);
        if (!frameless) {
            for (int k = 0; k < 8; k++) if (ir->used_cs[k]) a64_ldr_sp(&cb, A64_CALLEE[k], cs_off[k]);
            tb_u32(&cb, 0xA9407BFDU);
            tb_u32(&cb, 0x910003FFU | (frame << 10));
        }
        tb_u32(&cb, 0xD65F03C0U);

        // Patch intra-function branches
        for (uint32_t j = 0; j < n_jp; j++) {
            uint32_t tgt = lbl_off[jp[j].lbl];
            if (tgt == UINT32_MAX) continue;
            int32_t rel = ((int32_t)tgt - (int32_t)jp[j].pos) / 4;
            uint32_t ins = 0;
            if (jp[j].kind == 0)      ins = 0x14000000U | ((uint32_t)rel & 0x03FFFFFFU);
            else if (jp[j].kind == 1) ins = 0x54000000U | (((uint32_t)rel & 0x7FFFFU) << 5) | jp[j].aux;
            else                      ins = (jp[j].kind == 2 ? 0xB4000000U : 0xB5000000U) | (((uint32_t)rel & 0x7FFFFU) << 5) | jp[j].aux;
            memcpy(cb.buf + jp[j].pos, &ins, 4);
        }
        free(ir);
    }

    // Patch _start bl main and all inter-function bl calls
    int32_t main_rel = ((int32_t)fns[main_idx].code_off - (int32_t)start_bl) / 4;
    uint32_t bl_main = 0x94000000U | ((uint32_t)main_rel & 0x03FFFFFFU);
    memcpy(cb.buf + start_bl, &bl_main, 4);
    for (uint32_t ci = 0; ci < n_cfix; ci++) {
        for (uint32_t fi = 0; fi < n_fns; fi++) {
            if (fns[fi].sym == cfix[ci].target_sym) {
                int32_t rel = ((int32_t)fns[fi].code_off - (int32_t)cfix[ci].pos) / 4;
                uint32_t ins = 0x94000000U | ((uint32_t)rel & 0x03FFFFFFU);
                memcpy(cb.buf + cfix[ci].pos, &ins, 4);
                break;
            }
        }
    }

    bool ok = write_generic_elf64(out_path, 183 /* EM_AARCH64 */, 0x400000ULL, cb.buf, cb.len);
    tb_free(&cb);
    return ok;
}

// =============================================================================
// Target 2: RISC-V 64-Bit (RV64IM) Linear-Scan Native Emitter (LP64 ABI)
// Scratch: t0(x5), t1(x6); Frame: s0(x8), ra(x1), sp(x2)
// Caller: a0..a7(x10..x17), t2(x7), t3..t6(x28..x31); Callee: s1(x9), s2..s8(x18..x24)
// =============================================================================

static inline uint32_t rv_r(uint32_t f7, uint32_t rs2, uint32_t rs1, uint32_t f3, uint32_t rd, uint32_t op) {
    return (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op;
}
static inline uint32_t rv_i(int32_t imm, uint32_t rs1, uint32_t f3, uint32_t rd, uint32_t op) {
    return (((uint32_t)imm & 0xFFFU) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op;
}
static inline uint32_t rv_s(int32_t imm, uint32_t rs2, uint32_t rs1, uint32_t f3, uint32_t op) {
    uint32_t u = (uint32_t)imm;
    return (((u >> 5) & 0x7FU) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((u & 0x1FU) << 7) | op;
}
static inline uint32_t rv_b(int32_t off, uint32_t rs2, uint32_t rs1, uint32_t f3) {
    uint32_t u = (uint32_t)off;
    return (((u >> 12) & 1U) << 31) | (((u >> 5) & 0x3FU) << 25) | (rs2 << 20) | (rs1 << 15) |
           (f3 << 12) | (((u >> 1) & 0xFU) << 8) | (((u >> 11) & 1U) << 7) | 0x63U;
}
static inline uint32_t rv_j(int32_t off, uint32_t rd) {
    uint32_t u = (uint32_t)off;
    return (((u >> 20) & 1U) << 31) | (((u >> 1) & 0x3FFU) << 21) | (((u >> 11) & 1U) << 20) |
           (((u >> 12) & 0xFFU) << 12) | (rd << 7) | 0x6FU;
}
static void rv_mov_imm64(TBuf *cb, int rd, int64_t val) {
    if (val >= -2048 && val <= 2047) {
        tb_u32(cb, rv_i((int32_t)val, 0, 0, (uint32_t)rd, 0x13)); // addi rd, x0, val
        return;
    }
    if (val >= -2147483648LL && val <= 2147481599LL) {
        int32_t v = (int32_t)val;
        uint32_t hi = (uint32_t)((v + 0x800) >> 12);
        tb_u32(cb, (hi << 12) | ((uint32_t)rd << 7) | 0x37U); // lui rd, hi
        if (v & 0xFFF) tb_u32(cb, rv_i(v & 0xFFF, (uint32_t)rd, 0, (uint32_t)rd, 0x13));
        return;
    }
    // Exact 64-bit load: signed top 31 bits (always in [-2^30, 2^30-1]) + three unsigned 11-bit chunks (0..2047, no ORI sign-ext)
    int64_t hi31 = (int64_t)(((uint64_t)val >> 33) | ((val < 0) ? (~0ULL << 31) : 0ULL));
    rv_mov_imm64(cb, rd, hi31);
    tb_u32(cb, rv_i(11, (uint32_t)rd, 1, (uint32_t)rd, 0x13)); // slli rd, rd, 11
    tb_u32(cb, rv_i((int32_t)(((uint64_t)val >> 22) & 0x7FFU), (uint32_t)rd, 6, (uint32_t)rd, 0x13)); // ori
    tb_u32(cb, rv_i(11, (uint32_t)rd, 1, (uint32_t)rd, 0x13));
    tb_u32(cb, rv_i((int32_t)(((uint64_t)val >> 11) & 0x7FFU), (uint32_t)rd, 6, (uint32_t)rd, 0x13));
    tb_u32(cb, rv_i(11, (uint32_t)rd, 1, (uint32_t)rd, 0x13));
    tb_u32(cb, rv_i((int32_t)((uint64_t)val & 0x7FFU), (uint32_t)rd, 6, (uint32_t)rd, 0x13));
}
static void rv_ld_sp(TBuf *cb, int32_t off, uint32_t rd) {
    if (off >= -2048 && off <= 2047) {
        tb_u32(cb, rv_i(off, 2, 3, rd, 0x03)); // ld rd, off(sp)
        return;
    }
    rv_mov_imm64(cb, (int)rd, (int64_t)off);
    tb_u32(cb, rv_r(0, rd, 2, 0, rd, 0x33)); // add rd, sp, rd
    tb_u32(cb, rv_i(0, rd, 3, rd, 0x03));    // ld rd, 0(rd)
}
static void rv_sd_sp(TBuf *cb, int32_t off, uint32_t rs) {
    if (off >= -2048 && off <= 2047) {
        tb_u32(cb, rv_s(off, rs, 2, 3, 0x23)); // sd rs, off(sp)
        return;
    }
    uint32_t tmp = (rs == 6U) ? 5U : 6U;
    rv_mov_imm64(cb, (int)tmp, (int64_t)off);
    tb_u32(cb, rv_r(0, tmp, 2, 0, tmp, 0x33)); // add tmp, sp, tmp
    tb_u32(cb, rv_s(0, rs, tmp, 3, 0x23));     // sd rs, 0(tmp)
}
static int rv_load_v(MIr *ir, TBuf *cb, int16_t v, int scratch) {
    if (ir->v_reg[v] >= 0) return ir->v_reg[v];
    rv_ld_sp(cb, ir->v_spill[v], (uint32_t)scratch);
    return scratch;
}
static void rv_store_v(MIr *ir, TBuf *cb, int16_t v, int src) {
    if (ir->v_reg[v] >= 0) {
        if (ir->v_reg[v] != src) tb_u32(cb, rv_i(0, (uint32_t)src, 0, (uint32_t)ir->v_reg[v], 0x13));
    } else {
        rv_sd_sp(cb, ir->v_spill[v], (uint32_t)src);
    }
}
static void rv_emit_syscall(MIr *ir, TBuf *cb, int64_t cid, int16_t dst) {
    MIrCall *ci = &ir->calls[cid];
    bool cconf = false;
    for (uint8_t k = 0; k < ci->nargs; k++) {
        int sr = ir->v_reg[ci->args[k]];
        if (sr < 0) continue;
        for (uint8_t j = 0; j < k; j++) {
            int dr = (j == 0) ? 17 : (int)(10 + j - 1);
            if (sr == dr) cconf = true;
        }
    }
    if (cconf) {
        int32_t tsz = (int32_t)(((ci->nargs * 8U) + 15U) & ~15U);
        tb_u32(cb, rv_i(-tsz, 2, 0, 2, 0x13));
        for (uint8_t k = 0; k < ci->nargs; k++) {
            int r = (ir->v_reg[ci->args[k]] >= 0) ? ir->v_reg[ci->args[k]] : 5;
            if (ir->v_reg[ci->args[k]] < 0) rv_ld_sp(cb, ir->v_spill[ci->args[k]] + tsz, 5);
            rv_sd_sp(cb, (int32_t)(k * 8), (uint32_t)r);
        }
        for (uint8_t k = 0; k < ci->nargs; k++) {
            uint32_t dr = (k == 0) ? 17U : (uint32_t)(10 + k - 1);
            rv_ld_sp(cb, (int32_t)(k * 8), dr);
        }
        tb_u32(cb, rv_i(tsz, 2, 0, 2, 0x13));
    } else {
        for (uint8_t k = 0; k < ci->nargs; k++) {
            uint32_t dr = (k == 0) ? 17U : (uint32_t)(10 + k - 1);
            int sr = ir->v_reg[ci->args[k]];
            if (sr >= 0) { if (sr != (int)dr) tb_u32(cb, rv_i(0, (uint32_t)sr, 0, dr, 0x13)); }
            else rv_ld_sp(cb, ir->v_spill[ci->args[k]], dr);
        }
    }
    tb_u32(cb, 0x00000073U); // ecall
    rv_store_v(ir, cb, dst, 10);
}
static void rv_emit_vec_add4(MIr *ir, TBuf *cb, int64_t cid) {
    MIrCall *ci = &ir->calls[cid];
    tb_u32(cb, 0xCD027057U);                         // vsetivli x0, 4, e32, m1, ta, ma
    int ra = rv_load_v(ir, cb, ci->args[1], 5);
    tb_u32(cb, 0x02006087U | ((uint32_t)ra << 15));  // vle32.v v1, (ra)
    int rb = rv_load_v(ir, cb, ci->args[2], 6);
    tb_u32(cb, 0x02006107U | ((uint32_t)rb << 15));  // vle32.v v2, (rb)
    tb_u32(cb, 0x021100D7U);                         // vadd.vv v1, v1, v2
    int rd = rv_load_v(ir, cb, ci->args[0], 5);
    tb_u32(cb, 0x020060A7U | ((uint32_t)rd << 15));  // vse32.v v1, (rd)
}

static bool emit_riscv64_linux_ir(Ast *ast, uint32_t root, const char *out_path, Diag *diag) {
    MFn fns[MIR_MAX_FNS]; uint32_t n_fns = 0;
    uint32_t main_sym = strpool_intern_cstr(ast->sp, "main");
    int main_idx = -1;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len && n_fns < MIR_MAX_FNS; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_FN) {
            if (ast->nodes[nd].sym == main_sym) main_idx = (int)n_fns;
            fns[n_fns++] = (MFn){ ast->nodes[nd].sym, nd, 0, false };
        }
    }
    if (main_idx < 0) { diag_error(diag, ast->filename, 1, "missing_main", "no main function"); return false; }
    mir_mark_reachable(ast, fns, n_fns, main_idx);

    TBuf cb; tb_init(&cb);
    MCallFix *cfix = NULL; uint32_t n_cfix = 0;

    // _start: jal ra, main; addi a7, x0, 94 (SYS_exit_group); ecall
    uint32_t start_jal = cb.len;
    tb_u32(&cb, rv_j(0, 1));                 // jal ra, main
    tb_u32(&cb, rv_i(94, 0, 0, 17, 0x13));   // addi a7, x0, 94
    tb_u32(&cb, 0x00000073U);                // ecall

    static const int8_t RV_CALLER[13] = { 10, 11, 12, 13, 14, 15, 16, 17, 7, 28, 29, 30, 31 };
    static const int8_t RV_CALLEE[8]  = { 9, 18, 19, 20, 21, 22, 23, 24 };

    for (uint32_t fi = 0; fi < n_fns; fi++) {
        if (!fns[fi].used) continue;
        const Node *fn = &ast->nodes[fns[fi].node];
        fns[fi].code_off = cb.len;
        MIr *ir = (MIr *)calloc(1, sizeof(MIr));
        ir->ast = ast;
        ir->root = root;
        uint32_t nparams = fn->kids_len <= 8 ? fn->kids_len : 8;
        for (uint32_t p = 0; p < nparams; p++) {
            int16_t pv = mir_new_vreg(ir);
            ir->var_syms[ir->n_vars] = ast->nodes[ast->kids[fn->kids_off + p]].sym;
            ir->var_vregs[ir->n_vars++] = pv;
        }
        if (fn->kids_len > 8) mir_unsupported(ir, fn->line, "a function with more than 8 parameters");
        if (fn->b || fn->c) mir_unsupported(ir, fn->line, "'requires' and 'ensures'");
        mir_lower_stmt(ir, fn->a);
        if (ir->bad_line) {
            char msg[256];
            snprintf(msg, sizeof(msg), "%s is not supported on riscv64-linux yet (in function '%s')", ir->bad_what, strpool_get(ast->sp, fn->sym));
            diag_error(diag, ast->filename, ir->bad_line, "unsupported_on_target", msg);
            free(ir);
            tb_free(&cb);
            return false;
        }
        if (ir->overflow) {
            diag_error(diag, ast->filename, fn->line, "ir_overflow", "IR capacity exceeded");
            free(ir);
            tb_free(&cb);
            return false;
        }
        mir_opt_copy_dce(ir, nparams);
        mir_regalloc(ir, nparams, RV_CALLER, 13, RV_CALLEE, 8);

        int n_cs = 0;
        for (int k = 0; k < 8; k++) if (ir->used_cs[k]) n_cs++;
        bool frameless = (!ir->has_call && ir->n_spills == 0 && n_cs == 0);
        int32_t frame = 0;
        int32_t cs_off[8] = {0};
        if (!frameless) {
            int32_t slot = 16; // [sp+0]=ra, [sp+8]=s0
            for (int k = 0; k < 8; k++) if (ir->used_cs[k]) { cs_off[k] = slot; slot += 8; }
            for (int v = 0; v < ir->n_vregs; v++) if (ir->v_reg[v] < 0 && ir->v_spill[v] > 0) ir->v_spill[v] += slot - 8;
            slot += ir->n_spills * 8;
            frame = (slot + 15) & ~15;
            tb_u32(&cb, rv_i(-frame, 2, 0, 2, 0x13)); // addi sp, sp, -frame
            tb_u32(&cb, rv_s(0, 1, 2, 3, 0x23));      // sd ra, 0(sp)
            tb_u32(&cb, rv_s(8, 8, 2, 3, 0x23));      // sd s0, 8(sp)
            tb_u32(&cb, rv_i(frame, 2, 0, 8, 0x13));  // addi s0, sp, frame
            for (int k = 0; k < 8; k++) if (ir->used_cs[k]) tb_u32(&cb, rv_s(cs_off[k], (uint32_t)RV_CALLEE[k], 2, 3, 0x23));
        }
        bool conflict = false;
        for (uint32_t p = 0; p < nparams; p++) {
            int8_t dr = ir->v_reg[p];
            if (dr < 0 || dr == (int8_t)(10 + p)) continue;
            for (uint32_t q = p + 1; q < nparams; q++) if (dr == (int8_t)(10 + q)) conflict = true;
        }
        if (conflict) {
            int32_t tsz = (int32_t)(((nparams * 8U) + 15U) & ~15U);
            tb_u32(&cb, rv_i(-tsz, 2, 0, 2, 0x13));
            for (uint32_t p = 0; p < nparams; p++) tb_u32(&cb, rv_s((int32_t)(p * 8), 10 + p, 2, 3, 0x23));
            for (uint32_t p = 0; p < nparams; p++) {
                tb_u32(&cb, rv_i((int32_t)(p * 8), 2, 3, 5, 0x03)); // ld t0
                if (ir->v_reg[p] >= 0) tb_u32(&cb, rv_i(0, 5, 0, (uint32_t)ir->v_reg[p], 0x13));
                else rv_sd_sp(&cb, ir->v_spill[p] + tsz, 5);
            }
            tb_u32(&cb, rv_i(tsz, 2, 0, 2, 0x13));
        } else {
            for (uint32_t p = 0; p < nparams; p++) rv_store_v(ir, &cb, (int16_t)p, (int)(10 + p));
        }

        uint32_t lbl_off[MIR_MAX_LABELS];
        for (int l = 0; l < ir->n_labels; l++) lbl_off[l] = UINT32_MAX;
        struct { uint32_t pos; int32_t lbl; uint8_t kind; uint8_t r1; uint8_t r2; uint8_t f3; } jp[MIR_MAX_INSTS];
        uint32_t n_jp = 0;

        for (uint32_t i = 0; i < ir->n_insts; i++) {
            MIrInst *in = &ir->insts[i];
            switch ((MIrOp)in->op) {
            case MIR_NOP: break;
            case MIR_LABEL: lbl_off[in->imm] = cb.len; break;
            case MIR_MOV: {
                int ra = rv_load_v(ir, &cb, in->a, 5);
                rv_store_v(ir, &cb, in->dst, ra);
                break;
            }
            case MIR_IMM: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 5;
                rv_mov_imm64(&cb, dr, in->imm);
                if (ir->v_reg[in->dst] < 0) rv_sd_sp(&cb, ir->v_spill[in->dst], (uint32_t)dr);
                break;
            }
            case MIR_ADD: case MIR_SUB: case MIR_MUL: case MIR_SDIV: case MIR_SMOD:
            case MIR_AND: case MIR_OR: case MIR_XOR: case MIR_SHL: case MIR_SHR: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 5;
                int ra = rv_load_v(ir, &cb, in->a, 5);
                int rb = rv_load_v(ir, &cb, in->b, 6);
                uint32_t r1 = (uint32_t)ra, r2 = (uint32_t)rb, rd = (uint32_t)dr;
                if (in->op == MIR_ADD)       tb_u32(&cb, rv_r(0x00, r2, r1, 0, rd, 0x33));
                else if (in->op == MIR_SUB)  tb_u32(&cb, rv_r(0x20, r2, r1, 0, rd, 0x33));
                else if (in->op == MIR_MUL)  tb_u32(&cb, rv_r(0x01, r2, r1, 0, rd, 0x33));
                else if (in->op == MIR_SDIV) tb_u32(&cb, rv_r(0x01, r2, r1, 4, rd, 0x33));
                else if (in->op == MIR_SMOD) tb_u32(&cb, rv_r(0x01, r2, r1, 6, rd, 0x33));
                else if (in->op == MIR_AND)  tb_u32(&cb, rv_r(0x00, r2, r1, 7, rd, 0x33));
                else if (in->op == MIR_OR)   tb_u32(&cb, rv_r(0x00, r2, r1, 6, rd, 0x33));
                else if (in->op == MIR_XOR)  tb_u32(&cb, rv_r(0x00, r2, r1, 4, rd, 0x33));
                else if (in->op == MIR_SHL)  tb_u32(&cb, rv_r(0x00, r2, r1, 1, rd, 0x33));
                else                         tb_u32(&cb, rv_r(0x00, r2, r1, 5, rd, 0x33));
                if (ir->v_reg[in->dst] < 0) rv_sd_sp(&cb, ir->v_spill[in->dst], rd);
                break;
            }
            case MIR_NEG: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 5;
                int ra = rv_load_v(ir, &cb, in->a, 5);
                tb_u32(&cb, rv_r(0x20, (uint32_t)ra, 0, 0, (uint32_t)dr, 0x33)); // sub dr, x0, ra
                if (ir->v_reg[in->dst] < 0) rv_sd_sp(&cb, ir->v_spill[in->dst], (uint32_t)dr);
                break;
            }
            case MIR_NOT: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 5;
                int ra = rv_load_v(ir, &cb, in->a, 5);
                tb_u32(&cb, rv_i(1, (uint32_t)ra, 3, (uint32_t)dr, 0x13)); // sltiu dr, ra, 1
                if (ir->v_reg[in->dst] < 0) rv_sd_sp(&cb, ir->v_spill[in->dst], (uint32_t)dr);
                break;
            }
            case MIR_CMP_SET: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 5;
                int ra = rv_load_v(ir, &cb, in->a, 5);
                int rb = rv_load_v(ir, &cb, in->b, 6);
                uint32_t r1 = (uint32_t)ra, r2 = (uint32_t)rb, rd = (uint32_t)dr;
                if (in->aux == 0) { tb_u32(&cb, rv_r(0x00, r2, r1, 4, rd, 0x33)); tb_u32(&cb, rv_i(1, rd, 3, rd, 0x13)); } // eq
                else if (in->aux == 1) { tb_u32(&cb, rv_r(0x00, r2, r1, 4, rd, 0x33)); tb_u32(&cb, rv_r(0x00, rd, 0, 3, rd, 0x33)); } // ne
                else if (in->aux == 2) { tb_u32(&cb, rv_r(0x00, r2, r1, 2, rd, 0x33)); } // slt
                else if (in->aux == 3) { tb_u32(&cb, rv_r(0x00, r1, r2, 2, rd, 0x33)); tb_u32(&cb, rv_i(1, rd, 4, rd, 0x13)); } // le = !(b<a)
                else if (in->aux == 4) { tb_u32(&cb, rv_r(0x00, r1, r2, 2, rd, 0x33)); } // gt = b<a
                else                   { tb_u32(&cb, rv_r(0x00, r2, r1, 2, rd, 0x33)); tb_u32(&cb, rv_i(1, rd, 4, rd, 0x13)); } // ge = !(a<b)
                if (ir->v_reg[in->dst] < 0) rv_sd_sp(&cb, ir->v_spill[in->dst], rd);
                break;
            }
            case MIR_LOAD64: {
                int dr = (ir->v_reg[in->dst] >= 0) ? ir->v_reg[in->dst] : 5;
                int ra = rv_load_v(ir, &cb, in->a, 5);
                tb_u32(&cb, rv_i(0, (uint32_t)ra, 3, (uint32_t)dr, 0x03)); // ld dr, 0(ra)
                if (ir->v_reg[in->dst] < 0) rv_sd_sp(&cb, ir->v_spill[in->dst], (uint32_t)dr);
                break;
            }
            case MIR_STORE64: {
                int ra = rv_load_v(ir, &cb, in->a, 5);
                int rb = rv_load_v(ir, &cb, in->b, 6);
                tb_u32(&cb, rv_s(0, (uint32_t)rb, (uint32_t)ra, 3, 0x23)); // sd rb, 0(ra)
                break;
            }
            case MIR_JMP:
                jp[n_jp++] = (typeof(jp[0])){ cb.len, (int32_t)in->imm, 0, 0, 0, 0 };
                tb_u32(&cb, rv_j(0, 0));
                break;
            case MIR_JCC: {
                int ra = rv_load_v(ir, &cb, in->a, 5);
                int rb = rv_load_v(ir, &cb, in->b, 6);
                // 0=eq(f3=0), 1=ne(f3=1), 2=lt(f3=4), 3=le(swap,f3=5), 4=gt(swap,f3=4), 5=ge(f3=5)
                uint8_t r1 = (uint8_t)ra, r2 = (uint8_t)rb, f3 = 0;
                if (in->aux == 0) f3 = 0;
                else if (in->aux == 1) f3 = 1;
                else if (in->aux == 2) f3 = 4;
                else if (in->aux == 3) { r1 = (uint8_t)rb; r2 = (uint8_t)ra; f3 = 5; }
                else if (in->aux == 4) { r1 = (uint8_t)rb; r2 = (uint8_t)ra; f3 = 4; }
                else f3 = 5;
                jp[n_jp++] = (typeof(jp[0])){ cb.len, (int32_t)in->imm, 1, r1, r2, f3 };
                tb_u32(&cb, rv_b(0, r2, r1, f3));
                break;
            }
            case MIR_JZ: case MIR_JNZ: {
                int ra = rv_load_v(ir, &cb, in->a, 5);
                uint8_t f3 = (in->op == MIR_JZ) ? 0 : 1;
                jp[n_jp++] = (typeof(jp[0])){ cb.len, (int32_t)in->imm, 1, (uint8_t)ra, 0, f3 };
                tb_u32(&cb, rv_b(0, 0, (uint32_t)ra, f3));
                break;
            }
            case MIR_CALL: {
                MIrCall *ci = &ir->calls[in->imm];
                bool cconf = false;
                for (uint8_t k = 0; k < ci->nargs; k++) {
                    int sr = ir->v_reg[ci->args[k]];
                    if (sr >= 10 && sr < (int)(10 + k)) cconf = true;
                }
                if (cconf) {
                    int32_t tsz = (int32_t)(((ci->nargs * 8U) + 15U) & ~15U);
                    tb_u32(&cb, rv_i(-tsz, 2, 0, 2, 0x13));
                    for (uint8_t k = 0; k < ci->nargs; k++) {
                        int r = (ir->v_reg[ci->args[k]] >= 0) ? ir->v_reg[ci->args[k]] : 5;
                        if (ir->v_reg[ci->args[k]] < 0) rv_ld_sp(&cb, ir->v_spill[ci->args[k]] + tsz, 5);
                        rv_sd_sp(&cb, (int32_t)(k * 8), (uint32_t)r);
                    }
                    for (uint8_t k = 0; k < ci->nargs; k++) rv_ld_sp(&cb, (int32_t)(k * 8), 10 + k);
                    tb_u32(&cb, rv_i(tsz, 2, 0, 2, 0x13));
                } else {
                    for (uint8_t k = 0; k < ci->nargs; k++) {
                        int sr = ir->v_reg[ci->args[k]];
                        if (sr >= 0) { if (sr != (int)(10 + k)) tb_u32(&cb, rv_i(0, (uint32_t)sr, 0, 10 + k, 0x13)); }
                        else rv_ld_sp(&cb, ir->v_spill[ci->args[k]], 10 + k);
                    }
                }
                mir_add_call_fix(&cfix, &n_cfix, cb.len, ci->target_sym);
                tb_u32(&cb, rv_j(0, 1)); // jal ra, target
                rv_store_v(ir, &cb, in->dst, 10);
                break;
            }
            case MIR_SYSCALL:
                rv_emit_syscall(ir, &cb, in->imm, in->dst);
                break;
            case MIR_VEC_ADD4:
                rv_emit_vec_add4(ir, &cb, in->imm);
                break;
            case MIR_RET: {
                int ra = rv_load_v(ir, &cb, in->a, 10);
                if (ra != 10) tb_u32(&cb, rv_i(0, (uint32_t)ra, 0, 10, 0x13));
                if (!frameless) {
                    for (int k = 0; k < 8; k++) if (ir->used_cs[k]) tb_u32(&cb, rv_i(cs_off[k], 2, 3, (uint32_t)RV_CALLEE[k], 0x03));
                    tb_u32(&cb, rv_i(0, 2, 3, 1, 0x03));    // ld ra, 0(sp)
                    tb_u32(&cb, rv_i(8, 2, 3, 8, 0x03));    // ld s0, 8(sp)
                    tb_u32(&cb, rv_i(frame, 2, 0, 2, 0x13)); // addi sp, sp, frame
                }
                tb_u32(&cb, rv_i(0, 1, 0, 0, 0x67)); // jalr x0, ra, 0 (ret)
                break;
            }
            }
        }
        tb_u32(&cb, rv_i(0, 0, 0, 10, 0x13));
        if (!frameless) {
            for (int k = 0; k < 8; k++) if (ir->used_cs[k]) tb_u32(&cb, rv_i(cs_off[k], 2, 3, (uint32_t)RV_CALLEE[k], 0x03));
            tb_u32(&cb, rv_i(0, 2, 3, 1, 0x03));
            tb_u32(&cb, rv_i(8, 2, 3, 8, 0x03));
            tb_u32(&cb, rv_i(frame, 2, 0, 2, 0x13));
        }
        tb_u32(&cb, rv_i(0, 1, 0, 0, 0x67));

        for (uint32_t j = 0; j < n_jp; j++) {
            uint32_t tgt = lbl_off[jp[j].lbl];
            if (tgt == UINT32_MAX) continue;
            int32_t rel = (int32_t)tgt - (int32_t)jp[j].pos;
            uint32_t ins = (jp[j].kind == 0) ? rv_j(rel, 0) : rv_b(rel, jp[j].r2, jp[j].r1, jp[j].f3);
            memcpy(cb.buf + jp[j].pos, &ins, 4);
        }
        free(ir);
    }

    int32_t main_rel = (int32_t)fns[main_idx].code_off - (int32_t)start_jal;
    uint32_t jm = rv_j(main_rel, 1);
    memcpy(cb.buf + start_jal, &jm, 4);
    for (uint32_t ci = 0; ci < n_cfix; ci++) {
        for (uint32_t fi = 0; fi < n_fns; fi++) {
            if (fns[fi].sym == cfix[ci].target_sym) {
                int32_t rel = (int32_t)fns[fi].code_off - (int32_t)cfix[ci].pos;
                uint32_t ins = rv_j(rel, 1);
                memcpy(cb.buf + cfix[ci].pos, &ins, 4);
                break;
            }
        }
    }

    bool ok = write_generic_elf64(out_path, 243 /* EM_RISCV */, 0x10000ULL, cb.buf, cb.len);
    tb_free(&cb);
    return ok;
}
