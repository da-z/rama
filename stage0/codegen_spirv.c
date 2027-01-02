#include "rama.h"

// =============================================================================
// Direct Binary SPIR-V 1.3 Compute Shader Emitter (Zero External Tools)
// Compiles any homoiconic Rama CodeNode AST straight into binary SPIR-V words
// executable on Vulkan 1.1+ compute GPUs (RTX 5080, AMD, Intel).
// =============================================================================

// SPIR-V opcodes
#define SPV_MAGIC          0x07230203U
#define SPV_VERSION_1_3    0x00010300U
#define SPV_GENERATOR_RAMA 0x0052414DU

#define OP_MEMORY_MODEL      14
#define OP_ENTRY_POINT       15
#define OP_EXECUTION_MODE    16
#define OP_CAPABILITY        17
#define OP_TYPE_VOID         19
#define OP_TYPE_BOOL         20
#define OP_TYPE_INT          21
#define OP_TYPE_VECTOR       23
#define OP_TYPE_RUNTIME_ARR  29
#define OP_TYPE_STRUCT       30
#define OP_TYPE_POINTER      32
#define OP_TYPE_FUNCTION     33
#define OP_CONSTANT          43
#define OP_FUNCTION          54
#define OP_FUNCTION_END      56
#define OP_VARIABLE          59
#define OP_LOAD              61
#define OP_STORE             62
#define OP_ACCESS_CHAIN      65
#define OP_DECORATE          71
#define OP_MEMBER_DECORATE   72
#define OP_IADD             128
#define OP_ISUB             130
#define OP_IMUL             132
#define OP_UDIV             134
#define OP_UMOD             137
#define OP_SELECT           169
#define OP_IEQUAL           170
#define OP_INOT_EQUAL       171
#define OP_ULESS_THAN       176
#define OP_SHR_LOGICAL      194
#define OP_SHL              196
#define OP_BIT_OR           197
#define OP_BIT_XOR          198
#define OP_BIT_AND          199
#define OP_SELECTION_MERGE  247
#define OP_LABEL            248
#define OP_BRANCH           249
#define OP_BRANCH_COND      250
#define OP_RETURN           253

// Fixed SSA IDs
enum {
    ID_VOID = 1,
    ID_FN_VOID,
    ID_U32,
    ID_BOOL,
    ID_V3U32,
    ID_PTR_IN_V3U32,
    ID_PTR_IN_U32,
    ID_RT_ARR,
    ID_BUF_STRUCT,
    ID_PTR_SB_BUF,
    ID_PTR_SB_U32,
    ID_PARAMS_STRUCT,
    ID_PTR_SB_PARAMS,
    ID_C0,
    ID_C1,
    ID_GL_GID,
    ID_BUF0,
    ID_BUF1,
    ID_BUF_OUT,
    ID_BUF_PARAMS,
    ID_MAIN,
    ID_LBL_ENTRY,
    ID_LBL_BODY,
    ID_LBL_END,
    ID_P_GID_X,
    ID_GID,
    ID_P_N,
    ID_N,
    ID_IN_BOUNDS,
    ID_FIRST_DYNAMIC
};

typedef struct {
    uint32_t *w;
    uint32_t len;
    uint32_t cap;
} WordBuf;

static void wb_init(WordBuf *b) {
    b->cap = 512;
    b->len = 0;
    b->w = (uint32_t *)malloc(b->cap * sizeof(uint32_t));
}

static void wb_push(WordBuf *b, uint32_t v) {
    if (b->len >= b->cap) {
        b->cap *= 2;
        b->w = (uint32_t *)realloc(b->w, b->cap * sizeof(uint32_t));
    }
    b->w[b->len++] = v;
}

static void wb_op(WordBuf *b, uint16_t op, uint16_t words) {
    wb_push(b, ((uint32_t)words << 16) | (uint32_t)op);
}

typedef struct {
    WordBuf consts;
    WordBuf body;
    uint32_t next_id;
    // Constant deduplication table
    uint32_t cvals[256];
    uint32_t cids[256];
    uint32_t nconsts;
} SpvGen;

static uint32_t spv_const_u32(SpvGen *g, uint32_t val) {
    if (val == 0) return ID_C0;
    if (val == 1) return ID_C1;
    for (uint32_t i = 0; i < g->nconsts; i++) {
        if (g->cvals[i] == val) return g->cids[i];
    }
    uint32_t id = g->next_id++;
    wb_op(&g->consts, OP_CONSTANT, 4);
    wb_push(&g->consts, ID_U32);
    wb_push(&g->consts, id);
    wb_push(&g->consts, val);
    if (g->nconsts < 256) {
        g->cvals[g->nconsts] = val;
        g->cids[g->nconsts] = id;
        g->nconsts++;
    }
    return id;
}

static uint32_t spv_emit_node(SpvGen *g, const CodeNode *nd) {
    if (!nd) return ID_C0;
    switch ((CodeKind)nd->kind) {
    case CK_INT:
        return spv_const_u32(g, (uint32_t)nd->val);
    case CK_GID:
    case CK_VAR:
        return ID_GID;
    case CK_LOAD: {
        uint32_t idx = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->a);
        uint32_t buf_id = (nd->val == 0) ? ID_BUF0 : ID_BUF1;
        // Bounds-guarded load: if idx < n load buf[idx], else return 0 (matches CPU semantics, zero OOB reads!)
        uint32_t in_b = g->next_id++;
        wb_op(&g->body, OP_ULESS_THAN, 5);
        wb_push(&g->body, ID_BOOL);
        wb_push(&g->body, in_b);
        wb_push(&g->body, idx);
        wb_push(&g->body, ID_N);

        uint32_t safe_idx = g->next_id++;
        wb_op(&g->body, OP_SELECT, 6);
        wb_push(&g->body, ID_U32);
        wb_push(&g->body, safe_idx);
        wb_push(&g->body, in_b);
        wb_push(&g->body, idx);
        wb_push(&g->body, ID_C0);

        uint32_t ptr_id = g->next_id++;
        wb_op(&g->body, OP_ACCESS_CHAIN, 6);
        wb_push(&g->body, ID_PTR_SB_U32);
        wb_push(&g->body, ptr_id);
        wb_push(&g->body, buf_id);
        wb_push(&g->body, ID_C0);
        wb_push(&g->body, safe_idx);

        uint32_t raw_val = g->next_id++;
        wb_op(&g->body, OP_LOAD, 4);
        wb_push(&g->body, ID_U32);
        wb_push(&g->body, raw_val);
        wb_push(&g->body, ptr_id);

        uint32_t res_id = g->next_id++;
        wb_op(&g->body, OP_SELECT, 6);
        wb_push(&g->body, ID_U32);
        wb_push(&g->body, res_id);
        wb_push(&g->body, in_b);
        wb_push(&g->body, raw_val);
        wb_push(&g->body, ID_C0);
        return res_id;
    }
    case CK_ADD:
    case CK_SUB:
    case CK_MUL:
    case CK_DIV:
    case CK_MOD:
    case CK_BITAND:
    case CK_BITOR:
    case CK_BITXOR:
    case CK_SHL:
    case CK_SHR: {
        uint32_t a = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->a);
        uint32_t b = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->b);
        if (nd->kind == CK_DIV || nd->kind == CK_MOD) {
            // Total division/modulo: divisor 0 yields 0 (matches CPU semantics, zero GPU UB!)
            uint32_t is_z = g->next_id++;
            wb_op(&g->body, OP_IEQUAL, 5);
            wb_push(&g->body, ID_BOOL);
            wb_push(&g->body, is_z);
            wb_push(&g->body, b);
            wb_push(&g->body, ID_C0);

            uint32_t safe_b = g->next_id++;
            wb_op(&g->body, OP_SELECT, 6);
            wb_push(&g->body, ID_U32);
            wb_push(&g->body, safe_b);
            wb_push(&g->body, is_z);
            wb_push(&g->body, ID_C1);
            wb_push(&g->body, b);

            uint32_t raw = g->next_id++;
            wb_op(&g->body, (nd->kind == CK_DIV) ? OP_UDIV : OP_UMOD, 5);
            wb_push(&g->body, ID_U32);
            wb_push(&g->body, raw);
            wb_push(&g->body, a);
            wb_push(&g->body, safe_b);

            uint32_t res = g->next_id++;
            wb_op(&g->body, OP_SELECT, 6);
            wb_push(&g->body, ID_U32);
            wb_push(&g->body, res);
            wb_push(&g->body, is_z);
            wb_push(&g->body, ID_C0);
            wb_push(&g->body, raw);
            return res;
        }
        if (nd->kind == CK_SHL || nd->kind == CK_SHR) {
            // Mask shift count & 31 (matches CPU semantics, zero GPU UB for shift >= 32!)
            uint32_t c31 = spv_const_u32(g, 31U);
            uint32_t sb = g->next_id++;
            wb_op(&g->body, OP_BIT_AND, 5);
            wb_push(&g->body, ID_U32);
            wb_push(&g->body, sb);
            wb_push(&g->body, b);
            wb_push(&g->body, c31);

            uint32_t res = g->next_id++;
            wb_op(&g->body, (nd->kind == CK_SHL) ? OP_SHL : OP_SHR_LOGICAL, 5);
            wb_push(&g->body, ID_U32);
            wb_push(&g->body, res);
            wb_push(&g->body, a);
            wb_push(&g->body, sb);
            return res;
        }
        uint16_t op = OP_IADD;
        switch ((CodeKind)nd->kind) {
        case CK_ADD:    op = OP_IADD; break;
        case CK_SUB:    op = OP_ISUB; break;
        case CK_MUL:    op = OP_IMUL; break;
        case CK_BITAND: op = OP_BIT_AND; break;
        case CK_BITOR:  op = OP_BIT_OR; break;
        case CK_BITXOR: op = OP_BIT_XOR; break;
        default: break;
        }
        uint32_t res = g->next_id++;
        wb_op(&g->body, op, 5);
        wb_push(&g->body, ID_U32);
        wb_push(&g->body, res);
        wb_push(&g->body, a);
        wb_push(&g->body, b);
        return res;
    }
    case CK_LT:
    case CK_EQ: {
        uint32_t a = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->a);
        uint32_t b = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->b);
        uint32_t cmp = g->next_id++;
        wb_op(&g->body, (nd->kind == CK_LT) ? OP_ULESS_THAN : OP_IEQUAL, 5);
        wb_push(&g->body, ID_BOOL);
        wb_push(&g->body, cmp);
        wb_push(&g->body, a);
        wb_push(&g->body, b);
        uint32_t res = g->next_id++;
        wb_op(&g->body, OP_SELECT, 6);
        wb_push(&g->body, ID_U32);
        wb_push(&g->body, res);
        wb_push(&g->body, cmp);
        wb_push(&g->body, ID_C1);
        wb_push(&g->body, ID_C0);
        return res;
    }
    case CK_IF: {
        uint32_t c = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->a);
        uint32_t t = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->b);
        uint32_t e = spv_emit_node(g, (const CodeNode *)(intptr_t)nd->c);
        uint32_t cb = g->next_id++;
        wb_op(&g->body, OP_INOT_EQUAL, 5);
        wb_push(&g->body, ID_BOOL);
        wb_push(&g->body, cb);
        wb_push(&g->body, c);
        wb_push(&g->body, ID_C0);
        uint32_t res = g->next_id++;
        wb_op(&g->body, OP_SELECT, 6);
        wb_push(&g->body, ID_U32);
        wb_push(&g->body, res);
        wb_push(&g->body, cb);
        wb_push(&g->body, t);
        wb_push(&g->body, e);
        return res;
    }
    }
    return ID_C0;
}

uint32_t *spirv_compile_kernel(const CodeNode *root, uint32_t *out_word_count) {
    SpvGen g;
    memset(&g, 0, sizeof(g));
    wb_init(&g.consts);
    wb_init(&g.body);
    g.next_id = ID_FIRST_DYNAMIC;

    uint32_t res_id = spv_emit_node(&g, root);
    uint32_t ptr_out = g.next_id++;

    WordBuf out;
    wb_init(&out);

    // 1. Header
    wb_push(&out, SPV_MAGIC);
    wb_push(&out, SPV_VERSION_1_3);
    wb_push(&out, SPV_GENERATOR_RAMA);
    wb_push(&out, g.next_id);
    wb_push(&out, 0);

    // 2. Capabilities & Memory Model
    wb_op(&out, OP_CAPABILITY, 2);
    wb_push(&out, 1); // Shader
    wb_op(&out, OP_MEMORY_MODEL, 3);
    wb_push(&out, 0); // Logical
    wb_push(&out, 1); // GLSL450

    // 3. EntryPoint: GLCompute (5), %main, "main\0\0\0\0" (2 words), %gl_gid
    wb_op(&out, OP_ENTRY_POINT, 6);
    wb_push(&out, 5); // GLCompute
    wb_push(&out, ID_MAIN);
    wb_push(&out, 0x6E69616DU); // "main"
    wb_push(&out, 0x00000000U); // NUL terminator word
    wb_push(&out, ID_GL_GID);

    // ExecutionMode LocalSize 64 1 1
    wb_op(&out, OP_EXECUTION_MODE, 6);
    wb_push(&out, ID_MAIN);
    wb_push(&out, 17); // LocalSize
    wb_push(&out, 64);
    wb_push(&out, 1);
    wb_push(&out, 1);

    // 4. Decorations
    wb_op(&out, OP_DECORATE, 4); wb_push(&out, ID_GL_GID); wb_push(&out, 11); wb_push(&out, 28); // BuiltIn GlobalInvocationId
    wb_op(&out, OP_DECORATE, 4); wb_push(&out, ID_RT_ARR); wb_push(&out, 6); wb_push(&out, 4);   // ArrayStride 4
    wb_op(&out, OP_DECORATE, 3); wb_push(&out, ID_BUF_STRUCT); wb_push(&out, 2);                  // Block
    wb_op(&out, OP_MEMBER_DECORATE, 5); wb_push(&out, ID_BUF_STRUCT); wb_push(&out, 0); wb_push(&out, 35); wb_push(&out, 0); // Offset 0
    wb_op(&out, OP_DECORATE, 3); wb_push(&out, ID_PARAMS_STRUCT); wb_push(&out, 2);               // Block
    wb_op(&out, OP_MEMBER_DECORATE, 5); wb_push(&out, ID_PARAMS_STRUCT); wb_push(&out, 0); wb_push(&out, 35); wb_push(&out, 0);

    uint32_t bufs[4] = { ID_BUF0, ID_BUF1, ID_BUF_OUT, ID_BUF_PARAMS };
    for (uint32_t b = 0; b < 4; b++) {
        wb_op(&out, OP_DECORATE, 4); wb_push(&out, bufs[b]); wb_push(&out, 34); wb_push(&out, 0); // DescriptorSet 0
        wb_op(&out, OP_DECORATE, 4); wb_push(&out, bufs[b]); wb_push(&out, 33); wb_push(&out, b); // Binding b
    }

    // 5. Types, Constants & Global Variables
    wb_op(&out, OP_TYPE_VOID, 2); wb_push(&out, ID_VOID);
    wb_op(&out, OP_TYPE_FUNCTION, 3); wb_push(&out, ID_FN_VOID); wb_push(&out, ID_VOID);
    wb_op(&out, OP_TYPE_INT, 4); wb_push(&out, ID_U32); wb_push(&out, 32); wb_push(&out, 0);
    wb_op(&out, OP_TYPE_BOOL, 2); wb_push(&out, ID_BOOL);
    wb_op(&out, OP_TYPE_VECTOR, 4); wb_push(&out, ID_V3U32); wb_push(&out, ID_U32); wb_push(&out, 3);
    wb_op(&out, OP_TYPE_POINTER, 4); wb_push(&out, ID_PTR_IN_V3U32); wb_push(&out, 1); wb_push(&out, ID_V3U32);
    wb_op(&out, OP_TYPE_POINTER, 4); wb_push(&out, ID_PTR_IN_U32); wb_push(&out, 1); wb_push(&out, ID_U32);
    wb_op(&out, OP_TYPE_RUNTIME_ARR, 3); wb_push(&out, ID_RT_ARR); wb_push(&out, ID_U32);
    wb_op(&out, OP_TYPE_STRUCT, 3); wb_push(&out, ID_BUF_STRUCT); wb_push(&out, ID_RT_ARR);
    wb_op(&out, OP_TYPE_POINTER, 4); wb_push(&out, ID_PTR_SB_BUF); wb_push(&out, 12); wb_push(&out, ID_BUF_STRUCT);
    wb_op(&out, OP_TYPE_POINTER, 4); wb_push(&out, ID_PTR_SB_U32); wb_push(&out, 12); wb_push(&out, ID_U32);
    wb_op(&out, OP_TYPE_STRUCT, 3); wb_push(&out, ID_PARAMS_STRUCT); wb_push(&out, ID_U32);
    wb_op(&out, OP_TYPE_POINTER, 4); wb_push(&out, ID_PTR_SB_PARAMS); wb_push(&out, 12); wb_push(&out, ID_PARAMS_STRUCT);

    wb_op(&out, OP_CONSTANT, 4); wb_push(&out, ID_U32); wb_push(&out, ID_C0); wb_push(&out, 0);
    wb_op(&out, OP_CONSTANT, 4); wb_push(&out, ID_U32); wb_push(&out, ID_C1); wb_push(&out, 1);
    for (uint32_t i = 0; i < g.consts.len; i++) wb_push(&out, g.consts.w[i]);

    wb_op(&out, OP_VARIABLE, 4); wb_push(&out, ID_PTR_IN_V3U32); wb_push(&out, ID_GL_GID); wb_push(&out, 1);
    wb_op(&out, OP_VARIABLE, 4); wb_push(&out, ID_PTR_SB_BUF); wb_push(&out, ID_BUF0); wb_push(&out, 12);
    wb_op(&out, OP_VARIABLE, 4); wb_push(&out, ID_PTR_SB_BUF); wb_push(&out, ID_BUF1); wb_push(&out, 12);
    wb_op(&out, OP_VARIABLE, 4); wb_push(&out, ID_PTR_SB_BUF); wb_push(&out, ID_BUF_OUT); wb_push(&out, 12);
    wb_op(&out, OP_VARIABLE, 4); wb_push(&out, ID_PTR_SB_PARAMS); wb_push(&out, ID_BUF_PARAMS); wb_push(&out, 12);

    // 6. Main compute function
    wb_op(&out, OP_FUNCTION, 5); wb_push(&out, ID_VOID); wb_push(&out, ID_MAIN); wb_push(&out, 0); wb_push(&out, ID_FN_VOID);
    wb_op(&out, OP_LABEL, 2); wb_push(&out, ID_LBL_ENTRY);

    // gid = gl_GlobalInvocationID.x
    wb_op(&out, OP_ACCESS_CHAIN, 5); wb_push(&out, ID_PTR_IN_U32); wb_push(&out, ID_P_GID_X); wb_push(&out, ID_GL_GID); wb_push(&out, ID_C0);
    wb_op(&out, OP_LOAD, 4); wb_push(&out, ID_U32); wb_push(&out, ID_GID); wb_push(&out, ID_P_GID_X);
    // n = params.n
    wb_op(&out, OP_ACCESS_CHAIN, 5); wb_push(&out, ID_PTR_SB_U32); wb_push(&out, ID_P_N); wb_push(&out, ID_BUF_PARAMS); wb_push(&out, ID_C0);
    wb_op(&out, OP_LOAD, 4); wb_push(&out, ID_U32); wb_push(&out, ID_N); wb_push(&out, ID_P_N);
    // if (gid < n)
    wb_op(&out, OP_ULESS_THAN, 5); wb_push(&out, ID_BOOL); wb_push(&out, ID_IN_BOUNDS); wb_push(&out, ID_GID); wb_push(&out, ID_N);
    wb_op(&out, OP_SELECTION_MERGE, 3); wb_push(&out, ID_LBL_END); wb_push(&out, 0);
    wb_op(&out, OP_BRANCH_COND, 4); wb_push(&out, ID_IN_BOUNDS); wb_push(&out, ID_LBL_BODY); wb_push(&out, ID_LBL_END);

    wb_op(&out, OP_LABEL, 2); wb_push(&out, ID_LBL_BODY);
    for (uint32_t i = 0; i < g.body.len; i++) wb_push(&out, g.body.w[i]);
    // out[gid] = res
    wb_op(&out, OP_ACCESS_CHAIN, 6); wb_push(&out, ID_PTR_SB_U32); wb_push(&out, ptr_out); wb_push(&out, ID_BUF_OUT); wb_push(&out, ID_C0); wb_push(&out, ID_GID);
    wb_op(&out, OP_STORE, 3); wb_push(&out, ptr_out); wb_push(&out, res_id);
    wb_op(&out, OP_BRANCH, 2); wb_push(&out, ID_LBL_END);

    wb_op(&out, OP_LABEL, 2); wb_push(&out, ID_LBL_END);
    wb_op(&out, OP_RETURN, 1);
    wb_op(&out, OP_FUNCTION_END, 1);

    free(g.consts.w);
    free(g.body.w);
    *out_word_count = out.len;
    return out.w;
}

// Reference CPU evaluator for the exact same homoiconic CodeNode AST
int64_t rama_code_eval_cpu_one(const CodeNode *nd, const uint32_t *in0, const uint32_t *in1,
                               uint32_t n, uint32_t gid) {
    if (!nd) return 0;
    switch ((CodeKind)nd->kind) {
    case CK_INT: return (uint32_t)nd->val;
    case CK_GID:
    case CK_VAR: return gid;
    case CK_LOAD: {
        uint32_t idx = (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid);
        if (idx >= n) return 0;
        const uint32_t *buf = (nd->val == 0) ? in0 : in1;
        return buf ? buf[idx] : 0;
    }
    case CK_ADD:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) +
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
    case CK_SUB:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) -
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
    case CK_MUL:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) *
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
    case CK_DIV: {
        uint32_t a = (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid);
        uint32_t b = (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
        return b ? (a / b) : 0;
    }
    case CK_MOD: {
        uint32_t a = (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid);
        uint32_t b = (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
        return b ? (a % b) : 0;
    }
    case CK_BITAND:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) &
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
    case CK_BITOR:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) |
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
    case CK_BITXOR:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) ^
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid);
    case CK_SHL:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) <<
               ((uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid) & 31U);
    case CK_SHR:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) >>
               ((uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid) & 31U);
    case CK_LT:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) <
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid) ? 1U : 0U;
    case CK_EQ:
        return (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid) ==
               (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid) ? 1U : 0U;
    case CK_IF: {
        uint32_t c = (uint32_t)rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->a, in0, in1, n, gid);
        return c ? rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->b, in0, in1, n, gid)
                 : rama_code_eval_cpu_one((const CodeNode *)(intptr_t)nd->c, in0, in1, n, gid);
    }
    }
    return 0;
}

void rama_cpu_dispatch(const CodeNode *node, uint32_t n, const uint32_t *in0,
                       const uint32_t *in1, uint32_t *out) {
    for (uint32_t gid = 0; gid < n; gid++) {
        out[gid] = (uint32_t)rama_code_eval_cpu_one(node, in0, in1, n, gid);
    }
}
