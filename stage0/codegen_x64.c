#include "rama.h"
#include <dlfcn.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

// =============================================================================
// Direct x86-64 Machine-Code Generator, Static ELF64 Emitter, In-Memory JIT,
// and In-Place Incremental ELF Slot Patcher (Zero External Assembler/Linker)
// =============================================================================

// Global BSS layout addressed via R15 (100% position-independent for ELF & JIT!)
#define BSS_ARGC          0   // int64_t argc
#define BSS_ARGV          8   // char **argv
#define BSS_ARENA_PTR     16  // uint8_t *arena_cur
#define BSS_ARENA_END     24  // uint8_t *arena_end
#define BSS_DS_PTR        32  // uint8_t *datastack_cur (Goose-style data stack)
#define BSS_DS_END        40  // uint8_t *datastack_end
#define BSS_GPU_DISPATCH  48  // fn ptr for JIT GPU dispatch
#define BSS_GPU_DEVNAME   56  // fn ptr for JIT GPU device name
#define BSS_COMPILE_SPV   64  // fn ptr for JIT SPIR-V emit
#define BSS_CPU_DISPATCH  72  // fn ptr for JIT CPU dispatch
#define BSS_SHARED        80  // pointer to process shared BSS (self on main, parent shared on child threads)
#define BSS_CHUNK_LIST    88  // lock-free Treiber stack head of mmap'd arena/ds chunks (in shared BSS)
#define BSS_ARENA_RES     96  // uint8_t *arena_reserved_end (addresses past arena_end are reserved, not usable yet)
#define BSS_DS_RES        104 // uint8_t *datastack_reserved_end
#define BSS_DS_BASE       112 // uint8_t *datastack_base (first usable byte of the current range)
#define BSS_ALIVE         120 // child threads: 1 until the kernel clears it after the thread has exited
#define BSS_IDLE_MEMORY   120 // shared BSS: memory of finished threads, ready for the next thread
#define BSS_MEMORY_NOTE   48  // child threads: the list entry that describes this thread's memory
#define BSS_USER_SLOTS    128 // user/prelude global slots [128..4096]
// Service method dispatch table in BSS (supports nested `provide` across arbitrary call depth!)
#define MAX_LOOPS         64   // loops inside each other
#define BSS_SRV_TABLE     2048 // up to 128 function pointer slots, for the functions of a `proto` (1024 bytes)
#define BSS_EXTERN_TABLE  3072 // up to 128 extern FFI function pointer slots (1024 bytes)
#define BSS_DL_COUNT      4096
#define BSS_DL_DATA       4104 // Datalog fact store (up to 4096 triples: rel_id, a, b)
#define BSS_TOTAL_SIZE    (128 * 1024)

// x86-64 register numbers
enum {
    RAX = 0, RCX = 1, RDX = 2, RBX = 3, RSP = 4, RBP = 5, RSI = 6, RDI = 7,
    R8 = 8, R9 = 9, R10 = 10, R11 = 11, R12 = 12, R13 = 13, R14 = 14, R15 = 15
};

static const int ARG_REGS[6] = { RDI, RSI, RDX, RCX, R8, R9 };

typedef struct {
    uint8_t *buf;
    uint32_t len;
    uint32_t cap;
    uint32_t last_push_rax_pos; // exact offset of last `x_push_rax`, UINT32_MAX if none
} CodeBuf;

static void cb_init(CodeBuf *cb, uint32_t cap) {
    cb->cap = cap ? cap : 65536;
    cb->len = 0;
    cb->last_push_rax_pos = UINT32_MAX;
    cb->buf = (uint8_t *)malloc(cb->cap);
}

static void cb_free(CodeBuf *cb) {
    free(cb->buf);
    cb->buf = NULL;
    cb->len = cb->cap = 0;
    cb->last_push_rax_pos = UINT32_MAX;
}

static inline void cb_ensure(CodeBuf *cb, uint32_t extra) {
    if (__builtin_expect(cb->len + extra > cb->cap, 0)) {
        while (cb->len + extra > cb->cap) cb->cap *= 2;
        cb->buf = (uint8_t *)realloc(cb->buf, cb->cap);
    }
}

static inline void emit1(CodeBuf *cb, uint8_t b) { cb_ensure(cb, 1); cb->buf[cb->len++] = b; }
static inline void emit2(CodeBuf *cb, uint8_t a, uint8_t b) {
    cb_ensure(cb, 2); cb->buf[cb->len++] = a; cb->buf[cb->len++] = b;
}
static inline void emit3(CodeBuf *cb, uint8_t a, uint8_t b, uint8_t c) {
    cb_ensure(cb, 3); cb->buf[cb->len++] = a; cb->buf[cb->len++] = b; cb->buf[cb->len++] = c;
}
static inline void emit4(CodeBuf *cb, uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    cb_ensure(cb, 4);
    cb->buf[cb->len++] = a; cb->buf[cb->len++] = b; cb->buf[cb->len++] = c; cb->buf[cb->len++] = d;
}
static inline void emit_u32(CodeBuf *cb, uint32_t v) {
    cb_ensure(cb, 4); memcpy(cb->buf + cb->len, &v, 4); cb->len += 4;
}
static inline void emit_u64(CodeBuf *cb, uint64_t v) {
    cb_ensure(cb, 8); memcpy(cb->buf + cb->len, &v, 8); cb->len += 8;
}
static inline void patch_u32(CodeBuf *cb, uint32_t off, uint32_t v) {
    memcpy(cb->buf + off, &v, 4);
}

// REX prefix builder: W=64bit, R=reg ext, X=index ext, B=rm/base ext
static inline uint8_t rex(int w, int r, int x, int b) {
    return (uint8_t)(0x40 | (w ? 8 : 0) | ((r & 8) ? 4 : 0) | ((x & 8) ? 2 : 0) | ((b & 8) ? 1 : 0));
}

// Core x86-64 instructions
static void x_push(CodeBuf *cb, int r) {
    if (r >= 8) emit1(cb, 0x41);
    emit1(cb, (uint8_t)(0x50 + (r & 7)));
}
static void x_pop(CodeBuf *cb, int r) {
    if (r >= 8) emit1(cb, 0x41);
    emit1(cb, (uint8_t)(0x58 + (r & 7)));
}
static void x_ret(CodeBuf *cb) { emit1(cb, 0xC3); }
static void x_syscall(CodeBuf *cb) { emit2(cb, 0x0F, 0x05); }
static void x_mov_rr(CodeBuf *cb, int dst, int src) {
    if (dst == src) return;
    emit3(cb, rex(1, src, 0, dst), 0x89, (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7)));
}
static void x_mov_ri64(CodeBuf *cb, int dst, int64_t imm) {
    if (imm == 0) {
        // xor dst32, dst32 (zero-extends to 64-bit, 2-3 bytes!)
        if (dst >= 8) emit1(cb, rex(0, dst, 0, dst));
        emit2(cb, 0x31, (uint8_t)(0xC0 | ((dst & 7) << 3) | (dst & 7)));
        return;
    }
    if (imm >= 0 && imm <= 0x7FFFFFFFLL) {
        if (dst >= 8) emit1(cb, 0x41);
        emit1(cb, (uint8_t)(0xB8 + (dst & 7)));
        emit_u32(cb, (uint32_t)imm);
        return;
    }
    if (imm >= -0x80000000LL && imm < 0) {
        emit3(cb, rex(1, 0, 0, dst), 0xC7, (uint8_t)(0xC0 | (dst & 7)));
        emit_u32(cb, (uint32_t)(int32_t)imm);
        return;
    }
    emit2(cb, rex(1, 0, 0, dst), (uint8_t)(0xB8 + (dst & 7)));
    emit_u64(cb, (uint64_t)imm);
}

// Memory operand helper: [base + disp32]
static void x_mem_disp(CodeBuf *cb, int reg_field, int base, int32_t disp) {
    int b = base & 7;
    if (disp == 0 && b != 5) {
        emit1(cb, (uint8_t)((reg_field << 3) | b));
        if (b == 4) emit1(cb, 0x24); // SIB for RSP/R12
    } else if (disp >= -128 && disp <= 127) {
        emit1(cb, (uint8_t)(0x40 | (reg_field << 3) | b));
        if (b == 4) emit1(cb, 0x24);
        emit1(cb, (uint8_t)(int8_t)disp);
    } else {
        emit1(cb, (uint8_t)(0x80 | (reg_field << 3) | b));
        if (b == 4) emit1(cb, 0x24);
        emit_u32(cb, (uint32_t)disp);
    }
}

static void x_load64(CodeBuf *cb, int dst, int base, int32_t disp) {
    emit2(cb, rex(1, dst, 0, base), 0x8B);
    x_mem_disp(cb, dst & 7, base, disp);
}
static void x_store64(CodeBuf *cb, int base, int32_t disp, int src) {
    emit2(cb, rex(1, src, 0, base), 0x89);
    x_mem_disp(cb, src & 7, base, disp);
}
static void x_load64_sib(CodeBuf *cb, int dst, int base, int idx, int scale_bits) {
    int mod = ((base & 7) == 5) ? 1 : 0;
    emit2(cb, rex(1, dst, idx, base), 0x8B);
    emit1(cb, (uint8_t)((mod << 6) | ((dst & 7) << 3) | 4));
    emit1(cb, (uint8_t)((scale_bits << 6) | ((idx & 7) << 3) | (base & 7)));
    if (mod == 1) emit1(cb, 0);
}
static void x_store64_sib(CodeBuf *cb, int base, int idx, int scale_bits, int src) {
    int mod = ((base & 7) == 5) ? 1 : 0;
    emit2(cb, rex(1, src, idx, base), 0x89);
    emit1(cb, (uint8_t)((mod << 6) | ((src & 7) << 3) | 4));
    emit1(cb, (uint8_t)((scale_bits << 6) | ((idx & 7) << 3) | (base & 7)));
    if (mod == 1) emit1(cb, 0);
}
static void x_store8_sib(CodeBuf *cb, int base, int idx, int src) {
    int mod = ((base & 7) == 5) ? 1 : 0;
    if (src >= 4 || idx >= 8 || base >= 8) emit1(cb, rex(0, src, idx, base));
    emit1(cb, 0x88);
    emit1(cb, (uint8_t)((mod << 6) | ((src & 7) << 3) | 4));
    emit1(cb, (uint8_t)(((idx & 7) << 3) | (base & 7)));
    if (mod == 1) emit1(cb, 0);
}
static void x_load32s_sib(CodeBuf *cb, int dst, int base, int idx) {
    // movsxd dst, dword [base + idx*4]
    int mod = ((base & 7) == 5) ? 1 : 0;
    emit2(cb, rex(1, dst, idx, base), 0x63);
    emit1(cb, (uint8_t)((mod << 6) | ((dst & 7) << 3) | 4));
    emit1(cb, (uint8_t)((2 << 6) | ((idx & 7) << 3) | (base & 7)));
    if (mod == 1) emit1(cb, 0);
}
static void x_store32_sib(CodeBuf *cb, int base, int idx, int src) {
    // mov dword [base + idx*4], src32
    int mod = ((base & 7) == 5) ? 1 : 0;
    if (src >= 8 || idx >= 8 || base >= 8) emit1(cb, rex(0, src, idx, base));
    emit1(cb, 0x89);
    emit1(cb, (uint8_t)((mod << 6) | ((src & 7) << 3) | 4));
    emit1(cb, (uint8_t)((2 << 6) | ((idx & 7) << 3) | (base & 7)));
    if (mod == 1) emit1(cb, 0);
}
// SSE2 scalar f64 encoders (xmm0=0, xmm1=1; values travel in GP regs as IEEE-754 bit patterns)
static void x_movq_xmm_r(CodeBuf *cb, int xmm, int r) {
    emit4(cb, 0x66, rex(1, xmm, 0, r), 0x0F, 0x6E);
    emit1(cb, (uint8_t)(0xC0 | ((xmm & 7) << 3) | (r & 7)));
}
static void x_movq_r_xmm(CodeBuf *cb, int r, int xmm) {
    emit4(cb, 0x66, rex(1, xmm, 0, r), 0x0F, 0x7E);
    emit1(cb, (uint8_t)(0xC0 | ((xmm & 7) << 3) | (r & 7)));
}
static void x_sd_rr(CodeBuf *cb, uint8_t op, int dst, int src) {
    emit4(cb, 0xF2, 0x0F, op, (uint8_t)(0xC0 | ((dst & 7) << 3) | (src & 7)));
}
static void x_ucomisd(CodeBuf *cb, int a, int b) {
    emit4(cb, 0x66, 0x0F, 0x2E, (uint8_t)(0xC0 | ((a & 7) << 3) | (b & 7)));
}
static void x_cvtsi2sd(CodeBuf *cb, int xmm, int r) {
    emit4(cb, 0xF2, rex(1, xmm, 0, r), 0x0F, 0x2A);
    emit1(cb, (uint8_t)(0xC0 | ((xmm & 7) << 3) | (r & 7)));
}
static void x_cvttsd2si(CodeBuf *cb, int r, int xmm) {
    emit4(cb, 0xF2, rex(1, r, 0, xmm), 0x0F, 0x2C);
    emit1(cb, (uint8_t)(0xC0 | ((r & 7) << 3) | (xmm & 7)));
}
static void x_lea_rip(CodeBuf *cb, int dst, int32_t rel32) {
    emit3(cb, rex(1, dst, 0, 0), 0x8D, (uint8_t)(((dst & 7) << 3) | 5));
    emit_u32(cb, (uint32_t)rel32);
}
static void x_lea_disp(CodeBuf *cb, int dst, int base, int32_t disp) {
    emit2(cb, rex(1, dst, 0, base), 0x8D);
    x_mem_disp(cb, dst & 7, base, disp);
}
static void x_cmovcc_rr(CodeBuf *cb, uint8_t cc, int dst, int src) {
    emit4(cb, rex(1, dst, 0, src), 0x0F, cc, (uint8_t)(0xC0 | ((dst & 7) << 3) | (src & 7)));
}
static void x_add_rr(CodeBuf *cb, int dst, int src) {
    emit3(cb, rex(1, src, 0, dst), 0x01, (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7)));
}
static void x_sub_rr(CodeBuf *cb, int dst, int src) {
    emit3(cb, rex(1, src, 0, dst), 0x29, (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7)));
}
static inline bool x_is_i32(int64_t v) { return v >= -2147483648LL && v <= 2147483647LL; }

static void x_load8(CodeBuf *cb, int dst, int base, int32_t disp) {
    emit3(cb, rex(1, dst, 0, base), 0x0F, 0xB6);
    x_mem_disp(cb, dst & 7, base, disp);
}
static void x_load16(CodeBuf *cb, int dst, int base, int32_t disp) {
    emit3(cb, rex(1, dst, 0, base), 0x0F, 0xB7);
    x_mem_disp(cb, dst & 7, base, disp);
}
static void x_load32(CodeBuf *cb, int dst, int base, int32_t disp) {
    if (dst >= 8 || base >= 8) emit1(cb, rex(0, dst, 0, base));
    emit1(cb, 0x8B);
    x_mem_disp(cb, dst & 7, base, disp);
}
static void x_store8(CodeBuf *cb, int base, int32_t disp, int src) {
    if (src >= 4 || base >= 8) emit1(cb, rex(0, src, 0, base));
    emit1(cb, 0x88);
    x_mem_disp(cb, src & 7, base, disp);
}
static void x_store16(CodeBuf *cb, int base, int32_t disp, int src) {
    emit1(cb, 0x66);
    if (src >= 8 || base >= 8) emit1(cb, rex(0, src, 0, base));
    emit1(cb, 0x89);
    x_mem_disp(cb, src & 7, base, disp);
}
static void x_store32(CodeBuf *cb, int base, int32_t disp, int src) {
    if (src >= 8 || base >= 8) emit1(cb, rex(0, src, 0, base));
    emit1(cb, 0x89);
    x_mem_disp(cb, src & 7, base, disp);
}
static void x_alu_ri(CodeBuf *cb, int ext, int dst, int32_t imm) {
    if (imm >= -128 && imm <= 127) {
        emit4(cb, rex(1, 0, 0, dst), 0x83, (uint8_t)(0xC0 | (ext << 3) | (dst & 7)), (uint8_t)(int8_t)imm);
    } else {
        emit3(cb, rex(1, 0, 0, dst), 0x81, (uint8_t)(0xC0 | (ext << 3) | (dst & 7)));
        emit_u32(cb, (uint32_t)imm);
    }
}
static void x_alu_mi(CodeBuf *cb, int ext, int base, int32_t disp, int32_t imm) {
    if (imm >= -128 && imm <= 127) {
        emit2(cb, rex(1, 0, 0, base), 0x83);
        x_mem_disp(cb, ext, base, disp);
        emit1(cb, (uint8_t)(int8_t)imm);
    } else {
        emit2(cb, rex(1, 0, 0, base), 0x81);
        x_mem_disp(cb, ext, base, disp);
        emit_u32(cb, (uint32_t)imm);
    }
}
static void x_imul_ri(CodeBuf *cb, int dst, int src, int32_t imm) {
    if (imm >= -128 && imm <= 127) {
        emit4(cb, rex(1, dst, 0, src), 0x6B, (uint8_t)(0xC0 | ((dst & 7) << 3) | (src & 7)), (uint8_t)(int8_t)imm);
    } else {
        emit3(cb, rex(1, dst, 0, src), 0x69, (uint8_t)(0xC0 | ((dst & 7) << 3) | (src & 7)));
        emit_u32(cb, (uint32_t)imm);
    }
}
static void x_shift_ri(CodeBuf *cb, int ext, int dst, int amt) {
    int sh = amt & 63;
    if (sh == 0) return;
    if (sh == 1) emit3(cb, rex(1, 0, 0, dst), 0xD1, (uint8_t)(0xC0 | (ext << 3) | (dst & 7)));
    else emit4(cb, rex(1, 0, 0, dst), 0xC1, (uint8_t)(0xC0 | (ext << 3) | (dst & 7)), (uint8_t)sh);
}
static void x_sub_ri(CodeBuf *cb, int dst, int32_t imm) { x_alu_ri(cb, 5, dst, imm); }
static void x_add_ri(CodeBuf *cb, int dst, int32_t imm) { x_alu_ri(cb, 0, dst, imm); }
static void x_imul_rr(CodeBuf *cb, int dst, int src) {
    emit4(cb, rex(1, dst, 0, src), 0x0F, 0xAF, (uint8_t)(0xC0 | ((dst & 7) << 3) | (src & 7)));
}
static void x_and_rr(CodeBuf *cb, int dst, int src) {
    emit3(cb, rex(1, src, 0, dst), 0x21, (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7)));
}
static void x_or_rr(CodeBuf *cb, int dst, int src) {
    emit3(cb, rex(1, src, 0, dst), 0x09, (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7)));
}
static void x_xor_rr(CodeBuf *cb, int dst, int src) {
    emit3(cb, rex(1, src, 0, dst), 0x31, (uint8_t)(0xC0 | ((src & 7) << 3) | (dst & 7)));
}
static void x_shl_cl(CodeBuf *cb, int dst) {
    emit3(cb, rex(1, 0, 0, dst), 0xD3, (uint8_t)(0xE0 | (dst & 7)));
}
static void x_shr_cl(CodeBuf *cb, int dst) {
    emit3(cb, rex(1, 0, 0, dst), 0xD3, (uint8_t)(0xE8 | (dst & 7)));
}
static void x_neg(CodeBuf *cb, int dst) {
    emit3(cb, rex(1, 0, 0, dst), 0xF7, (uint8_t)(0xD8 | (dst & 7)));
}
static void x_cmp_rr(CodeBuf *cb, int a, int b) {
    emit3(cb, rex(1, b, 0, a), 0x39, (uint8_t)(0xC0 | ((b & 7) << 3) | (a & 7)));
}
static void x_test_rr(CodeBuf *cb, int a, int b) {
    emit3(cb, rex(1, b, 0, a), 0x85, (uint8_t)(0xC0 | ((b & 7) << 3) | (a & 7)));
}
static void x_setcc_al(CodeBuf *cb, uint8_t cc) {
    emit3(cb, 0x0F, cc, 0xC0); // setcc al
    emit4(cb, 0x48, 0x0F, 0xB6, 0xC0); // movzx rax, al
}
static uint32_t x_jmp_placeholder(CodeBuf *cb) {
    emit1(cb, 0xE9);
    uint32_t pos = cb->len;
    emit_u32(cb, 0);
    return pos;
}
static uint32_t x_jcc_placeholder(CodeBuf *cb, uint8_t cc) {
    emit2(cb, 0x0F, cc);
    uint32_t pos = cb->len;
    emit_u32(cb, 0);
    return pos;
}
static void x_patch_rel32(CodeBuf *cb, uint32_t disp_pos, uint32_t target) {
    if (target == cb->len) cb->last_push_rax_pos = UINT32_MAX;
    int32_t rel = (int32_t)target - (int32_t)(disp_pos + 4);
    patch_u32(cb, disp_pos, (uint32_t)rel);
}
static uint32_t x_call_placeholder(CodeBuf *cb) {
    emit1(cb, 0xE8);
    uint32_t pos = cb->len;
    emit_u32(cb, 0);
    return pos;
}
static void x_call_reg(CodeBuf *cb, int r) {
    if (r >= 8) emit1(cb, 0x41);
    emit2(cb, 0xFF, (uint8_t)(0xD0 | (r & 7)));
}

// Peephole helper: track exact position of `push rax` so we NEVER corrupt an unrelated trailing 0x50 byte!
static inline void x_push_rax(CodeBuf *cb) {
    cb->last_push_rax_pos = cb->len;
    x_push(cb, RAX);
}
static inline void x_pop_reg(CodeBuf *cb, int r) {
    if (cb->len > 0 && cb->last_push_rax_pos != UINT32_MAX &&
        cb->last_push_rax_pos + 1 == cb->len && cb->buf[cb->len - 1] == 0x50) {
        cb->len--;
        cb->last_push_rax_pos = UINT32_MAX;
        if (r != RAX) x_mov_rr(cb, r, RAX);
        return;
    }
    cb->last_push_rax_pos = UINT32_MAX;
    x_pop(cb, r);
}

// =============================================================================
// Compiler Codegen State
// =============================================================================

typedef struct {
    uint32_t sym;
    int32_t offset; // negative offset from RBP
    uint32_t ty;    // struct/enum type name if known
} CgLocal;

typedef struct {
    uint32_t call_disp_pos;
    uint32_t target_sym;
} CallReloc;

typedef struct {
    uint32_t lea_disp_pos;
    uint32_t str_idx;
} StrReloc;

// Internal runtime call relocation sentinel symbols (resolved in both full emit and incremental patch mode!)
#define SYM_RT_ALLOC    0xFFFFFFFDU
#define SYM_RT_DS_ALLOC 0xFFFFFFFCU
#define SYM_RT_DL_QUERY 0xFFFFFFFBU

typedef struct {
    uint32_t name;
    uint32_t field_count;
    uint32_t fields[128];
    uint32_t field_tys[128];
} CgStruct;

typedef enum {
    CLEANUP_DEFER = 0,
    CLEANUP_REGION = 1,
    CLEANUP_PROVIDE = 2,
} CleanupKind;

typedef struct {
    CleanupKind kind;
    uint32_t node;  // CLEANUP_DEFER expr
    int32_t loc1;   // CLEANUP_REGION wm_ptr_off, or CLEANUP_PROVIDE saved_slot_loc
    int32_t loc2;   // CLEANUP_PROVIDE srv_slot
} CgCleanup;

typedef struct {
    uint32_t enum_sym;
    uint32_t variant_sym;
    int64_t tag;
    uint32_t arity;
} CgVariant;

typedef struct {
    uint32_t name;
    uint32_t code_off;
    uint32_t code_len;
    uint32_t slot_cap;
    uint64_t sig_hash;
    uint64_t body_hash;
    uint32_t node;
    bool is_proof;
    bool const_ok;
    int64_t const_val;
    bool inline_ok;
} CgFn;

typedef struct {
    uint32_t lea_disp_pos;
    uint32_t target_sym;
} FnAddrReloc;

typedef struct {
    uint32_t srv_sym;
    uint32_t meth_sym;
    uint32_t slot;
} CgServiceSlot;

typedef struct {
    uint32_t lib_sym;
    uint32_t fn_sym;
    uint32_t node;
} CgExtern;

typedef struct {
    Ast *ast;
    Diag *diag;
    CodeBuf code;
    CodeBuf rodata;
    // Strings deduplicated in rodata
    uint32_t *str_syms;
    uint32_t *str_offs;
    uint32_t str_count, str_cap;
    // Relocations
    CallReloc *call_relocs;
    uint32_t call_reloc_count, call_reloc_cap;
    StrReloc *str_relocs;
    uint32_t str_reloc_count, str_reloc_cap;
    FnAddrReloc fn_addr_relocs[128];
    uint32_t fn_addr_reloc_count;
    CgServiceSlot srv_slots[128];
    uint32_t srv_slot_count;
    CgExtern externs[128];
    uint32_t extern_count;
    // Symbols
    CgFn *fns;
    uint32_t fn_count, fn_cap;
    uint32_t *fn_ht;
    uint32_t fn_ht_mask;
    CgStruct *structs;
    uint32_t struct_count, struct_cap;
    CgVariant *variants;
    uint32_t var_count, var_cap;
    // Current function frame
    CgLocal locals[512];
    uint32_t local_count;
    uint32_t loc_base;
    uint32_t max_slots;
    uint32_t cur_slots;
    CgCleanup cleanups[128];
    uint32_t cleanup_count;
    uint32_t cur_fn_ens;
    // Active loop break/continue patches
    uint32_t loop_continue_target[MAX_LOOPS];
    uint32_t *loop_break_patches[MAX_LOOPS];
    uint32_t loop_break_counts[MAX_LOOPS], loop_break_caps[MAX_LOOPS];
    uint32_t loop_cleanups[MAX_LOOPS]; // how many cleanups were pending when each loop began
    int loop_depth;
    // Built-in runtime routine offsets in `code`
    uint32_t rt_alloc_off;
    uint32_t rt_ds_alloc_off;
    uint32_t rt_datalog_init_off;
    uint32_t rt_datalog_query_off;
    bool has_datalog;
    // Active `provide` mapping for calls to a `proto`
    uint32_t prov_srvs[16];
    uint32_t prov_impls[16];
    uint32_t prov_count;
    // Callee-saved register allocation (RBX, R12, R13, R14) for hot locals at -O2
    uint32_t ra_syms[4];
    int8_t ra_regs[4];
    int32_t ra_save_offs[4];
    uint32_t ra_count;
    // Leaf-loop LICM: R11 caches data_ptr of licm_vec_sym
    uint32_t licm_vec_sym;
    int8_t licm_active;
    // Cached a[idx] value already in RAX right after `if a[idx] < ...`
    uint32_t rax_vec_sym;
    uint32_t rax_idx_sym;
    // Locals proven initialized to 0 before current loop (for sound branchless partition)
    uint32_t zero_init_syms[16];
    uint32_t zero_init_count;
    int opt_level;
    bool can_inline;
    int inline_depth;
    uint32_t inl_const_syms[8];
    int64_t inl_const_vals[8];
    uint32_t inl_const_count;
    uint32_t inl_const_base;
    int32_t tre_acc_off;
    uint32_t tre_top_pos;
    bool tre_active;
} Cg;

static uint32_t cg_add_string(Cg *cg, uint32_t sym) {
    for (uint32_t i = 0; i < cg->str_count; i++) {
        if (cg->str_syms[i] == sym) return i;
    }
    if (cg->str_count >= cg->str_cap) {
        cg->str_cap = cg->str_cap ? cg->str_cap * 2 : 128;
        cg->str_syms = (uint32_t *)realloc(cg->str_syms, cg->str_cap * sizeof(uint32_t));
        cg->str_offs = (uint32_t *)realloc(cg->str_offs, cg->str_cap * sizeof(uint32_t));
    }
    const char *s = strpool_get(cg->ast->sp, sym);
    uint32_t len = strpool_len(cg->ast->sp, sym);
    uint32_t off = cg->rodata.len;
    cb_ensure(&cg->rodata, len + 1);
    if (len > 0) memcpy(cg->rodata.buf + off, s, len);
    cg->rodata.buf[off + len] = '\0';
    cg->rodata.len += len + 1;
    uint32_t idx = cg->str_count++;
    cg->str_syms[idx] = sym;
    cg->str_offs[idx] = off;
    return idx;
}

static void cg_add_str_reloc(Cg *cg, uint32_t lea_pos, uint32_t str_idx) {
    if (cg->str_reloc_count >= cg->str_reloc_cap) {
        cg->str_reloc_cap = cg->str_reloc_cap ? cg->str_reloc_cap * 2 : 128;
        cg->str_relocs = (StrReloc *)realloc(cg->str_relocs, cg->str_reloc_cap * sizeof(StrReloc));
    }
    cg->str_relocs[cg->str_reloc_count++] = (StrReloc){ lea_pos, str_idx };
}

static void cg_add_call_reloc(Cg *cg, uint32_t disp_pos, uint32_t target_sym) {
    if (cg->call_reloc_count >= cg->call_reloc_cap) {
        cg->call_reloc_cap = cg->call_reloc_cap ? cg->call_reloc_cap * 2 : 256;
        cg->call_relocs = (CallReloc *)realloc(cg->call_relocs, cg->call_reloc_cap * sizeof(CallReloc));
    }
    cg->call_relocs[cg->call_reloc_count++] = (CallReloc){ disp_pos, target_sym };
}

static int32_t cg_find_local(Cg *cg, uint32_t sym, uint32_t *out_ty) {
    for (int i = (int)cg->local_count - 1; i >= (int)cg->loc_base; i--) {
        if (cg->locals[i].sym == sym) {
            if (out_ty) *out_ty = cg->locals[i].ty;
            return cg->locals[i].offset;
        }
    }
    return 0;
}

static inline void cg_load_loc(CodeBuf *cb, int dst, int32_t off) {
    if (off > 0) x_mov_rr(cb, dst, off);
    else x_load64(cb, dst, RBP, off);
}
static inline void cg_store_loc(CodeBuf *cb, int32_t off, int src) {
    if (off > 0) x_mov_rr(cb, off, src);
    else x_store64(cb, RBP, off, src);
}
static inline void cg_alu_loc_imm(CodeBuf *cb, int ext, int32_t off, int32_t imm) {
    if (off > 0) x_alu_ri(cb, ext, off, imm);
    else x_alu_mi(cb, ext, RBP, off, imm);
}

static int32_t cg_alloc_local(Cg *cg, uint32_t sym, uint32_t ty) {
    if (sym != 0 && cg->inline_depth == 0) {
        for (uint32_t k = 0; k < cg->ra_count; k++) {
            if (cg->ra_syms[k] == sym) {
                int32_t reg = (int32_t)cg->ra_regs[k];
                if (cg->local_count < 512) {
                    cg->locals[cg->local_count++] = (CgLocal){ sym, reg, ty };
                }
                return reg;
            }
        }
    }
    uint32_t slot = ++cg->cur_slots;
    if (slot > cg->max_slots) cg->max_slots = slot;
    int32_t off = -(int32_t)(slot * 8);
    if (sym != 0 && cg->local_count < 512) {
        cg->locals[cg->local_count++] = (CgLocal){ sym, off, ty };
    }
    return off;
}

typedef struct {
    uint32_t syms[64];
    uint32_t decls[64];
    uint32_t scores[64];
    uint32_t count;
} RaScan;

static int ra_scan_slot(RaScan *sc, uint32_t sym) {
    if (!sym) return -1;
    for (uint32_t i = 0; i < sc->count; i++) {
        if (sc->syms[i] == sym) return (int)i;
    }
    if (sc->count >= 64) return -1;
    int idx = (int)sc->count++;
    sc->syms[idx] = sym;
    sc->decls[idx] = 0;
    sc->scores[idx] = 0;
    return idx;
}

static void ra_scan_node(const Ast *ast, uint32_t nd, RaScan *sc, uint32_t weight) {
    if (!nd) return;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_IDENT) {
        int s = ra_scan_slot(sc, n->sym);
        if (s >= 0) sc->scores[s] += weight;
        return;
    }
    if (n->kind == ND_LET) {
        int s = ra_scan_slot(sc, n->sym);
        if (s >= 0) { sc->decls[s]++; sc->scores[s] += weight; }
        ra_scan_node(ast, n->a, sc, weight);
        return;
    }
    if (n->kind == ND_FOR) {
        int s = ra_scan_slot(sc, n->sym);
        if (s >= 0) { sc->decls[s]++; sc->scores[s] += weight; }
        ra_scan_node(ast, n->a, sc, weight);
        ra_scan_node(ast, n->b, sc, weight);
        uint32_t nw = weight < 512 ? weight * 8 : 4096;
        ra_scan_node(ast, n->c, sc, nw);
        return;
    }
    if (n->kind == ND_WHILE || n->kind == ND_LOOP) {
        uint32_t nw = weight < 512 ? weight * 8 : 4096;
        ra_scan_node(ast, n->a, sc, nw);
        ra_scan_node(ast, n->b, sc, nw);
        return;
    }
    if (n->kind == ND_ARM) {
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t bsym = ast->nodes[ast->kids[n->kids_off + i]].sym;
            int s = ra_scan_slot(sc, bsym);
            if (s >= 0) sc->decls[s] += 2; // keep match pattern bindings on stack
        }
        ra_scan_node(ast, n->a, sc, weight);
        ra_scan_node(ast, n->b, sc, weight);
        ra_scan_node(ast, n->c, sc, weight);
        return;
    }
    if (n->kind == ND_CALL) {
        if (n->op != 0 && n->a) ra_scan_node(ast, n->a, sc, weight);
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t kid = ast->kids[n->kids_off + i];
            if (i == 0 && n->op != 0 && kid == n->a) continue;
            ra_scan_node(ast, kid, sc, weight);
        }
        return;
    }
    ra_scan_node(ast, n->a, sc, weight);
    ra_scan_node(ast, n->b, sc, weight);
    ra_scan_node(ast, n->c, sc, weight);
    for (uint32_t i = 0; i < n->kids_len; i++) {
        ra_scan_node(ast, ast->kids[n->kids_off + i], sc, weight);
    }
}

static void cg_plan_regalloc(Cg *cg, const Node *fn_node) {
    static const int8_t CALLEE_REGS[4] = { RBX, R12, R13, R14 };
    cg->ra_count = 0;
    if (cg->opt_level < 2) return;
    RaScan sc;
    sc.count = 0;
    uint32_t sym_wild = strpool_intern_cstr(cg->ast->sp, "_");
    uint32_t sym_res = strpool_intern_cstr(cg->ast->sp, "result");
    for (uint32_t i = 0; i < fn_node->kids_len; i++) {
        uint32_t psym = cg->ast->nodes[cg->ast->kids[fn_node->kids_off + i]].sym;
        int s = ra_scan_slot(&sc, psym);
        if (s >= 0) { sc.decls[s]++; sc.scores[s] += 1; }
    }
    ra_scan_node(cg->ast, fn_node->a, &sc, 1);
    ra_scan_node(cg->ast, fn_node->b, &sc, 1);
    ra_scan_node(cg->ast, fn_node->c, &sc, 1);
    for (uint32_t r = 0; r < 4; r++) {
        int best = -1;
        uint32_t best_sc = 1;
        for (uint32_t i = 0; i < sc.count; i++) {
            if (sc.decls[i] != 1) continue;
            if (sc.syms[i] == sym_wild || sc.syms[i] == sym_res) continue;
            if (sc.scores[i] > best_sc) {
                best_sc = sc.scores[i];
                best = (int)i;
            }
        }
        if (best < 0) break;
        cg->ra_syms[cg->ra_count] = sc.syms[best];
        cg->ra_regs[cg->ra_count] = CALLEE_REGS[r];
        cg->ra_count++;
        sc.decls[best] = 99;
    }
}

static bool cg_is_leaf_loop_body(const Ast *ast, uint32_t nd, uint32_t *hot_vec) {
    if (!nd) return true;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_CALL || n->kind == ND_STRUCT_LIT ||
        n->kind == ND_QUERY || n->kind == ND_FACT || n->kind == ND_FSTR ||
        n->kind == ND_REGION || n->kind == ND_PROVIDE ||
        n->kind == ND_DEFER || n->kind == ND_FOR || n->kind == ND_WHILE ||
        n->kind == ND_LOOP || n->kind == ND_MATCH) {
        return false;
    }
    if ((n->kind == ND_INDEX && (n->op == 0 || n->op == 4)) && ast->nodes[n->a].kind == ND_IDENT) {
        if (*hot_vec == 0) *hot_vec = ast->nodes[n->a].sym;
    }
    if (!cg_is_leaf_loop_body(ast, n->a, hot_vec)) return false;
    if (!cg_is_leaf_loop_body(ast, n->b, hot_vec)) return false;
    if (!cg_is_leaf_loop_body(ast, n->c, hot_vec)) return false;
    for (uint32_t i = 0; i < n->kids_len; i++) {
        if (!cg_is_leaf_loop_body(ast, ast->kids[n->kids_off + i], hot_vec)) return false;
    }
    return true;
}

static bool cg_sym_mutated_in(const Ast *ast, uint32_t nd, uint32_t sym) {
    if (!nd || !sym) return false;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_LET && n->sym == sym) return true;
    if (n->kind == ND_ASSIGN) {
        const Node *lhs = &ast->nodes[n->a];
        if (lhs->kind == ND_IDENT && lhs->sym == sym) return true;
        if (lhs->kind == ND_FIELD_GET && ast->nodes[lhs->a].kind == ND_IDENT &&
            ast->nodes[lhs->a].sym == sym) return true;
    }
    if (cg_sym_mutated_in(ast, n->a, sym) || cg_sym_mutated_in(ast, n->b, sym) ||
        cg_sym_mutated_in(ast, n->c, sym)) return true;
    for (uint32_t i = 0; i < n->kids_len; i++) {
        if (cg_sym_mutated_in(ast, ast->kids[n->kids_off + i], sym)) return true;
    }
    return false;
}

static void cg_emit_epilogue(Cg *cg) {
    CodeBuf *cb = &cg->code;
    for (uint32_t k = 0; k < cg->ra_count; k++) {
        x_load64(cb, cg->ra_regs[k], RBP, cg->ra_save_offs[k]);
    }
    x_mov_rr(cb, RSP, RBP);
    x_pop(cb, RBP);
    x_ret(cb);
}

static CgStruct *cg_find_struct(Cg *cg, uint32_t name) {
    if (!name) return NULL;
    for (uint32_t i = 0; i < cg->struct_count; i++) {
        if (cg->structs[i].name == name) return &cg->structs[i];
    }
    const char *s = strpool_get(cg->ast->sp, name);
    const char *lt = s ? strchr(s, '<') : NULL;
    if (lt && lt > s) {
        size_t blen = (size_t)(lt - s);
        for (uint32_t i = 0; i < cg->struct_count; i++) {
            const char *sn = strpool_get(cg->ast->sp, cg->structs[i].name);
            if (sn && strlen(sn) == blen && memcmp(sn, s, blen) == 0) return &cg->structs[i];
        }
    }
    return NULL;
}

static int cg_find_field_offset(Cg *cg, uint32_t ty_hint, uint32_t field_sym, uint32_t line) {
    if (ty_hint != 0) {
        CgStruct *st = cg_find_struct(cg, ty_hint);
        if (st) {
            for (uint32_t f = 0; f < st->field_count; f++) {
                if (st->fields[f] == field_sym) return (int)(f * 8);
            }
            if (cg->diag) {
                char msg[256];
                snprintf(msg, sizeof(msg), "struct '%s' has no field '%s'",
                         strpool_get(cg->ast->sp, ty_hint), strpool_get(cg->ast->sp, field_sym));
                diag_error(cg->diag, cg->ast->filename, line, "unknown_field", msg);
            }
            return -1;
        }
    }
    int found_off = -1;
    uint32_t first_st = 0;
    for (uint32_t i = 0; i < cg->struct_count; i++) {
        for (uint32_t f = 0; f < cg->structs[i].field_count; f++) {
            if (cg->structs[i].fields[f] == field_sym) {
                int off = (int)(f * 8);
                if (found_off < 0) {
                    found_off = off;
                    first_st = cg->structs[i].name;
                } else if (off != found_off) {
                    if (cg->diag) {
                        char msg[256];
                        snprintf(msg, sizeof(msg),
                                 "ambiguous field '.%s' on untyped receiver (offset %d on '%s' vs %d on '%s'); add a type annotation",
                                 strpool_get(cg->ast->sp, field_sym), found_off,
                                 strpool_get(cg->ast->sp, first_st), off,
                                 strpool_get(cg->ast->sp, cg->structs[i].name));
                        diag_error(cg->diag, cg->ast->filename, line, "ambiguous_field", msg);
                    }
                    return -1;
                }
            }
        }
    }
    return found_off;
}

static uint32_t cg_infer_expr_ty(Cg *cg, uint32_t nd) {
    if (!nd) return 0;
    Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_IDENT) {
        uint32_t ty = 0;
        cg_find_local(cg, n->sym, &ty);
        return ty;
    }
    if (n->kind == ND_STRUCT_LIT) return n->sym;
    if (n->kind == ND_CALL && n->sym) {
        // Look up function return type via fn_ht (if built) or linear scan
        for (uint32_t i = 0; i < cg->fn_count; i++) {
            if (cg->fns[i].name == n->sym) return cg->ast->nodes[cg->fns[i].node].sym2;
        }
    }
    if (n->kind == ND_FIELD_GET) {
        uint32_t base_ty = cg_infer_expr_ty(cg, n->a);
        if (base_ty != 0) {
            CgStruct *st = cg_find_struct(cg, base_ty);
            if (st) {
                for (uint32_t f = 0; f < st->field_count; f++) {
                    if (st->fields[f] == n->sym) return st->field_tys[f];
                }
            }
        }
    }
    return 0;
}

static CgVariant *cg_find_variant_in(Cg *cg, uint32_t enum_sym, uint32_t sym) {
    for (uint32_t i = 0; i < cg->var_count; i++) {
        if ((!enum_sym || cg->variants[i].enum_sym == enum_sym) &&
            cg->variants[i].variant_sym == sym) {
            return &cg->variants[i];
        }
    }
    return NULL;
}

static CgVariant *cg_find_variant(Cg *cg, uint32_t sym) {
    return cg_find_variant_in(cg, 0, sym);
}

static int cg_find_srv_slot(Cg *cg, uint32_t srv_sym, uint32_t meth_sym) {
    for (uint32_t i = 0; i < cg->srv_slot_count; i++) {
        if (cg->srv_slots[i].srv_sym == srv_sym && cg->srv_slots[i].meth_sym == meth_sym) {
            return (int)cg->srv_slots[i].slot;
        }
    }
    return -1;
}

static void cg_fn_ht_build(Cg *cg) {
    uint32_t nb = 64;
    while (nb < cg->fn_count * 2 + 16) nb *= 2;
    free(cg->fn_ht);
    cg->fn_ht = (uint32_t *)calloc(nb, sizeof(uint32_t));
    cg->fn_ht_mask = nb - 1;
    for (uint32_t i = 0; i < cg->fn_count; i++) {
        uint32_t idx = (cg->fns[i].name * 2654435761U) & cg->fn_ht_mask;
        while (cg->fn_ht[idx]) idx = (idx + 1) & cg->fn_ht_mask;
        cg->fn_ht[idx] = i + 1;
    }
}

static CgFn *cg_find_fn(Cg *cg, uint32_t sym) {
    if (!cg->fn_ht) return NULL;
    uint32_t idx = (sym * 2654435761U) & cg->fn_ht_mask;
    while (cg->fn_ht[idx]) {
        uint32_t id = cg->fn_ht[idx] - 1;
        if (cg->fns[id].name == sym) return &cg->fns[id];
        idx = (idx + 1) & cg->fn_ht_mask;
    }
    return NULL;
}

#define ARENA_RESERVE (64LL << 30) // addresses reserved at a time; only touched pages use memory
#define ARENA_COMMIT  (1 << 20)    // pages become usable in steps of this size

// Rounds rsi up to a multiple of ARENA_COMMIT.
static void emit_round_commit(CodeBuf *cb) {
    x_add_ri(cb, RSI, ARENA_COMMIT - 1);
    emit4(cb, 0x48, 0x81, 0xE6, 0x00); emit3(cb, 0x00, 0xF0, 0xFF); // and rsi, -ARENA_COMMIT
}

// Emit the position-independent bump allocator `rt_alloc(rdi = size) -> rax`.
// It reserves one large address range and makes pages usable in steps, so the newest buffer can grow
// without moving. Every major system offers these two steps (`VirtualAlloc` on Windows).
static void emit_rt_alloc(Cg *cg, int32_t ptr_off, int32_t end_off, int32_t res_off) {
    CodeBuf *cb = &cg->code;
    uint32_t start = cb->len;
    uint32_t oom[4];
    // Guard against negative or overflow-prone sizes (unsigned >= 0x7FFFFFFFFFFFF000 -> OOM trap 105)
    x_mov_ri64(cb, RDX, 0x7FFFFFFFFFFFF000LL);
    x_cmp_rr(cb, RDI, RDX);
    oom[0] = x_jcc_placeholder(cb, 0x83); // jae oom_trap
    // Align size up to 8 bytes: rdi = (rdi + 7) & ~7
    x_add_ri(cb, RDI, 7);
    emit4(cb, 0x48, 0x83, 0xE7, 0xF8); // and rdi, -8
    x_load64(cb, RAX, R15, ptr_off);
    x_mov_rr(cb, RDX, RAX);
    x_add_rr(cb, RDX, RDI); // cannot wrap: size < 2^63 and addresses < 2^47
    x_load64(cb, RCX, R15, end_off);
    x_cmp_rr(cb, RDX, RCX);
    uint32_t j_slow = x_jcc_placeholder(cb, 0x87); // ja slow_path
    x_store64(cb, R15, ptr_off, RDX);
    x_ret(cb);

    x_patch_rel32(cb, j_slow, cb->len);
    x_push(cb, RDI); // save requested size
    x_load64(cb, RCX, R15, res_off);
    x_cmp_rr(cb, RDX, RCX); // rdx = wanted end; before the first reservation, rcx is 0
    uint32_t j_reserve = x_jcc_placeholder(cb, 0x87);

    // Commit: mprotect(end, round(wanted - end), PROT_READ | PROT_WRITE), then retry
    x_load64(cb, RDI, R15, end_off);
    x_mov_rr(cb, RSI, RDX);
    x_sub_rr(cb, RSI, RDI);
    emit_round_commit(cb);
    x_push(cb, RSI);
    x_mov_ri64(cb, RDX, 3);
    x_mov_ri64(cb, RAX, 10); // SYS_mprotect
    x_syscall(cb);
    x_pop_reg(cb, RSI);
    x_test_rr(cb, RAX, RAX);
    oom[1] = x_jcc_placeholder(cb, 0x85);
    x_load64(cb, RAX, R15, end_off);
    x_add_rr(cb, RAX, RSI);
    x_store64(cb, R15, end_off, RAX);
    x_pop_reg(cb, RDI);
    x_patch_rel32(cb, x_jmp_placeholder(cb), start);

    // Reserve: mmap(NULL, max(ARENA_RESERVE, needed), PROT_NONE, PRIVATE | ANONYMOUS | NORESERVE).
    // If that fails (for example under `ulimit -v`), try again with only the needed size.
    x_patch_rel32(cb, j_reserve, cb->len);
    x_mov_rr(cb, RSI, RDI);
    x_add_ri(cb, RSI, 16); // chunk header
    emit_round_commit(cb);
    x_push(cb, RSI); // needed size
    x_mov_ri64(cb, RCX, ARENA_RESERVE);
    x_cmp_rr(cb, RSI, RCX);
    uint32_t j_large = x_jcc_placeholder(cb, 0x87);
    x_mov_rr(cb, RSI, RCX);
    x_patch_rel32(cb, j_large, cb->len);
    uint32_t l_map = cb->len;
    x_push(cb, RSI);
    x_mov_ri64(cb, RAX, 9); // SYS_mmap
    x_mov_ri64(cb, RDI, 0);
    x_mov_ri64(cb, RDX, 0);
    x_mov_ri64(cb, R10, 0x4022);
    x_mov_ri64(cb, R8, -1);
    x_mov_ri64(cb, R9, 0);
    x_syscall(cb);
    x_pop_reg(cb, RSI);
    x_pop_reg(cb, RCX);
    x_mov_ri64(cb, RDX, -4095);
    x_cmp_rr(cb, RAX, RDX);
    uint32_t j_mapped = x_jcc_placeholder(cb, 0x82);
    x_cmp_rr(cb, RSI, RCX);
    oom[2] = x_jcc_placeholder(cb, 0x84);
    x_mov_rr(cb, RSI, RCX);
    x_push(cb, RCX);
    x_patch_rel32(cb, x_jmp_placeholder(cb), l_map);

    x_patch_rel32(cb, j_mapped, cb->len);
    x_push(cb, RAX);
    x_push(cb, RSI);
    if (ptr_off == BSS_DS_PTR) {
        // Keep small data stacks small: a transparent huge page would use 2 MiB at once
        x_mov_rr(cb, RDI, RAX);
        x_mov_ri64(cb, RDX, 15); // MADV_NOHUGEPAGE
        x_mov_ri64(cb, RAX, 28); // SYS_madvise
        x_syscall(cb);
        emit4(cb, 0x48, 0x8B, 0x44, 0x24); emit1(cb, 8); // mov rax, [rsp + 8]
    }
    x_mov_rr(cb, RDI, RAX);
    x_mov_ri64(cb, RSI, ARENA_COMMIT);
    x_mov_ri64(cb, RDX, 3);
    x_mov_ri64(cb, RAX, 10); // SYS_mprotect
    x_syscall(cb);
    x_pop_reg(cb, RSI);
    x_pop_reg(cb, R8); // r8 = chunk base
    x_test_rr(cb, RAX, RAX);
    oom[3] = x_jcc_placeholder(cb, 0x85);
    // Chunk header: [0] = next chunk, [8] = chunk size. Push it onto the shared lock-free list, which
    // the JIT walks to unmap everything.
    x_store64(cb, R8, 8, RSI);
    x_load64(cb, R9, R15, BSS_SHARED);
    x_load64(cb, RAX, R9, BSS_CHUNK_LIST);
    uint32_t cas_lbl = cb->len;
    x_store64(cb, R8, 0, RAX);
    emit4(cb, 0xF0, 0x4D, 0x0F, 0xB1); // lock cmpxchg [r9 + BSS_CHUNK_LIST], r8
    emit2(cb, 0x41, (uint8_t)BSS_CHUNK_LIST);
    x_patch_rel32(cb, x_jcc_placeholder(cb, 0x85), cas_lbl);
    x_add_rr(cb, RSI, R8);
    x_store64(cb, R15, res_off, RSI);
    x_mov_rr(cb, RAX, R8);
    x_add_ri(cb, RAX, ARENA_COMMIT);
    x_store64(cb, R15, end_off, RAX);
    x_add_ri(cb, R8, 16);
    x_store64(cb, R15, ptr_off, R8);
    if (ptr_off == BSS_DS_PTR) x_store64(cb, R15, BSS_DS_BASE, R8);
    x_pop_reg(cb, RDI);
    x_patch_rel32(cb, x_jmp_placeholder(cb), start);

    for (int i = 0; i < 4; i++) x_patch_rel32(cb, oom[i], cb->len);
    emit1(cb, 0xBF); emit_u32(cb, 105); // mov edi, 105 (OOM / invalid alloc)
    emit1(cb, 0xB8); emit_u32(cb, 231); // mov eax, 231 (SYS_exit_group)
    emit2(cb, 0x0F, 0x05);              // syscall
}

// Resets the data stack to the mark in rcx. If the stack has since moved to a newer range, everything
// in that range is newer than the mark, so the reset goes to the start of the range instead.
static void emit_ds_reset(CodeBuf *cb) {
    emit4(cb, 0x49, 0x3B, 0x4F, BSS_DS_BASE); // cmp rcx, [r15 + BSS_DS_BASE]
    uint32_t j_below = x_jcc_placeholder(cb, 0x82);
    emit4(cb, 0x49, 0x3B, 0x4F, BSS_DS_END); // cmp rcx, [r15 + BSS_DS_END]
    uint32_t j_inside = x_jcc_placeholder(cb, 0x86);
    x_patch_rel32(cb, j_below, cb->len);
    x_load64(cb, RCX, R15, BSS_DS_BASE);
    x_patch_rel32(cb, j_inside, cb->len);
    x_store64(cb, R15, BSS_DS_PTR, RCX);
}

static void cg_expr(Cg *cg, uint32_t nd);
static void cg_stmt(Cg *cg, uint32_t nd);

static bool cg_is_builtin_name(const char *name) {
    return strcmp(name, "#same") == 0 || strcmp(name, "load8") == 0 || strcmp(name, "store8") == 0 ||
           strcmp(name, "load16") == 0 || strcmp(name, "store16") == 0 ||
           strcmp(name, "load32") == 0 || strcmp(name, "store32") == 0 || strcmp(name, "load64") == 0 ||
           strcmp(name, "store64") == 0 || strcmp(name, "alloc") == 0 || strcmp(name, "ds_alloc") == 0 ||
           strcmp(name, "ds_mark") == 0 || strcmp(name, "ds_reset") == 0 || strcmp(name, "bss_get") == 0 ||
           strcmp(name, "bss_set") == 0 || strcmp(name, "argc") == 0 || strcmp(name, "argv") == 0 ||
           strncmp(name, "syscall", 7) == 0 || strcmp(name, "gpu_dispatch") == 0 ||
           strcmp(name, "gpu_device_name") == 0 || strcmp(name, "compile_spirv") == 0 ||
           strcmp(name, "cpu_dispatch") == 0 || strcmp(name, "assert") == 0 ||
           strcmp(name, "assert_eq") == 0 || strcmp(name, "to_f64") == 0 ||
           strcmp(name, "to_i64") == 0 || strcmp(name, "sqrt") == 0 ||
           strcmp(name, "f64_bits") == 0 || strcmp(name, "bits_to_f64") == 0 ||
           strcmp(name, "vec_add4") == 0 ||
           strcmp(name, "popcnt64") == 0 || strcmp(name, "clz64") == 0 || strcmp(name, "ctz64") == 0 ||
           strcmp(name, "load_f32") == 0 || strcmp(name, "store_f32") == 0 || strcmp(name, "fma_f64") == 0 ||
           strcmp(name, "simd_f64_sum") == 0 || strcmp(name, "simd_f64_axpy") == 0 ||
           strcmp(name, "simd_f32_dot") == 0 || strcmp(name, "simd_f32_axpy") == 0 ||
           strcmp(name, "simd_f32_sum") == 0;
}

static void cg_magic_s64(int64_t d, int64_t *out_m, int *out_s) {
    uint64_t ad = (uint64_t)d;
    uint64_t t = (1ULL << 63);
    uint64_t anc = t - 1ULL - (t % ad);
    int p = 63;
    uint64_t q1 = t / anc;
    uint64_t r1 = t - q1 * anc;
    uint64_t q2 = t / ad;
    uint64_t r2 = t - q2 * ad;
    uint64_t delta;
    do {
        p++;
        q1 <<= 1; r1 <<= 1;
        if (r1 >= anc) { q1++; r1 -= anc; }
        q2 <<= 1; r2 <<= 1;
        if (r2 >= ad) { q2++; r2 -= ad; }
        delta = ad - r2;
    } while (q1 < delta || (q1 == delta && r1 == 0));
    *out_m = (int64_t)(q2 + 1ULL);
    *out_s = p - 64;
}

static bool cg_eval_const_cg(Cg *cg, uint32_t nd, int depth, int64_t *out) {
    if (!nd || depth >= 30) return false;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_BOOL) { *out = n->ival; return true; }
    if (n->kind == ND_IDENT && cg->inl_const_count > cg->inl_const_base) {
        for (int i = (int)cg->inl_const_count - 1; i >= (int)cg->inl_const_base; i--) {
            if (cg->inl_const_syms[i] == n->sym) {
                bool shadowed = false;
                uint32_t seen_cnt = 0;
                for (uint32_t li = cg->loc_base; li < cg->local_count; li++) {
                    if (cg->locals[li].sym == n->sym) seen_cnt++;
                }
                if (seen_cnt > 1) shadowed = true;
                if (!shadowed) { *out = cg->inl_const_vals[i]; return true; }
            }
        }
    }
    if (n->kind == ND_CALL && cg->can_inline && n->op == 0 && n->kids_len == 0 && n->sym) {
        CgFn *fn = cg_find_fn(cg, n->sym);
        if (fn && fn->const_ok) { *out = fn->const_val; return true; }
        return false;
    }
    if (n->kind == ND_UNOP) {
        if (n->flags & 1) return false;
        int64_t a;
        if (!cg_eval_const_cg(cg, n->a, depth + 1, &a)) return false;
        if (n->op == TOK_MINUS) { *out = (int64_t)(-(uint64_t)a); return true; }
        if (n->op == TOK_BANG) { *out = !a; return true; }
        return false;
    }
    if (n->kind == ND_BINOP) {
        if (n->flags & 1) return false;
        int64_t a, b;
        if (!cg_eval_const_cg(cg, n->a, depth + 1, &a) || !cg_eval_const_cg(cg, n->b, depth + 1, &b)) return false;
        switch (n->op) {
        case TOK_PLUS:    *out = (int64_t)((uint64_t)a + (uint64_t)b); return true;
        case TOK_MINUS:   *out = (int64_t)((uint64_t)a - (uint64_t)b); return true;
        case TOK_STAR:    *out = (int64_t)((uint64_t)a * (uint64_t)b); return true;
        case TOK_SLASH:   if (b == 0 || (a == INT64_MIN && b == -1)) return false; *out = a / b; return true;
        case TOK_PERCENT: if (b == 0 || (a == INT64_MIN && b == -1)) return false; *out = a % b; return true;
        case TOK_AMP:     *out = a & b; return true;
        case TOK_PIPE:    *out = a | b; return true;
        case TOK_CARET:   *out = a ^ b; return true;
        case TOK_SHL:     if (b < 0 || b >= 64) return false; *out = (int64_t)((uint64_t)a << b); return true;
        case TOK_SHR:     if (b < 0 || b >= 64) return false; *out = (int64_t)((uint64_t)a >> b); return true;
        case TOK_EQEQ:    *out = (a == b); return true;
        case TOK_NEQ:     *out = (a != b); return true;
        case TOK_LT:      *out = (a < b); return true;
        case TOK_LE:      *out = (a <= b); return true;
        case TOK_GT:      *out = (a > b); return true;
        case TOK_GE:      *out = (a >= b); return true;
        default: return false;
        }
    }
    return false;
}

static int cg_log2_pow2(int64_t v) {
    if (v <= 1 || (v & (v - 1)) != 0) return 0;
    int k = 0;
    uint64_t x = (uint64_t)v;
    while (x > 1) { x >>= 1; k++; }
    return k;
}

static bool cg_is_simple(Cg *cg, uint32_t nd) {
    if (!nd) return true;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_FLOAT || n->kind == ND_BOOL) return true;
    if (n->kind == ND_IDENT) return cg_find_local(cg, n->sym, NULL) != 0;
    if (cg->opt_level >= 2 && (n->kind == ND_BINOP || n->kind == ND_UNOP || n->kind == ND_CALL)) {
        int64_t tmp;
        if (cg_eval_const_cg(cg, nd, 0, &tmp)) return true;
    }
    return false;
}

static bool cg_emit_simple_to(Cg *cg, uint32_t nd, int dst) {
    CodeBuf *cb = &cg->code;
    if (!nd) { x_mov_ri64(cb, dst, 0); return true; }
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_FLOAT || n->kind == ND_BOOL) { x_mov_ri64(cb, dst, n->ival); return true; }
    if (n->kind == ND_IDENT) {
        int32_t off = cg_find_local(cg, n->sym, NULL);
        if (off != 0) { cg_load_loc(cb, dst, off); return true; }
        return false;
    }
    if (cg->opt_level >= 2 && (n->kind == ND_BINOP || n->kind == ND_UNOP || n->kind == ND_CALL)) {
        int64_t val;
        if (cg_eval_const_cg(cg, nd, 0, &val)) { x_mov_ri64(cb, dst, val); return true; }
    }
    return false;
}

static int32_t cg_try_scaled8_loc(Cg *cg, uint32_t nd) {
    if (!nd) return 0;
    const Node *n = &cg->ast->nodes[nd];
    if (n->kind != ND_BINOP) return 0;
    int64_t c;
    if (n->op == TOK_STAR) {
        if (cg->ast->nodes[n->a].kind == ND_IDENT && cg_eval_const_cg(cg, n->b, 0, &c) && c == 8)
            return cg_find_local(cg, cg->ast->nodes[n->a].sym, NULL);
        if (cg->ast->nodes[n->b].kind == ND_IDENT && cg_eval_const_cg(cg, n->a, 0, &c) && c == 8)
            return cg_find_local(cg, cg->ast->nodes[n->b].sym, NULL);
    } else if (n->op == TOK_SHL) {
        if (cg->ast->nodes[n->a].kind == ND_IDENT && cg_eval_const_cg(cg, n->b, 0, &c) && c == 3)
            return cg_find_local(cg, cg->ast->nodes[n->a].sym, NULL);
    }
    return 0;
}

static void cg_emit_cmp(Cg *cg, uint32_t lhs, uint32_t rhs) {
    CodeBuf *cb = &cg->code;
    if (cg->opt_level >= 2) {
        int64_t imm;
        if (cg_eval_const_cg(cg, rhs, 0, &imm) && x_is_i32(imm)) {
            if (cg->ast->nodes[lhs].kind == ND_IDENT) {
                int32_t loff = cg_find_local(cg, cg->ast->nodes[lhs].sym, NULL);
                if (loff > 0) {
                    if (imm == 0) x_test_rr(cb, loff, loff);
                    else x_alu_ri(cb, 7, loff, (int32_t)imm);
                    return;
                }
            }
            cg_expr(cg, lhs);
            if (imm == 0) x_test_rr(cb, RAX, RAX);
            else x_alu_ri(cb, 7, RAX, (int32_t)imm);
            return;
        }
        if (cg->ast->nodes[rhs].kind == ND_IDENT) {
            int32_t roff = cg_find_local(cg, cg->ast->nodes[rhs].sym, NULL);
            if (roff > 0) {
                if (cg->ast->nodes[lhs].kind == ND_IDENT) {
                    int32_t loff = cg_find_local(cg, cg->ast->nodes[lhs].sym, NULL);
                    if (loff > 0) {
                        x_cmp_rr(cb, loff, roff);
                        return;
                    }
                }
                cg_expr(cg, lhs);
                x_cmp_rr(cb, RAX, roff);
                return;
            }
        }
        if (cg_is_simple(cg, rhs)) {
            cg_expr(cg, lhs);
            cg_emit_simple_to(cg, rhs, RCX);
            x_cmp_rr(cb, RAX, RCX);
            return;
        }
    }
    cg_expr(cg, lhs); x_push_rax(cb);
    cg_expr(cg, rhs); x_mov_rr(cb, RCX, RAX); x_pop_reg(cb, RAX);
    x_cmp_rr(cb, RAX, RCX);
}

static uint32_t cg_jcc_false(Cg *cg, uint32_t cond) {
    CodeBuf *cb = &cg->code;
    if (cg->opt_level >= 2 && cond) {
        const Node *n = &cg->ast->nodes[cond];
        if (n->kind == ND_UNOP && n->op == TOK_BANG) {
            cg_expr(cg, n->a);
            x_test_rr(cb, RAX, RAX);
            return x_jcc_placeholder(cb, 0x85);
        }
        if (n->kind == ND_BINOP && !(n->flags & 1)) {
            uint8_t inv = 0;
            switch (n->op) {
            case TOK_EQEQ: inv = 0x85; break;
            case TOK_NEQ:  inv = 0x84; break;
            case TOK_LT:   inv = 0x8D; break;
            case TOK_LE:   inv = 0x8F; break;
            case TOK_GT:   inv = 0x8E; break;
            case TOK_GE:   inv = 0x8C; break;
            default: break;
            }
            if (inv) {
                cg_emit_cmp(cg, n->a, n->b);
                return x_jcc_placeholder(cb, inv);
            }
        }
    }
    cg_expr(cg, cond);
    x_test_rr(cb, RAX, RAX);
    return x_jcc_placeholder(cb, 0x84);
}

static bool cg_inline_expr_ok(const Ast *ast, uint32_t nd, uint32_t self_sym, int *budget, bool allow_calls) {
    if (!nd) return true;
    if (--(*budget) < 0) return false;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_BOOL || n->kind == ND_STR || n->kind == ND_IDENT) return true;
    if (n->kind == ND_UNOP || n->kind == ND_MOVE || n->kind == ND_FIELD_GET)
        return cg_inline_expr_ok(ast, n->a, self_sym, budget, allow_calls);
    if (n->kind == ND_BINOP || n->kind == ND_INDEX)
        return cg_inline_expr_ok(ast, n->a, self_sym, budget, allow_calls) &&
               cg_inline_expr_ok(ast, n->b, self_sym, budget, allow_calls);
    if (n->kind == ND_IF && n->c != 0) {
        const Node *tb = &ast->nodes[n->b];
        const Node *eb = &ast->nodes[n->c];
        if (tb->kind == ND_BLOCK && tb->kids_len == 1 && eb->kind == ND_BLOCK && eb->kids_len == 1) {
            const Node *ts = &ast->nodes[ast->kids[tb->kids_off]];
            const Node *es = &ast->nodes[ast->kids[eb->kids_off]];
            if (ts->kind == ND_EXPR_STMT && es->kind == ND_EXPR_STMT) {
                return cg_inline_expr_ok(ast, n->a, self_sym, budget, allow_calls) &&
                       cg_inline_expr_ok(ast, ts->a, self_sym, budget, allow_calls) &&
                       cg_inline_expr_ok(ast, es->a, self_sym, budget, allow_calls);
            }
        }
        return false;
    }
    if (n->kind == ND_CALL) {
        if (!allow_calls) return false;
        if ((n->op == 0 || n->op == 2) && n->sym == self_sym) return false;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            if (!cg_inline_expr_ok(ast, ast->kids[n->kids_off + i], self_sym, budget, allow_calls)) return false;
        }
        return true;
    }
    return false;
}

static void cg_analyze_fns(Cg *cg) {
    if (!cg->can_inline) return;
    const Ast *ast = cg->ast;
    for (int round = 0; round < 3; round++) {
        bool changed = false;
        for (uint32_t i = 0; i < cg->fn_count; i++) {
            if (cg->fns[i].const_ok) continue;
            const Node *fn = &ast->nodes[cg->fns[i].node];
            if (cg_is_builtin_name(strpool_get(ast->sp, fn->sym))) continue;
            if (fn->kids_len == 0 && fn->b == 0 && fn->c == 0 && fn->ival == 0 && fn->a) {
                const Node *body = &ast->nodes[fn->a];
                uint32_t expr = 0;
                if (body->kind == ND_BLOCK && body->kids_len == 1) {
                    const Node *st = &ast->nodes[ast->kids[body->kids_off]];
                    if (st->kind == ND_RETURN || st->kind == ND_EXPR_STMT) expr = st->a;
                }
                int64_t val = 0;
                if (expr && cg_eval_const_cg(cg, expr, 0, &val)) {
                    cg->fns[i].const_ok = true;
                    cg->fns[i].const_val = val;
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
    for (uint32_t i = 0; i < cg->fn_count; i++) {
        if (cg->fns[i].const_ok) continue;
        const Node *fn = &ast->nodes[cg->fns[i].node];
        if (cg_is_builtin_name(strpool_get(ast->sp, fn->sym))) continue;
        if (fn->kids_len <= 4 && fn->b == 0 && fn->c == 0 && fn->ival == 0 && fn->a) {
            const Node *body = &ast->nodes[fn->a];
            if (body->kind == ND_BLOCK && body->kids_len >= 1 && body->kids_len <= 6) {
                bool allow_calls = (body->kids_len <= 2);
                int budget = 24;
                bool ok = true;
                for (uint32_t s = 0; s + 1 < body->kids_len; s++) {
                    const Node *st = &ast->nodes[ast->kids[body->kids_off + s]];
                    if (st->kind == ND_EXPR_STMT || st->kind == ND_LET) {
                        if (!cg_inline_expr_ok(ast, st->a, fn->sym, &budget, allow_calls)) { ok = false; break; }
                    } else if (st->kind == ND_ASSIGN && ast->nodes[st->a].kind == ND_IDENT) {
                        if (!cg_inline_expr_ok(ast, st->b, fn->sym, &budget, allow_calls)) { ok = false; break; }
                    } else {
                        ok = false; break;
                    }
                }
                if (ok) {
                    const Node *last = &ast->nodes[ast->kids[body->kids_off + body->kids_len - 1]];
                    if (last->kind != ND_RETURN || !cg_inline_expr_ok(ast, last->a, fn->sym, &budget, allow_calls)) ok = false;
                }
                cg->fns[i].inline_ok = ok;
            }
        }
    }
}

// Is a name of the function `fnd` already in use, or used twice in it? What is known about a variable is kept by its name here,
// so such a function is called, not expanded. Stage 1 keeps it by register and expands these too.
static bool cg_names_clash(const Cg *cg, const Node *fnd, const uint32_t *more, uint32_t n_more) {
    const Ast *ast = cg->ast;
    const Node *body = &ast->nodes[fnd->a];
    uint32_t names[64], n = 0;
    for (uint32_t i = 0; i < fnd->kids_len + body->kids_len; i++) {
        const Node *x = &ast->nodes[i < fnd->kids_len ? ast->kids[fnd->kids_off + i] : ast->kids[body->kids_off + i - fnd->kids_len]];
        if (i >= fnd->kids_len && x->kind != ND_LET) continue;
        for (uint32_t j = 0; j < n; j++) if (names[j] == x->sym) return true;
        for (uint32_t j = 0; j < cg->local_count; j++) if (cg->locals[j].sym == x->sym) return true;
        for (uint32_t j = 0; j < n_more; j++) if (more[j] == x->sym) return true;
        if (n == 64) return true;
        names[n++] = x->sym;
    }
    return false;
}

static bool cg_try_inline(Cg *cg, const Node *n) {
    if (!cg->can_inline || (n->op != 0 && n->op != 2) || !n->sym) return false;
    CgFn *fn = cg_find_fn(cg, n->sym);
    if (!fn) return false;
    uint32_t st_i = (n->op == 2) ? 1 : 0;
    uint32_t na = (n->kids_len > st_i) ? (n->kids_len - st_i) : 0;
    const Node *fnd = &cg->ast->nodes[fn->node];
    if (na != fnd->kids_len) return false;
    if (fn->const_ok) {
        x_mov_ri64(&cg->code, RAX, fn->const_val);
        return true;
    }
    if (!fn->inline_ok || cg->inline_depth >= 3 || cg->local_count + na >= 500 || cg_names_clash(cg, fnd, NULL, 0)) return false;
    uint32_t saved_l = cg->local_count;
    uint32_t saved_sp = cg->cur_slots;
    int32_t arg_offs[4] = {0, 0, 0, 0};
    const Node *body = &cg->ast->nodes[fnd->a];
    bool has_mut = false;
    for (uint32_t s = 0; s + 1 < body->kids_len; s++) {
        if (cg->ast->nodes[cg->ast->kids[body->kids_off + s]].kind == ND_ASSIGN) { has_mut = true; break; }
    }
    uint32_t prev_ic = cg->inl_const_count;
    bool arg_is_const[4] = {false, false, false, false};
    int64_t arg_cvals[4] = {0, 0, 0, 0};
    for (uint32_t i = 0; i < na; i++) {
        uint32_t arg = cg->ast->kids[n->kids_off + st_i + i];
        int32_t cur_off = 0;
        bool can_alias = false;
        if (!has_mut && i < 4 && cg_eval_const_cg(cg, arg, 0, &arg_cvals[i])) {
            arg_is_const[i] = true;
        }
        if (!has_mut && cg->ast->nodes[arg].kind == ND_IDENT) {
            int32_t coff = cg_find_local(cg, cg->ast->nodes[arg].sym, NULL);
            if (coff != 0) {
                bool rest_simple = true;
                for (uint32_t j = i + 1; j < na; j++) {
                    if (!cg_is_simple(cg, cg->ast->kids[n->kids_off + st_i + j])) { rest_simple = false; break; }
                }
                if (rest_simple) { can_alias = true; cur_off = coff; }
            }
        }
        if (!can_alias) {
            cg_expr(cg, arg);
            const Node *pnd = &cg->ast->nodes[cg->ast->kids[fnd->kids_off + i]];
            cur_off = cg_alloc_local(cg, 0, pnd->sym2);
            x_store64(&cg->code, RBP, cur_off, RAX);
        }
        arg_offs[i] = cur_off;
    }
    uint32_t pbase = cg->local_count;
    for (uint32_t i = 0; i < na; i++) {
        const Node *pnd = &cg->ast->nodes[cg->ast->kids[fnd->kids_off + i]];
        if (cg->local_count < 512) {
            cg->locals[cg->local_count++] = (CgLocal){ pnd->sym, arg_offs[i], pnd->sym2 };
        }
        if (i < 4 && arg_is_const[i] && cg->inl_const_count < 8) {
            cg->inl_const_syms[cg->inl_const_count] = pnd->sym;
            cg->inl_const_vals[cg->inl_const_count] = arg_cvals[i];
            cg->inl_const_count++;
        }
    }
    uint32_t prev_base = cg->loc_base;
    uint32_t prev_ib = cg->inl_const_base;
    cg->loc_base = pbase;
    cg->inl_const_base = prev_ic;
    cg->inline_depth++;
    for (uint32_t s = 0; s + 1 < body->kids_len; s++) {
        cg_stmt(cg, cg->ast->kids[body->kids_off + s]);
    }
    cg_expr(cg, cg->ast->nodes[cg->ast->kids[body->kids_off + body->kids_len - 1]].a);
    cg->inline_depth--;
    cg->inl_const_base = prev_ib;
    cg->inl_const_count = prev_ic;
    cg->loc_base = prev_base;
    cg->local_count = saved_l;
    cg->cur_slots = saved_sp;
    return true;
}

// Emit runtime construction of a homoiconic CodeNode (40 bytes: kind, val, a, b, c)
static void cg_emit_code_node(Cg *cg, uint32_t nd) {
    CodeBuf *cb = &cg->code;
    Node *n = &cg->ast->nodes[nd];

    // Splice ~expr: evaluate expr directly to get runtime CodeNode*!
    if (n->kind == ND_SPLICE) {
        cg_expr(cg, n->a);
        return;
    }

    int64_t kind = CK_INT, val = 0;
    uint32_t ca = 0, cb_nd = 0, cc = 0;

    if (n->kind == ND_INT || n->kind == ND_BOOL) {
        kind = CK_INT;
        val = n->ival;
    } else if (n->kind == ND_IDENT) {
        const char *s = strpool_get(cg->ast->sp, n->sym);
        if (strcmp(s, "gid") == 0 || strcmp(s, "i") == 0) {
            kind = CK_GID;
        } else {
            // Check if quoting a known kernel function by name `'my_kernel`!
            CgFn *kf = cg_find_fn(cg, n->sym);
            if (kf && cg->ast->nodes[kf->node].a) {
                uint32_t body = cg->ast->nodes[kf->node].a;
                if (cg->ast->nodes[body].kind == ND_BLOCK && cg->ast->nodes[body].kids_len > 0) {
                    uint32_t last = cg->ast->kids[cg->ast->nodes[body].kids_off + cg->ast->nodes[body].kids_len - 1];
                    if (cg->ast->nodes[last].kind == ND_EXPR_STMT || cg->ast->nodes[last].kind == ND_RETURN) {
                        cg_emit_code_node(cg, cg->ast->nodes[last].a);
                        return;
                    }
                }
                cg_emit_code_node(cg, body);
                return;
            }
            // Otherwise evaluate local int variable as constant CK_INT!
            cg_expr(cg, nd);
            x_push_rax(cb); // val
            x_mov_ri64(cb, RDI, 40);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
            x_mov_ri64(cb, RCX, CK_INT);
            x_store64(cb, RAX, 0, RCX);
            x_pop_reg(cb, RCX);
            x_store64(cb, RAX, 8, RCX);
            x_mov_ri64(cb, RCX, 0);
            x_store64(cb, RAX, 16, RCX);
            x_store64(cb, RAX, 24, RCX);
            x_store64(cb, RAX, 32, RCX);
            return;
        }
    } else if (n->kind == ND_CALL && n->sym &&
               strcmp(strpool_get(cg->ast->sp, n->sym), "load") == 0 && n->kids_len == 2) {
        kind = CK_LOAD;
        uint32_t arg0 = cg->ast->kids[n->kids_off];
        val = (cg->ast->nodes[arg0].kind == ND_INT) ? cg->ast->nodes[arg0].ival : 0;
        ca = cg->ast->kids[n->kids_off + 1];
    } else if (n->kind == ND_BINOP) {
        ca = n->a;
        cb_nd = n->b;
        switch (n->op) {
        case TOK_PLUS:    kind = CK_ADD; break;
        case TOK_MINUS:   kind = CK_SUB; break;
        case TOK_STAR:    kind = CK_MUL; break;
        case TOK_SLASH:   kind = CK_DIV; break;
        case TOK_PERCENT: kind = CK_MOD; break;
        case TOK_AMP:     kind = CK_BITAND; break;
        case TOK_PIPE:    kind = CK_BITOR; break;
        case TOK_CARET:   kind = CK_BITXOR; break;
        case TOK_SHL:     kind = CK_SHL; break;
        case TOK_SHR:     kind = CK_SHR; break;
        case TOK_LT:      kind = CK_LT; break;
        case TOK_EQEQ:    kind = CK_EQ; break;
        default:          kind = CK_ADD; break;
        }
    } else if (n->kind == ND_IF) {
        kind = CK_IF;
        ca = n->a;
        cb_nd = n->b;
        cc = n->c;
    } else if (n->kind == ND_BLOCK && n->kids_len > 0) {
        uint32_t last = cg->ast->kids[n->kids_off + n->kids_len - 1];
        if (cg->ast->nodes[last].kind == ND_EXPR_STMT || cg->ast->nodes[last].kind == ND_RETURN) {
            cg_emit_code_node(cg, cg->ast->nodes[last].a);
            return;
        }
    }

    // Evaluate children a, b, c on stack
    if (ca) cg_emit_code_node(cg, ca); else x_mov_ri64(cb, RAX, 0);
    x_push_rax(cb);
    if (cb_nd) cg_emit_code_node(cg, cb_nd); else x_mov_ri64(cb, RAX, 0);
    x_push_rax(cb);
    if (cc) cg_emit_code_node(cg, cc); else x_mov_ri64(cb, RAX, 0);
    x_push_rax(cb);

    x_mov_ri64(cb, RDI, 40);
    uint32_t pos = x_call_placeholder(cb);
    cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
    x_mov_ri64(cb, RCX, kind); x_store64(cb, RAX, 0, RCX);
    x_mov_ri64(cb, RCX, val);  x_store64(cb, RAX, 8, RCX);
    x_pop_reg(cb, RCX);        x_store64(cb, RAX, 32, RCX); // c
    x_pop_reg(cb, RCX);        x_store64(cb, RAX, 24, RCX); // b
    x_pop_reg(cb, RCX);        x_store64(cb, RAX, 16, RCX); // a
}

// Helper: emit 16-byte stack-aligned call to C host function in RAX (preserves RSP via RBX)
static void x_call_c_aligned(CodeBuf *cb) {
    x_push(cb, RBX);
    x_mov_rr(cb, RBX, RSP);
    emit4(cb, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
    x_call_reg(cb, RAX);
    x_mov_rr(cb, RSP, RBX);
    x_pop(cb, RBX);
}

// Emit a single match pattern test; returns jump placeholder pos (0 for wildcard).
// When jump_on_match is false, jumps on mismatch; when true, jumps on match.
static uint32_t cg_emit_pat_test(Cg *cg, Node *pn, int32_t sc_off, uint32_t sym_str_eq, bool jump_on_match) {
    CodeBuf *cb = &cg->code;
    if (pn->op == 1) {
        x_load64(cb, RAX, RBP, sc_off);
        x_mov_ri64(cb, RCX, pn->ival);
        x_cmp_rr(cb, RAX, RCX);
        return x_jcc_placeholder(cb, jump_on_match ? 0x84 : 0x85);
    }
    if (pn->op == 2) {
        uint32_t sidx = cg_add_string(cg, pn->sym);
        x_lea_rip(cb, RDI, 0);
        cg_add_str_reloc(cg, cb->len - 4, sidx);
        x_load64(cb, RSI, RBP, sc_off);
        uint32_t cpos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, cpos, sym_str_eq);
        x_test_rr(cb, RAX, RAX);
        return x_jcc_placeholder(cb, jump_on_match ? 0x85 : 0x84);
    }
    if (!pn->sym2 && pn->sym && strcmp(strpool_get(cg->ast->sp, pn->sym), "_") == 0) {
        return 0;
    }
    CgVariant *cv = cg_find_variant_in(cg, pn->sym2, pn->sym);
    int64_t tag = cv ? cv->tag : 0;
    x_load64(cb, RAX, RBP, sc_off);
    x_load64(cb, RAX, RAX, 0);
    x_mov_ri64(cb, RCX, tag);
    x_cmp_rr(cb, RAX, RCX);
    return x_jcc_placeholder(cb, jump_on_match ? 0x84 : 0x85);
}

static void cg_emit_str_lit_reg(Cg *cg, int dst, const char *s) {
    uint32_t sym = strpool_intern_cstr(cg->ast->sp, s ? s : "");
    uint32_t sidx = cg_add_string(cg, sym);
    x_lea_rip(&cg->code, dst, 0);
    cg_add_str_reloc(cg, cg->code.len - 4, sidx);
}

static void cg_emit_assert_fail_call(Cg *cg, uint32_t line, const char *op_s,
                                     int32_t off_a, int32_t off_b, int kind, uint32_t msg_nd) {
    CodeBuf *cb = &cg->code;
    uint32_t sym_fail = strpool_intern_cstr(cg->ast->sp, "__rama_assert_fail");
    if (!cg_find_fn(cg, sym_fail)) {
        x_mov_ri64(cb, RDI, 103);
        x_mov_ri64(cb, RAX, 231);
        x_syscall(cb);
        return;
    }
    if (msg_nd) cg_expr(cg, msg_nd);
    else cg_emit_str_lit_reg(cg, RAX, "");
    x_sub_ri(cb, RSP, 8); // 16-byte align stack with 7th arg push
    x_push(cb, RAX);
    cg_emit_str_lit_reg(cg, RDI, cg->ast->filename ? cg->ast->filename : "<input>");
    x_mov_ri64(cb, RSI, (int64_t)line);
    cg_emit_str_lit_reg(cg, RDX, op_s);
    if (kind != 0) {
        x_load64(cb, RCX, RBP, off_a);
        x_load64(cb, R8, RBP, off_b);
    } else {
        x_mov_ri64(cb, RCX, 0);
        x_mov_ri64(cb, R8, 0);
    }
    x_mov_ri64(cb, R9, (int64_t)kind);
    uint32_t pos = x_call_placeholder(cb);
    cg_add_call_reloc(cg, pos, sym_fail);
    x_add_ri(cb, RSP, 16);
}

static bool cg_emit_assert(Cg *cg, Node *n, bool is_eq) {
    CodeBuf *cb = &cg->code;
    uint32_t na = n->kids_len;
    uint32_t off = n->kids_off;
    if ((n->flags & CALL_FLAG_PROVED_ASSERT) && cg->opt_level >= 2) {
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    bool is_str = (n->flags & CALL_FLAG_STR_ASSERT) != 0;
    bool is_flt = (n->flags & CALL_FLAG_FLOAT_ASSERT) != 0;
    uint32_t msg_nd = (is_eq && na == 3) ? cg->ast->kids[off + 2]
                    : (!is_eq && na == 2) ? cg->ast->kids[off + 1] : 0;
    if (is_eq) {
        int saved_slots = cg->cur_slots;
        int32_t oa = cg_alloc_local(cg, 0, 0);
        int32_t ob = cg_alloc_local(cg, 0, 0);
        cg_expr(cg, cg->ast->kids[off]);     x_store64(cb, RBP, oa, RAX);
        cg_expr(cg, cg->ast->kids[off + 1]); x_store64(cb, RBP, ob, RAX);
        uint32_t j_pass = 0;
        if (is_str) {
            x_load64(cb, RDI, RBP, oa);
            x_load64(cb, RSI, RBP, ob);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, strpool_intern_cstr(cg->ast->sp, "str_eq"));
            x_test_rr(cb, RAX, RAX);
            j_pass = x_jcc_placeholder(cb, 0x85); // jnz pass
        } else if (is_flt) {
            x_load64(cb, RAX, RBP, oa);
            x_load64(cb, RCX, RBP, ob);
            // movq xmm0, rax; movq xmm1, rcx; ucomisd xmm0, xmm1; jp fail (+6); je pass
            emit1(cb, 0x66); emit1(cb, 0x48); emit1(cb, 0x0F); emit1(cb, 0x6E); emit1(cb, 0xC0);
            emit1(cb, 0x66); emit1(cb, 0x48); emit1(cb, 0x0F); emit1(cb, 0x6E); emit1(cb, 0xC9);
            emit1(cb, 0x66); emit1(cb, 0x0F); emit1(cb, 0x2E); emit1(cb, 0xC1);
            emit1(cb, 0x7A); emit1(cb, 0x06); // jp over 6-byte je rel32 into assert_fail
            j_pass = x_jcc_placeholder(cb, 0x84); // je pass
        } else {
            x_load64(cb, RAX, RBP, oa);
            x_load64(cb, RCX, RBP, ob);
            x_cmp_rr(cb, RAX, RCX);
            j_pass = x_jcc_placeholder(cb, 0x84); // je pass
        }
        cg_emit_assert_fail_call(cg, n->line, "==", oa, ob, is_str ? 2 : 1, msg_nd);
        x_patch_rel32(cb, j_pass, cb->len);
        cg->cur_slots = saved_slots;
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    uint32_t cond = cg->ast->kids[off];
    Node cn = cg->ast->nodes[cond];
    bool is_cmp = (cn.kind == ND_BINOP && !(cn.flags & 1) &&
                   (cn.op == TOK_EQEQ || cn.op == TOK_NEQ || cn.op == TOK_LT ||
                    cn.op == TOK_LE || cn.op == TOK_GT || cn.op == TOK_GE));
    if (is_cmp) {
        const char *op_s = (cn.op == TOK_EQEQ) ? "==" : (cn.op == TOK_NEQ) ? "!=" :
                           (cn.op == TOK_LT) ? "<" : (cn.op == TOK_LE) ? "<=" :
                           (cn.op == TOK_GT) ? ">" : ">=";
        int saved_slots = cg->cur_slots;
        int32_t oa = cg_alloc_local(cg, 0, 0);
        int32_t ob = cg_alloc_local(cg, 0, 0);
        cg_expr(cg, cn.a); x_store64(cb, RBP, oa, RAX);
        cg_expr(cg, cn.b); x_store64(cb, RBP, ob, RAX);
        uint32_t j_pass = 0;
        if (is_str) {
            x_load64(cb, RDI, RBP, oa);
            x_load64(cb, RSI, RBP, ob);
            bool eq_op = (cn.op == TOK_EQEQ || cn.op == TOK_NEQ);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, strpool_intern_cstr(cg->ast->sp, eq_op ? "str_eq" : "str_cmp"));
            x_test_rr(cb, RAX, RAX);
            uint8_t cc = (cn.op == TOK_EQEQ) ? 0x85 : (cn.op == TOK_NEQ) ? 0x84 :
                         (cn.op == TOK_LT) ? 0x8C : (cn.op == TOK_LE) ? 0x8E :
                         (cn.op == TOK_GT) ? 0x8F : 0x8D;
            j_pass = x_jcc_placeholder(cb, cc);
        } else {
            x_load64(cb, RAX, RBP, oa);
            x_load64(cb, RCX, RBP, ob);
            x_cmp_rr(cb, RAX, RCX);
            uint8_t cc = (cn.op == TOK_EQEQ) ? 0x84 : (cn.op == TOK_NEQ) ? 0x85 :
                         (cn.op == TOK_LT) ? 0x8C : (cn.op == TOK_LE) ? 0x8E :
                         (cn.op == TOK_GT) ? 0x8F : 0x8D;
            j_pass = x_jcc_placeholder(cb, cc);
        }
        cg_emit_assert_fail_call(cg, n->line, op_s, oa, ob, is_str ? 2 : 1, msg_nd);
        x_patch_rel32(cb, j_pass, cb->len);
        cg->cur_slots = saved_slots;
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    cg_expr(cg, cond);
    x_test_rr(cb, RAX, RAX);
    uint32_t j_pass = x_jcc_placeholder(cb, 0x85); // jnz pass
    cg_emit_assert_fail_call(cg, n->line, "", 0, 0, 0, msg_nd);
    x_patch_rel32(cb, j_pass, cb->len);
    x_mov_ri64(cb, RAX, 0);
    return true;
}

static bool cg_try_hw_scalar_builtin(Cg *cg, const char *name, uint32_t off, uint32_t na) {
    CodeBuf *cb = &cg->code;
    if (strcmp(name, "popcnt64") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        emit4(cb, 0xF3, 0x48, 0x0F, 0xB8); emit1(cb, 0xC0); // popcnt rax, rax
        return true;
    }
    if (strcmp(name, "clz64") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        emit4(cb, 0xF3, 0x48, 0x0F, 0xBD); emit1(cb, 0xC0); // lzcnt rax, rax
        return true;
    }
    if (strcmp(name, "ctz64") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        emit4(cb, 0xF3, 0x48, 0x0F, 0xBC); emit1(cb, 0xC0); // tzcnt rax, rax
        return true;
    }
    if (strcmp(name, "load_f32") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_pop_reg(cb, RCX);
        emit4(cb, 0xF3, 0x0F, 0x5A, 0x04); emit1(cb, 0x01); // cvtss2sd xmm0, dword [rcx + rax]
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "store_f32") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 2]);
        x_pop_reg(cb, RSI);
        x_pop_reg(cb, RDI);
        x_movq_xmm_r(cb, 0, RAX);
        emit4(cb, 0xF2, 0x0F, 0x5A, 0xC0);                  // cvtsd2ss xmm0, xmm0
        emit4(cb, 0xF3, 0x0F, 0x11, 0x04); emit1(cb, 0x37); // movss dword [rdi + rsi], xmm0
        return true;
    }
    if (strcmp(name, "fma_f64") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 2]);
        x_movq_xmm_r(cb, 2, RAX);
        x_pop_reg(cb, RAX); x_movq_xmm_r(cb, 1, RAX);
        x_pop_reg(cb, RAX); x_movq_xmm_r(cb, 0, RAX);
        emit4(cb, 0xC4, 0xE2, 0xF1, 0xA9); emit1(cb, 0xC2); // vfmadd213sd xmm0, xmm1, xmm2
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    return false;
}

static bool cg_try_hw_simd_builtin(Cg *cg, const char *name, uint32_t off, uint32_t na) {
    CodeBuf *cb = &cg->code;
    if (strcmp(name, "simd_f64_sum") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_mov_rr(cb, RSI, RAX);
        x_pop_reg(cb, RDI);
        emit4(cb, 0xC5, 0xFD, 0x57, 0xC0); // vxorpd ymm0, ymm0, ymm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, RDX, RSI);
        emit4(cb, 0x48, 0x83, 0xEA, 0x04); // sub rdx, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, RDX);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFD, 0x58, 0x07); // vaddpd ymm0, ymm0, [rdi]
        emit4(cb, 0x48, 0x83, 0xC7, 0x20); // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x04); // add rcx, 4
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit4(cb, 0xC4, 0xE3, 0x7D, 0x19); emit2(cb, 0xC1, 0x01); // vextractf128 xmm1, ymm0, 1
        emit4(cb, 0xC5, 0xF9, 0x58, 0xC1); // vaddpd xmm0, xmm0, xmm1
        emit4(cb, 0xC5, 0xF9, 0x7C, 0xC0); // vhaddpd xmm0, xmm0, xmm0
        emit3(cb, 0xC5, 0xF8, 0x77);       // vzeroupper
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, RSI);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF2, 0x0F, 0x58, 0x07); // addsd xmm0, [rdi]
        emit4(cb, 0x48, 0x83, 0xC7, 0x08); // add rdi, 8
        emit4(cb, 0x48, 0x83, 0xC1, 0x01); // add rcx, 1
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "simd_f64_axpy") == 0 && na == 4) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // dst
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // x
        cg_expr(cg, cg->ast->kids[off + 2]); x_push_rax(cb); // alpha
        cg_expr(cg, cg->ast->kids[off + 3]); x_mov_rr(cb, R8, RAX); // n
        x_pop_reg(cb, RAX); // alpha
        x_pop_reg(cb, RSI); // x
        x_pop_reg(cb, RDI); // dst
        x_movq_xmm_r(cb, 0, RAX);
        emit4(cb, 0xC4, 0xE2, 0x7D, 0x19); emit1(cb, 0xD0); // vbroadcastsd ymm2, xmm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, R9, R8);
        emit4(cb, 0x49, 0x83, 0xE9, 0x04); // sub r9, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, R9);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFD, 0x10, 0x0F); // vmovupd ymm1, [rdi]
        emit4(cb, 0xC4, 0xE2, 0xED, 0xB8); emit1(cb, 0x0E); // vfmadd231pd ymm1, ymm2, [rsi]
        emit4(cb, 0xC5, 0xFD, 0x11, 0x0F); // vmovupd [rdi], ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x20); // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC6, 0x20); // add rsi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x04); // add rcx, 4
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit3(cb, 0xC5, 0xF8, 0x77);       // vzeroupper
        x_movq_xmm_r(cb, 0, RAX);          // reload alpha
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, R8);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF2, 0x0F, 0x10, 0x0E); // movsd xmm1, [rsi]
        emit4(cb, 0xF2, 0x0F, 0x59, 0xC8); // mulsd xmm1, xmm0
        emit4(cb, 0xF2, 0x0F, 0x58, 0x0F); // addsd xmm1, [rdi]
        emit4(cb, 0xF2, 0x0F, 0x11, 0x0F); // movsd [rdi], xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x08); // add rdi, 8
        emit4(cb, 0x48, 0x83, 0xC6, 0x08); // add rsi, 8
        emit4(cb, 0x48, 0x83, 0xC1, 0x01); // add rcx, 1
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "simd_f32_dot") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // a
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // b
        cg_expr(cg, cg->ast->kids[off + 2]); x_mov_rr(cb, RDX, RAX); // n
        x_pop_reg(cb, RSI); // b
        x_pop_reg(cb, RDI); // a
        emit4(cb, 0xC5, 0xFC, 0x57, 0xC0); // vxorps ymm0, ymm0, ymm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, R8, RDX);
        emit4(cb, 0x49, 0x83, 0xE8, 0x08); // sub r8, 8
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, R8);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFC, 0x10, 0x0F); // vmovups ymm1, [rdi]
        emit4(cb, 0xC4, 0xE2, 0x75, 0xB8); emit1(cb, 0x06); // vfmadd231ps ymm0, ymm1, [rsi]
        emit4(cb, 0x48, 0x83, 0xC7, 0x20); // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC6, 0x20); // add rsi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x08); // add rcx, 8
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit4(cb, 0xC4, 0xE3, 0x7D, 0x19); emit2(cb, 0xC1, 0x01); // vextractf128 xmm1, ymm0, 1
        emit4(cb, 0xC5, 0xF8, 0x58, 0xC1); // vaddps xmm0, xmm0, xmm1
        emit4(cb, 0xC5, 0xFB, 0x7C, 0xC0); // vhaddps xmm0, xmm0, xmm0
        emit4(cb, 0xC5, 0xFB, 0x7C, 0xC0); // vhaddps xmm0, xmm0, xmm0
        emit3(cb, 0xC5, 0xF8, 0x77);       // vzeroupper
        emit4(cb, 0xF3, 0x0F, 0x5A, 0xC0); // cvtss2sd xmm0, xmm0
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, RDX);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF3, 0x0F, 0x5A, 0x0F); // cvtss2sd xmm1, [rdi]
        emit4(cb, 0xF3, 0x0F, 0x5A, 0x16); // cvtss2sd xmm2, [rsi]
        emit4(cb, 0xF2, 0x0F, 0x59, 0xCA); // mulsd xmm1, xmm2
        emit4(cb, 0xF2, 0x0F, 0x58, 0xC1); // addsd xmm0, xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x04); // add rdi, 4
        emit4(cb, 0x48, 0x83, 0xC6, 0x04); // add rsi, 4
        emit4(cb, 0x48, 0x83, 0xC1, 0x01); // add rcx, 1
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "simd_f32_axpy") == 0 && na == 4) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // dst
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // x
        cg_expr(cg, cg->ast->kids[off + 2]); x_push_rax(cb); // alpha
        cg_expr(cg, cg->ast->kids[off + 3]); x_mov_rr(cb, R8, RAX); // n
        x_pop_reg(cb, RAX); // alpha
        x_pop_reg(cb, RSI); // x
        x_pop_reg(cb, RDI); // dst
        x_movq_xmm_r(cb, 0, RAX);
        emit4(cb, 0xF2, 0x0F, 0x5A, 0xC0);                  // cvtsd2ss xmm0, xmm0
        emit4(cb, 0xC4, 0xE2, 0x7D, 0x18); emit1(cb, 0xD0); // vbroadcastss ymm2, xmm0
        emit3(cb, 0x48, 0x31, 0xC9);                        // xor rcx, rcx
        x_mov_rr(cb, R9, R8);
        emit4(cb, 0x49, 0x83, 0xE9, 0x08);                  // sub r9, 8
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, R9);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFC, 0x10, 0x0F);                  // vmovups ymm1, [rdi]
        emit4(cb, 0xC4, 0xE2, 0x6D, 0xB8); emit1(cb, 0x0E); // vfmadd231ps ymm1, ymm2, [rsi]
        emit4(cb, 0xC5, 0xFC, 0x11, 0x0F);                  // vmovups [rdi], ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x20);                  // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC6, 0x20);                  // add rsi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x08);                  // add rcx, 8
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit3(cb, 0xC5, 0xF8, 0x77);                        // vzeroupper
        x_movq_xmm_r(cb, 0, RAX);                           // reload alpha
        emit4(cb, 0xF2, 0x0F, 0x5A, 0xC0);                  // cvtsd2ss xmm0, xmm0
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, R8);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF3, 0x0F, 0x10, 0x0E);                  // movss xmm1, [rsi]
        emit4(cb, 0xF3, 0x0F, 0x59, 0xC8);                  // mulss xmm1, xmm0
        emit4(cb, 0xF3, 0x0F, 0x58, 0x0F);                  // addss xmm1, [rdi]
        emit4(cb, 0xF3, 0x0F, 0x11, 0x0F);                  // movss [rdi], xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x04);                  // add rdi, 4
        emit4(cb, 0x48, 0x83, 0xC6, 0x04);                  // add rsi, 4
        emit4(cb, 0x48, 0x83, 0xC1, 0x01);                  // add rcx, 1
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "simd_f32_sum") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_mov_rr(cb, RSI, RAX);
        x_pop_reg(cb, RDI);
        emit4(cb, 0xC5, 0xFC, 0x57, 0xC0); // vxorps ymm0, ymm0, ymm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, RDX, RSI);
        emit4(cb, 0x48, 0x83, 0xEA, 0x08); // sub rdx, 8
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, RDX);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFC, 0x58, 0x07); // vaddps ymm0, ymm0, [rdi]
        emit4(cb, 0x48, 0x83, 0xC7, 0x20); // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x08); // add rcx, 8
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit4(cb, 0xC4, 0xE3, 0x7D, 0x19); emit2(cb, 0xC1, 0x01); // vextractf128 xmm1, ymm0, 1
        emit4(cb, 0xC5, 0xF8, 0x58, 0xC1); // vaddps xmm0, xmm0, xmm1
        emit4(cb, 0xC5, 0xFB, 0x7C, 0xC0); // vhaddps xmm0, xmm0, xmm0
        emit4(cb, 0xC5, 0xFB, 0x7C, 0xC0); // vhaddps xmm0, xmm0, xmm0
        emit3(cb, 0xC5, 0xF8, 0x77);       // vzeroupper
        emit4(cb, 0xF3, 0x0F, 0x5A, 0xC0); // cvtss2sd xmm0, xmm0
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, RSI);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF3, 0x0F, 0x5A, 0x0F); // cvtss2sd xmm1, [rdi]
        emit4(cb, 0xF2, 0x0F, 0x58, 0xC1); // addsd xmm0, xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x04); // add rdi, 4
        emit4(cb, 0x48, 0x83, 0xC1, 0x01); // add rcx, 1
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    return false;
}

// A finished thread hands its arena and data stack to the next one, which continues after the last used
// byte. Values the finished thread returned stay valid, and starting many threads in turn uses no new
// addresses. Entry: [0] next, [8..64) the seven slots below.
static const int32_t thread_memory_slots[7] = {
    BSS_ARENA_PTR, BSS_ARENA_END, BSS_ARENA_RES, BSS_DS_PTR, BSS_DS_END, BSS_DS_RES, BSS_DS_BASE
};

// Pushes the list rdx..r8 (first..last entry) onto the idle list in the shared BSS at rcx.
static void cg_emit_push_idle(CodeBuf *cb) {
    x_load64(cb, RAX, RCX, BSS_IDLE_MEMORY);
    uint32_t retry = cb->len;
    x_store64(cb, R8, 0, RAX);
    emit4(cb, 0xF0, 0x48, 0x0F, 0xB1); emit2(cb, 0x51, BSS_IDLE_MEMORY); // lock cmpxchg [rcx + 120], rdx
    x_patch_rel32(cb, x_jcc_placeholder(cb, 0x85), retry);
}

// Takes the whole idle list, keeps the first entry and puts the others back.
static void cg_emit_thread_memory_take(CodeBuf *cb) {
    x_load64(cb, RCX, R15, BSS_SHARED);
    x_mov_ri64(cb, RAX, 0);
    emit4(cb, 0x48, 0x87, 0x41, BSS_IDLE_MEMORY); // xchg [rcx + 120], rax
    x_store64(cb, R15, BSS_MEMORY_NOTE, RAX);
    x_test_rr(cb, RAX, RAX);
    uint32_t j_none = x_jcc_placeholder(cb, 0x84);
    for (int i = 0; i < 7; i++) {
        x_load64(cb, RDX, RAX, (i + 1) * 8);
        x_store64(cb, R15, thread_memory_slots[i], RDX);
    }
    x_load64(cb, RDX, RAX, 0);
    x_test_rr(cb, RDX, RDX);
    uint32_t j_single = x_jcc_placeholder(cb, 0x84);
    x_mov_rr(cb, RAX, RDX);
    uint32_t walk = cb->len;
    x_mov_rr(cb, R8, RAX);
    x_load64(cb, RAX, R8, 0);
    x_test_rr(cb, RAX, RAX);
    x_patch_rel32(cb, x_jcc_placeholder(cb, 0x85), walk);
    cg_emit_push_idle(cb);
    x_patch_rel32(cb, j_none, cb->len);
    x_patch_rel32(cb, j_single, cb->len);
}

static void cg_emit_thread_memory_give(Cg *cg) {
    CodeBuf *cb = &cg->code;
    x_load64(cb, RAX, R15, BSS_MEMORY_NOTE);
    x_test_rr(cb, RAX, RAX);
    uint32_t j_have = x_jcc_placeholder(cb, 0x85);
    x_mov_ri64(cb, RDI, 64);
    cg_add_call_reloc(cg, x_call_placeholder(cb), SYM_RT_ALLOC);
    x_patch_rel32(cb, j_have, cb->len);
    for (int i = 0; i < 7; i++) {
        x_load64(cb, RDX, R15, thread_memory_slots[i]);
        x_store64(cb, RAX, (i + 1) * 8, RDX);
    }
    x_load64(cb, RCX, R15, BSS_SHARED);
    x_mov_rr(cb, RDX, RAX);
    x_mov_rr(cb, R8, RAX);
    cg_emit_push_idle(cb);
}

static bool cg_try_builtin_call(Cg *cg, Node *n) {
    CodeBuf *cb = &cg->code;
    if (n->op == 1 || n->op == 2 || n->op == 3 || !n->sym) return false;
    const char *name = strpool_get(cg->ast->sp, n->sym);
    uint32_t na = n->kids_len;
    uint32_t off = n->kids_off;

    // First-class power-assert intrinsics: assert(cond[, msg]) & assert_eq(got, want[, msg])
    if ((strcmp(name, "assert") == 0 && (na == 1 || na == 2)) ||
        (strcmp(name, "assert_eq") == 0 && (na == 2 || na == 3))) {
        return cg_emit_assert(cg, n, strcmp(name, "assert_eq") == 0);
    }

    // #same(a, b) — raw 64-bit pointer equality (used by str_eq fast path)
    if (strcmp(name, "#same") == 0 && na == 2) {
        cg_emit_cmp(cg, cg->ast->kids[off], cg->ast->kids[off + 1]);
        x_setcc_al(cb, 0x94);
        return true;
    }
    // Inline raw memory load/store intrinsics (1-2 x86-64 instructions!)
    int lsz = 0, ssz = 0;
    if (na == 2) {
        if (strcmp(name, "load8") == 0) lsz = 1;
        else if (strcmp(name, "load16") == 0) lsz = 2;
        else if (strcmp(name, "load32") == 0) lsz = 4;
        else if (strcmp(name, "load64") == 0) lsz = 8;
    } else if (na == 3) {
        if (strcmp(name, "store8") == 0) ssz = 1;
        else if (strcmp(name, "store16") == 0) ssz = 2;
        else if (strcmp(name, "store32") == 0) ssz = 4;
        else if (strcmp(name, "store64") == 0) ssz = 8;
    }
    if (lsz) {
        uint32_t p_nd = cg->ast->kids[off], o_nd = cg->ast->kids[off + 1];
        if (cg->opt_level >= 2) {
            int64_t disp;
            if (cg_eval_const_cg(cg, o_nd, 0, &disp) && x_is_i32(disp)) {
                cg_expr(cg, p_nd);
                if (lsz == 1) x_load8(cb, RAX, RAX, (int32_t)disp);
                else if (lsz == 2) x_load16(cb, RAX, RAX, (int32_t)disp);
                else if (lsz == 4) x_load32(cb, RAX, RAX, (int32_t)disp);
                else x_load64(cb, RAX, RAX, (int32_t)disp);
                return true;
            }
            if (lsz == 8) {
                int32_t soff = cg_try_scaled8_loc(cg, o_nd);
                if (soff != 0) {
                    cg_expr(cg, p_nd);
                    cg_load_loc(cb, RCX, soff);
                    emit4(cb, 0x48, 0x8B, 0x04, 0xC8);
                    return true;
                }
            }
            if (cg_is_simple(cg, o_nd)) {
                cg_expr(cg, p_nd);
                cg_emit_simple_to(cg, o_nd, RCX);
                if (lsz == 1) { emit4(cb, 0x48, 0x0F, 0xB6, 0x04); emit1(cb, 0x08); }
                else if (lsz == 2) { emit4(cb, 0x48, 0x0F, 0xB7, 0x04); emit1(cb, 0x08); }
                else if (lsz == 4) emit3(cb, 0x8B, 0x04, 0x08);
                else emit4(cb, 0x48, 0x8B, 0x04, 0x08);
                return true;
            }
        }
        cg_expr(cg, p_nd); x_push_rax(cb);
        cg_expr(cg, o_nd); x_pop_reg(cb, RCX);
        if (lsz == 1) { emit4(cb, 0x48, 0x0F, 0xB6, 0x04); emit1(cb, 0x01); }
        else if (lsz == 2) { emit4(cb, 0x48, 0x0F, 0xB7, 0x04); emit1(cb, 0x01); }
        else if (lsz == 4) emit3(cb, 0x8B, 0x04, 0x01);
        else emit4(cb, 0x48, 0x8B, 0x04, 0x01);
        return true;
    }
    if (ssz) {
        uint32_t p_nd = cg->ast->kids[off], o_nd = cg->ast->kids[off + 1], v_nd = cg->ast->kids[off + 2];
        if (cg->opt_level >= 2 && cg_is_simple(cg, v_nd)) {
            int64_t disp;
            if (cg_eval_const_cg(cg, o_nd, 0, &disp) && x_is_i32(disp)) {
                cg_expr(cg, p_nd);
                cg_emit_simple_to(cg, v_nd, RCX);
                if (ssz == 1) x_store8(cb, RAX, (int32_t)disp, RCX);
                else if (ssz == 2) x_store16(cb, RAX, (int32_t)disp, RCX);
                else if (ssz == 4) x_store32(cb, RAX, (int32_t)disp, RCX);
                else x_store64(cb, RAX, (int32_t)disp, RCX);
                x_mov_rr(cb, RAX, RCX);
                return true;
            }
            if (ssz == 8) {
                int32_t soff = cg_try_scaled8_loc(cg, o_nd);
                if (soff != 0) {
                    cg_expr(cg, p_nd);
                    cg_load_loc(cb, RCX, soff);
                    cg_emit_simple_to(cg, v_nd, RDX);
                    emit4(cb, 0x48, 0x89, 0x14, 0xC8);
                    x_mov_rr(cb, RAX, RDX);
                    return true;
                }
            }
            if (cg_is_simple(cg, o_nd)) {
                cg_expr(cg, p_nd);
                cg_emit_simple_to(cg, o_nd, RCX);
                cg_emit_simple_to(cg, v_nd, RDX);
                if (ssz == 1) emit3(cb, 0x88, 0x14, 0x08);
                else if (ssz == 2) emit4(cb, 0x66, 0x89, 0x14, 0x08);
                else if (ssz == 4) emit3(cb, 0x89, 0x14, 0x08);
                else emit4(cb, 0x48, 0x89, 0x14, 0x08);
                x_mov_rr(cb, RAX, RDX);
                return true;
            }
        }
        cg_expr(cg, p_nd); x_push_rax(cb);
        cg_expr(cg, o_nd); x_push_rax(cb);
        cg_expr(cg, v_nd);
        x_pop_reg(cb, RDX); x_pop_reg(cb, RCX);
        if (ssz == 1) emit3(cb, 0x88, 0x04, 0x11);
        else if (ssz == 2) emit4(cb, 0x66, 0x89, 0x04, 0x11);
        else if (ssz == 4) emit3(cb, 0x89, 0x04, 0x11);
        else emit4(cb, 0x48, 0x89, 0x04, 0x11);
        return true;
    }
    // O(1) arena allocator and Goose-style data-stack allocator
    if (strcmp(name, "alloc") == 0 && na == 1) {
        int64_t imm;
        if (cg->opt_level >= 2 && cg_eval_const_cg(cg, cg->ast->kids[off], 0, &imm) &&
            imm > 0 && imm <= 4096) {
            int32_t aligned = (int32_t)((imm + 7) & ~7LL);
            x_load64(cb, RAX, R15, BSS_ARENA_PTR);
            x_mov_rr(cb, RDX, RAX);
            x_add_ri(cb, RDX, aligned);
            x_load64(cb, RCX, R15, BSS_ARENA_END);
            x_cmp_rr(cb, RDX, RCX);
            uint32_t j_slow = x_jcc_placeholder(cb, 0x87); // ja slow
            x_store64(cb, R15, BSS_ARENA_PTR, RDX);
            uint32_t j_done = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_slow, cb->len);
            x_mov_ri64(cb, RDI, aligned);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
            x_patch_rel32(cb, j_done, cb->len);
            return true;
        }
        cg_expr(cg, cg->ast->kids[off]);
        x_mov_rr(cb, RDI, RAX);
        uint32_t pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
        return true;
    }
    if (strcmp(name, "ds_alloc") == 0 && na == 1) {
        int64_t imm;
        if (cg->opt_level >= 2 && cg_eval_const_cg(cg, cg->ast->kids[off], 0, &imm) &&
            imm > 0 && imm <= 4096) {
            int32_t aligned = (int32_t)((imm + 7) & ~7LL);
            x_load64(cb, RAX, R15, BSS_DS_PTR);
            x_mov_rr(cb, RDX, RAX);
            x_add_ri(cb, RDX, aligned);
            x_load64(cb, RCX, R15, BSS_DS_END);
            x_cmp_rr(cb, RDX, RCX);
            uint32_t j_slow = x_jcc_placeholder(cb, 0x87); // ja slow
            x_store64(cb, R15, BSS_DS_PTR, RDX);
            uint32_t j_done = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_slow, cb->len);
            x_mov_ri64(cb, RDI, aligned);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, SYM_RT_DS_ALLOC);
            x_patch_rel32(cb, j_done, cb->len);
            return true;
        }
        cg_expr(cg, cg->ast->kids[off]);
        x_mov_rr(cb, RDI, RAX);
        uint32_t pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, pos, SYM_RT_DS_ALLOC);
        return true;
    }
    if (strcmp(name, "to_f64") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        x_cvtsi2sd(cb, 0, RAX);
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "to_i64") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        x_movq_xmm_r(cb, 0, RAX);
        x_cvttsd2si(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "sqrt") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        x_movq_xmm_r(cb, 0, RAX);
        x_sd_rr(cb, 0x51, 0, 0); // sqrtsd xmm0, xmm0
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    if ((strcmp(name, "f64_bits") == 0 || strcmp(name, "bits_to_f64") == 0) && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        return true;
    }
    if (cg->opt_level >= 2 && na == 2 &&
        (strcmp(name, "vec32_push") == 0 || strcmp(name, "Vec32__push") == 0)) {
        uint32_t v_nd = cg->ast->kids[off];
        uint32_t val_nd = cg->ast->kids[off + 1];
        if (cg->ast->nodes[v_nd].kind == ND_IDENT) {
            int32_t voff = cg_find_local(cg, cg->ast->nodes[v_nd].sym, NULL);
            if (voff != 0 && cg_find_fn(cg, n->sym)) {
                cg_expr(cg, val_nd);
                x_mov_rr(cb, RDX, RAX);
                cg_load_loc(cb, RSI, voff);
                x_load64(cb, RCX, RSI, 8);
                x_load64(cb, R8, RSI, 16);
                x_cmp_rr(cb, RCX, R8);
                uint32_t j_slow = x_jcc_placeholder(cb, 0x8D);
                x_load64(cb, R9, RSI, 0);
                x_store32_sib(cb, R9, RCX, RDX);
                if (strcmp(name, "Vec32__push") == 0) x_mov_rr(cb, RAX, RSI);
                else x_mov_rr(cb, RAX, RCX);
                x_add_ri(cb, RCX, 1);
                x_store64(cb, RSI, 8, RCX);
                uint32_t j_done = x_jmp_placeholder(cb);
                x_patch_rel32(cb, j_slow, cb->len);
                x_mov_rr(cb, RDI, RSI);
                x_mov_rr(cb, RSI, RDX);
                uint32_t pos = x_call_placeholder(cb);
                cg_add_call_reloc(cg, pos, n->sym);
                x_patch_rel32(cb, j_done, cb->len);
                return true;
            }
        }
    }
    if (cg->opt_level >= 2 && na == 2 &&
        (strcmp(name, "vec_push") == 0 || strcmp(name, "Vec__push") == 0)) {
        uint32_t v_nd = cg->ast->kids[off];
        uint32_t val_nd = cg->ast->kids[off + 1];
        if (cg->ast->nodes[v_nd].kind == ND_IDENT) {
            int32_t voff = cg_find_local(cg, cg->ast->nodes[v_nd].sym, NULL);
            if (voff != 0 && cg_find_fn(cg, n->sym)) {
                cg_expr(cg, val_nd);
                x_mov_rr(cb, RDX, RAX);     // rdx = val
                cg_load_loc(cb, RSI, voff); // rsi = v
                x_load64(cb, RCX, RSI, 8);  // rcx = len
                x_load64(cb, R8, RSI, 16);  // r8 = cap
                x_cmp_rr(cb, RCX, R8);
                uint32_t j_slow = x_jcc_placeholder(cb, 0x8D); // jge slow
                x_load64(cb, R9, RSI, 0);   // r9 = data
                x_store64_sib(cb, R9, RCX, 3, RDX);
                if (strcmp(name, "Vec__push") == 0) {
                    x_mov_rr(cb, RAX, RSI);
                } else {
                    x_mov_rr(cb, RAX, RCX);
                }
                x_add_ri(cb, RCX, 1);
                x_store64(cb, RSI, 8, RCX);
                uint32_t j_done = x_jmp_placeholder(cb);
                x_patch_rel32(cb, j_slow, cb->len);
                x_mov_rr(cb, RDI, RSI);
                x_mov_rr(cb, RSI, RDX);
                uint32_t pos = x_call_placeholder(cb);
                cg_add_call_reloc(cg, pos, n->sym);
                x_patch_rel32(cb, j_done, cb->len);
                return true;
            }
        }
    }
    if (cg->opt_level >= 2 && strcmp(name, "vec_view") == 0 && na == 4) {
        int64_t has_hi = 0;
        uint32_t v_nd = cg->ast->kids[off];
        uint32_t lo_nd = cg->ast->kids[off + 1];
        uint32_t hi_nd = cg->ast->kids[off + 2];
        uint32_t hh_nd = cg->ast->kids[off + 3];
        if (cg->ast->nodes[v_nd].kind == ND_IDENT && cg_eval_const_cg(cg, hh_nd, 0, &has_hi)) {
            int32_t voff = cg_find_local(cg, cg->ast->nodes[v_nd].sym, NULL);
            if (voff != 0 && (has_hi == 0 || cg_is_simple(cg, hi_nd))) {
                int64_t lo_const = -1;
                bool lo_is_zero = (cg_eval_const_cg(cg, lo_nd, 0, &lo_const) && lo_const == 0);
                if (!lo_is_zero) {
                    cg_expr(cg, lo_nd);
                    x_mov_rr(cb, RCX, RAX); // rcx = lo
                } else {
                    x_mov_ri64(cb, RCX, 0);
                }
                cg_load_loc(cb, RSI, voff); // rsi = v
                x_load64(cb, R8, RSI, 8);   // r8 = n = v.len
                if (has_hi == 0) {
                    x_mov_rr(cb, RDX, R8);  // rdx = hi = n
                } else {
                    cg_emit_simple_to(cg, hi_nd, RDX); // rdx = hi
                }
                if (!lo_is_zero) {
                    x_test_rr(cb, RCX, RCX);
                    uint32_t j_lo_pos = x_jcc_placeholder(cb, 0x89); // jns
                    x_add_rr(cb, RCX, R8);
                    x_test_rr(cb, RCX, RCX);
                    uint32_t j_lo_ok = x_jcc_placeholder(cb, 0x89); // jns
                    x_mov_ri64(cb, RCX, 0);
                    x_patch_rel32(cb, j_lo_ok, cb->len);
                    x_patch_rel32(cb, j_lo_pos, cb->len);
                    x_cmp_rr(cb, RCX, R8);
                    uint32_t j_lo_le = x_jcc_placeholder(cb, 0x8E); // jle
                    x_mov_rr(cb, RCX, R8);
                    x_patch_rel32(cb, j_lo_le, cb->len);
                }
                if (has_hi != 0) {
                    x_test_rr(cb, RDX, RDX);
                    uint32_t j_hi_pos = x_jcc_placeholder(cb, 0x89); // jns
                    x_add_rr(cb, RDX, R8);
                    x_patch_rel32(cb, j_hi_pos, cb->len);
                    x_cmp_rr(cb, RDX, RCX);
                    uint32_t j_hi_ge = x_jcc_placeholder(cb, 0x8D); // jge
                    x_mov_rr(cb, RDX, RCX);
                    x_patch_rel32(cb, j_hi_ge, cb->len);
                    x_cmp_rr(cb, RDX, R8);
                    uint32_t j_hi_le = x_jcc_placeholder(cb, 0x8E); // jle
                    x_mov_rr(cb, RDX, R8);
                    x_patch_rel32(cb, j_hi_le, cb->len);
                }
                // Inline ds_alloc(24): rax = hdr
                x_load64(cb, RAX, R15, BSS_DS_PTR);
                x_mov_rr(cb, R9, RAX);
                x_add_ri(cb, R9, 24);
                x_load64(cb, RDI, R15, BSS_DS_END);
                x_cmp_rr(cb, R9, RDI);
                uint32_t j_ds_ok = x_jcc_placeholder(cb, 0x86); // jbe ok
                x_push(cb, RSI); x_push(cb, RCX); x_push(cb, RDX);
                x_mov_ri64(cb, RDI, 24);
                uint32_t pos = x_call_placeholder(cb);
                cg_add_call_reloc(cg, pos, SYM_RT_DS_ALLOC);
                x_pop(cb, RDX); x_pop(cb, RCX); x_pop(cb, RSI);
                uint32_t j_ds_done = x_jmp_placeholder(cb);
                x_patch_rel32(cb, j_ds_ok, cb->len);
                x_store64(cb, R15, BSS_DS_PTR, R9);
                x_patch_rel32(cb, j_ds_done, cb->len);
                // hdr.len = hi - lo; hdr.data = v.data + lo*8; hdr.cap = 0
                if (!lo_is_zero) x_sub_rr(cb, RDX, RCX);
                x_store64(cb, RAX, 8, RDX);
                x_load64(cb, R9, RSI, 0);
                if (!lo_is_zero) {
                    x_shift_ri(cb, 4, RCX, 3); // lo *= 8
                    x_add_rr(cb, R9, RCX);
                }
                x_store64(cb, RAX, 0, R9);
                x_mov_ri64(cb, R8, 0);
                x_store64(cb, RAX, 16, R8);
                return true;
            }
        }
    }
    if (strcmp(name, "ds_mark") == 0 && na == 0) {
        x_load64(cb, RAX, R15, BSS_DS_PTR);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_has_ds = x_jcc_placeholder(cb, 0x85);
        x_mov_ri64(cb, RDI, 8);
        uint32_t pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, pos, SYM_RT_DS_ALLOC);
        x_store64(cb, R15, BSS_DS_PTR, RAX);
        x_patch_rel32(cb, j_has_ds, cb->len);
        return true;
    }
    if (strcmp(name, "ds_reset") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_skip = x_jcc_placeholder(cb, 0x84); // jz skip (never reset BSS_DS_PTR to NULL)
        x_mov_rr(cb, RCX, RAX);
        emit_ds_reset(cb);
        x_patch_rel32(cb, j_skip, cb->len);
        return true;
    }
    // Global static BSS slots (for std/prelude.rama state, shared across threads via BSS_SHARED)
    if (strcmp(name, "bss_get") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        x_load64(cb, RCX, R15, BSS_SHARED);
        // rax = [rcx + 128 + rax*8]
        emit4(cb, 0x48, 0x8B, 0x84, 0xC1); emit_u32(cb, BSS_USER_SLOTS);
        return true;
    }
    if (strcmp(name, "bss_set") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]);
        x_pop_reg(cb, RCX);
        x_load64(cb, RDX, R15, BSS_SHARED);
        // [rdx + 128 + rcx*8] = rax
        emit4(cb, 0x48, 0x89, 0x84, 0xCA); emit_u32(cb, BSS_USER_SLOTS);
        return true;
    }
    // argc() and argv(i)
    if (strcmp(name, "argc") == 0 && na == 0) {
        x_load64(cb, RAX, R15, BSS_SHARED);
        x_load64(cb, RAX, RAX, BSS_ARGC);
        return true;
    }
    if (strcmp(name, "argv") == 0 && na == 1) {
        cg_expr(cg, cg->ast->kids[off]);
        x_load64(cb, RCX, R15, BSS_SHARED);
        x_load64(cb, RCX, RCX, BSS_ARGV);
        // mov rax, [rcx + rax*8]
        emit4(cb, 0x48, 0x8B, 0x04, 0xC1);
        return true;
    }
    // Raw Linux x86-64 syscall intrinsics: syscall1..syscall6(num, a1..a6)
    if (strncmp(name, "syscall", 7) == 0 && name[7] >= '0' && name[7] <= '6' && name[8] == '\0') {
        uint32_t k = (uint32_t)(name[7] - '0');
        if (na == k + 1) {
            static const int SYS_REGS[6] = { RDI, RSI, RDX, R10, R8, R9 };
            for (uint32_t i = 0; i < na; i++) {
                cg_expr(cg, cg->ast->kids[off + i]);
                x_push_rax(cb);
            }
            for (int i = (int)k - 1; i >= 0; i--) x_pop_reg(cb, SYS_REGS[i]);
            x_pop_reg(cb, RAX);
            x_syscall(cb);
            return true;
        }
    }
    // GPU / Homoiconic JIT bridge intrinsics (16-byte stack-aligned for SysV C/Vulkan ABI)
    if (strcmp(name, "gpu_dispatch") == 0 && na == 5) {
        for (uint32_t i = 0; i < 5; i++) { cg_expr(cg, cg->ast->kids[off + i]); x_push_rax(cb); }
        for (int i = 4; i >= 0; i--) x_pop_reg(cb, ARG_REGS[i]);
        x_load64(cb, RAX, R15, BSS_SHARED);
        x_load64(cb, RAX, RAX, BSS_GPU_DISPATCH);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_zero = x_jcc_placeholder(cb, 0x84); // jz
        x_call_c_aligned(cb);
        uint32_t j_done = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_zero, cb->len);
        x_mov_ri64(cb, RAX, 0);
        x_patch_rel32(cb, j_done, cb->len);
        return true;
    }
    if (strcmp(name, "cpu_dispatch_native") == 0 && na == 5) {
        for (uint32_t i = 0; i < 5; i++) { cg_expr(cg, cg->ast->kids[off + i]); x_push_rax(cb); }
        for (int i = 4; i >= 0; i--) x_pop_reg(cb, ARG_REGS[i]);
        x_load64(cb, RAX, R15, BSS_SHARED);
        x_load64(cb, RAX, RAX, BSS_CPU_DISPATCH);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_zero = x_jcc_placeholder(cb, 0x84);
        x_call_c_aligned(cb);
        x_patch_rel32(cb, j_zero, cb->len);
        return true;
    }
    if (strcmp(name, "gpu_device_name") == 0 && na == 0) {
        x_load64(cb, RAX, R15, BSS_SHARED);
        x_load64(cb, RAX, RAX, BSS_GPU_DEVNAME);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_zero = x_jcc_placeholder(cb, 0x84);
        x_call_c_aligned(cb);
        uint32_t j_done = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_zero, cb->len);
        uint32_t sidx = cg_add_string(cg, strpool_intern_cstr(cg->ast->sp, "static-cpu"));
        x_lea_rip(cb, RAX, 0);
        cg_add_str_reloc(cg, cb->len - 4, sidx);
        x_patch_rel32(cb, j_done, cb->len);
        return true;
    }
    if (strcmp(name, "simd_i32_sum") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // ptr
        cg_expr(cg, cg->ast->kids[off + 1]); x_mov_rr(cb, RSI, RAX); // n
        x_pop_reg(cb, RDI);
        emit4(cb, 0xC5, 0xFD, 0xEF, 0xC0); // vpxor ymm0, ymm0, ymm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, RDX, RSI);
        emit4(cb, 0x48, 0x83, 0xEA, 0x04); // sub rdx, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, RDX);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F); // jg tail
        emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit1(cb, 0x0F); // vpmovsxdq ymm1, [rdi]
        emit4(cb, 0xC5, 0xFD, 0xD4, 0xC1); // vpaddq ymm0, ymm0, ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x10); // add rdi, 16
        emit4(cb, 0x48, 0x83, 0xC1, 0x04); // add rcx, 4
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit4(cb, 0xC4, 0xE3, 0x7D, 0x39); emit2(cb, 0xC1, 0x01); // vextracti128 xmm1, ymm0, 1
        emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1); // vpaddq xmm0, xmm0, xmm1
        emit4(cb, 0xC5, 0xF1, 0x73, 0xD8); emit1(cb, 0x08); // vpsrldq xmm1, xmm0, 8
        emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1); // vpaddq xmm0, xmm0, xmm1
        x_movq_r_xmm(cb, RAX, 0);
        emit3(cb, 0xC5, 0xF8, 0x77); // vzeroupper
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, RSI);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D); // jge done
        emit3(cb, 0x4C, 0x63, 0x07); // movsxd r8, dword [rdi]
        x_add_rr(cb, RAX, R8);
        emit4(cb, 0x48, 0x83, 0xC7, 0x04); // add rdi, 4
        emit4(cb, 0x48, 0x83, 0xC1, 0x01); // add rcx, 1
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        return true;
    }
    if (strcmp(name, "simd_i64_sum") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_mov_rr(cb, RSI, RAX);
        x_pop_reg(cb, RDI);
        emit4(cb, 0xC5, 0xFD, 0xEF, 0xC0); // vpxor ymm0, ymm0, ymm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, RDX, RSI);
        emit4(cb, 0x48, 0x83, 0xEA, 0x04); // sub rdx, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, RDX);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFE, 0x6F, 0x0F); // vmovdqu ymm1, [rdi]
        emit4(cb, 0xC5, 0xFD, 0xD4, 0xC1); // vpaddq ymm0, ymm0, ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x20); // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x04); // add rcx, 4
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit4(cb, 0xC4, 0xE3, 0x7D, 0x39); emit2(cb, 0xC1, 0x01);
        emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1);
        emit4(cb, 0xC5, 0xF1, 0x73, 0xD8); emit1(cb, 0x08);
        emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1);
        x_movq_r_xmm(cb, RAX, 0);
        emit3(cb, 0xC5, 0xF8, 0x77);
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, RSI);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit3(cb, 0x48, 0x03, 0x07); // add rax, [rdi]
        emit4(cb, 0x48, 0x83, 0xC7, 0x08);
        emit4(cb, 0x48, 0x83, 0xC1, 0x01);
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        return true;
    }
    if (strcmp(name, "simd_f64_dot") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // a
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // b
        cg_expr(cg, cg->ast->kids[off + 2]); x_mov_rr(cb, RDX, RAX); // n
        x_pop_reg(cb, RSI);
        x_pop_reg(cb, RDI);
        emit4(cb, 0xC5, 0xFD, 0x57, 0xC0); // vxorpd ymm0, ymm0, ymm0
        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
        x_mov_rr(cb, R8, RDX);
        emit4(cb, 0x49, 0x83, 0xE8, 0x04); // sub r8, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, R8);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFD, 0x10, 0x0F); // vmovupd ymm1, [rdi]
        emit4(cb, 0xC5, 0xF5, 0x59, 0x0E); // vmulpd ymm1, ymm1, [rsi]
        emit4(cb, 0xC5, 0xFD, 0x58, 0xC1); // vaddpd ymm0, ymm0, ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x20); // add rdi, 32
        emit4(cb, 0x48, 0x83, 0xC6, 0x20); // add rsi, 32
        emit4(cb, 0x48, 0x83, 0xC1, 0x04); // add rcx, 4
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit4(cb, 0xC4, 0xE3, 0x7D, 0x19); emit2(cb, 0xC1, 0x01); // vextractf128 xmm1, ymm0, 1
        emit4(cb, 0xC5, 0xF9, 0x58, 0xC1); // vaddpd xmm0, xmm0, xmm1
        emit4(cb, 0xC5, 0xF9, 0x7C, 0xC0); // vhaddpd xmm0, xmm0, xmm0
        emit3(cb, 0xC5, 0xF8, 0x77);       // vzeroupper
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, RDX);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF2, 0x0F, 0x10, 0x0F); // movsd xmm1, [rdi]
        emit4(cb, 0xF2, 0x0F, 0x59, 0x0E); // mulsd xmm1, [rsi]
        emit4(cb, 0xF2, 0x0F, 0x58, 0xC1); // addsd xmm0, xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x08);
        emit4(cb, 0x48, 0x83, 0xC6, 0x08);
        emit4(cb, 0x48, 0x83, 0xC1, 0x01);
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_movq_r_xmm(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "simd_f64_bcast_vv") == 0 && na == 5) {
        int64_t bop = cg->ast->nodes[cg->ast->kids[off + 4]].ival;
        uint8_t vop = (bop == 0) ? 0x58 : (bop == 1) ? 0x5C : (bop == 2) ? 0x59 : 0x5E;
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // dst
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // a
        cg_expr(cg, cg->ast->kids[off + 2]); x_push_rax(cb); // b
        cg_expr(cg, cg->ast->kids[off + 3]); x_mov_rr(cb, R8, RAX); // n
        x_pop_reg(cb, RDX); // b
        x_pop_reg(cb, RSI); // a
        x_pop_reg(cb, RDI); // dst
        emit3(cb, 0x48, 0x31, 0xC9); // xor rcx, rcx
        x_mov_rr(cb, R9, R8);
        emit4(cb, 0x49, 0x83, 0xE9, 0x04); // sub r9, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, R9);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFD, 0x10, 0x0E); // vmovupd ymm1, [rsi]
        emit4(cb, 0xC5, 0xF5, vop, 0x0A);  // v{add,sub,mul,div}pd ymm1, ymm1, [rdx]
        emit4(cb, 0xC5, 0xFD, 0x11, 0x0F); // vmovupd [rdi], ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x20);
        emit4(cb, 0x48, 0x83, 0xC6, 0x20);
        emit4(cb, 0x48, 0x83, 0xC2, 0x20);
        emit4(cb, 0x48, 0x83, 0xC1, 0x04);
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit3(cb, 0xC5, 0xF8, 0x77); // vzeroupper
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, R8);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF2, 0x0F, 0x10, 0x0E); // movsd xmm1, [rsi]
        emit4(cb, 0xF2, 0x0F, vop, 0x0A);  // {add,sub,mul,div}sd xmm1, [rdx]
        emit4(cb, 0xF2, 0x0F, 0x11, 0x0F); // movsd [rdi], xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x08);
        emit4(cb, 0x48, 0x83, 0xC6, 0x08);
        emit4(cb, 0x48, 0x83, 0xC2, 0x08);
        emit4(cb, 0x48, 0x83, 0xC1, 0x01);
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "simd_f64_bcast_vs") == 0 && na == 5) {
        int64_t bop = cg->ast->nodes[cg->ast->kids[off + 4]].ival;
        uint8_t vop = (bop == 0) ? 0x58 : (bop == 1) ? 0x5C : (bop == 2) ? 0x59 : 0x5E;
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // dst
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // a
        cg_expr(cg, cg->ast->kids[off + 2]); x_push_rax(cb); // scalar f64 bits
        cg_expr(cg, cg->ast->kids[off + 3]); x_mov_rr(cb, R8, RAX); // n
        x_pop_reg(cb, RAX); // scalar
        x_pop_reg(cb, RSI); // a
        x_pop_reg(cb, RDI); // dst
        x_movq_xmm_r(cb, 0, RAX); // xmm0 = scalar
        emit4(cb, 0xC4, 0xE2, 0x7D, 0x19); emit1(cb, 0xD0); // vbroadcastsd ymm2, xmm0
        emit3(cb, 0x48, 0x31, 0xC9); // xor rcx, rcx
        x_mov_rr(cb, R9, R8);
        emit4(cb, 0x49, 0x83, 0xE9, 0x04); // sub r9, 4
        uint32_t l_vec = cb->len;
        x_cmp_rr(cb, RCX, R9);
        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
        emit4(cb, 0xC5, 0xFD, 0x10, 0x0E); // vmovupd ymm1, [rsi]
        emit4(cb, 0xC5, 0xF5, vop, 0xCA);  // v{add,sub,mul,div}pd ymm1, ymm1, ymm2
        emit4(cb, 0xC5, 0xFD, 0x11, 0x0F); // vmovupd [rdi], ymm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x20);
        emit4(cb, 0x48, 0x83, 0xC6, 0x20);
        emit4(cb, 0x48, 0x83, 0xC1, 0x04);
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, l_vec);
        x_patch_rel32(cb, j_tail, cb->len);
        emit3(cb, 0xC5, 0xF8, 0x77); // vzeroupper
        x_movq_xmm_r(cb, 0, RAX); // reload xmm0 after vzeroupper
        uint32_t l_sc = cb->len;
        x_cmp_rr(cb, RCX, R8);
        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
        emit4(cb, 0xF2, 0x0F, 0x10, 0x0E); // movsd xmm1, [rsi]
        emit4(cb, 0xF2, 0x0F, vop, 0xC8);  // {add,sub,mul,div}sd xmm1, xmm0
        emit4(cb, 0xF2, 0x0F, 0x11, 0x0F); // movsd [rdi], xmm1
        emit4(cb, 0x48, 0x83, 0xC7, 0x08);
        emit4(cb, 0x48, 0x83, 0xC6, 0x08);
        emit4(cb, 0x48, 0x83, 0xC1, 0x01);
        uint32_t j_scb = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_scb, l_sc);
        x_patch_rel32(cb, j_done, cb->len);
        x_mov_ri64(cb, RAX, 0);
        return true;
    }
    if (strcmp(name, "vec_add4") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);       // dst
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb);       // a
        cg_expr(cg, cg->ast->kids[off + 2]); x_mov_rr(cb, RDX, RAX); // b
        x_pop_reg(cb, RSI);                                        // a
        x_pop_reg(cb, RAX);                                        // dst (return value)
        emit4(cb, 0xF3, 0x0F, 0x6F, 0x06);                         // movdqu xmm0, [rsi]
        emit4(cb, 0xF3, 0x0F, 0x6F, 0x0A);                         // movdqu xmm1, [rdx]
        emit4(cb, 0x66, 0x0F, 0xFE, 0xC1);                         // paddd xmm0, xmm1
        emit4(cb, 0xF3, 0x0F, 0x7F, 0x00);                         // movdqu [rax], xmm0
        return true;
    }
    if (cg_try_hw_scalar_builtin(cg, name, off, na)) return true;
    if (cg_try_hw_simd_builtin(cg, name, off, na)) return true;
    if (strcmp(name, "atomic_load") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_mov_rr(cb, RSI, RAX);
        x_pop_reg(cb, RDI);
        emit4(cb, 0x48, 0x8B, 0x04, 0x37); // mov rax, [rdi + rsi]
        return true;
    }
    if (strcmp(name, "atomic_store") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 2]);
        x_pop_reg(cb, RSI);
        x_pop_reg(cb, RDI);
        emit4(cb, 0x48, 0x87, 0x04, 0x37); // xchg [rdi + rsi], rax (seq_cst store)
        return true;
    }
    if (strcmp(name, "atomic_add") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 2]);
        x_pop_reg(cb, RSI);
        x_pop_reg(cb, RDI);
        emit1(cb, 0xF0); emit4(cb, 0x48, 0x0F, 0xC1, 0x04); emit1(cb, 0x37); // lock xadd [rdi + rsi], rax
        return true;
    }
    if (strcmp(name, "atomic_cas") == 0 && na == 4) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 2]); x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 3]); x_mov_rr(cb, RCX, RAX);
        x_pop_reg(cb, RAX); // expected
        x_pop_reg(cb, RSI);
        x_pop_reg(cb, RDI);
        emit1(cb, 0xF0); emit4(cb, 0x48, 0x0F, 0xB1, 0x0C); emit1(cb, 0x37); // lock cmpxchg [rdi + rsi], rcx
        return true;
    }
    if (strcmp(name, "fn_call1") == 0 && na == 2) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb);
        cg_expr(cg, cg->ast->kids[off + 1]); x_mov_rr(cb, RDI, RAX);
        x_pop_reg(cb, RAX);
        emit2(cb, 0xFF, 0xD0); // call rax
        return true;
    }
    if (strcmp(name, "rt_spawn") == 0 && na == 3) {
        cg_expr(cg, cg->ast->kids[off]);     x_push_rax(cb); // fn_ptr
        cg_expr(cg, cg->ast->kids[off + 1]); x_push_rax(cb); // arg
        cg_expr(cg, cg->ast->kids[off + 2]); x_mov_rr(cb, RDX, RAX); // stack_top
        x_pop_reg(cb, RSI); // arg
        x_pop_reg(cb, RDI); // fn_ptr
        // Reserve a 16-byte aligned 128-byte per-thread TLS header at top of child stack
        // with private arena/data-stack bump pointers and a link to shared BSS!
        emit4(cb, 0x48, 0x83, 0xE2, 0xF0); // and rdx, -16
        x_sub_ri(cb, RDX, 128);            // rdx = child_tls
        x_mov_ri64(cb, RAX, 0);
        x_store64(cb, RDX, BSS_ARENA_PTR, RAX);
        x_store64(cb, RDX, BSS_ARENA_END, RAX);
        x_store64(cb, RDX, BSS_ARENA_RES, RAX);
        x_store64(cb, RDX, BSS_DS_RES, RAX);
        x_store64(cb, RDX, BSS_DS_PTR, RAX);
        x_store64(cb, RDX, BSS_DS_END, RAX);
        x_load64(cb, RAX, R15, BSS_SHARED);
        x_store64(cb, RDX, BSS_SHARED, RAX);
        x_mov_ri64(cb, RAX, 1);
        x_store64(cb, RDX, BSS_ALIVE, RAX);
        emit3(cb, 0x4C, 0x8D, 0x52); emit1(cb, BSS_ALIVE); // lea r10, [rdx + BSS_ALIVE]
        emit4(cb, 0x48, 0x83, 0xEA, 0x10); // sub rdx, 16 (child stack below TLS header)
        emit3(cb, 0x48, 0x89, 0x3A);       // mov [rdx], rdi (fn_ptr)
        emit4(cb, 0x48, 0x89, 0x72, 0x08); // mov [rdx + 8], rsi (arg)
        x_mov_rr(cb, RSI, RDX);            // rsi = child_stack
        x_mov_ri64(cb, RDI, 0x00210F00);   // CLONE_VM|CLONE_FS|CLONE_FILES|CLONE_SIGHAND|CLONE_THREAD|CLONE_CHILD_CLEARTID
        emit2(cb, 0x31, 0xD2);             // xor edx, edx
        emit3(cb, 0x45, 0x31, 0xC0);       // xor r8d, r8d
        x_mov_ri64(cb, RAX, 56);           // SYS_clone
        x_syscall(cb);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_parent = x_jcc_placeholder(cb, 0x85); // jnz parent
        // Child thread: pop fn_ptr & arg, point R15 to private child_tls, keep RSP 16-byte aligned, call fn_ptr(arg)
        emit4(cb, 0x4C, 0x8D, 0x7C, 0x24); emit1(cb, 0x10); // lea r15, [rsp + 16] (child_tls; the stack grows below it)
        cg_emit_thread_memory_take(cb);
        emit4(cb, 0x48, 0x8B, 0x04, 0x24);       // mov rax, [rsp]
        emit4(cb, 0x48, 0x8B, 0x7C, 0x24); emit1(cb, 0x08); // mov rdi, [rsp + 8]
        emit4(cb, 0x48, 0x83, 0xC4, 0x10);       // add rsp, 16 (rsp == child_tls, 16-byte aligned!)
        emit2(cb, 0xFF, 0xD0);                   // call rax
        cg_emit_thread_memory_give(cg);
        emit2(cb, 0x31, 0xFF);                   // xor edi, edi
        x_mov_ri64(cb, RAX, 60);                 // SYS_exit (thread only!)
        x_syscall(cb);
        x_patch_rel32(cb, j_parent, cb->len);
        return true;
    }
    if (strcmp(name, "compile_spirv_words") == 0 && na == 2) {
        for (uint32_t i = 0; i < 2; i++) { cg_expr(cg, cg->ast->kids[off + i]); x_push_rax(cb); }
        x_pop_reg(cb, RSI);
        x_pop_reg(cb, RDI);
        x_load64(cb, RAX, R15, BSS_SHARED);
        x_load64(cb, RAX, RAX, BSS_COMPILE_SPV);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_zero = x_jcc_placeholder(cb, 0x84);
        x_call_c_aligned(cb);
        x_patch_rel32(cb, j_zero, cb->len);
        return true;
    }
    // Check if it's an enum/inductive constructor call `C(a0, a1, ...)`!
    CgVariant *cv = cg_find_variant(cg, n->sym);
    if (cv) {
        for (uint32_t i = 0; i < na; i++) {
            cg_expr(cg, cg->ast->kids[off + i]);
            x_push_rax(cb);
        }
        x_mov_ri64(cb, RDI, (int64_t)((na + 1) * 8));
        uint32_t pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
        x_mov_ri64(cb, RCX, cv->tag);
        x_store64(cb, RAX, 0, RCX);
        for (int i = (int)na - 1; i >= 0; i--) {
            x_pop_reg(cb, RCX);
            x_store64(cb, RAX, (i + 1) * 8, RCX);
        }
        return true;
    }
    return false;
}

static int cg_enter_loop(Cg *cg) {
    if (cg->loop_depth == MAX_LOOPS) {
        fprintf(stderr, "error[loop_depth]: more than %d loops inside each other\n", MAX_LOOPS);
        exit(1);
    }
    return cg->loop_depth++;
}

static void cg_emit_cleanups(Cg *cg, uint32_t from_count) {
    CodeBuf *cb = &cg->code;
    for (int i = (int)cg->cleanup_count - 1; i >= (int)from_count; i--) {
        CgCleanup *cl = &cg->cleanups[i];
        if (cl->kind == CLEANUP_DEFER) {
            cg_expr(cg, cl->node);
        } else if (cl->kind == CLEANUP_REGION) {
            x_load64(cb, RCX, RBP, cl->loc1);
            emit_ds_reset(cb);
        } else if (cl->kind == CLEANUP_PROVIDE) {
            x_load64(cb, RCX, RBP, cl->loc1);
            x_load64(cb, RDX, R15, BSS_SHARED);
            x_store64(cb, RDX, (int32_t)(BSS_SRV_TABLE + cl->loc2 * 8), RCX);
        }
    }
}

static void cg_emit_contract_trap(Cg *cg, uint32_t cond_nd, int64_t exit_code) {
    CodeBuf *cb = &cg->code;
    cg_expr(cg, cond_nd);
    x_test_rr(cb, RAX, RAX);
    uint32_t j_ok = x_jcc_placeholder(cb, 0x85); // jne ok
    x_mov_ri64(cb, RAX, 60); // SYS_exit
    x_mov_ri64(cb, RDI, exit_code);
    x_syscall(cb);
    x_patch_rel32(cb, j_ok, cb->len);
}

static void cg_expr(Cg *cg, uint32_t nd) {
    CodeBuf *cb = &cg->code;
    if (!nd) { x_mov_ri64(cb, RAX, 0); return; }

    Node *n = &cg->ast->nodes[nd];
    // -O2 Constant Folding (proved sound in AnTT `Lowering.cfold-sound`)
    if (cg->opt_level >= 2 && (n->kind == ND_BINOP || n->kind == ND_UNOP)) {
        int64_t cval = 0;
        if (cg_eval_const_cg(cg, nd, 0, &cval)) {
            x_mov_ri64(cb, RAX, cval);
            return;
        }
    }
    switch (n->kind) {
    case ND_INT:
    case ND_FLOAT:
    case ND_BOOL:
        x_mov_ri64(cb, RAX, n->ival);
        return;

    case ND_STR: {
        uint32_t sidx = cg_add_string(cg, n->sym);
        x_lea_rip(cb, RAX, 0);
        cg_add_str_reloc(cg, cb->len - 4, sidx);
        return;
    }

    case ND_IDENT: {
        int32_t off = cg_find_local(cg, n->sym, NULL);
        if (off != 0) {
            cg_load_loc(cb, RAX, off);
            return;
        }
        // Unit enum variant (0-arity constructor)
        CgVariant *cv = cg_find_variant(cg, n->sym);
        if (cv) {
            x_mov_ri64(cb, RDI, 8);
            uint32_t pos = x_call_placeholder(cb);
            cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
            x_mov_ri64(cb, RCX, cv->tag);
            x_store64(cb, RAX, 0, RCX);
            return;
        }
        // Function pointer reference (`Task.spawn(worker, arg)`)
        if (cg_find_fn(cg, n->sym)) {
            x_lea_rip(cb, RAX, 0);
            if (cg->fn_addr_reloc_count < 128) {
                cg->fn_addr_relocs[cg->fn_addr_reloc_count++] = (FnAddrReloc){ cb->len - 4, n->sym };
            }
            return;
        }
        x_mov_ri64(cb, RAX, 0);
        return;
    }

    case ND_MOVE:
        cg_expr(cg, n->a);
        return;

    case ND_QUOTE:
        cg_emit_code_node(cg, n->a);
        return;

    case ND_SPLICE:
        cg_expr(cg, n->a);
        return;

    case ND_UNOP:
        cg_expr(cg, n->a);
        if (n->op == TOK_MINUS) {
            if (n->flags & 1) {
                x_mov_ri64(cb, RCX, (int64_t)0x8000000000000000ULL);
                x_xor_rr(cb, RAX, RCX);
            } else {
                x_neg(cb, RAX);
            }
        } else if (n->op == TOK_BANG) {
            x_test_rr(cb, RAX, RAX);
            x_setcc_al(cb, 0x94); // sete
        }
        return;

    case ND_BINOP: {
        if (n->flags & 1) {
            if (cg->opt_level >= 2 && cg_is_simple(cg, n->b)) {
                cg_expr(cg, n->a);
                cg_emit_simple_to(cg, n->b, RCX);
            } else {
                cg_expr(cg, n->a);
                x_push_rax(cb);
                cg_expr(cg, n->b);
                x_mov_rr(cb, RCX, RAX);
                x_pop_reg(cb, RAX);
            }
            x_movq_xmm_r(cb, 0, RAX);
            x_movq_xmm_r(cb, 1, RCX);
            if (n->op == TOK_PLUS) { x_sd_rr(cb, 0x58, 0, 1); x_movq_r_xmm(cb, RAX, 0); return; }
            if (n->op == TOK_MINUS) { x_sd_rr(cb, 0x5C, 0, 1); x_movq_r_xmm(cb, RAX, 0); return; }
            if (n->op == TOK_STAR) { x_sd_rr(cb, 0x59, 0, 1); x_movq_r_xmm(cb, RAX, 0); return; }
            if (n->op == TOK_SLASH) { x_sd_rr(cb, 0x5E, 0, 1); x_movq_r_xmm(cb, RAX, 0); return; }
            x_ucomisd(cb, 0, 1);
            if (n->op == TOK_EQEQ) {
                emit3(cb, 0x0F, 0x94, 0xC0); // sete al
                emit3(cb, 0x0F, 0x9B, 0xC1); // setnp cl
                emit2(cb, 0x20, 0xC8);       // and al, cl
                emit4(cb, 0x48, 0x0F, 0xB6, 0xC0);
            } else if (n->op == TOK_NEQ) {
                emit3(cb, 0x0F, 0x95, 0xC0); // setne al
                emit3(cb, 0x0F, 0x9A, 0xC1); // setp cl
                emit2(cb, 0x08, 0xC8);       // or al, cl
                emit4(cb, 0x48, 0x0F, 0xB6, 0xC0);
            } else if (n->op == TOK_LT) {
                x_ucomisd(cb, 1, 0); x_setcc_al(cb, 0x97); // seta (b > a, false on NaN)
            } else if (n->op == TOK_LE) {
                x_ucomisd(cb, 1, 0); x_setcc_al(cb, 0x93); // setae (b >= a, false on NaN)
            } else if (n->op == TOK_GT) {
                x_setcc_al(cb, 0x97); // seta (a > b, false on NaN)
            } else if (n->op == TOK_GE) {
                x_setcc_al(cb, 0x93); // setae (a >= b, false on NaN)
            }
            return;
        }
        // Short-circuit && and ||
        if (n->op == TOK_ANDAND) {
            cg_expr(cg, n->a);
            x_test_rr(cb, RAX, RAX);
            uint32_t j_false = x_jcc_placeholder(cb, 0x84);
            cg_expr(cg, n->b);
            x_test_rr(cb, RAX, RAX);
            x_setcc_al(cb, 0x95); // setne
            uint32_t j_end = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_false, cb->len);
            x_mov_ri64(cb, RAX, 0);
            x_patch_rel32(cb, j_end, cb->len);
            return;
        }
        if (n->op == TOK_OROR) {
            cg_expr(cg, n->a);
            x_test_rr(cb, RAX, RAX);
            uint32_t j_true = x_jcc_placeholder(cb, 0x85);
            cg_expr(cg, n->b);
            x_test_rr(cb, RAX, RAX);
            x_setcc_al(cb, 0x95);
            uint32_t j_end = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j_true, cb->len);
            x_mov_ri64(cb, RAX, 1);
            x_patch_rel32(cb, j_end, cb->len);
            return;
        }
        if (cg->opt_level >= 2) {
            if (n->op == TOK_EQEQ || n->op == TOK_NEQ || n->op == TOK_LT ||
                n->op == TOK_LE || n->op == TOK_GT || n->op == TOK_GE) {
                cg_emit_cmp(cg, n->a, n->b);
                uint8_t cc = (n->op == TOK_EQEQ) ? 0x94 : (n->op == TOK_NEQ) ? 0x95 :
                             (n->op == TOK_LT) ? 0x9C : (n->op == TOK_LE) ? 0x9E :
                             (n->op == TOK_GT) ? 0x9F : 0x9D;
                x_setcc_al(cb, cc);
                return;
            }
            int64_t imm;
            if (cg_eval_const_cg(cg, n->b, 0, &imm)) {
                if (n->op == TOK_PLUS && x_is_i32(imm)) {
                    cg_expr(cg, n->a); if (imm != 0) x_add_ri(cb, RAX, (int32_t)imm); return;
                }
                if (n->op == TOK_MINUS && x_is_i32(imm)) {
                    cg_expr(cg, n->a); if (imm != 0) x_sub_ri(cb, RAX, (int32_t)imm); return;
                }
                if (n->op == TOK_STAR) {
                    if (imm == 0) { cg_expr(cg, n->a); x_mov_ri64(cb, RAX, 0); return; }
                    if (imm == 1) { cg_expr(cg, n->a); return; }
                    int p2 = cg_log2_pow2(imm);
                    if (p2 > 0) { cg_expr(cg, n->a); x_shift_ri(cb, 4, RAX, p2); return; }
                    if (x_is_i32(imm)) { cg_expr(cg, n->a); x_imul_ri(cb, RAX, RAX, (int32_t)imm); return; }
                }
                if (n->op == TOK_AMP && x_is_i32(imm)) {
                    cg_expr(cg, n->a); x_alu_ri(cb, 4, RAX, (int32_t)imm); return;
                }
                if (n->op == TOK_PIPE && x_is_i32(imm)) {
                    cg_expr(cg, n->a); if (imm != 0) x_alu_ri(cb, 1, RAX, (int32_t)imm); return;
                }
                if (n->op == TOK_CARET && x_is_i32(imm)) {
                    cg_expr(cg, n->a); if (imm != 0) x_alu_ri(cb, 6, RAX, (int32_t)imm); return;
                }
                if (n->op == TOK_SHL && imm >= 0 && imm < 64) {
                    cg_expr(cg, n->a); x_shift_ri(cb, 4, RAX, (int)imm); return;
                }
                if (n->op == TOK_SHR && imm >= 0 && imm < 64) {
                    cg_expr(cg, n->a); x_shift_ri(cb, 5, RAX, (int)imm); return;
                }
                if ((n->op == TOK_SLASH || n->op == TOK_PERCENT) && imm >= 2 && imm <= 1000000000) {
                    cg_expr(cg, n->a);
                    int64_t magic_m = 0;
                    int magic_s = 0;
                    cg_magic_s64(imm, &magic_m, &magic_s);
                    x_mov_rr(cb, R8, RAX);      // r8 = n
                    x_mov_ri64(cb, RCX, magic_m);
                    emit3(cb, 0x48, 0xF7, 0xE9); // imul rcx -> rdx:rax = n * magic_m
                    if (magic_m < 0) x_add_rr(cb, RDX, R8);
                    if (magic_s > 0) x_shift_ri(cb, 7, RDX, magic_s); // sar rdx, magic_s
                    x_mov_rr(cb, RCX, R8);
                    x_shift_ri(cb, 5, RCX, 63);  // shr rcx, 63 (sign bit)
                    x_add_rr(cb, RDX, RCX);      // rdx = exact signed quotient n / imm
                    if (n->op == TOK_SLASH) {
                        x_mov_rr(cb, RAX, RDX);
                    } else {
                        x_imul_ri(cb, RDX, RDX, (int32_t)imm);
                        x_mov_rr(cb, RAX, R8);
                        x_sub_rr(cb, RAX, RDX);
                    }
                    return;
                }
            }
            if (cg_is_simple(cg, n->b)) {
                cg_expr(cg, n->a);
                cg_emit_simple_to(cg, n->b, RCX);
                switch (n->op) {
                case TOK_PLUS:    x_add_rr(cb, RAX, RCX); break;
                case TOK_MINUS:   x_sub_rr(cb, RAX, RCX); break;
                case TOK_STAR:    x_imul_rr(cb, RAX, RCX); break;
                case TOK_SLASH:   emit2(cb, 0x48, 0x99); emit3(cb, 0x48, 0xF7, 0xF9); break;
                case TOK_PERCENT: emit2(cb, 0x48, 0x99); emit3(cb, 0x48, 0xF7, 0xF9); x_mov_rr(cb, RAX, RDX); break;
                case TOK_AMP:     x_and_rr(cb, RAX, RCX); break;
                case TOK_PIPE:    x_or_rr(cb, RAX, RCX); break;
                case TOK_CARET:   x_xor_rr(cb, RAX, RCX); break;
                case TOK_SHL:     x_shl_cl(cb, RAX); break;
                case TOK_SHR:     x_shr_cl(cb, RAX); break;
                default: break;
                }
                return;
            }
        }
        cg_expr(cg, n->a);
        x_push_rax(cb);
        cg_expr(cg, n->b);
        x_mov_rr(cb, RCX, RAX); // rhs in rcx
        x_pop_reg(cb, RAX);     // lhs in rax
        switch (n->op) {
        case TOK_PLUS:  x_add_rr(cb, RAX, RCX); break;
        case TOK_MINUS: x_sub_rr(cb, RAX, RCX); break;
        case TOK_STAR:  x_imul_rr(cb, RAX, RCX); break;
        case TOK_SLASH:
            emit2(cb, 0x48, 0x99); // cqo
            emit3(cb, 0x48, 0xF7, 0xF9); // idiv rcx
            break;
        case TOK_PERCENT:
            emit2(cb, 0x48, 0x99); // cqo
            emit3(cb, 0x48, 0xF7, 0xF9); // idiv rcx
            x_mov_rr(cb, RAX, RDX);
            break;
        case TOK_AMP:   x_and_rr(cb, RAX, RCX); break;
        case TOK_PIPE:  x_or_rr(cb, RAX, RCX); break;
        case TOK_CARET: x_xor_rr(cb, RAX, RCX); break;
        case TOK_SHL:   x_shl_cl(cb, RAX); break;
        case TOK_SHR:   x_shr_cl(cb, RAX); break;
        case TOK_EQEQ:  x_cmp_rr(cb, RAX, RCX); x_setcc_al(cb, 0x94); break;
        case TOK_NEQ:   x_cmp_rr(cb, RAX, RCX); x_setcc_al(cb, 0x95); break;
        case TOK_LT:    x_cmp_rr(cb, RAX, RCX); x_setcc_al(cb, 0x9C); break;
        case TOK_LE:    x_cmp_rr(cb, RAX, RCX); x_setcc_al(cb, 0x9E); break;
        case TOK_GT:    x_cmp_rr(cb, RAX, RCX); x_setcc_al(cb, 0x9F); break;
        case TOK_GE:    x_cmp_rr(cb, RAX, RCX); x_setcc_al(cb, 0x9D); break;
        default: break;
        }
        return;
    }

    case ND_STRUCT_LIT: {
        CgStruct *st = cg_find_struct(cg, n->sym);
        uint32_t nf = st ? st->field_count : n->kids_len;
        if (nf == 0) nf = 1;
        x_mov_ri64(cb, RDI, (int64_t)(nf * 8));
        uint32_t pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, pos, SYM_RT_ALLOC);
        x_push_rax(cb); // struct ptr
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t fnd = cg->ast->kids[n->kids_off + i];
            int foff = cg_find_field_offset(cg, n->sym, cg->ast->nodes[fnd].sym, n->line);
            if (foff < 0) foff = (int)(i * 8);
            cg_expr(cg, cg->ast->nodes[fnd].a);
            x_load64(cb, RCX, RSP, 0);
            x_store64(cb, RCX, foff, RAX);
        }
        x_pop_reg(cb, RAX);
        return;
    }

    case ND_FIELD_GET: {
        uint32_t ty_hint = n->sym2 ? n->sym2 : cg_infer_expr_ty(cg, n->a);
        int foff = cg_find_field_offset(cg, ty_hint, n->sym, n->line);
        if (foff < 0) foff = 0;
        cg_expr(cg, n->a);
        x_load64(cb, RAX, RAX, foff);
        return;
    }

    case ND_INDEX: {
        if (cg->opt_level >= 2 && cg->ast->nodes[n->a].kind == ND_IDENT) {
            uint32_t asym = cg->ast->nodes[n->a].sym;
            int32_t aoff = cg_find_local(cg, asym, NULL);
            if (aoff != 0) {
                bool cached_data = ((n->op == 0 || n->op == 4) && (n->flags & 1) && cg->licm_active && asym == cg->licm_vec_sym);
                if (cached_data && cg->ast->nodes[n->b].kind == ND_IDENT) {
                    int32_t ioff = cg_find_local(cg, cg->ast->nodes[n->b].sym, NULL);
                    if (ioff > 0) {
                        if (n->op == 4) x_load32s_sib(cb, RAX, R11, ioff);
                        else x_load64_sib(cb, RAX, R11, ioff, 3);
                        return;
                    }
                }
                cg_expr(cg, n->b);
                if (cached_data) {
                    if (n->op == 4) x_load32s_sib(cb, RAX, R11, RAX);
                    else x_load64_sib(cb, RAX, R11, RAX, 3);
                    return;
                }
                cg_load_loc(cb, RCX, aoff);
                if (n->op == 1) {
                    if (!(n->flags & 1)) {
                        emit3(cb, 0x48, 0x85, 0xC0);       // test rax, rax
                        emit2(cb, 0x78, 0x12);             // js trap (+18)
                        emit2(cb, 0x31, 0xD2);             // xor edx, edx
                        emit4(cb, 0x80, 0x3C, 0x11, 0x00); // cmp byte [rcx + rdx], 0
                        emit2(cb, 0x74, 0x0A);             // je trap (+10)
                        emit3(cb, 0x48, 0x39, 0xC2);       // cmp rdx, rax
                        emit2(cb, 0x74, 0x11);             // je ok (+17)
                        emit3(cb, 0x48, 0xFF, 0xC2);       // inc rdx
                        emit2(cb, 0xEB, 0xF0);             // jmp loop (-16)
                        emit1(cb, 0xBF); emit_u32(cb, 104);
                        emit1(cb, 0xB8); emit_u32(cb, 231);
                        emit2(cb, 0x0F, 0x05);
                    }
                    emit4(cb, 0x48, 0x0F, 0xB6, 0x04);
                    emit1(cb, 0x01);
                } else {
                    if (!(n->flags & 1)) {
                        emit4(cb, 0x48, 0x3B, 0x41, 0x08); // cmp rax, [rcx + 8]
                        emit2(cb, 0x72, 0x0C);             // jb +12
                        emit1(cb, 0xBF); emit_u32(cb, 104);
                        emit1(cb, 0xB8); emit_u32(cb, 231);
                        emit2(cb, 0x0F, 0x05);
                    }
                    x_load64(cb, RCX, RCX, 0);
                    if (n->op == 2) {
                        emit4(cb, 0x48, 0x0F, 0xB6, 0x04);
                        emit1(cb, 0x01);
                    } else if (n->op == 4) {
                        x_load32s_sib(cb, RAX, RCX, RAX);
                    } else {
                        emit4(cb, 0x48, 0x8B, 0x04, 0xC1);
                    }
                }
                return;
            }
        }
        cg_expr(cg, n->a);
        x_push_rax(cb);
        cg_expr(cg, n->b);
        x_pop_reg(cb, RCX);
        if (n->op == 1) {
            if (!(n->flags & 1)) {
                emit3(cb, 0x48, 0x85, 0xC0);       // test rax, rax
                emit2(cb, 0x78, 0x12);             // js trap (+18)
                emit2(cb, 0x31, 0xD2);             // xor edx, edx
                emit4(cb, 0x80, 0x3C, 0x11, 0x00); // cmp byte [rcx + rdx], 0
                emit2(cb, 0x74, 0x0A);             // je trap (+10)
                emit3(cb, 0x48, 0x39, 0xC2);       // cmp rdx, rax
                emit2(cb, 0x74, 0x11);             // je ok (+17)
                emit3(cb, 0x48, 0xFF, 0xC2);       // inc rdx
                emit2(cb, 0xEB, 0xF0);             // jmp loop (-16)
                emit1(cb, 0xBF); emit_u32(cb, 104);
                emit1(cb, 0xB8); emit_u32(cb, 231);
                emit2(cb, 0x0F, 0x05);
            }
            // String byte indexing `s[i]`: movzx rax, byte [rcx + rax]
            emit4(cb, 0x48, 0x0F, 0xB6, 0x04);
            emit1(cb, 0x01);
        } else {
            // Runtime bounds-check trap (exit 104) when index is not statically proved by BCE
            if (!(n->flags & 1)) {
                emit4(cb, 0x48, 0x3B, 0x41, 0x08); // cmp rax, [rcx + 8]
                emit2(cb, 0x72, 0x0C);             // jb +12
                emit1(cb, 0xBF); emit_u32(cb, 104); // mov edi, 104
                emit1(cb, 0xB8); emit_u32(cb, 231); // mov eax, 231 (SYS_exit_group)
                emit2(cb, 0x0F, 0x05);             // syscall
            }
            x_load64(cb, RCX, RCX, 0);
            if (n->op == 2) {
                emit4(cb, 0x48, 0x0F, 0xB6, 0x04);
                emit1(cb, 0x01);
            } else if (n->op == 4) {
                x_load32s_sib(cb, RAX, RCX, RAX);
            } else {
                emit4(cb, 0x48, 0x8B, 0x04, 0xC1);
            }
        }
        return;
    }

    case ND_CALL: {
        if (cg_try_builtin_call(cg, n)) return;
        // Extern FFI call (`extern "lib..." { fn ... }`) via SysV x86-64 ABI
        if (n->op == 0 && cg->extern_count > 0) {
            int ext_idx = -1;
            for (uint32_t ei = 0; ei < cg->extern_count; ei++) {
                if (cg->externs[ei].fn_sym == n->sym) { ext_idx = (int)ei; break; }
            }
            if (ext_idx >= 0) {
                Node *efn = &cg->ast->nodes[cg->externs[ext_idx].node];
                uint32_t sym_f64 = strpool_intern_cstr(cg->ast->sp, "f64");
                uint32_t na = n->kids_len;
                if (na > 64) {
                    if (cg->diag) diag_error(cg->diag, cg->ast->filename, n->line, "ffi_too_many_args",
                                             "extern FFI call exceeds 64-argument limit");
                    return;
                }
                uint8_t arg_cls[64];  // 0=GPR reg, 1=XMM reg, 2=stack slot
                uint8_t arg_slot[64];
                uint32_t n_gpr = 0, n_xmm = 0, n_stack = 0;
                for (uint32_t i = 0; i < na; i++) {
                    bool fp = (i < efn->kids_len && cg->ast->nodes[cg->ast->kids[efn->kids_off + i]].sym2 == sym_f64);
                    if (fp) {
                        if (n_xmm < 8) { arg_cls[i] = 1; arg_slot[i] = (uint8_t)n_xmm++; }
                        else { arg_cls[i] = 2; arg_slot[i] = (uint8_t)n_stack++; }
                    } else {
                        if (n_gpr < 6) { arg_cls[i] = 0; arg_slot[i] = (uint8_t)n_gpr++; }
                        else { arg_cls[i] = 2; arg_slot[i] = (uint8_t)n_stack++; }
                    }
                }
                for (uint32_t i = 0; i < na; i++) {
                    cg_expr(cg, cg->ast->kids[n->kids_off + i]);
                    x_push_rax(cb);
                }
                // Preserve RBX as anchor to evaluated args; align RSP to 16 bytes including stack args!
                x_push(cb, RBX);
                x_mov_rr(cb, RBX, RSP);
                emit4(cb, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
                if (n_stack & 1U) x_sub_ri(cb, RSP, 8);
                for (int s = (int)n_stack - 1; s >= 0; s--) {
                    for (uint32_t i = 0; i < na; i++) {
                        if (arg_cls[i] == 2 && arg_slot[i] == (uint8_t)s) {
                            x_load64(cb, RAX, RBX, (int32_t)(8 + (na - 1 - i) * 8));
                            x_push_rax(cb);
                            break;
                        }
                    }
                }
                for (uint32_t i = 0; i < na; i++) {
                    int32_t disp = (int32_t)(8 + (na - 1 - i) * 8);
                    if (arg_cls[i] == 1) {
                        x_load64(cb, RAX, RBX, disp);
                        x_movq_xmm_r(cb, (int)arg_slot[i], RAX);
                    } else if (arg_cls[i] == 0) {
                        x_load64(cb, ARG_REGS[arg_slot[i]], RBX, disp);
                    }
                }
                x_load64(cb, R11, R15, BSS_SHARED);
                x_load64(cb, R11, R11, (int32_t)(BSS_EXTERN_TABLE + (uint32_t)ext_idx * 8U));
                x_mov_ri64(cb, RAX, (int64_t)n_xmm); // SysV ABI %al = number of XMM args (0..8)
                emit3(cb, 0x41, 0xFF, 0xD3);       // call r11
                x_mov_rr(cb, RSP, RBX);
                x_pop(cb, RBX);
                if (na > 0) x_add_ri(cb, RSP, (int32_t)(na * 8));
                if (efn->sym2 == sym_f64) {
                    x_movq_r_xmm(cb, RAX, 0);
                }
                return;
            }
        }
        if (cg_try_inline(cg, n)) return;

        // Resolve active provider if op == 3 (inside a `needs { S }` fn) or op == 2
        uint32_t target_sym = n->sym;
        uint32_t start_arg = (n->op == 2 || n->op == 3) ? 1 : 0;
        int srv_slot = -1;
        if (n->op == 3 && cg->ast->nodes[n->a].kind == ND_IDENT) {
            uint32_t srv = cg->ast->nodes[n->a].sym;
            srv_slot = cg_find_srv_slot(cg, srv, n->sym);
        }

        uint32_t na = (n->kids_len > start_arg) ? (n->kids_len - start_arg) : 0;
        uint32_t stack_args = (na > 6) ? (na - 6) : 0;

        bool fast_args = false;
        if (cg->opt_level >= 2 && na <= 6) {
            if (na == 0) {
                fast_args = true;
            } else if (na == 1) {
                cg_expr(cg, cg->ast->kids[n->kids_off + start_arg]);
                x_mov_rr(cb, ARG_REGS[0], RAX);
                fast_args = true;
            } else {
                bool all_s = true;
                for (uint32_t i = 0; i < na; i++) {
                    if (!cg_is_simple(cg, cg->ast->kids[n->kids_off + start_arg + i])) { all_s = false; break; }
                }
                if (all_s) {
                    for (uint32_t i = 0; i < na; i++) {
                        cg_emit_simple_to(cg, cg->ast->kids[n->kids_off + start_arg + i], ARG_REGS[i]);
                    }
                    fast_args = true;
                }
            }
        }
        // Evaluate all arguments left-to-right onto stack, then pop into ABI slots.
        // Note: for na > 6, na + stack_args = 6 + 2*stack_args is ALWAYS even (16-byte aligned)!
        if (!fast_args) {
            for (uint32_t i = 0; i < na; i++) {
                cg_expr(cg, cg->ast->kids[n->kids_off + start_arg + i]);
                x_push_rax(cb);
            }
        }
        if (na <= 6) {
            if (!fast_args) {
                for (int i = (int)na - 1; i >= 0; i--) x_pop_reg(cb, ARG_REGS[i]);
            }
            if (srv_slot >= 0) {
                x_load64(cb, RAX, R15, BSS_SHARED);
                x_load64(cb, RAX, RAX, (int32_t)(BSS_SRV_TABLE + srv_slot * 8));
                x_call_reg(cb, RAX);
            } else {
                uint32_t pos = x_call_placeholder(cb);
                cg_add_call_reloc(cg, pos, target_sym);
            }
        } else {
            // arg[k] is at [rsp + (na - 1 - k)*8]
            for (int i = 0; i < 6; i++) {
                x_load64(cb, ARG_REGS[i], RSP, (int32_t)((na - 1 - (uint32_t)i) * 8));
            }
            // Push stack args in reverse (arg[na-1] down to arg[6])
            for (int i = (int)na - 1; i >= 6; i--) {
                int32_t cur_off = (int32_t)(((na - 1 - (uint32_t)i) + (na - 1 - (uint32_t)i)) * 8);
                x_load64(cb, RAX, RSP, cur_off);
                x_push_rax(cb);
            }
            if (srv_slot >= 0) {
                x_load64(cb, RAX, R15, BSS_SHARED);
                x_load64(cb, RAX, RAX, (int32_t)(BSS_SRV_TABLE + srv_slot * 8));
                x_call_reg(cb, RAX);
            } else {
                uint32_t pos = x_call_placeholder(cb);
                cg_add_call_reloc(cg, pos, target_sym);
            }
            x_add_ri(cb, RSP, (int32_t)((na + stack_args) * 8));
        }
        return;
    }

    case ND_IF: {
        uint32_t j_else = cg_jcc_false(cg, n->a);
        cg_expr(cg, n->b);
        uint32_t j_end = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_else, cb->len);
        if (n->c) cg_expr(cg, n->c);
        else x_mov_ri64(cb, RAX, 0);
        x_patch_rel32(cb, j_end, cb->len);
        return;
    }

    case ND_MATCH: {
        cg_expr(cg, n->a);
        int32_t sc_off = cg_alloc_local(cg, 0, 0);
        x_store64(cb, RBP, sc_off, RAX);

        uint32_t sym_str_eq = strpool_intern_cstr(cg->ast->sp, "str_eq");
        uint32_t end_jumps[128];
        uint32_t n_ends = 0;

        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t arm = cg->ast->kids[n->kids_off + i];
            Node *an = &cg->ast->nodes[arm];
            uint32_t j_next = 0;
            uint32_t j_guard = 0;
            bool is_wild = false;
            bool has_guard = (an->b != 0);

            if (!an->c) {
                uint32_t jp = cg_emit_pat_test(cg, an, sc_off, sym_str_eq, false);
                if (jp == 0) is_wild = true;
                else j_next = jp;
            } else {
                uint32_t match_jumps[64];
                uint32_t n_mj = 0;
                bool saw_wild = false;
                uint32_t pat = arm;
                while (pat) {
                    Node *pn = &cg->ast->nodes[pat];
                    uint32_t jp = cg_emit_pat_test(cg, pn, sc_off, sym_str_eq, true);
                    if (jp == 0) {
                        saw_wild = true;
                        break;
                    }
                    if (n_mj < 64) match_jumps[n_mj++] = jp;
                    pat = pn->c;
                }
                if (!saw_wild) {
                    j_next = x_jmp_placeholder(cb);
                } else {
                    is_wild = true;
                }
                for (uint32_t m = 0; m < n_mj; m++) x_patch_rel32(cb, match_jumps[m], cb->len);
            }

            uint32_t saved_l = cg->local_count;
            for (uint32_t b = 0; b < an->kids_len; b++) {
                uint32_t bsym = cg->ast->nodes[cg->ast->kids[an->kids_off + b]].sym;
                int32_t boff = cg_alloc_local(cg, bsym, 0);
                x_load64(cb, RAX, RBP, sc_off);
                x_load64(cb, RAX, RAX, (int32_t)((b + 1) * 8));
                x_store64(cb, RBP, boff, RAX);
            }
            if (has_guard) {
                j_guard = cg_jcc_false(cg, an->b);
            }
            cg_expr(cg, an->a);
            cg->local_count = saved_l;

            if (n_ends < 128) end_jumps[n_ends++] = x_jmp_placeholder(cb);
            if (!is_wild) x_patch_rel32(cb, j_next, cb->len);
            if (has_guard) x_patch_rel32(cb, j_guard, cb->len);
        }
        x_mov_ri64(cb, RAX, 0);
        for (uint32_t i = 0; i < n_ends; i++) x_patch_rel32(cb, end_jumps[i], cb->len);
        return;
    }

    case ND_QUERY: {
        // Declarative Datalog query: query rel(a, b) -> 1/0 if b!=0, else count of matching tuples!
        uint64_t rel_id = (uint64_t)n->sym;
        x_mov_ri64(cb, RDI, (int64_t)rel_id);
        x_push(cb, RDI);
        cg_expr(cg, n->a);
        x_push_rax(cb);
        if (n->b) {
            cg_expr(cg, n->b);
            x_push_rax(cb);
            x_mov_ri64(cb, RCX, 1); // exists mode
        } else {
            x_mov_ri64(cb, RAX, 0);
            x_push_rax(cb);
            x_mov_ri64(cb, RCX, 0); // count mode
        }
        x_pop_reg(cb, RDX); // b
        x_pop_reg(cb, RSI); // a
        x_pop_reg(cb, RDI); // rel_id
        uint32_t pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, pos, SYM_RT_DL_QUERY);
        return;
    }

    case ND_BLOCK: {
        // Fast path for desugared `a[i] <-> a[j]` (4-stmt block): 4 instructions, 0 stack slots!
        if (cg->opt_level >= 2 && n->op == 0 && n->kids_len == 4) {
            const Node *s0 = &cg->ast->nodes[cg->ast->kids[n->kids_off + 0]];
            const Node *s1 = &cg->ast->nodes[cg->ast->kids[n->kids_off + 1]];
            const Node *s2 = &cg->ast->nodes[cg->ast->kids[n->kids_off + 2]];
            const Node *s3 = &cg->ast->nodes[cg->ast->kids[n->kids_off + 3]];
            if (s0->kind == ND_LET && s1->kind == ND_LET && s0->sym != s1->sym &&
                s2->kind == ND_ASSIGN && s2->op == TOK_ASSIGN &&
                s3->kind == ND_ASSIGN && s3->op == TOK_ASSIGN &&
                cg->ast->nodes[s0->a].kind == ND_INDEX && cg->ast->nodes[s0->a].op == 0 &&
                cg->ast->nodes[s1->a].kind == ND_INDEX && cg->ast->nodes[s1->a].op == 0 &&
                cg->ast->nodes[s2->a].kind == ND_INDEX && cg->ast->nodes[s2->a].op == 0 &&
                cg->ast->nodes[s3->a].kind == ND_INDEX && cg->ast->nodes[s3->a].op == 0 &&
                cg->ast->nodes[s2->b].kind == ND_IDENT && cg->ast->nodes[s2->b].sym == s1->sym &&
                cg->ast->nodes[s3->b].kind == ND_IDENT && cg->ast->nodes[s3->b].sym == s0->sym) {
                const Node *ix0 = &cg->ast->nodes[s0->a];
                const Node *ix1 = &cg->ast->nodes[s1->a];
                const Node *ix2 = &cg->ast->nodes[s2->a];
                const Node *ix3 = &cg->ast->nodes[s3->a];
                if (cg->ast->nodes[ix0->a].kind == ND_IDENT && cg->ast->nodes[ix0->b].kind == ND_IDENT &&
                    cg->ast->nodes[ix1->a].kind == ND_IDENT && cg->ast->nodes[ix1->b].kind == ND_IDENT &&
                    cg->ast->nodes[ix2->a].kind == ND_IDENT && cg->ast->nodes[ix2->b].kind == ND_IDENT &&
                    cg->ast->nodes[ix3->a].kind == ND_IDENT && cg->ast->nodes[ix3->b].kind == ND_IDENT) {
                    uint32_t asym = cg->ast->nodes[ix0->a].sym;
                    uint32_t isym = cg->ast->nodes[ix0->b].sym;
                    uint32_t jsym = cg->ast->nodes[ix1->b].sym;
                    if (cg->ast->nodes[ix1->a].sym == asym &&
                        cg->ast->nodes[ix2->a].sym == asym && cg->ast->nodes[ix2->b].sym == isym &&
                        cg->ast->nodes[ix3->a].sym == asym && cg->ast->nodes[ix3->b].sym == jsym) {
                        int32_t aoff = cg_find_local(cg, asym, NULL);
                        int32_t ioff = cg_find_local(cg, isym, NULL);
                        int32_t joff = cg_find_local(cg, jsym, NULL);
                        if (aoff != 0 && ioff != 0 && joff != 0) {
                            int base_r = RCX;
                            if (cg->licm_active && asym == cg->licm_vec_sym) {
                                base_r = R11;
                            } else {
                                cg_load_loc(cb, RCX, aoff);
                                x_load64(cb, RCX, RCX, 0);
                            }
                            int ir = (ioff > 0) ? ioff : R8;
                            int jr = (joff > 0) ? joff : R9;
                            if (ioff < 0) x_load64(cb, R8, RBP, ioff);
                            if (joff < 0) x_load64(cb, R9, RBP, joff);
                            if (!(ix0->flags & 1) || !(ix1->flags & 1) || !(ix2->flags & 1) || !(ix3->flags & 1)) {
                                cg_load_loc(cb, RDX, aoff);
                                x_load64(cb, RDX, RDX, 8); // rdx = a.len
                                if (!(ix0->flags & 1) || !(ix2->flags & 1)) {
                                    x_cmp_rr(cb, ir, RDX);
                                    emit2(cb, 0x72, 0x0C);
                                    emit1(cb, 0xBF); emit_u32(cb, 104);
                                    emit1(cb, 0xB8); emit_u32(cb, 231);
                                    emit2(cb, 0x0F, 0x05);
                                }
                                if (!(ix1->flags & 1) || !(ix3->flags & 1)) {
                                    x_cmp_rr(cb, jr, RDX);
                                    emit2(cb, 0x72, 0x0C);
                                    emit1(cb, 0xBF); emit_u32(cb, 104);
                                    emit1(cb, 0xB8); emit_u32(cb, 231);
                                    emit2(cb, 0x0F, 0x05);
                                }
                            }
                            if (cg->rax_vec_sym == asym && cg->rax_idx_sym == jsym) {
                                cg->rax_vec_sym = 0; cg->rax_idx_sym = 0;
                                x_load64_sib(cb, RDX, base_r, ir, 3);
                                x_store64_sib(cb, base_r, ir, 3, RAX);
                                x_store64_sib(cb, base_r, jr, 3, RDX);
                            } else if (cg->rax_vec_sym == asym && cg->rax_idx_sym == isym) {
                                cg->rax_vec_sym = 0; cg->rax_idx_sym = 0;
                                x_load64_sib(cb, RDX, base_r, jr, 3);
                                x_store64_sib(cb, base_r, ir, 3, RDX);
                                x_store64_sib(cb, base_r, jr, 3, RAX);
                            } else {
                                x_load64_sib(cb, RAX, base_r, ir, 3);
                                x_load64_sib(cb, RDX, base_r, jr, 3);
                                x_store64_sib(cb, base_r, ir, 3, RDX);
                                x_store64_sib(cb, base_r, jr, 3, RAX);
                            }
                            return;
                        }
                    }
                }
            }
        }
        uint32_t saved_l = cg->local_count;
        uint32_t saved_c = cg->cleanup_count;
        uint32_t saved_z = cg->zero_init_count;
        if (cg->opt_level < 2 || n->kids_len == 0) x_mov_ri64(cb, RAX, 0);
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = cg->ast->kids[n->kids_off + i];
            uint32_t inner = (cg->ast->nodes[st].kind == ND_EXPR_STMT) ? cg->ast->nodes[st].a : st;
            if (cg->opt_level >= 2 && i + 1 < n->kids_len &&
                cg->ast->nodes[inner].kind == ND_IF && cg->ast->nodes[inner].c == 0) {
                cg->rax_vec_sym = 0; cg->rax_idx_sym = 0;
                const Node *ifn = &cg->ast->nodes[inner];
                uint32_t j_else = cg_jcc_false(cg, ifn->a);
                cg_expr(cg, ifn->b);
                x_patch_rel32(cb, j_else, cb->len);
            } else {
                if (i > 0) { cg->rax_vec_sym = 0; cg->rax_idx_sym = 0; }
                cg_stmt(cg, st);
            }
        }
        if (cg->cleanup_count > saved_c) {
            x_push_rax(cb);
            cg_emit_cleanups(cg, saved_c);
            x_pop_reg(cb, RAX);
            cg->cleanup_count = saved_c;
        }
        if (n->op == 0) {
            cg->local_count = saved_l;
            if (cg->zero_init_count > saved_z) cg->zero_init_count = saved_z;
        }
        return;
    }

    default:
        x_mov_ri64(cb, RAX, 0);
        return;
    }
}

static void cg_stmt(Cg *cg, uint32_t nd) {
    CodeBuf *cb = &cg->code;
    if (!nd) return;
    Node *n = &cg->ast->nodes[nd];

    switch (n->kind) {
    case ND_LET: {
        uint32_t ty = n->sym2;
        if (ty == 0 && n->a) {
            ty = cg_infer_expr_ty(cg, n->a);
        }
        if (n->sym) {
            for (uint32_t zi = 0; zi < cg->zero_init_count; zi++) {
                if (cg->zero_init_syms[zi] == n->sym) cg->zero_init_syms[zi] = 0;
            }
        }
        int64_t zv = -1;
        if (cg->opt_level >= 2 && n->sym && cg->zero_init_count < 16 &&
            cg_eval_const_cg(cg, n->a, 0, &zv) && zv == 0) {
            cg->zero_init_syms[cg->zero_init_count++] = n->sym;
        }
        cg_expr(cg, n->a);
        int32_t off = cg_alloc_local(cg, n->sym, ty);
        cg_store_loc(cb, off, RAX);
        return;
    }

    case ND_ASSIGN: {
        Node *lhs = &cg->ast->nodes[n->a];
        if (lhs->kind == ND_IDENT) {
            for (uint32_t zi = 0; zi < cg->zero_init_count; zi++) {
                if (cg->zero_init_syms[zi] == lhs->sym) cg->zero_init_syms[zi] = 0;
            }
            int32_t off = cg_find_local(cg, lhs->sym, NULL);
            if (off == 0) {
                char msg[128];
                snprintf(msg, sizeof(msg), "undefined variable '%s' in assignment",
                         strpool_get(cg->ast->sp, lhs->sym));
                diag_error(cg->diag, cg->ast->filename, n->line, "undefined_var", msg);
                return;
            }
            if (n->op == TOK_ASSIGN) {
                cg_expr(cg, n->b);
                cg_store_loc(cb, off, RAX);
            } else {
                int64_t imm;
                if (!(n->flags & 1) && cg->opt_level >= 2 && cg_eval_const_cg(cg, n->b, 0, &imm) && x_is_i32(imm)) {
                    if (imm != 0) cg_alu_loc_imm(cb, (n->op == TOK_PLUS_EQ) ? 0 : 5, off, (int32_t)imm);
                    return;
                }
                cg_expr(cg, n->b);
                x_mov_rr(cb, RCX, RAX);
                cg_load_loc(cb, RAX, off);
                if (n->flags & 1) {
                    x_movq_xmm_r(cb, 0, RAX);
                    x_movq_xmm_r(cb, 1, RCX);
                    x_sd_rr(cb, (n->op == TOK_PLUS_EQ) ? 0x58 : 0x5C, 0, 1);
                    x_movq_r_xmm(cb, RAX, 0);
                } else {
                    if (n->op == TOK_PLUS_EQ) x_add_rr(cb, RAX, RCX);
                    else if (n->op == TOK_MINUS_EQ) x_sub_rr(cb, RAX, RCX);
                }
                cg_store_loc(cb, off, RAX);
            }
        } else if (lhs->kind == ND_FIELD_GET) {
            uint32_t ty_hint = lhs->sym2 ? lhs->sym2 : cg_infer_expr_ty(cg, lhs->a);
            int foff = cg_find_field_offset(cg, ty_hint, lhs->sym, lhs->line);
            if (foff < 0) foff = 0;
            cg_expr(cg, lhs->a);
            x_push_rax(cb);
            cg_expr(cg, n->b);
            x_pop_reg(cb, RCX);
            if (n->op == TOK_ASSIGN) {
                x_store64(cb, RCX, foff, RAX);
            } else {
                x_load64(cb, RDX, RCX, foff);
                if (n->op == TOK_PLUS_EQ) x_add_rr(cb, RDX, RAX);
                else x_sub_rr(cb, RDX, RAX);
                x_store64(cb, RCX, foff, RDX);
            }
        } else if (lhs->kind == ND_INDEX) {
            if (cg->opt_level >= 2 &&
                cg->ast->nodes[lhs->a].kind == ND_IDENT &&
                cg->ast->nodes[lhs->b].kind == ND_IDENT) {
                uint32_t asym = cg->ast->nodes[lhs->a].sym;
                int32_t aoff = cg_find_local(cg, asym, NULL);
                int32_t ioff = cg_find_local(cg, cg->ast->nodes[lhs->b].sym, NULL);
                if (aoff != 0 && ioff != 0) {
                    cg_expr(cg, n->b);
                    int ir = (ioff > 0) ? ioff : RDX;
                    if (ioff < 0) x_load64(cb, RDX, RBP, ioff);
                    int base_r = RCX;
                    if ((lhs->flags & 1) && (lhs->op == 0 || lhs->op == 4) && cg->licm_active && asym == cg->licm_vec_sym) {
                        base_r = R11;
                    } else {
                        cg_load_loc(cb, RCX, aoff);
                        if (!(lhs->flags & 1)) {
                            if (ir != RDX) x_mov_rr(cb, RDX, ir);
                            emit4(cb, 0x48, 0x3B, 0x51, 0x08); // cmp rdx, [rcx + 8]
                            emit2(cb, 0x72, 0x0C);             // jb +12
                            emit1(cb, 0xBF); emit_u32(cb, 104);
                            emit1(cb, 0xB8); emit_u32(cb, 231);
                            emit2(cb, 0x0F, 0x05);
                        }
                        x_load64(cb, RCX, RCX, 0);
                    }
                    if (lhs->op == 2) x_store8_sib(cb, base_r, ir, RAX);
                    else if (lhs->op == 4) x_store32_sib(cb, base_r, ir, RAX);
                    else x_store64_sib(cb, base_r, ir, 3, RAX);
                    return;
                }
            }
            cg_expr(cg, lhs->a); x_push_rax(cb); // arr / bytes
            cg_expr(cg, lhs->b); x_push_rax(cb); // idx
            cg_expr(cg, n->b);                   // val in rax
            x_pop_reg(cb, RDX);                  // idx
            x_pop_reg(cb, RCX);                  // arr / bytes
            if (!(lhs->flags & 1)) {
                emit4(cb, 0x48, 0x3B, 0x51, 0x08); // cmp rdx, [rcx + 8]
                emit2(cb, 0x72, 0x0C);             // jb +12
                emit1(cb, 0xBF); emit_u32(cb, 104); // mov edi, 104
                emit1(cb, 0xB8); emit_u32(cb, 231); // mov eax, 231
                emit2(cb, 0x0F, 0x05);             // syscall
            }
            x_load64(cb, RCX, RCX, 0);           // data_ptr
            if (lhs->op == 2) {
                // Bytes write `b[i] = v`: mov byte [rcx + rdx], al
                emit3(cb, 0x88, 0x04, 0x11);
            } else if (lhs->op == 4) {
                x_store32_sib(cb, RCX, RDX, RAX);
            } else {
                // mov [rcx + rdx*8], rax
                emit4(cb, 0x48, 0x89, 0x04, 0xD1);
            }
        }
        return;
    }

    case ND_WHILE: {
        int d = cg_enter_loop(cg);
        cg->loop_break_counts[d] = 0;
        cg->loop_cleanups[d] = cg->cleanup_count;
        uint32_t top = cb->len;
        cg->loop_continue_target[d] = top;
        uint32_t j_exit = cg_jcc_false(cg, n->a);
        cg_expr(cg, n->b);
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, top);
        uint32_t end = cb->len;
        x_patch_rel32(cb, j_exit, end);
        for (uint32_t i = 0; i < cg->loop_break_counts[d]; i++) {
            x_patch_rel32(cb, cg->loop_break_patches[d][i], end);
        }
        cg->loop_depth--;
        return;
    }

    case ND_FOR: {
        uint32_t saved_l = cg->local_count;
        if (n->op == 1) {
            // String byte iteration: `for b in s { ... }`
            cg_expr(cg, n->a);
            int32_t ptr_off = cg_alloc_local(cg, 0, 0);
            x_store64(cb, RBP, ptr_off, RAX);
            int32_t idx_off = cg_alloc_local(cg, 0, 0);
            x_mov_ri64(cb, RAX, 0);
            x_store64(cb, RBP, idx_off, RAX);
            int32_t iv_off = cg_alloc_local(cg, n->sym, 0);

            int d = cg_enter_loop(cg);
            cg->loop_break_counts[d] = 0;
            cg->loop_cleanups[d] = cg->cleanup_count;
            uint32_t check_pos = cb->len;
            x_load64(cb, RCX, RBP, ptr_off);
            emit3(cb, 0x48, 0x85, 0xC9); // test rcx, rcx
            uint32_t j_null = x_jcc_placeholder(cb, 0x84); // jz exit
            x_load64(cb, RAX, RBP, idx_off);
            emit4(cb, 0x48, 0x0F, 0xB6, 0x04); emit1(cb, 0x01); // movzx rax, byte [rcx + rax]
            emit3(cb, 0x48, 0x85, 0xC0); // test rax, rax
            uint32_t j_exit = x_jcc_placeholder(cb, 0x84); // jz exit
            cg_store_loc(cb, iv_off, RAX);

            uint32_t j_to_body = x_jmp_placeholder(cb);
            uint32_t cont_pos = cb->len;
            cg->loop_continue_target[d] = cont_pos;
            x_load64(cb, RAX, RBP, idx_off);
            x_add_ri(cb, RAX, 1);
            x_store64(cb, RBP, idx_off, RAX);
            x_patch_rel32(cb, x_jmp_placeholder(cb), check_pos);

            x_patch_rel32(cb, j_to_body, cb->len);
            cg_expr(cg, n->c);
            x_patch_rel32(cb, x_jmp_placeholder(cb), cont_pos);

            uint32_t end = cb->len;
            x_patch_rel32(cb, j_null, end);
            x_patch_rel32(cb, j_exit, end);
            for (uint32_t i = 0; i < cg->loop_break_counts[d]; i++) {
                x_patch_rel32(cb, cg->loop_break_patches[d][i], end);
            }
            cg->loop_depth--;
            cg->local_count = saved_l;
            return;
        }
        if (n->op == 2 || n->op == 3 || n->op == 4) {
            // Vec (op==2), Bytes/Vec<u8> (op==3), or Vec<i32> (op==4) iteration
            cg_expr(cg, n->a);
            int32_t vec_off = cg_alloc_local(cg, 0, 0);
            int32_t idx_off = cg_alloc_local(cg, 0, 0);
            int32_t iv_off = cg_alloc_local(cg, n->sym, 0);
            x_store64(cb, RBP, vec_off, RAX);
            emit3(cb, 0x48, 0x85, 0xC0); // test rax, rax
            uint32_t j_null = x_jcc_placeholder(cb, 0x84);
            x_mov_ri64(cb, RAX, 0);
            x_store64(cb, RBP, idx_off, RAX);

            int d = cg_enter_loop(cg);
            cg->loop_break_counts[d] = 0;
            cg->loop_cleanups[d] = cg->cleanup_count;
            uint32_t check_pos = cb->len;
            x_load64(cb, RCX, RBP, vec_off);
            x_load64(cb, RCX, RCX, 8); // len
            x_load64(cb, RAX, RBP, idx_off);
            x_cmp_rr(cb, RAX, RCX);
            uint32_t j_exit = x_jcc_placeholder(cb, 0x8D); // jge exit
            x_load64(cb, RCX, RBP, vec_off);
            x_load64(cb, RCX, RCX, 0); // data_ptr
            if (n->op == 3) {
                emit4(cb, 0x48, 0x0F, 0xB6, 0x04); // movzx rax, byte [rcx + rax]
                emit1(cb, 0x01);
            } else if (n->op == 4) {
                x_load32s_sib(cb, RAX, RCX, RAX);
            } else {
                emit4(cb, 0x48, 0x8B, 0x04, 0xC1); // mov rax, [rcx + rax*8]
            }
            cg_store_loc(cb, iv_off, RAX);

            uint32_t j_to_body = x_jmp_placeholder(cb);
            uint32_t cont_pos = cb->len;
            cg->loop_continue_target[d] = cont_pos;
            x_load64(cb, RAX, RBP, idx_off);
            x_add_ri(cb, RAX, 1);
            x_store64(cb, RBP, idx_off, RAX);
            x_patch_rel32(cb, x_jmp_placeholder(cb), check_pos);

            x_patch_rel32(cb, j_to_body, cb->len);
            cg_expr(cg, n->c);
            x_patch_rel32(cb, x_jmp_placeholder(cb), cont_pos);

            uint32_t end = cb->len;
            x_patch_rel32(cb, j_null, end);
            x_patch_rel32(cb, j_exit, end);
            for (uint32_t i = 0; i < cg->loop_break_counts[d]; i++) {
                x_patch_rel32(cb, cg->loop_break_patches[d][i], end);
            }
            cg->loop_depth--;
            cg->local_count = saved_l;
            return;
        }
        cg_expr(cg, n->a);
        int32_t iv_off = cg_alloc_local(cg, n->sym, 0);
        cg_store_loc(cb, iv_off, RAX);
        cg_expr(cg, n->b);

        uint32_t hvec = 0;
        bool leaf_opt = (cg->opt_level >= 2 && !cg->licm_active && cg_is_leaf_loop_body(cg->ast, n->c, &hvec));
        int32_t end_off = 0;
        if (leaf_opt) {
            x_mov_rr(cb, R10, RAX);
            end_off = R10;
            if (hvec != 0 && !cg_sym_mutated_in(cg->ast, n->c, hvec)) {
                int32_t hoff = cg_find_local(cg, hvec, NULL);
                if (hoff != 0) {
                    cg_load_loc(cb, R11, hoff);
                    x_test_rr(cb, R11, R11); // null is fine as long as the loop does not use it
                    uint32_t j_null = x_jcc_placeholder(cb, 0x84);
                    x_load64(cb, R11, R11, 0);
                    x_patch_rel32(cb, j_null, cb->len);
                    cg->licm_vec_sym = hvec;
                    cg->licm_active = 1;
                }
            }
            // Auto-AVX2 vectorize `for i in 0..end { acc += v[i] }` and `for i in 0..end { acc += v[i] ^ k }`!
            int64_t lo_c = -1;
            if (cg->licm_active && cg_eval_const_cg(cg, n->a, 0, &lo_c) && lo_c == 0 &&
                cg->ast->nodes[n->c].kind == ND_BLOCK && cg->ast->nodes[n->c].kids_len == 1) {
                const Node *st = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[n->c].kids_off]];
                if (st->kind == ND_ASSIGN && st->op == TOK_PLUS_EQ && !(st->flags & 1) &&
                    st->a && cg->ast->nodes[st->a].kind == ND_IDENT && st->b) {
                    uint32_t acc_sym = cg->ast->nodes[st->a].sym;
                    int32_t acc_off = cg_find_local(cg, acc_sym, NULL);
                    uint32_t idx_nd = st->b;
                    uint32_t xor_nd = 0;
                    if (cg->ast->nodes[idx_nd].kind == ND_BINOP && cg->ast->nodes[idx_nd].op == TOK_CARET) {
                        uint32_t ba = cg->ast->nodes[idx_nd].a;
                        uint32_t bb = cg->ast->nodes[idx_nd].b;
                        if (cg->ast->nodes[ba].kind == ND_INDEX && cg_is_simple(cg, bb)) {
                            idx_nd = ba; xor_nd = bb;
                        } else if (cg->ast->nodes[bb].kind == ND_INDEX && cg_is_simple(cg, ba)) {
                            idx_nd = bb; xor_nd = ba;
                        }
                    }
                    const Node *ix = &cg->ast->nodes[idx_nd];
                    bool xor_ok = true;
                    if (xor_nd && cg->ast->nodes[xor_nd].kind == ND_IDENT) {
                        uint32_t xs = cg->ast->nodes[xor_nd].sym;
                        if (xs == n->sym || xs == acc_sym) xor_ok = false;
                    }
                    if (acc_off != 0 && acc_sym != n->sym && xor_ok &&
                        ix->kind == ND_INDEX && (ix->op == 4 || ix->op == 0) &&
                        ix->a && cg->ast->nodes[ix->a].kind == ND_IDENT && cg->ast->nodes[ix->a].sym == hvec &&
                        ix->b && cg->ast->nodes[ix->b].kind == ND_IDENT && cg->ast->nodes[ix->b].sym == n->sym) {
                        bool is32 = (ix->op == 4);
                        emit3(cb, 0x48, 0x31, 0xC0); // xor rax, rax
                        x_test_rr(cb, R10, R10);
                        uint32_t j_skip_avx = x_jcc_placeholder(cb, 0x8E); // jle done (avoid signed R10-4 wrap)
                        if (!(ix->flags & 1)) {
                            int32_t hvec_off = cg_find_local(cg, hvec, NULL);
                            cg_load_loc(cb, RCX, hvec_off);
                            emit4(cb, 0x4C, 0x3B, 0x51, 0x08); // cmp r10, [rcx + 8]
                            emit2(cb, 0x76, 0x0C);             // jbe +12
                            emit1(cb, 0xBF); emit_u32(cb, 104);
                            emit1(cb, 0xB8); emit_u32(cb, 231);
                            emit2(cb, 0x0F, 0x05);
                        }
                        x_mov_rr(cb, RDI, R11);
                        if (xor_nd) {
                            cg_emit_simple_to(cg, xor_nd, R9);
                            x_movq_xmm_r(cb, 2, R9);
                            emit4(cb, 0xC4, 0xE2, 0x7D, 0x59); emit1(cb, 0xD2); // vpbroadcastq ymm2, xmm2
                        }
                        emit4(cb, 0xC5, 0xFD, 0xEF, 0xC0); // vpxor ymm0, ymm0, ymm0
                        emit3(cb, 0x48, 0x31, 0xC9);       // xor rcx, rcx
                        x_mov_rr(cb, RDX, R10);
                        emit4(cb, 0x48, 0x83, 0xEA, 0x04); // sub rdx, 4
                        uint32_t l_vec = cb->len;
                        x_cmp_rr(cb, RCX, RDX);
                        uint32_t j_tail = x_jcc_placeholder(cb, 0x8F);
                        if (is32) { emit4(cb, 0xC4, 0xE2, 0x7D, 0x25); emit1(cb, 0x0F); } // vpmovsxdq ymm1, [rdi]
                        else      { emit4(cb, 0xC5, 0xFE, 0x6F, 0x0F); }                  // vmovdqu ymm1, [rdi]
                        if (xor_nd) emit4(cb, 0xC5, 0xF5, 0xEF, 0xCA); // vpxor ymm1, ymm1, ymm2
                        emit4(cb, 0xC5, 0xFD, 0xD4, 0xC1); // vpaddq ymm0, ymm0, ymm1
                        emit4(cb, 0x48, 0x83, 0xC7, is32 ? 0x10 : 0x20);
                        emit4(cb, 0x48, 0x83, 0xC1, 0x04);
                        uint32_t j_vb = x_jmp_placeholder(cb);
                        x_patch_rel32(cb, j_vb, l_vec);
                        x_patch_rel32(cb, j_tail, cb->len);
                        emit4(cb, 0xC4, 0xE3, 0x7D, 0x39); emit2(cb, 0xC1, 0x01);
                        emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1);
                        emit4(cb, 0xC5, 0xF1, 0x73, 0xD8); emit1(cb, 0x08);
                        emit4(cb, 0xC5, 0xF9, 0xD4, 0xC1);
                        x_movq_r_xmm(cb, RAX, 0);
                        emit3(cb, 0xC5, 0xF8, 0x77); // vzeroupper
                        uint32_t l_sc = cb->len;
                        x_cmp_rr(cb, RCX, R10);
                        uint32_t j_done = x_jcc_placeholder(cb, 0x8D);
                        if (is32) emit3(cb, 0x4C, 0x63, 0x07); // movsxd r8, [rdi]
                        else      emit3(cb, 0x4C, 0x8B, 0x07); // mov r8, [rdi]
                        if (xor_nd) x_xor_rr(cb, R8, R9);
                        x_add_rr(cb, RAX, R8);
                        emit4(cb, 0x48, 0x83, 0xC7, is32 ? 0x04 : 0x08);
                        emit4(cb, 0x48, 0x83, 0xC1, 0x01);
                        uint32_t j_scb = x_jmp_placeholder(cb);
                        x_patch_rel32(cb, j_scb, l_sc);
                        x_patch_rel32(cb, j_done, cb->len);
                        x_patch_rel32(cb, j_skip_avx, cb->len);
                        cg_load_loc(cb, RDX, acc_off);
                        x_add_rr(cb, RAX, RDX);
                        cg_store_loc(cb, acc_off, RAX);
                        cg->licm_active = 0;
                        cg->local_count = saved_l;
                        return;
                    }
                }
            }
        } else {
            end_off = cg_alloc_local(cg, 0, 0);
            x_store64(cb, RBP, end_off, RAX);
        }

        int d = cg_enter_loop(cg);
        cg->loop_break_counts[d] = 0;
        cg->loop_cleanups[d] = cg->cleanup_count;
        if (iv_off > 0 && end_off > 0) {
            x_cmp_rr(cb, iv_off, end_off);
        } else {
            cg_load_loc(cb, RAX, iv_off);
            cg_load_loc(cb, RCX, end_off);
            x_cmp_rr(cb, RAX, RCX);
        }
        uint32_t j_exit = x_jcc_placeholder(cb, 0x8D); // jge exit

        // Detect branchless partition pattern ONCE before the loop so a single pre-loop range check
        // proves 0 <= i <= j < end <= a.len() with zero per-iteration overhead!
        bool bl_ok = false;
        uint8_t bl_cmov_cc = 0;
        int32_t bl_poff = 0, bl_ioff = 0;
        uint32_t bl_isym = 0;
        bool bl_need_chk = true;
        {
            const Node *bn0 = &cg->ast->nodes[n->c];
            int64_t lo_v0 = -1;
            if (d == 0 && leaf_opt && cg->licm_active && iv_off > 0 &&
                cg_eval_const_cg(cg, n->a, 0, &lo_v0) && lo_v0 == 0 &&
                bn0->kind == ND_BLOCK && bn0->op == 0 && bn0->kids_len == 1) {
                uint32_t k0 = cg->ast->kids[bn0->kids_off];
                uint32_t inner = (cg->ast->nodes[k0].kind == ND_EXPR_STMT) ? cg->ast->nodes[k0].a : k0;
                if (cg->ast->nodes[inner].kind == ND_IF && cg->ast->nodes[inner].c == 0) {
                    const Node *ifn = &cg->ast->nodes[inner];
                    if (ifn->b && cg->ast->nodes[ifn->b].kind == ND_BLOCK && cg->ast->nodes[ifn->b].kids_len == 2) {
                        const Node *cn = &cg->ast->nodes[ifn->a];
                        uint8_t cc = 0;
                        if (cn->kind == ND_BINOP) {
                            if (cn->op == TOK_LT) cc = 0x4C;
                            else if (cn->op == TOK_LE) cc = 0x4E;
                            else if (cn->op == TOK_GT) cc = 0x4F;
                            else if (cn->op == TOK_GE) cc = 0x4D;
                            else if (cn->op == TOK_EQEQ) cc = 0x44;
                            else if (cn->op == TOK_NEQ) cc = 0x45;
                        }
                        if (cc != 0 && cg->ast->nodes[cn->a].kind == ND_INDEX &&
                            cg->ast->nodes[cn->a].op == 0 &&
                            cg->ast->nodes[cg->ast->nodes[cn->a].a].kind == ND_IDENT &&
                            cg->ast->nodes[cg->ast->nodes[cn->a].a].sym == cg->licm_vec_sym &&
                            cg->ast->nodes[cg->ast->nodes[cn->a].b].kind == ND_IDENT &&
                            cg->ast->nodes[cg->ast->nodes[cn->a].b].sym == n->sym &&
                            cg->ast->nodes[cn->b].kind == ND_IDENT) {
                            uint32_t psym = cg->ast->nodes[cn->b].sym;
                            int32_t poff = cg_find_local(cg, psym, NULL);
                            const Node *tb = &cg->ast->nodes[ifn->b];
                            const Node *sw = &cg->ast->nodes[cg->ast->kids[tb->kids_off + 0]];
                            const Node *inc = &cg->ast->nodes[cg->ast->kids[tb->kids_off + 1]];
                            int64_t inc_v = 0;
                            if (poff > 0 && sw->kind == ND_BLOCK && sw->op == 0 && sw->kids_len == 4 &&
                                inc->kind == ND_ASSIGN && inc->op == TOK_PLUS_EQ &&
                                cg->ast->nodes[inc->a].kind == ND_IDENT &&
                                cg_eval_const_cg(cg, inc->b, 0, &inc_v) && inc_v == 1) {
                                uint32_t isym = cg->ast->nodes[inc->a].sym;
                                int32_t ioff = cg_find_local(cg, isym, NULL);
                                bool i_zero = false;
                                for (uint32_t zi = 0; zi < cg->zero_init_count; zi++) {
                                    if (cg->zero_init_syms[zi] == isym) { i_zero = true; break; }
                                }
                                const Node *s0 = &cg->ast->nodes[cg->ast->kids[sw->kids_off + 0]];
                                const Node *s1 = &cg->ast->nodes[cg->ast->kids[sw->kids_off + 1]];
                                const Node *s2 = &cg->ast->nodes[cg->ast->kids[sw->kids_off + 2]];
                                const Node *s3 = &cg->ast->nodes[cg->ast->kids[sw->kids_off + 3]];
                                if (i_zero && ioff > 0 && isym != n->sym && isym != psym &&
                                    s0->kind == ND_LET && s1->kind == ND_LET && s0->sym != s1->sym &&
                                    s2->kind == ND_ASSIGN && s2->op == TOK_ASSIGN &&
                                    s3->kind == ND_ASSIGN && s3->op == TOK_ASSIGN &&
                                    cg->ast->nodes[s0->a].kind == ND_INDEX && cg->ast->nodes[s0->a].op == 0 &&
                                    cg->ast->nodes[s1->a].kind == ND_INDEX && cg->ast->nodes[s1->a].op == 0 &&
                                    cg->ast->nodes[s2->a].kind == ND_INDEX && cg->ast->nodes[s2->a].op == 0 &&
                                    cg->ast->nodes[s3->a].kind == ND_INDEX && cg->ast->nodes[s3->a].op == 0 &&
                                    cg->ast->nodes[s2->b].kind == ND_IDENT && cg->ast->nodes[s2->b].sym == s1->sym &&
                                    cg->ast->nodes[s3->b].kind == ND_IDENT && cg->ast->nodes[s3->b].sym == s0->sym) {
                                    const Node *ix0 = &cg->ast->nodes[s0->a];
                                    const Node *ix1 = &cg->ast->nodes[s1->a];
                                    const Node *ix2 = &cg->ast->nodes[s2->a];
                                    const Node *ix3 = &cg->ast->nodes[s3->a];
                                    if (cg->ast->nodes[ix0->a].kind == ND_IDENT && cg->ast->nodes[ix0->a].sym == cg->licm_vec_sym &&
                                        cg->ast->nodes[ix1->a].kind == ND_IDENT && cg->ast->nodes[ix1->a].sym == cg->licm_vec_sym &&
                                        cg->ast->nodes[ix2->a].kind == ND_IDENT && cg->ast->nodes[ix2->a].sym == cg->licm_vec_sym &&
                                        cg->ast->nodes[ix3->a].kind == ND_IDENT && cg->ast->nodes[ix3->a].sym == cg->licm_vec_sym &&
                                        cg->ast->nodes[ix0->b].kind == ND_IDENT && cg->ast->nodes[ix1->b].kind == ND_IDENT &&
                                        cg->ast->nodes[ix2->b].kind == ND_IDENT && cg->ast->nodes[ix3->b].kind == ND_IDENT) {
                                        uint32_t k_a = cg->ast->nodes[ix0->b].sym;
                                        uint32_t k_b = cg->ast->nodes[ix1->b].sym;
                                        if (cg->ast->nodes[ix2->b].sym == k_a && cg->ast->nodes[ix3->b].sym == k_b &&
                                            ((k_a == isym && k_b == n->sym) || (k_a == n->sym && k_b == isym))) {
                                            bl_ok = true;
                                            bl_cmov_cc = cc;
                                            bl_poff = poff;
                                            bl_ioff = ioff;
                                            bl_isym = isym;
                                            bl_need_chk = !(cg->ast->nodes[cn->a].flags & 1);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if (bl_ok && bl_need_chk) {
            int32_t hvec_off = cg_find_local(cg, cg->licm_vec_sym, NULL);
            cg_load_loc(cb, RCX, hvec_off);
            emit4(cb, 0x4C, 0x3B, 0x51, 0x08); // cmp r10, [rcx + 8] (unsigned <=)
            emit2(cb, 0x76, 0x0C);             // jbe +12
            emit1(cb, 0xBF); emit_u32(cb, 104);
            emit1(cb, 0xB8); emit_u32(cb, 231);
            emit2(cb, 0x0F, 0x05);
        }

        // Bottom-tested loop: 0 unconditional jumps, 1 conditional branch per iteration!
        uint32_t j_entry = x_jmp_placeholder(cb);
        uint32_t cont_pos = cb->len;
        cg->loop_continue_target[d] = cont_pos;
        if (iv_off > 0) {
            x_add_ri(cb, iv_off, 1);
            if (end_off > 0) {
                x_cmp_rr(cb, iv_off, end_off);
            } else {
                x_load64(cb, RCX, RBP, end_off);
                x_cmp_rr(cb, iv_off, RCX);
            }
        } else {
            x_load64(cb, RAX, RBP, iv_off);
            x_add_ri(cb, RAX, 1);
            x_store64(cb, RBP, iv_off, RAX);
            cg_load_loc(cb, RCX, end_off);
            x_cmp_rr(cb, RAX, RCX);
        }
        uint32_t j_exit2 = x_jcc_placeholder(cb, 0x8D); // jge exit

        if (cg->opt_level >= 2) {
            while (cb->len & 15) emit1(cb, 0x90); // 16-byte align hot loop body
        }
        uint32_t body_pos = cb->len;
        x_patch_rel32(cb, j_entry, body_pos);
        const Node *bn = &cg->ast->nodes[n->c];
        if (cg->opt_level >= 2 && bn->kind == ND_BLOCK && bn->op == 0 && bn->kids_len == 1) {
            uint32_t k0 = cg->ast->kids[bn->kids_off];
            uint32_t inner = (cg->ast->nodes[k0].kind == ND_EXPR_STMT) ? cg->ast->nodes[k0].a : k0;
            if (cg->ast->nodes[inner].kind == ND_IF && cg->ast->nodes[inner].c == 0) {
                const Node *ifn = &cg->ast->nodes[inner];
                bool emitted_branchless = false;
                if (bl_ok) {
                    for (uint32_t zi = 0; zi < cg->zero_init_count; zi++) {
                        if (cg->zero_init_syms[zi] == bl_isym) cg->zero_init_syms[zi] = 0;
                    }
                    x_load64_sib(cb, RAX, R11, iv_off, 3);
                    x_load64_sib(cb, RDX, R11, bl_ioff, 3);
                    x_mov_rr(cb, RCX, RDX);
                    x_mov_rr(cb, R8, RAX);
                    x_cmp_rr(cb, RAX, bl_poff);
                    x_cmovcc_rr(cb, bl_cmov_cc, RCX, RAX);
                    x_cmovcc_rr(cb, bl_cmov_cc, R8, RDX);
                    x_store64_sib(cb, R11, bl_ioff, 3, RCX);
                    x_store64_sib(cb, R11, iv_off, 3, R8);
                    x_lea_disp(cb, R9, bl_ioff, 1);
                    x_cmovcc_rr(cb, bl_cmov_cc, bl_ioff, R9);
                    emitted_branchless = true;
                }
                if (!emitted_branchless) {
                    uint32_t j_else = cg_jcc_false(cg, ifn->a);
                    // If cond is `a[j] <op> <simple>`, RAX still holds `a[j]` at entry to then-body!
                    const Node *cn = &cg->ast->nodes[ifn->a];
                    if (cn->kind == ND_BINOP && cg->ast->nodes[cn->a].kind == ND_INDEX &&
                        cg->ast->nodes[cn->a].op == 0 &&
                        cg->ast->nodes[cg->ast->nodes[cn->a].a].kind == ND_IDENT &&
                        cg->ast->nodes[cg->ast->nodes[cn->a].b].kind == ND_IDENT &&
                        cg_is_simple(cg, cn->b)) {
                        cg->rax_vec_sym = cg->ast->nodes[cg->ast->nodes[cn->a].a].sym;
                        cg->rax_idx_sym = cg->ast->nodes[cg->ast->nodes[cn->a].b].sym;
                    }
                    cg_expr(cg, ifn->b);
                    cg->rax_vec_sym = 0; cg->rax_idx_sym = 0;
                    x_patch_rel32(cb, j_else, cb->len);
                }
            } else {
                cg_expr(cg, n->c);
            }
        } else {
            cg_expr(cg, n->c);
        }
        if (iv_off > 0) {
            x_add_ri(cb, iv_off, 1);
            if (end_off > 0) {
                x_cmp_rr(cb, iv_off, end_off);
            } else {
                x_load64(cb, RCX, RBP, end_off);
                x_cmp_rr(cb, iv_off, RCX);
            }
        } else {
            x_load64(cb, RAX, RBP, iv_off);
            x_add_ri(cb, RAX, 1);
            x_store64(cb, RBP, iv_off, RAX);
            cg_load_loc(cb, RCX, end_off);
            x_cmp_rr(cb, RAX, RCX);
        }
        uint32_t j_loop = x_jcc_placeholder(cb, 0x8C); // jl body_pos
        x_patch_rel32(cb, j_loop, body_pos);

        uint32_t end = cb->len;
        x_patch_rel32(cb, j_exit, end);
        x_patch_rel32(cb, j_exit2, end);
        for (uint32_t i = 0; i < cg->loop_break_counts[d]; i++) {
            x_patch_rel32(cb, cg->loop_break_patches[d][i], end);
        }
        if (leaf_opt) {
            cg->licm_vec_sym = 0;
            cg->licm_active = 0;
        }
        cg->loop_depth--;
        cg->local_count = saved_l;
        return;
    }

    case ND_LOOP: {
        int d = cg_enter_loop(cg);
        cg->loop_break_counts[d] = 0;
        cg->loop_cleanups[d] = cg->cleanup_count;
        uint32_t top = cb->len;
        cg->loop_continue_target[d] = top;
        cg_expr(cg, n->a);
        uint32_t j_back = x_jmp_placeholder(cb);
        x_patch_rel32(cb, j_back, top);
        uint32_t end = cb->len;
        for (uint32_t i = 0; i < cg->loop_break_counts[d]; i++) {
            x_patch_rel32(cb, cg->loop_break_patches[d][i], end);
        }
        cg->loop_depth--;
        return;
    }

    case ND_BREAK:
        if (cg->loop_depth > 0) {
            int d = cg->loop_depth - 1;
            cg_emit_cleanups(cg, cg->loop_cleanups[d]);
            if (cg->loop_break_counts[d] == cg->loop_break_caps[d]) {
                cg->loop_break_caps[d] = cg->loop_break_caps[d] ? cg->loop_break_caps[d] * 2 : 16;
                cg->loop_break_patches[d] = (uint32_t *)realloc(cg->loop_break_patches[d], cg->loop_break_caps[d] * sizeof(uint32_t));
            }
            cg->loop_break_patches[d][cg->loop_break_counts[d]++] = x_jmp_placeholder(cb);
        }
        return;

    case ND_CONTINUE:
        if (cg->loop_depth > 0) {
            cg_emit_cleanups(cg, cg->loop_cleanups[cg->loop_depth - 1]);
            uint32_t j = x_jmp_placeholder(cb);
            x_patch_rel32(cb, j, cg->loop_continue_target[cg->loop_depth - 1]);
        }
        return;

    case ND_RETURN:
        if (n->a) cg_expr(cg, n->a);
        else x_mov_ri64(cb, RAX, 0);
        if (cg->cleanup_count > 0) {
            x_push_rax(cb);
            cg_emit_cleanups(cg, 0);
            x_pop_reg(cb, RAX);
        }
        if (cg->cur_fn_ens != 0) {
            uint32_t saved_l = cg->local_count;
            uint32_t res_sym = strpool_intern_cstr(cg->ast->sp, "result");
            int32_t res_off = cg_alloc_local(cg, res_sym, 0);
            x_store64(cb, RBP, res_off, RAX);
            cg_emit_contract_trap(cg, cg->cur_fn_ens, 102);
            x_load64(cb, RAX, RBP, res_off);
            cg->local_count = saved_l;
        }
        if (cg->tre_active) {
            x_load64(cb, RCX, RBP, cg->tre_acc_off);
            x_add_rr(cb, RAX, RCX);
        }
        cg_emit_epilogue(cg);
        return;

    case ND_DEFER:
        if (cg->cleanup_count < 128) {
            cg->cleanups[cg->cleanup_count++] = (CgCleanup){ CLEANUP_DEFER, n->a, 0, 0 };
        }
        return;

    case ND_REGION: {
        // Goose-style O(1) data-stack mark & reset
        int32_t wm_ptr_off = cg_alloc_local(cg, 0, 0);
        x_load64(cb, RAX, R15, BSS_DS_PTR);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_has_ds = x_jcc_placeholder(cb, 0x85); // jnz has_ds
        x_mov_ri64(cb, RDI, 8);
        uint32_t ds_init_pos = x_call_placeholder(cb);
        cg_add_call_reloc(cg, ds_init_pos, SYM_RT_DS_ALLOC);
        x_store64(cb, R15, BSS_DS_PTR, RAX);
        x_patch_rel32(cb, j_has_ds, cb->len);
        x_store64(cb, RBP, wm_ptr_off, RAX);
        uint32_t saved_c = cg->cleanup_count;
        if (cg->cleanup_count < 128) {
            cg->cleanups[cg->cleanup_count++] = (CgCleanup){ CLEANUP_REGION, 0, wm_ptr_off, 0 };
        }
        cg_expr(cg, n->a);
        x_push_rax(cb);
        cg_emit_cleanups(cg, saved_c);
        cg->cleanup_count = saved_c;
        x_pop_reg(cb, RAX);
        return;
    }

    case ND_PROVIDE: {
        // Save previous method pointers on stack, install provided impl methods into BSS_SRV_TABLE, run body, restore!
        uint32_t saved_c = cg->cleanup_count;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t bnd = cg->ast->kids[n->kids_off + i];
            uint32_t srv = cg->ast->nodes[bnd].sym;
            uint32_t imp = cg->ast->nodes[bnd].sym2;
            for (uint32_t s = 0; s < cg->srv_slot_count && cg->cleanup_count < 128; s++) {
                if (cg->srv_slots[s].srv_sym != srv) continue;
                int slot = (int)cg->srv_slots[s].slot;
                int32_t loc = cg_alloc_local(cg, 0, 0);
                x_load64(cb, RDX, R15, BSS_SHARED);
                x_load64(cb, RAX, RDX, (int32_t)(BSS_SRV_TABLE + slot * 8));
                x_store64(cb, RBP, loc, RAX);
                cg->cleanups[cg->cleanup_count++] = (CgCleanup){ CLEANUP_PROVIDE, 0, loc, slot };

                char mangled[256];
                snprintf(mangled, sizeof(mangled), "%s__%s",
                         strpool_get(cg->ast->sp, imp),
                         strpool_get(cg->ast->sp, cg->srv_slots[s].meth_sym));
                uint32_t ms = strpool_intern_cstr(cg->ast->sp, mangled);
                x_lea_rip(cb, RAX, 0);
                if (cg->fn_addr_reloc_count < 128) {
                    cg->fn_addr_relocs[cg->fn_addr_reloc_count++] = (FnAddrReloc){ cb->len - 4, ms };
                }
                x_load64(cb, RDX, R15, BSS_SHARED);
                x_store64(cb, RDX, (int32_t)(BSS_SRV_TABLE + slot * 8), RAX);
            }
        }
        cg_expr(cg, n->a);
        x_push_rax(cb);
        cg_emit_cleanups(cg, saved_c);
        cg->cleanup_count = saved_c;
        x_pop_reg(cb, RAX);
        return;
    }

    case ND_EXPR_STMT:
        cg_expr(cg, n->a);
        return;

    default:
        cg_expr(cg, nd);
        return;
    }
}

// Emit native Datalog fixed-point runtime (`rt_datalog_query` + `rt_datalog_init`)
// Table layout in BSS:
//   [r15 + BSS_DL_COUNT] = count (N)
//   [r15 + BSS_DL_DATA + i*24] = { rel_id, a, b }
static void emit_datalog_runtime(Cg *cg, uint32_t root) {
    CodeBuf *cb = &cg->code;

    // rt_datalog_query(rdi=rel, rsi=a, rdx=b, rcx=exists_mode) -> rax
    cg->rt_datalog_query_off = cb->len;
    x_push(cb, RBP);
    x_mov_rr(cb, RBP, RSP);
    x_mov_ri64(cb, R8, 0);  // result count / found
    x_mov_ri64(cb, R9, 0);  // index i = 0
    x_load64(cb, R11, R15, BSS_SHARED);
    x_load64(cb, R10, R11, BSS_DL_COUNT); // n
    // r11 = shared_bss + BSS_DL_DATA
    x_add_ri(cb, R11, BSS_DL_DATA);

    uint32_t q_loop = cb->len;
    x_cmp_rr(cb, R9, R10);
    uint32_t j_done = x_jcc_placeholder(cb, 0x8D); // jge done

    // check rel == [r11] && a == [r11+8]
    x_load64(cb, RAX, R11, 0);
    x_cmp_rr(cb, RAX, RDI);
    uint32_t j_skip1 = x_jcc_placeholder(cb, 0x85);
    x_load64(cb, RAX, R11, 8);
    x_cmp_rr(cb, RAX, RSI);
    uint32_t j_skip2 = x_jcc_placeholder(cb, 0x85);

    // If exists_mode (rcx != 0), also check b == [r11+16]
    x_test_rr(cb, RCX, RCX);
    uint32_t j_count = x_jcc_placeholder(cb, 0x84);
    x_load64(cb, RAX, R11, 16);
    x_cmp_rr(cb, RAX, RDX);
    uint32_t j_skip3 = x_jcc_placeholder(cb, 0x85);
    x_mov_ri64(cb, RAX, 1);
    x_pop(cb, RBP);
    x_ret(cb);

    x_patch_rel32(cb, j_count, cb->len);
    x_add_ri(cb, R8, 1);

    uint32_t next_lbl = cb->len;
    x_patch_rel32(cb, j_skip1, next_lbl);
    x_patch_rel32(cb, j_skip2, next_lbl);
    x_patch_rel32(cb, j_skip3, next_lbl);
    x_add_ri(cb, R9, 1);
    x_add_ri(cb, R11, 24);
    uint32_t j_back = x_jmp_placeholder(cb);
    x_patch_rel32(cb, j_back, q_loop);

    x_patch_rel32(cb, j_done, cb->len);
    x_mov_rr(cb, RAX, R8);
    x_pop(cb, RBP);
    x_ret(cb);

    // Helper: dl_insert(rdi=rel, rsi=a, rdx=b) -> rax (1 if inserted new, 0 if dup)
    uint32_t dl_insert_off = cb->len;
    x_push(cb, RDI); x_push(cb, RSI); x_push(cb, RDX);
    x_mov_ri64(cb, RCX, 1);
    uint32_t c_q = x_call_placeholder(cb);
    x_patch_rel32(cb, c_q, cg->rt_datalog_query_off);
    x_pop(cb, RDX); x_pop(cb, RSI); x_pop(cb, RDI);
    x_test_rr(cb, RAX, RAX);
    uint32_t j_dup = x_jcc_placeholder(cb, 0x85);
    x_load64(cb, R8, R15, BSS_DL_COUNT);
    x_mov_ri64(cb, R9, 4096);
    x_cmp_rr(cb, R8, R9);
    uint32_t j_full = x_jcc_placeholder(cb, 0x8D);
    // off = r8 * 24
    x_mov_rr(cb, R9, R8);
    x_imul_rr(cb, R9, R9); // wait: multiply by 24 cleanly!
    cb->len -= 4; // undo imul r9, r9
    x_mov_ri64(cb, R10, 24);
    x_imul_rr(cb, R9, R10);
    x_add_rr(cb, R9, R15);
    x_add_ri(cb, R9, BSS_DL_DATA);
    x_store64(cb, R9, 0, RDI);
    x_store64(cb, R9, 8, RSI);
    x_store64(cb, R9, 16, RDX);
    x_add_ri(cb, R8, 1);
    x_store64(cb, R15, BSS_DL_COUNT, R8);
    x_mov_ri64(cb, RAX, 1);
    x_ret(cb);
    uint32_t ret0_lbl = cb->len;
    x_patch_rel32(cb, j_dup, ret0_lbl);
    x_patch_rel32(cb, j_full, ret0_lbl);
    x_mov_ri64(cb, RAX, 0);
    x_ret(cb);

    // rt_datalog_init(): insert all static facts and iterate fixed point over rules!
    cg->rt_datalog_init_off = cb->len;
    x_push(cb, RBP);
    x_mov_rr(cb, RBP, RSP);
    x_sub_ri(cb, RSP, 48); // [rbp-8]=changed, [rbp-16]=i, [rbp-24]=j, [rbp-32]=n

    uint32_t off = cg->ast->nodes[root].kids_off;
    uint32_t len = cg->ast->nodes[root].kids_len;
    bool any_rules = false;
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = cg->ast->kids[off + i];
        Node *fn = &cg->ast->nodes[nd];
        if (fn->kind == ND_FACT) {
            int64_t a = 0, b = 0;
            cg_eval_const_cg(cg, fn->a, 0, &a);
            cg_eval_const_cg(cg, fn->b, 0, &b);
            x_mov_ri64(cb, RDI, (int64_t)fn->sym);
            x_mov_ri64(cb, RSI, a);
            x_mov_ri64(cb, RDX, b);
            uint32_t c_ins = x_call_placeholder(cb);
            x_patch_rel32(cb, c_ins, dl_insert_off);
        } else if (fn->kind == ND_RULE) {
            any_rules = true;
        }
    }

    if (any_rules) {
        uint32_t fp_top = cb->len;
        x_mov_ri64(cb, RAX, 0);
        x_store64(cb, RBP, -8, RAX); // changed = 0

        for (uint32_t i = 0; i < len; i++) {
            uint32_t nd = cg->ast->kids[off + i];
            Node *rn = &cg->ast->nodes[nd];
            if (rn->kind != ND_RULE || rn->kids_len == 0) continue;

            if (rn->kids_len == 1) {
                // Single-atom rule: head(x, y) :- body(x, y)
                Node *b0 = &cg->ast->nodes[cg->ast->kids[rn->kids_off]];
                x_load64(cb, RAX, R15, BSS_DL_COUNT);
                x_store64(cb, RBP, -32, RAX);
                x_mov_ri64(cb, RAX, 0);
                x_store64(cb, RBP, -16, RAX);
                uint32_t l1 = cb->len;
                x_load64(cb, RAX, RBP, -16);
                x_load64(cb, RCX, RBP, -32);
                x_cmp_rr(cb, RAX, RCX);
                uint32_t j_end1 = x_jcc_placeholder(cb, 0x8D);
                x_mov_ri64(cb, RDX, 24);
                x_imul_rr(cb, RAX, RDX);
                x_add_rr(cb, RAX, R15);
                x_add_ri(cb, RAX, BSS_DL_DATA);
                x_load64(cb, RCX, RAX, 0);
                x_mov_ri64(cb, RDX, (int64_t)b0->sym);
                x_cmp_rr(cb, RCX, RDX);
                uint32_t j_sk1 = x_jcc_placeholder(cb, 0x85);
                x_mov_ri64(cb, RDI, (int64_t)rn->sym);
                if (b0->a == rn->a && b0->b == rn->b) {
                    x_load64(cb, RSI, RAX, 8);
                    x_load64(cb, RDX, RAX, 16);
                } else if (b0->b == rn->a && b0->a == rn->b) {
                    x_load64(cb, RSI, RAX, 16);
                    x_load64(cb, RDX, RAX, 8);
                } else if (b0->a == rn->a && b0->a == rn->b) {
                    x_load64(cb, RSI, RAX, 8);
                    x_load64(cb, RDX, RAX, 8);
                } else if (b0->b == rn->a && b0->b == rn->b) {
                    x_load64(cb, RSI, RAX, 16);
                    x_load64(cb, RDX, RAX, 16);
                } else {
                    diag_error(cg->diag, cg->ast->filename, rn->line, "datalog_unbound_var",
                               "Datalog rule head references variable not bound in body");
                }
                uint32_t c_ins = x_call_placeholder(cb);
                x_patch_rel32(cb, c_ins, dl_insert_off);
                x_load64(cb, RCX, RBP, -8);
                x_or_rr(cb, RCX, RAX);
                x_store64(cb, RBP, -8, RCX);
                x_patch_rel32(cb, j_sk1, cb->len);
                x_load64(cb, RAX, RBP, -16);
                x_add_ri(cb, RAX, 1);
                x_store64(cb, RBP, -16, RAX);
                uint32_t jb1 = x_jmp_placeholder(cb);
                x_patch_rel32(cb, jb1, l1);
                x_patch_rel32(cb, j_end1, cb->len);
            } else if (rn->kids_len == 2) {
                // General binary join rule matching actual head/body variable bindings!
                Node *b0 = &cg->ast->nodes[cg->ast->kids[rn->kids_off]];
                Node *b1 = &cg->ast->nodes[cg->ast->kids[rn->kids_off + 1]];
                // Map head vars rn->a, rn->b to (atom 0/1, offset 8/16)
                int h0_atom = -1, h0_off = 0, h1_atom = -1, h1_off = 0;
                if (rn->a == b0->a) { h0_atom = 0; h0_off = 8; }
                else if (rn->a == b0->b) { h0_atom = 0; h0_off = 16; }
                else if (rn->a == b1->a) { h0_atom = 1; h0_off = 8; }
                else if (rn->a == b1->b) { h0_atom = 1; h0_off = 16; }
                if (rn->b == b0->a) { h1_atom = 0; h1_off = 8; }
                else if (rn->b == b0->b) { h1_atom = 0; h1_off = 16; }
                else if (rn->b == b1->a) { h1_atom = 1; h1_off = 8; }
                else if (rn->b == b1->b) { h1_atom = 1; h1_off = 16; }
                if (h0_atom < 0 || h1_atom < 0) {
                    diag_error(cg->diag, cg->ast->filename, rn->line, "datalog_unbound_var",
                               "Datalog rule head references variable not bound in body");
                    continue;
                }
                x_load64(cb, RAX, R15, BSS_DL_COUNT);
                x_store64(cb, RBP, -32, RAX);
                x_mov_ri64(cb, RAX, 0);
                x_store64(cb, RBP, -16, RAX); // i = 0
                uint32_t li = cb->len;
                x_load64(cb, RAX, RBP, -16);
                x_load64(cb, RCX, RBP, -32);
                x_cmp_rr(cb, RAX, RCX);
                uint32_t j_ei = x_jcc_placeholder(cb, 0x8D);
                x_mov_ri64(cb, RDX, 24); x_imul_rr(cb, RAX, RDX); x_add_rr(cb, RAX, R15); x_add_ri(cb, RAX, BSS_DL_DATA);
                x_load64(cb, RCX, RAX, 0);
                x_mov_ri64(cb, RDX, (int64_t)b0->sym);
                x_cmp_rr(cb, RCX, RDX);
                uint32_t j_si = x_jcc_placeholder(cb, 0x85);
                uint32_t j_si_eq = 0;
                if (b0->a == b0->b) {
                    x_load64(cb, RCX, RAX, 8);
                    x_load64(cb, RDX, RAX, 16);
                    x_cmp_rr(cb, RCX, RDX);
                    j_si_eq = x_jcc_placeholder(cb, 0x85);
                }

                // Inner loop j = 0..n
                x_mov_ri64(cb, RAX, 0);
                x_store64(cb, RBP, -24, RAX);
                uint32_t lj = cb->len;
                x_load64(cb, RAX, RBP, -24);
                x_load64(cb, RCX, RBP, -32);
                x_cmp_rr(cb, RAX, RCX);
                uint32_t j_ej = x_jcc_placeholder(cb, 0x8D);
                x_mov_ri64(cb, RDX, 24); x_imul_rr(cb, RAX, RDX); x_add_rr(cb, RAX, R15); x_add_ri(cb, RAX, BSS_DL_DATA);
                x_load64(cb, RCX, RAX, 0);
                x_mov_ri64(cb, RDX, (int64_t)b1->sym);
                x_cmp_rr(cb, RCX, RDX);
                uint32_t j_sj[8];
                uint32_t n_jsj = 0;
                j_sj[n_jsj++] = x_jcc_placeholder(cb, 0x85);
                if (b1->a == b1->b) {
                    x_load64(cb, RCX, RAX, 8);
                    x_load64(cb, RDX, RAX, 16);
                    x_cmp_rr(cb, RCX, RDX);
                    j_sj[n_jsj++] = x_jcc_placeholder(cb, 0x85);
                }

                // Load ptr_i into r8, ptr_j in rax; check ALL variable equalities between b0 and b1
                x_load64(cb, R8, RBP, -16);
                x_mov_ri64(cb, RDX, 24); x_imul_rr(cb, R8, RDX); x_add_rr(cb, R8, R15); x_add_ri(cb, R8, BSS_DL_DATA);
                uint32_t b0v[2] = { b0->a, b0->b };
                uint32_t b1v[2] = { b1->a, b1->b };
                for (int c0 = 0; c0 < 2; c0++) {
                    for (int c1 = 0; c1 < 2; c1++) {
                        if (b0v[c0] == b1v[c1] && n_jsj < 8) {
                            x_load64(cb, RCX, R8, (c0 + 1) * 8);
                            x_load64(cb, RDX, RAX, (c1 + 1) * 8);
                            x_cmp_rr(cb, RCX, RDX);
                            j_sj[n_jsj++] = x_jcc_placeholder(cb, 0x85);
                        }
                    }
                }

                x_mov_ri64(cb, RDI, (int64_t)rn->sym);
                x_load64(cb, RSI, h0_atom == 0 ? R8 : RAX, h0_off);
                x_load64(cb, RDX, h1_atom == 0 ? R8 : RAX, h1_off);
                uint32_t c_ins = x_call_placeholder(cb);
                x_patch_rel32(cb, c_ins, dl_insert_off);
                x_load64(cb, RCX, RBP, -8);
                x_or_rr(cb, RCX, RAX);
                x_store64(cb, RBP, -8, RCX);

                uint32_t nj = cb->len;
                for (uint32_t k = 0; k < n_jsj; k++) x_patch_rel32(cb, j_sj[k], nj);
                x_load64(cb, RAX, RBP, -24); x_add_ri(cb, RAX, 1); x_store64(cb, RBP, -24, RAX);
                uint32_t jbj = x_jmp_placeholder(cb); x_patch_rel32(cb, jbj, lj);

                uint32_t ni = cb->len;
                x_patch_rel32(cb, j_ej, ni);
                x_patch_rel32(cb, j_si, ni);
                if (j_si_eq) x_patch_rel32(cb, j_si_eq, ni);
                x_load64(cb, RAX, RBP, -16); x_add_ri(cb, RAX, 1); x_store64(cb, RBP, -16, RAX);
                uint32_t jbi = x_jmp_placeholder(cb); x_patch_rel32(cb, jbi, li);
                x_patch_rel32(cb, j_ei, cb->len);
            } else if (rn->kids_len > 2) {
                diag_error(cg->diag, cg->ast->filename, rn->line, "datalog_unsupported_rule",
                           "Datalog rules with more than 2 body atoms are not supported (split into binary rules)");
            }
        }

        x_load64(cb, RAX, RBP, -8);
        x_test_rr(cb, RAX, RAX);
        uint32_t j_again = x_jcc_placeholder(cb, 0x85);
        x_patch_rel32(cb, j_again, fp_top);
    }

    x_mov_rr(cb, RSP, RBP);
    x_pop(cb, RBP);
    x_ret(cb);
}

static void cg_dce_mark_sym(Cg *cg, uint32_t sym, uint8_t *used, uint32_t *q, uint32_t *qlen) {
    if (!sym) return;
    CgFn *f = cg_find_fn(cg, sym);
    if (!f) return;
    uint32_t id = (uint32_t)(f - cg->fns);
    if (!used[id]) {
        used[id] = 1;
        q[(*qlen)++] = id;
    }
}

static void cg_dce_walk(Cg *cg, uint32_t nd, uint8_t *used, uint32_t *q, uint32_t *qlen) {
    if (!nd) return;
    const Node *n = &cg->ast->nodes[nd];
    if (n->sym) cg_dce_mark_sym(cg, n->sym, used, q, qlen);
    if (n->kind == ND_CALL && n->sym) {
        const char *cn = strpool_get(cg->ast->sp, n->sym);
        if (strcmp(cn, "assert") == 0 || strcmp(cn, "assert_eq") == 0) {
            cg_dce_mark_sym(cg, strpool_intern_cstr(cg->ast->sp, "__rama_assert_fail"), used, q, qlen);
            cg_dce_mark_sym(cg, strpool_intern_cstr(cg->ast->sp, "str_eq"), used, q, qlen);
            cg_dce_mark_sym(cg, strpool_intern_cstr(cg->ast->sp, "str_cmp"), used, q, qlen);
        }
    } else if (n->kind == ND_MATCH) {
        cg_dce_mark_sym(cg, strpool_intern_cstr(cg->ast->sp, "str_eq"), used, q, qlen);
    } else if (n->kind == ND_PROVIDE) {
        for (uint32_t k = 0; k < n->kids_len; k++) {
            uint32_t bnd = cg->ast->kids[n->kids_off + k];
            uint32_t imp = cg->ast->nodes[bnd].sym2;
            if (!imp) continue;
            char pre[256];
            snprintf(pre, sizeof(pre), "%s__", strpool_get(cg->ast->sp, imp));
            size_t plen = strlen(pre);
            for (uint32_t fi = 0; fi < cg->fn_count; fi++) {
                const char *fnm = strpool_get(cg->ast->sp, cg->fns[fi].name);
                if (strncmp(fnm, pre, plen) == 0) {
                    cg_dce_mark_sym(cg, cg->fns[fi].name, used, q, qlen);
                }
            }
        }
    }
    cg_dce_walk(cg, n->a, used, q, qlen);
    cg_dce_walk(cg, n->b, used, q, qlen);
    cg_dce_walk(cg, n->c, used, q, qlen);
    for (uint32_t i = 0; i < n->kids_len; i++) {
        cg_dce_walk(cg, cg->ast->kids[n->kids_off + i], used, q, qlen);
    }
}

#include "ir_x64.c"

// Compile one top-level function into cg->code
static void cg_compile_fn(Cg *cg, CgFn *fn, bool pad_slot) {
    if (cg_try_compile_fn_ir(cg, fn, pad_slot)) return;
    CodeBuf *cb = &cg->code;
    Node *n = &cg->ast->nodes[fn->node];
    fn->code_off = cb->len;

    cg->local_count = 0;
    cg->loc_base = 0;
    cg->max_slots = 0;
    cg->cur_slots = 0;
    cg->inline_depth = 0;
    cg->cleanup_count = 0;
    cg->cur_fn_ens = n->c;
    cg->loop_depth = 0;
    cg->prov_count = 0;
    cg->licm_vec_sym = 0;
    cg->licm_active = 0;
    cg->rax_vec_sym = 0;
    cg->rax_idx_sym = 0;
    cg->zero_init_count = 0;
    cb->last_push_rax_pos = UINT32_MAX;

    cg_plan_regalloc(cg, n);

    // Shrink-wrap fast early-return guard `if p0.len() <= C { return }` before prologue!
    bool skip_first_stmt = false;
    if (cg->opt_level >= 2 && cg->ra_count > 0 && n->b == 0 && n->c == 0 && n->kids_len >= 1 &&
        n->a && cg->ast->nodes[n->a].kind == ND_BLOCK && cg->ast->nodes[n->a].kids_len >= 2) {
        uint32_t p0_sym = cg->ast->nodes[cg->ast->kids[n->kids_off]].sym;
        uint32_t k0 = cg->ast->kids[cg->ast->nodes[n->a].kids_off];
        uint32_t inner = (cg->ast->nodes[k0].kind == ND_EXPR_STMT) ? cg->ast->nodes[k0].a : k0;
        const Node *ifn = &cg->ast->nodes[inner];
        if (ifn->kind == ND_IF && ifn->c == 0 && ifn->b &&
            cg->ast->nodes[ifn->b].kind == ND_BLOCK && cg->ast->nodes[ifn->b].kids_len == 1) {
            const Node *rb = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[ifn->b].kids_off]];
            int64_t ret_v = 0;
            bool ret_ok = (rb->kind == ND_RETURN && (!rb->a || cg_eval_const_cg(cg, rb->a, 0, &ret_v)));
            const Node *cn = &cg->ast->nodes[ifn->a];
            int64_t cmp_v = 0;
            if (ret_ok && cn->kind == ND_BINOP &&
                (cn->op == TOK_LE || cn->op == TOK_LT || cn->op == TOK_EQEQ) &&
                cg_eval_const_cg(cg, cn->b, 0, &cmp_v) && x_is_i32(cmp_v)) {
                const Node *lh = &cg->ast->nodes[cn->a];
                bool is_p0_len = false;
                if (lh->kind == ND_CALL && lh->kids_len == 1 &&
                    cg->ast->nodes[cg->ast->kids[lh->kids_off]].kind == ND_IDENT &&
                    cg->ast->nodes[cg->ast->kids[lh->kids_off]].sym == p0_sym) {
                    const char *cname = strpool_get(cg->ast->sp, lh->sym);
                    if (strcmp(cname, "Vec__len") == 0 || strcmp(cname, "vec_len") == 0 ||
                        strcmp(cname, "Bytes__len") == 0 || strcmp(cname, "bytes_len") == 0) {
                        is_p0_len = true;
                    }
                }
                if (is_p0_len) {
                    x_load64(cb, RAX, RDI, 8);
                    x_alu_ri(cb, 7, RAX, (int32_t)cmp_v);
                    uint8_t inv = (cn->op == TOK_LE) ? 0x8F : (cn->op == TOK_LT) ? 0x8D : 0x85;
                    uint32_t j_enter = x_jcc_placeholder(cb, inv);
                    x_mov_ri64(cb, RAX, ret_v);
                    x_ret(cb);
                    x_patch_rel32(cb, j_enter, cb->len);
                    skip_first_stmt = true;
                }
            }
        } else if (cg->ast->nodes[n->a].kids_len >= 3) {
            // Shrink-wrap `let l = load64(p0, 0); if l == 0 { return C }` (zero frame on leaf nodes!)
            const Node *l0 = &cg->ast->nodes[k0];
            uint32_t k1 = cg->ast->kids[cg->ast->nodes[n->a].kids_off + 1];
            uint32_t in1 = (cg->ast->nodes[k1].kind == ND_EXPR_STMT) ? cg->ast->nodes[k1].a : k1;
            const Node *if1 = &cg->ast->nodes[in1];
            if (l0->kind == ND_LET && l0->a && cg->ast->nodes[l0->a].kind == ND_CALL &&
                cg->ast->nodes[l0->a].kids_len == 2 &&
                strcmp(strpool_get(cg->ast->sp, cg->ast->nodes[l0->a].sym), "load64") == 0) {
                uint32_t a0 = cg->ast->kids[cg->ast->nodes[l0->a].kids_off];
                uint32_t a1 = cg->ast->kids[cg->ast->nodes[l0->a].kids_off + 1];
                int64_t off_v = -1;
                if (cg->ast->nodes[a0].kind == ND_IDENT && cg->ast->nodes[a0].sym == p0_sym &&
                    cg_eval_const_cg(cg, a1, 0, &off_v) && off_v == 0 &&
                    if1->kind == ND_IF && if1->c == 0 && if1->b &&
                    cg->ast->nodes[if1->b].kind == ND_BLOCK && cg->ast->nodes[if1->b].kids_len == 1) {
                    const Node *rb = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[if1->b].kids_off]];
                    int64_t ret_v = 0, cmp_v = -1;
                    const Node *cn = &cg->ast->nodes[if1->a];
                    if (rb->kind == ND_RETURN && (!rb->a || cg_eval_const_cg(cg, rb->a, 0, &ret_v)) &&
                        cn->kind == ND_BINOP && cn->op == TOK_EQEQ &&
                        cg->ast->nodes[cn->a].kind == ND_IDENT && cg->ast->nodes[cn->a].sym == l0->sym &&
                        cg_eval_const_cg(cg, cn->b, 0, &cmp_v) && cmp_v == 0) {
                        x_load64(cb, RAX, RDI, 0);
                        x_test_rr(cb, RAX, RAX);
                        uint32_t j_enter = x_jcc_placeholder(cb, 0x85); // jnz enter
                        x_mov_ri64(cb, RAX, ret_v);
                        x_ret(cb);
                        x_patch_rel32(cb, j_enter, cb->len);
                    }
                }
            } else if (l0->kind == ND_LET && l0->a && cg->ast->nodes[l0->a].kind == ND_CALL &&
                       cg->ast->nodes[l0->a].kids_len == 1 &&
                       strcmp(strpool_get(cg->ast->sp, cg->ast->nodes[l0->a].sym), "ds_alloc") == 0) {
                // Shrink-wrap `let n = ds_alloc(16); if p0 == 0 { store64(n,0,0); store64(n,8,0); return n }`
                int64_t sz_v = 0;
                if (cg_eval_const_cg(cg, cg->ast->kids[cg->ast->nodes[l0->a].kids_off], 0, &sz_v) && sz_v == 16 &&
                    if1->kind == ND_IF && if1->c == 0 && if1->b &&
                    cg->ast->nodes[if1->b].kind == ND_BLOCK && cg->ast->nodes[if1->b].kids_len == 3) {
                    const Node *cn = &cg->ast->nodes[if1->a];
                    int64_t cmp_v = -1;
                    const Node *b0 = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[if1->b].kids_off + 0]];
                    const Node *b1 = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[if1->b].kids_off + 1]];
                    const Node *b2 = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[if1->b].kids_off + 2]];
                    uint32_t s0 = (b0->kind == ND_EXPR_STMT) ? b0->a : cg->ast->kids[cg->ast->nodes[if1->b].kids_off + 0];
                    uint32_t s1 = (b1->kind == ND_EXPR_STMT) ? b1->a : cg->ast->kids[cg->ast->nodes[if1->b].kids_off + 1];
                    const Node *st0 = &cg->ast->nodes[s0];
                    const Node *st1 = &cg->ast->nodes[s1];
                    int64_t o0 = -1, v0 = -1, o1 = -1, v1 = -1;
                    if (cn->kind == ND_BINOP && cn->op == TOK_EQEQ &&
                        cg->ast->nodes[cn->a].kind == ND_IDENT && cg->ast->nodes[cn->a].sym == p0_sym &&
                        cg_eval_const_cg(cg, cn->b, 0, &cmp_v) && cmp_v == 0 &&
                        st0->kind == ND_CALL && st0->kids_len == 3 && strcmp(strpool_get(cg->ast->sp, st0->sym), "store64") == 0 &&
                        cg->ast->nodes[cg->ast->kids[st0->kids_off]].sym == l0->sym &&
                        cg_eval_const_cg(cg, cg->ast->kids[st0->kids_off + 1], 0, &o0) && o0 == 0 &&
                        cg_eval_const_cg(cg, cg->ast->kids[st0->kids_off + 2], 0, &v0) && v0 == 0 &&
                        st1->kind == ND_CALL && st1->kids_len == 3 && strcmp(strpool_get(cg->ast->sp, st1->sym), "store64") == 0 &&
                        cg->ast->nodes[cg->ast->kids[st1->kids_off]].sym == l0->sym &&
                        cg_eval_const_cg(cg, cg->ast->kids[st1->kids_off + 1], 0, &o1) && o1 == 8 &&
                        cg_eval_const_cg(cg, cg->ast->kids[st1->kids_off + 2], 0, &v1) && v1 == 0 &&
                        b2->kind == ND_RETURN && b2->a && cg->ast->nodes[b2->a].kind == ND_IDENT &&
                        cg->ast->nodes[b2->a].sym == l0->sym) {
                        x_test_rr(cb, RDI, RDI);
                        uint32_t j_enter = x_jcc_placeholder(cb, 0x85); // jnz enter
                        x_load64(cb, RAX, R15, BSS_DS_PTR);
                        x_mov_rr(cb, RDX, RAX);
                        x_add_ri(cb, RDX, 16);
                        x_load64(cb, RCX, R15, BSS_DS_END);
                        x_cmp_rr(cb, RDX, RCX);
                        uint32_t j_slow = x_jcc_placeholder(cb, 0x87); // ja slow (enter full prologue)
                        x_store64(cb, R15, BSS_DS_PTR, RDX);
                        emit2(cb, 0x31, 0xC9); // xor ecx, ecx
                        x_store64(cb, RAX, 0, RCX);
                        x_store64(cb, RAX, 8, RCX);
                        x_ret(cb);
                        x_patch_rel32(cb, j_slow, cb->len);
                        x_patch_rel32(cb, j_enter, cb->len);
                    }
                }
            }
        }
    }

    // Prologue: push rbp; mov rbp, rsp; sub rsp, <frame_size_placeholder>
    x_push(cb, RBP);
    x_mov_rr(cb, RBP, RSP);
    emit3(cb, 0x48, 0x81, 0xEC); // sub rsp, imm32
    uint32_t frame_imm_pos = cb->len;
    emit_u32(cb, 0);

    // Save callee-saved registers allocated to hot locals
    for (uint32_t k = 0; k < cg->ra_count; k++) {
        cg->ra_save_offs[k] = cg_alloc_local(cg, 0, 0);
        x_store64(cb, RBP, cg->ra_save_offs[k], cg->ra_regs[k]);
    }

    // Bind parameters (0..5 from ARG_REGS, 6+ from [rbp + 16 + (i-6)*8])
    int32_t param_offs[6] = {0, 0, 0, 0, 0, 0};
    uint32_t param_syms[6] = {0, 0, 0, 0, 0, 0};
    for (uint32_t i = 0; i < n->kids_len; i++) {
        uint32_t pnd = cg->ast->kids[n->kids_off + i];
        uint32_t psym = cg->ast->nodes[pnd].sym;
        uint32_t pty = cg->ast->nodes[pnd].sym2;
        int32_t off = cg_alloc_local(cg, psym, pty);
        if (i < 6) {
            param_offs[i] = off;
            param_syms[i] = psym;
            cg_store_loc(cb, off, ARG_REGS[i]);
        } else {
            x_load64(cb, RAX, RBP, (int32_t)(16 + (i - 6) * 8));
            cg_store_loc(cb, off, RAX);
        }
    }

    // Enforce runtime `requires` precondition contract if present (exits 101 on violation)
    if (n->b != 0) {
        cg_emit_contract_trap(cg, n->b, 101);
    }

    // Tail-Recursive Accumulation Elimination (TRE-Add) at -O2:
    //   Form A: `return lhs + self_fn(args...)`  (e.g. `bintrees` `check`)
    //   Form B: `if cond { acc += self_fn(args...) }; return acc` (e.g. `tree` `sum_tree`)
    int tre_form = 0;
    uint32_t tre_lhs = 0, tre_call = 0, tre_if_cond = 0, tre_acc_var = 0;
    if (cg->opt_level >= 2 && !skip_first_stmt && n->b == 0 && n->c == 0 &&
        n->kids_len >= 1 && n->kids_len <= 6 &&
        n->a && cg->ast->nodes[n->a].kind == ND_BLOCK && cg->ast->nodes[n->a].kids_len >= 2) {
        const Node *bn = &cg->ast->nodes[n->a];
        uint32_t nb = bn->kids_len;
        bool has_cl = false;
        for (uint32_t si = 0; si < nb; si++) {
            uint8_t sk = cg->ast->nodes[cg->ast->kids[bn->kids_off + si]].kind;
            if (sk == ND_DEFER || sk == ND_REGION || sk == ND_PROVIDE) { has_cl = true; break; }
        }
        if (!has_cl) {
            const Node *last = &cg->ast->nodes[cg->ast->kids[bn->kids_off + nb - 1]];
            if (last->kind == ND_RETURN && last->a) {
                const Node *ra = &cg->ast->nodes[last->a];
                if (ra->kind == ND_BINOP && ra->op == TOK_PLUS && !(ra->flags & 1) && ra->b) {
                    const Node *rc = &cg->ast->nodes[ra->b];
                    if (rc->kind == ND_CALL && rc->op == 0 && rc->sym == n->sym && rc->kids_len == n->kids_len) {
                        tre_form = 1; tre_lhs = ra->a; tre_call = ra->b;
                    }
                } else if (nb >= 3 && ra->kind == ND_IDENT) {
                    uint32_t prev_nd = cg->ast->kids[bn->kids_off + nb - 2];
                    uint32_t p_in = (cg->ast->nodes[prev_nd].kind == ND_EXPR_STMT) ? cg->ast->nodes[prev_nd].a : prev_nd;
                    const Node *pif = &cg->ast->nodes[p_in];
                    if (pif->kind == ND_IF && pif->c == 0 && pif->b &&
                        cg->ast->nodes[pif->b].kind == ND_BLOCK && cg->ast->nodes[pif->b].kids_len == 1) {
                        const Node *as = &cg->ast->nodes[cg->ast->kids[cg->ast->nodes[pif->b].kids_off]];
                        if (as->kind == ND_ASSIGN && as->op == TOK_PLUS_EQ && !(as->flags & 1) &&
                            as->a && cg->ast->nodes[as->a].kind == ND_IDENT &&
                            cg->ast->nodes[as->a].sym == ra->sym && as->b) {
                            const Node *rc = &cg->ast->nodes[as->b];
                            if (rc->kind == ND_CALL && rc->op == 0 && rc->sym == n->sym && rc->kids_len == n->kids_len) {
                                tre_form = 2; tre_if_cond = pif->a; tre_acc_var = ra->sym; tre_call = as->b;
                            }
                        }
                    }
                }
            }
        }
    }

    if (tre_form != 0) {
        const Node *bn = &cg->ast->nodes[n->a];
        uint32_t nb = bn->kids_len;
        cg->tre_acc_off = cg_alloc_local(cg, 0, 0);
        x_mov_ri64(cb, RAX, 0);
        x_store64(cb, RBP, cg->tre_acc_off, RAX);
        cg->tre_top_pos = cb->len;
        cg->tre_active = true;
        uint32_t saved_l = cg->local_count;
        uint32_t emit_n = (tre_form == 1) ? (nb - 1) : (nb - 2);
        for (uint32_t i = 0; i < emit_n; i++) {
            cg_stmt(cg, cg->ast->kids[bn->kids_off + i]);
        }
        const Node *tc = &cg->ast->nodes[tre_call];
        if (tre_form == 1) {
            cg_expr(cg, tre_lhs);
            x_load64(cb, RCX, RBP, cg->tre_acc_off);
            x_add_rr(cb, RAX, RCX);
            x_store64(cb, RBP, cg->tre_acc_off, RAX);
            uint32_t ch_idx[6]; uint32_t n_ch = 0;
            for (uint32_t ai = 0; ai < n->kids_len; ai++) {
                uint32_t a_nd = cg->ast->kids[tc->kids_off + ai];
                if (cg->ast->nodes[a_nd].kind == ND_IDENT && cg->ast->nodes[a_nd].sym == param_syms[ai]) continue;
                cg_expr(cg, a_nd);
                x_push_rax(cb);
                ch_idx[n_ch++] = ai;
            }
            for (int ci = (int)n_ch - 1; ci >= 0; ci--) {
                x_pop_reg(cb, RAX);
                cg_store_loc(cb, param_offs[ch_idx[ci]], RAX);
            }
            uint32_t jb = x_jmp_placeholder(cb);
            x_patch_rel32(cb, jb, cg->tre_top_pos);
        } else {
            uint32_t j_done = cg_jcc_false(cg, tre_if_cond);
            int32_t aoff = cg_find_local(cg, tre_acc_var, NULL);
            cg_load_loc(cb, RAX, aoff);
            x_load64(cb, RCX, RBP, cg->tre_acc_off);
            x_add_rr(cb, RAX, RCX);
            x_store64(cb, RBP, cg->tre_acc_off, RAX);
            uint32_t ch_idx[6]; uint32_t n_ch = 0;
            for (uint32_t ai = 0; ai < n->kids_len; ai++) {
                uint32_t a_nd = cg->ast->kids[tc->kids_off + ai];
                if (cg->ast->nodes[a_nd].kind == ND_IDENT && cg->ast->nodes[a_nd].sym == param_syms[ai]) continue;
                cg_expr(cg, a_nd);
                x_push_rax(cb);
                ch_idx[n_ch++] = ai;
            }
            for (int ci = (int)n_ch - 1; ci >= 0; ci--) {
                x_pop_reg(cb, RAX);
                cg_store_loc(cb, param_offs[ch_idx[ci]], RAX);
            }
            uint32_t jb = x_jmp_placeholder(cb);
            x_patch_rel32(cb, jb, cg->tre_top_pos);
            x_patch_rel32(cb, j_done, cb->len);
            cg_stmt(cg, cg->ast->kids[bn->kids_off + nb - 1]);
        }
        cg->tre_active = false;
        cg->local_count = saved_l;
    } else if (skip_first_stmt) {
        const Node *bn = &cg->ast->nodes[n->a];
        uint32_t saved_l = cg->local_count;
        uint32_t saved_c = cg->cleanup_count;
        for (uint32_t i = 1; i < bn->kids_len; i++) {
            uint32_t st = cg->ast->kids[bn->kids_off + i];
            uint32_t inner = (cg->ast->nodes[st].kind == ND_EXPR_STMT) ? cg->ast->nodes[st].a : st;
            if (i + 1 < bn->kids_len && cg->ast->nodes[inner].kind == ND_IF && cg->ast->nodes[inner].c == 0) {
                const Node *ifn = &cg->ast->nodes[inner];
                uint32_t j_else = cg_jcc_false(cg, ifn->a);
                cg_expr(cg, ifn->b);
                x_patch_rel32(cb, j_else, cb->len);
            } else {
                cg_stmt(cg, st);
            }
        }
        if (cg->cleanup_count > saved_c) {
            x_push_rax(cb);
            cg_emit_cleanups(cg, saved_c);
            x_pop_reg(cb, RAX);
            cg->cleanup_count = saved_c;
        }
        if (bn->op == 0) cg->local_count = saved_l;
    } else {
        cg_expr(cg, n->a);
    }

    if (cg->cleanup_count > 0) {
        x_push_rax(cb);
        cg_emit_cleanups(cg, 0);
        cg->cleanup_count = 0;
        x_pop_reg(cb, RAX);
    }
    // `main` implicitly returns 0 when falling off the end of its block
    if (n->a && cg->ast->nodes[n->a].kind == ND_BLOCK &&
        strcmp(strpool_get(cg->ast->sp, fn->name), "main") == 0) {
        x_mov_ri64(cb, RAX, 0);
    }
    // Enforce runtime `ensures` postcondition contract if present (exits 102 on violation)
    if (cg->cur_fn_ens != 0) {
        uint32_t saved_l = cg->local_count;
        uint32_t res_sym = strpool_intern_cstr(cg->ast->sp, "result");
        int32_t res_off = cg_alloc_local(cg, res_sym, 0);
        x_store64(cb, RBP, res_off, RAX);
        cg_emit_contract_trap(cg, cg->cur_fn_ens, 102);
        x_load64(cb, RAX, RBP, res_off);
        cg->local_count = saved_l;
    }

    // Default epilogue
    cg_emit_epilogue(cg);

    uint32_t frame_sz = ((cg->max_slots * 8) + 31U) & ~15U;
    patch_u32(cb, frame_imm_pos, frame_sz);

    fn->code_len = cb->len - fn->code_off;
    if (pad_slot) {
        // Reserve small padded slot (rounded up to 64 bytes + 64 bytes slack) for O(1) in-place ELF patching!
        uint32_t slot = ((fn->code_len + 64U) + 63U) & ~63U;
        while (cb->len - fn->code_off < slot) emit1(cb, 0x90); // nop padding
        fn->slot_cap = slot;
    } else {
        fn->slot_cap = fn->code_len;
    }
}

// =============================================================================
// Static Linux x86-64 ELF64 Writer (Zero External Linker)
// =============================================================================

#define ELF_BASE_VADDR 0x400000ULL
#define ELF_HDR_SIZE   (64U + 2U * 56U) // 176 bytes
#define ELF_TEXT_OFF   256U

static void elf64_put_shdr(uint8_t *dst, uint32_t sh_name, uint32_t sh_type, uint64_t sh_flags,
                           uint64_t sh_addr, uint64_t sh_offset, uint64_t sh_size,
                           uint32_t sh_link, uint32_t sh_info, uint64_t sh_addralign, uint64_t sh_entsize) {
    memcpy(dst + 0, &sh_name, 4);
    memcpy(dst + 4, &sh_type, 4);
    memcpy(dst + 8, &sh_flags, 8);
    memcpy(dst + 16, &sh_addr, 8);
    memcpy(dst + 24, &sh_offset, 8);
    memcpy(dst + 32, &sh_size, 8);
    memcpy(dst + 40, &sh_link, 4);
    memcpy(dst + 44, &sh_info, 4);
    memcpy(dst + 48, &sh_addralign, 8);
    memcpy(dst + 56, &sh_entsize, 8);
}

static void elf64_put_sym(uint8_t *dst, uint32_t st_name, uint8_t st_info, uint8_t st_other,
                          uint16_t st_shndx, uint64_t st_value, uint64_t st_size) {
    memcpy(dst + 0, &st_name, 4);
    dst[4] = st_info;
    dst[5] = st_other;
    memcpy(dst + 6, &st_shndx, 2);
    memcpy(dst + 8, &st_value, 8);
    memcpy(dst + 16, &st_size, 8);
}

static bool write_static_elf64(const char *path, const uint8_t *code, uint32_t code_len,
                               const uint8_t *rodata, uint32_t rodata_len,
                               uint32_t entry_off, uint32_t rt_alloc_off, uint32_t rt_ds_alloc_off,
                               const CgFn *fns, uint32_t fn_count, StrPool *sp,
                               uint64_t *out_bss_vaddr, uint32_t *out_elf_size) {
    uint32_t rodata_off = (ELF_TEXT_OFF + code_len + 15U) & ~15U;
    uint32_t rx_size = rodata_off + rodata_len;
    uint64_t bss_vaddr = (ELF_BASE_VADDR + rx_size + 4095ULL) & ~4095ULL;
    if (out_bss_vaddr) *out_bss_vaddr = bss_vaddr;

    // Build .strtab and count emitted symbols (0=STN_UNDEF, 1=_start, 2=__rama_rt_alloc, 3=__rama_rt_ds_alloc, ...)
    static const char shstrtab[] = "\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
    uint32_t shstrtab_size = (uint32_t)(sizeof(shstrtab) - 1);

    uint32_t sym_count = 4; // STN_UNDEF + 3 runtime/entry symbols
    uint32_t strtab_cap = 128;
    for (uint32_t i = 0; i < fn_count; i++) {
        if (fns[i].code_len == 0) continue;
        sym_count++;
        strtab_cap += strpool_len(sp, fns[i].name) + 1;
    }
    char *strtab = (char *)malloc(strtab_cap);
    uint32_t strtab_len = 0;
    strtab[strtab_len++] = '\0';
    uint32_t name_start = strtab_len;
    memcpy(strtab + strtab_len, "_start", 7); strtab_len += 7;
    uint32_t name_rt_alloc = strtab_len;
    memcpy(strtab + strtab_len, "__rama_rt_alloc", 16); strtab_len += 16;
    uint32_t name_rt_ds = strtab_len;
    memcpy(strtab + strtab_len, "__rama_rt_ds_alloc", 19); strtab_len += 19;

    uint32_t *fn_name_offs = (uint32_t *)calloc(fn_count ? fn_count : 1, sizeof(uint32_t));
    uint32_t first_fn_off = code_len;
    for (uint32_t i = 0; i < fn_count; i++) {
        if (fns[i].code_len == 0) continue;
        if (fns[i].code_off < first_fn_off) first_fn_off = fns[i].code_off;
        uint32_t sl = strpool_len(sp, fns[i].name);
        if (strtab_len + sl + 1 > strtab_cap) {
            strtab_cap = (strtab_len + sl + 1) * 2;
            strtab = (char *)realloc(strtab, strtab_cap);
        }
        fn_name_offs[i] = strtab_len;
        memcpy(strtab + strtab_len, strpool_get(sp, fns[i].name), sl);
        strtab_len += sl;
        strtab[strtab_len++] = '\0';
    }

    uint32_t symtab_off = (rx_size + 7U) & ~7U;
    uint32_t symtab_size = sym_count * 24U;
    uint32_t strtab_off = symtab_off + symtab_size;
    uint32_t shstrtab_off = strtab_off + strtab_len;
    uint32_t shdr_off = (shstrtab_off + shstrtab_size + 7U) & ~7U;
    uint32_t total_size = shdr_off + 6U * 64U;
    if (out_elf_size) *out_elf_size = total_size;

    uint8_t *img = (uint8_t *)calloc(1, total_size);
    // ELF64 Header (64 bytes)
    img[0] = 0x7F; img[1] = 'E'; img[2] = 'L'; img[3] = 'F';
    img[4] = 2; // ELFCLASS64
    img[5] = 1; // ELFDATA2LSB
    img[6] = 1; // EV_CURRENT
    uint16_t e_type = 2;      // ET_EXEC
    uint16_t e_machine = 62;  // EM_X86_64
    uint32_t e_version = 1;
    uint64_t e_entry = ELF_BASE_VADDR + ELF_TEXT_OFF + entry_off;
    uint64_t e_phoff = 64;
    uint64_t e_shoff = shdr_off;
    uint16_t e_ehsize = 64;
    uint16_t e_phentsize = 56;
    uint16_t e_phnum = 3;
    uint16_t e_shentsize = 64;
    uint16_t e_shnum = 6;
    uint16_t e_shstrndx = 5;
    memcpy(img + 16, &e_type, 2);
    memcpy(img + 18, &e_machine, 2);
    memcpy(img + 20, &e_version, 4);
    memcpy(img + 24, &e_entry, 8);
    memcpy(img + 32, &e_phoff, 8);
    memcpy(img + 40, &e_shoff, 8);
    memcpy(img + 52, &e_ehsize, 2);
    memcpy(img + 54, &e_phentsize, 2);
    memcpy(img + 56, &e_phnum, 2);
    memcpy(img + 58, &e_shentsize, 2);
    memcpy(img + 60, &e_shnum, 2);
    memcpy(img + 62, &e_shstrndx, 2);

    // Program Header 0: PT_LOAD RX (headers + .text + .rodata; .symtab is non-loaded!)
    uint32_t p0_type = 1, p0_flags = 5; // PT_LOAD, PF_R|PF_X
    uint64_t p0_off = 0, p0_vaddr = ELF_BASE_VADDR, p0_sz = rx_size, p0_align = 0x1000;
    uint8_t *ph0 = img + 64;
    memcpy(ph0 + 0, &p0_type, 4);
    memcpy(ph0 + 4, &p0_flags, 4);
    memcpy(ph0 + 8, &p0_off, 8);
    memcpy(ph0 + 16, &p0_vaddr, 8);
    memcpy(ph0 + 24, &p0_vaddr, 8);
    memcpy(ph0 + 32, &p0_sz, 8);
    memcpy(ph0 + 40, &p0_sz, 8);
    memcpy(ph0 + 48, &p0_align, 8);

    // Program Header 1: PT_LOAD RW (.bss, filesz=0, memsz=BSS_TOTAL_SIZE)
    uint32_t p1_type = 1, p1_flags = 6; // PT_LOAD, PF_R|PF_W
    uint64_t p1_off = 0, p1_filesz = 0, p1_memsz = BSS_TOTAL_SIZE, p1_align = 0x1000;
    uint8_t *ph1 = img + 64 + 56;
    memcpy(ph1 + 0, &p1_type, 4);
    memcpy(ph1 + 4, &p1_flags, 4);
    memcpy(ph1 + 8, &p1_off, 8);
    memcpy(ph1 + 16, &bss_vaddr, 8);
    memcpy(ph1 + 24, &bss_vaddr, 8);
    memcpy(ph1 + 32, &p1_filesz, 8);
    memcpy(ph1 + 40, &p1_memsz, 8);
    memcpy(ph1 + 48, &p1_align, 8);

    // Program Header 2: PT_GNU_STACK (non-executable RW stack: PF_R|PF_W)
    uint32_t p2_type = 0x6474e551U, p2_flags = 6;
    uint64_t p2_zero = 0, p2_align = 16;
    uint8_t *ph2 = img + 64 + 2 * 56;
    memcpy(ph2 + 0, &p2_type, 4);
    memcpy(ph2 + 4, &p2_flags, 4);
    memcpy(ph2 + 8, &p2_zero, 8);
    memcpy(ph2 + 16, &p2_zero, 8);
    memcpy(ph2 + 24, &p2_zero, 8);
    memcpy(ph2 + 32, &p2_zero, 8);
    memcpy(ph2 + 40, &p2_zero, 8);
    memcpy(ph2 + 48, &p2_align, 8);

    memcpy(img + ELF_TEXT_OFF, code, code_len);
    if (rodata_len > 0) memcpy(img + rodata_off, rodata, rodata_len);

    // Populate .symtab
    uint8_t *sym_p = img + symtab_off;
    uint64_t text_vaddr = ELF_BASE_VADDR + ELF_TEXT_OFF;
    uint32_t start_sz = rt_alloc_off > entry_off ? (rt_alloc_off - entry_off) : 0;
    uint32_t rta_sz = rt_ds_alloc_off > rt_alloc_off ? (rt_ds_alloc_off - rt_alloc_off) : 0;
    uint32_t rtd_sz = first_fn_off > rt_ds_alloc_off ? (first_fn_off - rt_ds_alloc_off) : 0;
    elf64_put_sym(sym_p + 24, name_start, 0x12, 0, 1, text_vaddr + entry_off, start_sz);
    elf64_put_sym(sym_p + 48, name_rt_alloc, 0x12, 0, 1, text_vaddr + rt_alloc_off, rta_sz);
    elf64_put_sym(sym_p + 72, name_rt_ds, 0x12, 0, 1, text_vaddr + rt_ds_alloc_off, rtd_sz);
    uint32_t sidx = 4;
    for (uint32_t i = 0; i < fn_count; i++) {
        if (fns[i].code_len == 0) continue;
        elf64_put_sym(sym_p + sidx * 24U, fn_name_offs[i], 0x12, 0, 1,
                      text_vaddr + fns[i].code_off, fns[i].code_len);
        sidx++;
    }
    memcpy(img + strtab_off, strtab, strtab_len);
    memcpy(img + shstrtab_off, shstrtab, shstrtab_size);

    // Populate 6 Section Headers: 0=NULL, 1=.text, 2=.rodata, 3=.symtab, 4=.strtab, 5=.shstrtab
    uint8_t *sh = img + shdr_off;
    elf64_put_shdr(sh + 1 * 64, 1, 1, 6, text_vaddr, ELF_TEXT_OFF, code_len, 0, 0, 16, 0);
    elf64_put_shdr(sh + 2 * 64, 7, 1, 2, ELF_BASE_VADDR + rodata_off, rodata_off, rodata_len, 0, 0, 16, 0);
    elf64_put_shdr(sh + 3 * 64, 15, 2, 0, 0, symtab_off, symtab_size, 4, 1, 8, 24);
    elf64_put_shdr(sh + 4 * 64, 23, 3, 0, 0, strtab_off, strtab_len, 0, 0, 1, 0);
    elf64_put_shdr(sh + 5 * 64, 31, 3, 0, 0, shstrtab_off, shstrtab_size, 0, 0, 1, 0);

    free(strtab);
    free(fn_name_offs);

    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0755);
    if (fd < 0) { free(img); return false; }
    size_t done = 0;
    while (done < total_size) {
        ssize_t w = write(fd, img + done, total_size - done);
        if (w <= 0) { close(fd); free(img); return false; }
        done += (size_t)w;
    }
    close(fd);
    free(img);
    return true;
}

static bool write_dynamic_elf64(const char *path, uint8_t *code, uint32_t code_len,
                                uint32_t bss_imm_pos,
                                const uint8_t *rodata, uint32_t rodata_len,
                                uint32_t entry_off, uint32_t rt_alloc_off, uint32_t rt_ds_alloc_off,
                                const CgFn *fns, uint32_t fn_count,
                                const CgExtern *externs, uint32_t extern_count, StrPool *sp,
                                uint32_t *out_elf_size) {
    static const char interp_str[] = "/lib64/ld-linux-x86-64.so.2";
    static const char shstrtab[] = "\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
    uint32_t shstrtab_size = (uint32_t)(sizeof(shstrtab) - 1);
    uint32_t text_off = 512U;
    uint32_t rodata_off = (text_off + code_len + 15U) & ~15U;
    uint32_t interp_off = (rodata_off + rodata_len + 7U) & ~7U;
    uint32_t interp_len = (uint32_t)sizeof(interp_str); // 28 including NUL

    // Unique DT_NEEDED libraries + .dynstr
    uint32_t uniq_libs[128];
    uint32_t uniq_lib_offs[128];
    uint32_t uniq_lib_cnt = 0;
    uint32_t ext_name_offs[128];
    char *dynstr = (char *)malloc(8192);
    uint32_t dynstr_len = 0, dynstr_cap = 8192;
    dynstr[dynstr_len++] = '\0';
    for (uint32_t i = 0; i < extern_count; i++) {
        bool found = false;
        for (uint32_t u = 0; u < uniq_lib_cnt; u++) {
            if (uniq_libs[u] == externs[i].lib_sym) { found = true; break; }
        }
        if (!found && uniq_lib_cnt < 128) {
            const char *ls = strpool_get(sp, externs[i].lib_sym);
            uint32_t ll = strpool_len(sp, externs[i].lib_sym);
            if (dynstr_len + ll + 1 > dynstr_cap) { dynstr_cap = (dynstr_len + ll + 1) * 2; dynstr = (char *)realloc(dynstr, dynstr_cap); }
            uniq_libs[uniq_lib_cnt] = externs[i].lib_sym;
            uniq_lib_offs[uniq_lib_cnt] = dynstr_len;
            memcpy(dynstr + dynstr_len, ls, ll); dynstr_len += ll; dynstr[dynstr_len++] = '\0';
            uniq_lib_cnt++;
        }
        const char *fs = strpool_get(sp, externs[i].fn_sym);
        uint32_t fl = strpool_len(sp, externs[i].fn_sym);
        if (dynstr_len + fl + 1 > dynstr_cap) { dynstr_cap = (dynstr_len + fl + 1) * 2; dynstr = (char *)realloc(dynstr, dynstr_cap); }
        ext_name_offs[i] = dynstr_len;
        memcpy(dynstr + dynstr_len, fs, fl); dynstr_len += fl; dynstr[dynstr_len++] = '\0';
    }

    uint32_t dynstr_off = (interp_off + interp_len + 7U) & ~7U;
    uint32_t dynsym_off = (dynstr_off + dynstr_len + 7U) & ~7U;
    uint32_t dynsym_size = (1U + extern_count) * 24U;
    uint32_t hash_off = (dynsym_off + dynsym_size + 7U) & ~7U;
    uint32_t hash_size = (2U + 1U + (1U + extern_count)) * 4U;
    uint32_t rela_off = (hash_off + hash_size + 7U) & ~7U;
    uint32_t rela_size = extern_count * 24U;
    uint32_t rx_size = rela_off + rela_size;

    uint32_t dyn_file_off = (rx_size + 4095U) & ~4095U;
    uint32_t dyn_entries = uniq_lib_cnt + 10U;
    uint32_t dyn_size = dyn_entries * 16U;
    uint32_t dyn_size_aligned = (dyn_size + 63U) & ~63U;
    uint64_t rw_vaddr = ELF_BASE_VADDR + dyn_file_off;
    uint64_t bss_vaddr = rw_vaddr + dyn_size_aligned;
    memcpy(code + bss_imm_pos, &bss_vaddr, 8);

    // Build .strtab for static .symtab (nm/perf/gdb)
    uint32_t sym_count = 4;
    uint32_t strtab_cap = 128;
    for (uint32_t i = 0; i < fn_count; i++) {
        if (fns[i].code_len == 0) continue;
        sym_count++;
        strtab_cap += strpool_len(sp, fns[i].name) + 1;
    }
    char *strtab = (char *)malloc(strtab_cap);
    uint32_t strtab_len = 0;
    strtab[strtab_len++] = '\0';
    uint32_t name_start = strtab_len; memcpy(strtab + strtab_len, "_start", 7); strtab_len += 7;
    uint32_t name_rta = strtab_len; memcpy(strtab + strtab_len, "__rama_rt_alloc", 16); strtab_len += 16;
    uint32_t name_rtd = strtab_len; memcpy(strtab + strtab_len, "__rama_rt_ds_alloc", 19); strtab_len += 19;
    uint32_t *fn_name_offs = (uint32_t *)calloc(fn_count ? fn_count : 1, sizeof(uint32_t));
    uint32_t first_fn_off = code_len;
    for (uint32_t i = 0; i < fn_count; i++) {
        if (fns[i].code_len == 0) continue;
        if (fns[i].code_off < first_fn_off) first_fn_off = fns[i].code_off;
        uint32_t sl = strpool_len(sp, fns[i].name);
        if (strtab_len + sl + 1 > strtab_cap) { strtab_cap = (strtab_len + sl + 1) * 2; strtab = (char *)realloc(strtab, strtab_cap); }
        fn_name_offs[i] = strtab_len;
        memcpy(strtab + strtab_len, strpool_get(sp, fns[i].name), sl);
        strtab_len += sl; strtab[strtab_len++] = '\0';
    }

    uint32_t symtab_off = (dyn_file_off + dyn_size + 7U) & ~7U;
    uint32_t symtab_size = sym_count * 24U;
    uint32_t strtab_off = symtab_off + symtab_size;
    uint32_t shstrtab_off = strtab_off + strtab_len;
    uint32_t shdr_off = (shstrtab_off + shstrtab_size + 7U) & ~7U;
    uint32_t total_size = shdr_off + 6U * 64U;
    if (out_elf_size) *out_elf_size = total_size;

    uint8_t *img = (uint8_t *)calloc(1, total_size);
    // ELF64 header
    img[0] = 0x7F; img[1] = 'E'; img[2] = 'L'; img[3] = 'F';
    img[4] = 2; img[5] = 1; img[6] = 1;
    uint16_t e_type = 2, e_machine = 62, e_ehsize = 64, e_phentsize = 56, e_phnum = 5;
    uint16_t e_shentsize = 64, e_shnum = 6, e_shstrndx = 5;
    uint32_t e_version = 1;
    uint64_t e_entry = ELF_BASE_VADDR + text_off + entry_off, e_phoff = 64, e_shoff = shdr_off;
    memcpy(img + 16, &e_type, 2); memcpy(img + 18, &e_machine, 2); memcpy(img + 20, &e_version, 4);
    memcpy(img + 24, &e_entry, 8); memcpy(img + 32, &e_phoff, 8); memcpy(img + 40, &e_shoff, 8);
    memcpy(img + 52, &e_ehsize, 2); memcpy(img + 54, &e_phentsize, 2); memcpy(img + 56, &e_phnum, 2);
    memcpy(img + 58, &e_shentsize, 2); memcpy(img + 60, &e_shnum, 2); memcpy(img + 62, &e_shstrndx, 2);

    // 5 Program Headers: 0=PT_INTERP, 1=PT_LOAD(RX), 2=PT_LOAD(RW), 3=PT_DYNAMIC, 4=PT_GNU_STACK(RW)
    struct { uint32_t t, f; uint64_t off, va, fsz, msz, al; } phs[5] = {
        { 3, 4, interp_off, ELF_BASE_VADDR + interp_off, interp_len, interp_len, 1 },
        { 1, 5, 0, ELF_BASE_VADDR, rx_size, rx_size, 0x1000 },
        { 1, 6, dyn_file_off, rw_vaddr, dyn_size, dyn_size_aligned + BSS_TOTAL_SIZE, 0x1000 },
        { 2, 6, dyn_file_off, rw_vaddr, dyn_size, dyn_size, 8 },
        { 0x6474e551U, 6, 0, 0, 0, 0, 16 },
    };
    for (int i = 0; i < 5; i++) {
        uint8_t *ph = img + 64 + i * 56;
        memcpy(ph + 0, &phs[i].t, 4); memcpy(ph + 4, &phs[i].f, 4);
        memcpy(ph + 8, &phs[i].off, 8); memcpy(ph + 16, &phs[i].va, 8); memcpy(ph + 24, &phs[i].va, 8);
        memcpy(ph + 32, &phs[i].fsz, 8); memcpy(ph + 40, &phs[i].msz, 8); memcpy(ph + 48, &phs[i].al, 8);
    }

    memcpy(img + text_off, code, code_len);
    if (rodata_len > 0) memcpy(img + rodata_off, rodata, rodata_len);
    memcpy(img + interp_off, interp_str, interp_len);
    memcpy(img + dynstr_off, dynstr, dynstr_len);
    for (uint32_t i = 0; i < extern_count; i++) {
        elf64_put_sym(img + dynsym_off + (i + 1U) * 24U, ext_name_offs[i], 0x12, 0, 0, 0, 0);
    }
    uint32_t h_nb = 1, h_nc = 1U + extern_count;
    memcpy(img + hash_off + 0, &h_nb, 4);
    memcpy(img + hash_off + 4, &h_nc, 4);
    for (uint32_t i = 0; i < extern_count; i++) {
        uint8_t *rp = img + rela_off + i * 24U;
        uint64_t r_off = bss_vaddr + BSS_EXTERN_TABLE + (uint64_t)i * 8ULL;
        uint64_t r_info = ((uint64_t)(i + 1U) << 32) | 6ULL; // R_X86_64_GLOB_DAT
        uint64_t r_add = 0;
        memcpy(rp + 0, &r_off, 8); memcpy(rp + 8, &r_info, 8); memcpy(rp + 16, &r_add, 8);
    }

    // Populate .dynamic
    uint8_t *dp = img + dyn_file_off;
    uint32_t di = 0;
    for (uint32_t u = 0; u < uniq_lib_cnt; u++) {
        uint64_t tag = 1, val = uniq_lib_offs[u]; // DT_NEEDED
        memcpy(dp + di * 16U, &tag, 8); memcpy(dp + di * 16U + 8, &val, 8); di++;
    }
    uint64_t dt_pairs[][2] = {
        { 4, ELF_BASE_VADDR + hash_off },   // DT_HASH
        { 5, ELF_BASE_VADDR + dynstr_off }, // DT_STRTAB
        { 6, ELF_BASE_VADDR + dynsym_off }, // DT_SYMTAB
        { 7, ELF_BASE_VADDR + rela_off },   // DT_RELA
        { 8, rela_size },                   // DT_RELASZ
        { 9, 24 },                          // DT_RELAENT
        { 10, dynstr_len },                 // DT_STRSZ
        { 11, 24 },                         // DT_SYMENT
        { 0, 0 },                           // DT_NULL
    };
    for (size_t k = 0; k < sizeof(dt_pairs) / sizeof(dt_pairs[0]); k++) {
        memcpy(dp + di * 16U, &dt_pairs[k][0], 8);
        memcpy(dp + di * 16U + 8, &dt_pairs[k][1], 8);
        di++;
    }

    // Populate .symtab + Section Headers
    uint8_t *sym_p = img + symtab_off;
    uint64_t text_vaddr = ELF_BASE_VADDR + text_off;
    uint32_t start_sz = rt_alloc_off > entry_off ? (rt_alloc_off - entry_off) : 0;
    uint32_t rta_sz = rt_ds_alloc_off > rt_alloc_off ? (rt_ds_alloc_off - rt_alloc_off) : 0;
    uint32_t rtd_sz = first_fn_off > rt_ds_alloc_off ? (first_fn_off - rt_ds_alloc_off) : 0;
    elf64_put_sym(sym_p + 24, name_start, 0x12, 0, 1, text_vaddr + entry_off, start_sz);
    elf64_put_sym(sym_p + 48, name_rta, 0x12, 0, 1, text_vaddr + rt_alloc_off, rta_sz);
    elf64_put_sym(sym_p + 72, name_rtd, 0x12, 0, 1, text_vaddr + rt_ds_alloc_off, rtd_sz);
    uint32_t sidx = 4;
    for (uint32_t i = 0; i < fn_count; i++) {
        if (fns[i].code_len == 0) continue;
        elf64_put_sym(sym_p + sidx * 24U, fn_name_offs[i], 0x12, 0, 1, text_vaddr + fns[i].code_off, fns[i].code_len);
        sidx++;
    }
    memcpy(img + strtab_off, strtab, strtab_len);
    memcpy(img + shstrtab_off, shstrtab, shstrtab_size);
    uint8_t *sh = img + shdr_off;
    elf64_put_shdr(sh + 1 * 64, 1, 1, 6, text_vaddr, text_off, code_len, 0, 0, 16, 0);
    elf64_put_shdr(sh + 2 * 64, 7, 1, 2, ELF_BASE_VADDR + rodata_off, rodata_off, rodata_len, 0, 0, 16, 0);
    elf64_put_shdr(sh + 3 * 64, 15, 2, 0, 0, symtab_off, symtab_size, 4, 1, 8, 24);
    elf64_put_shdr(sh + 4 * 64, 23, 3, 0, 0, strtab_off, strtab_len, 0, 0, 1, 0);
    elf64_put_shdr(sh + 5 * 64, 31, 3, 0, 0, shstrtab_off, shstrtab_size, 0, 0, 1, 0);

    free(dynstr);
    free(strtab);
    free(fn_name_offs);

    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0755);
    if (fd < 0) { free(img); return false; }
    size_t done = 0;
    while (done < total_size) {
        ssize_t w = write(fd, img + done, total_size - done);
        if (w <= 0) { close(fd); free(img); return false; }
        done += (size_t)w;
    }
    close(fd);
    free(img);
    return true;
}

// JIT host bridge callbacks (called directly from JIT-compiled x86-64 code!)
static int64_t jit_bridge_gpu_dispatch(int64_t code_ptr, int64_t n, int64_t in0, int64_t in1, int64_t out) {
    char dev[128];
    bool ok = rama_gpu_dispatch((const CodeNode *)(intptr_t)code_ptr, (uint32_t)n,
                                (const uint32_t *)(intptr_t)in0, (const uint32_t *)(intptr_t)in1,
                                (uint32_t *)(intptr_t)out, dev, sizeof(dev));
    return ok ? 1 : 0;
}

static int64_t jit_bridge_cpu_dispatch(int64_t code_ptr, int64_t n, int64_t in0, int64_t in1, int64_t out) {
    rama_cpu_dispatch((const CodeNode *)(intptr_t)code_ptr, (uint32_t)n,
                      (const uint32_t *)(intptr_t)in0, (const uint32_t *)(intptr_t)in1,
                      (uint32_t *)(intptr_t)out);
    return 1;
}

static int64_t jit_bridge_gpu_devname(void) {
    return (int64_t)(intptr_t)rama_gpu_device_name();
}

static int64_t jit_bridge_compile_spirv(int64_t code_ptr, int64_t out_len_ptr) {
    uint32_t wc = 0;
    uint32_t *w = spirv_compile_kernel((const CodeNode *)(intptr_t)code_ptr, &wc);
    if (out_len_ptr) *(int64_t *)(intptr_t)out_len_ptr = (int64_t)wc;
    return (int64_t)(intptr_t)w;
}

// =============================================================================
// Top-Level Compile & Emit Driver (Incremental ELF Patch + Full Build + JIT)
// =============================================================================

bool codegen_compile_and_emit(
    Ast *ast, uint32_t root, const CompileOpts *opts, IncCache *cache,
    CompileStats *cstats, Diag *diag, int *out_jit_exit) {

    uint64_t t_cg_start = rama_now_ns();
    Cg cg;
    memset(&cg, 0, sizeof(cg));
    cg.ast = ast;
    cg.diag = diag;
    cg.opt_level = opts->opt_level;
    cb_init(&cg.code, 65536);
    cb_init(&cg.rodata, 8192);

    uint32_t off = ast->nodes[root].kids_off;
    uint32_t len = ast->nodes[root].kids_len;

    // Collect structs, enum/inductive variants, functions, and check for datalog facts/rules
    for (uint32_t i = 0; i < len; i++) {
        uint32_t nd = ast->kids[off + i];
        Node *n = &ast->nodes[nd];
        if (n->kind == ND_STRUCT) {
            if (cg.struct_count >= cg.struct_cap) {
                cg.struct_cap = cg.struct_cap ? cg.struct_cap * 2 : 32;
                cg.structs = (CgStruct *)realloc(cg.structs, cg.struct_cap * sizeof(CgStruct));
            }
            CgStruct *st = &cg.structs[cg.struct_count++];
            memset(st, 0, sizeof(*st));
            st->name = n->sym;
            st->field_count = n->kids_len < 128 ? n->kids_len : 128;
            for (uint32_t f = 0; f < st->field_count; f++) {
                uint32_t fnd = ast->kids[n->kids_off + f];
                st->fields[f] = ast->nodes[fnd].sym;
                st->field_tys[f] = ast->nodes[fnd].sym2;
            }
        } else if (n->kind == ND_ENUM || n->kind == ND_INDUCTIVE) {
            if (n->kind == ND_INDUCTIVE && n->a != 0) continue; // Erased indexed Prop family
            for (uint32_t v = 0; v < n->kids_len; v++) {
                uint32_t vnd = ast->kids[n->kids_off + v];
                if (cg.var_count >= cg.var_cap) {
                    cg.var_cap = cg.var_cap ? cg.var_cap * 2 : 64;
                    cg.variants = (CgVariant *)realloc(cg.variants, cg.var_cap * sizeof(CgVariant));
                }
                cg.variants[cg.var_count++] = (CgVariant){
                    n->sym, ast->nodes[vnd].sym, (int64_t)v, ast->nodes[vnd].kids_len
                };
            }
        } else if (n->kind == ND_FN && n->a != 0 && !(n->flags & FN_FLAG_GENERIC)) {
            if (cg.fn_count >= cg.fn_cap) {
                cg.fn_cap = cg.fn_cap ? cg.fn_cap * 2 : 128;
                cg.fns = (CgFn *)realloc(cg.fns, cg.fn_cap * sizeof(CgFn));
            }
            CgFn *fn = &cg.fns[cg.fn_count++];
            memset(fn, 0, sizeof(*fn));
            fn->name = n->sym;
            fn->node = nd;
            fn->sig_hash = n->sig_hash;
            fn->body_hash = n->body_hash;
        } else if (n->kind == ND_PROTO) {
            for (uint32_t m = 0; m < n->kids_len && cg.srv_slot_count < 128; m++) {
                uint32_t mnd = ast->kids[n->kids_off + m];
                if (ast_takes_self(ast, mnd)) continue; // belongs to a value and needs no slot
                cg.srv_slots[cg.srv_slot_count] = (CgServiceSlot){
                    n->sym, ast->nodes[mnd].sym, cg.srv_slot_count
                };
                cg.srv_slot_count++;
            }
        } else if (n->kind == ND_EXTERN) {
            for (uint32_t m = 0; m < n->kids_len && cg.extern_count < 128; m++) {
                uint32_t fnd = ast->kids[n->kids_off + m];
                cg.externs[cg.extern_count++] = (CgExtern){
                    n->sym, ast->nodes[fnd].sym, fnd
                };
            }
        } else if (n->kind == ND_FACT || n->kind == ND_RULE) {
            cg.has_datalog = true;
        }
    }

    if (cstats) cstats->fns_total = cg.fn_count;
    cg_fn_ht_build(&cg);
    cg.can_inline = (opts->opt_level >= 2 && !opts->incremental);
    cg_analyze_fns(&cg);

    // Hash all struct, enum/inductive, and proto layouts so incremental cache invalidates on any layout change!
    uint64_t layout_hash = 14695981039346656037ULL;
    for (uint32_t i = 0; i < cg.struct_count; i++) {
        layout_hash ^= rama_hash64(strpool_get(ast->sp, cg.structs[i].name),
                                   strpool_len(ast->sp, cg.structs[i].name));
        layout_hash *= 1099511628211ULL;
        layout_hash ^= (uint64_t)cg.structs[i].field_count;
        layout_hash *= 1099511628211ULL;
        for (uint32_t f = 0; f < cg.structs[i].field_count; f++) {
            layout_hash ^= rama_hash64(strpool_get(ast->sp, cg.structs[i].fields[f]),
                                       strpool_len(ast->sp, cg.structs[i].fields[f]));
            layout_hash *= 1099511628211ULL;
        }
    }
    for (uint32_t i = 0; i < cg.var_count; i++) {
        layout_hash ^= rama_hash64(strpool_get(ast->sp, cg.variants[i].variant_sym),
                                   strpool_len(ast->sp, cg.variants[i].variant_sym));
        layout_hash *= 1099511628211ULL;
        layout_hash ^= ((uint64_t)cg.variants[i].tag << 16) ^ cg.variants[i].arity;
        layout_hash *= 1099511628211ULL;
    }
    for (uint32_t i = 0; i < cg.srv_slot_count; i++) {
        layout_hash ^= rama_hash64(strpool_get(ast->sp, cg.srv_slots[i].srv_sym),
                                   strpool_len(ast->sp, cg.srv_slots[i].srv_sym));
        layout_hash *= 1099511628211ULL;
        layout_hash ^= rama_hash64(strpool_get(ast->sp, cg.srv_slots[i].meth_sym),
                                   strpool_len(ast->sp, cg.srv_slots[i].meth_sym));
        layout_hash *= 1099511628211ULL;
        layout_hash ^= (uint64_t)cg.srv_slots[i].slot;
        layout_hash *= 1099511628211ULL;
    }
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) { // `is_a` depends on them
        Node n = ast->nodes[ast->kids[ast->nodes[root].kids_off + i]];
        if (n.kind == ND_CONST || n.kind == ND_STRUCT || n.kind == ND_ENUM || n.kind == ND_INDUCTIVE) {
            layout_hash ^= n.body_hash;
            layout_hash *= 1099511628211ULL;
        }
        if (n.kind != ND_IMPL || !n.sym) continue;
        layout_hash ^= rama_hash64(strpool_get(ast->sp, n.sym), strpool_len(ast->sp, n.sym));
        layout_hash *= 1099511628211ULL;
        layout_hash ^= rama_hash64(strpool_get(ast->sp, n.sym2), strpool_len(ast->sp, n.sym2));
        layout_hash *= 1099511628211ULL;
    }
    layout_hash ^= (uint64_t)opts->opt_level ^ 0x52414D41303631ULL;
    layout_hash *= 1099511628211ULL;

    // -------------------------------------------------------------------------
    // Incremental Fast Path: In-Place ELF64 Function Slot Patching!
    // If cache exists, all signatures, layouts & count match, and output ELF exists on disk,
    // recompile ONLY changed functions and patch their bytes directly into ELF!
    // -------------------------------------------------------------------------
    if (opts->incremental && !opts->jit_run && opts->output_path && cache && cache->loaded &&
        cache->count == cg.fn_count && cache->hdr.layout_hash == layout_hash && !cg.has_datalog &&
        cg.extern_count == 0) {
        struct stat est;
        if (stat(opts->output_path, &est) == 0 && (uint32_t)est.st_size == cache->hdr.elf_size) {
            bool all_sigs_match = true;
            uint32_t dirty_indices[256];
            uint32_t n_dirty = 0;

            for (uint32_t i = 0; i < cg.fn_count; i++) {
                uint64_t nh = rama_hash64(strpool_get(ast->sp, cg.fns[i].name),
                                          strpool_len(ast->sp, cg.fns[i].name));
                const CacheEntry *ce = cache_find(cache, nh);
                if (!ce || ce->sig_hash != cg.fns[i].sig_hash) {
                    all_sigs_match = false;
                    break;
                }
                cg.fns[i].code_off = ce->elf_code_off - ELF_TEXT_OFF;
                cg.fns[i].slot_cap = ce->slot_cap;
                cg.fns[i].code_len = ce->code_len;
                if (ce->body_hash != cg.fns[i].body_hash) {
                    if (n_dirty < 256) dirty_indices[n_dirty++] = i;
                    else { all_sigs_match = false; break; }
                }
            }

            if (all_sigs_match) {
                if (n_dirty == 0) {
                    // ZERO functions changed: instant O(1) no-op build!
                    if (cstats) {
                        cstats->fns_cached = cg.fn_count;
                        cstats->fns_recompiled = 0;
                        cstats->patched_in_place = true;
                        cstats->codegen_ns = rama_now_ns() - t_cg_start;
                    }
                    cb_free(&cg.code); cb_free(&cg.rodata);
                    free(cg.fns); free(cg.fn_ht); free(cg.structs); free(cg.variants);
                    return true;
                }

                // Attempt to compile ONLY the dirty functions and patch their ELF slots in-place!
                // Note: skip if dirty function introduces new string literals
                cg.rt_alloc_off = (uint32_t)(cache->hdr.rt_hash & 0xFFFFFFFFULL);
                cg.rt_ds_alloc_off = (uint32_t)(cache->hdr.rt_hash >> 32);
                bool can_patch = true;
                uint32_t patch_buf_offs[256];
                uint32_t patch_lens[256];

                for (uint32_t d = 0; d < n_dirty; d++) {
                    CgFn *fn = &cg.fns[dirty_indices[d]];
                    uint32_t saved_off = fn->code_off;
                    uint32_t saved_cap = fn->slot_cap;
                    uint32_t r0 = cg.call_reloc_count;
                    uint32_t s0 = cg.str_reloc_count;
                    uint32_t fa0 = cg.fn_addr_reloc_count;
                    uint32_t buf_start = cg.code.len;

                    cg_compile_fn(&cg, fn, false);
                    uint32_t new_len = fn->code_len;
                    if (new_len > saved_cap || cg.str_reloc_count > s0) {
                        can_patch = false;
                        break;
                    }
                    // Resolve ALL calls (including rt_alloc/rt_ds_alloc) relative to true ELF offset `saved_off`!
                    for (uint32_t r = r0; r < cg.call_reloc_count; r++) {
                        uint32_t tsym = cg.call_relocs[r].target_sym;
                        uint32_t target_off = 0;
                        if (tsym == SYM_RT_ALLOC) {
                            target_off = cg.rt_alloc_off;
                        } else if (tsym == SYM_RT_DS_ALLOC) {
                            target_off = cg.rt_ds_alloc_off;
                        } else if (tsym == SYM_RT_DL_QUERY) {
                            can_patch = false;
                            break;
                        } else {
                            CgFn *tf = cg_find_fn(&cg, tsym);
                            if (!tf) { can_patch = false; break; }
                            target_off = tf->code_off;
                        }
                        uint32_t rel_in_fn = cg.call_relocs[r].call_disp_pos - buf_start;
                        int32_t rel = (int32_t)target_off - (int32_t)(saved_off + rel_in_fn + 4);
                        patch_u32(&cg.code, cg.call_relocs[r].call_disp_pos, (uint32_t)rel);
                    }
                    if (!can_patch) break;
                    // Also relocate `provide` fn_addr_relocs relative to `saved_off`!
                    for (uint32_t fa = fa0; fa < cg.fn_addr_reloc_count; fa++) {
                        CgFn *tf = cg_find_fn(&cg, cg.fn_addr_relocs[fa].target_sym);
                        if (!tf) { can_patch = false; break; }
                        uint32_t rel_in_fn = cg.fn_addr_relocs[fa].lea_disp_pos - buf_start;
                        int32_t rel = (int32_t)tf->code_off - (int32_t)(saved_off + rel_in_fn + 4);
                        patch_u32(&cg.code, cg.fn_addr_relocs[fa].lea_disp_pos, (uint32_t)rel);
                    }
                    if (!can_patch) break;
                    fn->code_off = saved_off;
                    fn->slot_cap = saved_cap;
                    patch_buf_offs[d] = buf_start;
                    patch_lens[d] = new_len;
                }

                // Patch in-place via pwrite!
                if (can_patch) {
                    int fd = open(opts->output_path, O_RDWR);
                    if (fd >= 0) {
                        for (uint32_t d = 0; d < n_dirty; d++) {
                            CgFn *fn = &cg.fns[dirty_indices[d]];
                            uint8_t slot_bytes[4096];
                            uint32_t sl = fn->slot_cap;
                            uint8_t *tmp = (sl <= sizeof(slot_bytes)) ? slot_bytes : (uint8_t *)malloc(sl);
                            memset(tmp, 0x90, sl);
                            memcpy(tmp, cg.code.buf + patch_buf_offs[d], patch_lens[d]);
                            ssize_t w = pwrite(fd, tmp, sl, (off_t)(ELF_TEXT_OFF + fn->code_off));
                            if (tmp != slot_bytes) free(tmp);
                            if (w != (ssize_t)sl) { can_patch = false; break; }
                            // Update cache entry body_hash & code_len
                            uint64_t nh = rama_hash64(strpool_get(ast->sp, fn->name),
                                                      strpool_len(ast->sp, fn->name));
                            for (uint32_t e = 0; e < cache->count; e++) {
                                if (cache->entries[e].name_hash == nh) {
                                    cache->entries[e].body_hash = fn->body_hash;
                                    cache->entries[e].code_len = patch_lens[d];
                                    break;
                                }
                            }
                        }
                        close(fd);
                        if (can_patch) {
                            cache_save(opts->cache_path, &cache->hdr, cache->entries, cache->count);
                            if (cstats) {
                                cstats->fns_cached = cg.fn_count - n_dirty;
                                cstats->fns_recompiled = n_dirty;
                                cstats->patched_in_place = true;
                                cstats->codegen_ns = rama_now_ns() - t_cg_start;
                            }
                            cb_free(&cg.code); cb_free(&cg.rodata);
                            free(cg.fns); free(cg.fn_ht); free(cg.structs); free(cg.variants);
                            free(cg.call_relocs); free(cg.str_relocs);
                            free(cg.str_syms); free(cg.str_offs);
                            return true;
                        }
                    }
                }
                // Reset buffers cleanly if falling back to full emit
                cg.code.len = 0;
                cg.code.last_push_rax_pos = UINT32_MAX;
                cg.rodata.len = 0;
                cg.call_reloc_count = 0;
                cg.str_reloc_count = 0;
                cg.fn_addr_reloc_count = 0;
                cg.str_count = 0;
            }
        }
    }

    // -------------------------------------------------------------------------
    // Full Emit Path (Cold Build or Signature Change)
    // -------------------------------------------------------------------------
    CodeBuf *cb = &cg.code;

    // 1. Entry stub `_start` (for static ELF64) or JIT trampoline
    uint32_t entry_off = 0;
    uint32_t bss_imm_pos = 0;
    uint32_t call_dl_init_pos = 0;
    uint32_t call_main_pos = 0;

    if (opts->jit_run) {
        // JIT entry: int64_t jit_entry(void *bss_ptr) — rdi = bss_ptr
        // Preserve callee-saved RBP, RBX, R15 and maintain 16-byte stack alignment
        x_push(cb, RBP);
        x_mov_rr(cb, RBP, RSP);
        x_push(cb, RBX);
        x_push(cb, R15);
        x_mov_rr(cb, R15, RDI);
        x_store64(cb, R15, BSS_SHARED, R15);
        if (cg.has_datalog) call_dl_init_pos = x_call_placeholder(cb);
        call_main_pos = x_call_placeholder(cb);
        x_pop(cb, R15);
        x_pop(cb, RBX);
        x_pop(cb, RBP);
        x_ret(cb);
    } else {
        // Linux ELF64 `_start`:
        //   [rsp] = argc, rsp+8 = argv
        //   movabs r15, <bss_vaddr_placeholder>
        emit2(cb, 0x49, 0xBF); // movabs r15, imm64
        bss_imm_pos = cb->len;
        emit_u64(cb, 0);
        x_store64(cb, R15, BSS_SHARED, R15);
        // Save argc & argv into BSS
        x_load64(cb, RAX, RSP, 0);
        x_store64(cb, R15, BSS_ARGC, RAX);
        // lea rax, [rsp + 8]
        emit4(cb, 0x48, 0x8D, 0x44, 0x24); emit1(cb, 8);
        x_store64(cb, R15, BSS_ARGV, RAX);
        // Align stack to 16 bytes
        emit4(cb, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
        if (cg.has_datalog) call_dl_init_pos = x_call_placeholder(cb);
        call_main_pos = x_call_placeholder(cb);
        // exit_group(rax)
        x_mov_rr(cb, RDI, RAX);
        x_mov_ri64(cb, RAX, 231); // SYS_exit_group
        x_syscall(cb);
    }

    // 2. Built-in bump allocators (`rt_alloc` and `rt_ds_alloc`)
    cg.rt_alloc_off = cb->len;
    emit_rt_alloc(&cg, BSS_ARENA_PTR, BSS_ARENA_END, BSS_ARENA_RES);
    cg.rt_ds_alloc_off = cb->len;
    emit_rt_alloc(&cg, BSS_DS_PTR, BSS_DS_END, BSS_DS_RES);

    // 3. Built-in Datalog engine (only emitted if program declares `fact` or `rule`)
    if (cg.has_datalog) {
        emit_datalog_runtime(&cg, root);
        x_patch_rel32(cb, call_dl_init_pos, cg.rt_datalog_init_off);
    }

    // 4. Emit reachable user functions (0-multiplicity proofs and dead prelude fns are erased!)
    uint32_t main_sym = strpool_intern_cstr(ast->sp, "main");
    CgFn *main_fn = cg_find_fn(&cg, main_sym);
    if (!main_fn) {
        diag_error(diag, ast->filename, 1, "missing_main", "program has no 'main' function");
        goto cleanup_fail;
    }
    uint8_t *fn_used = NULL;
    if (!opts->incremental && cg.fn_count > 0) {
        fn_used = (uint8_t *)calloc(cg.fn_count, 1);
        uint32_t *q = (uint32_t *)malloc(cg.fn_count * sizeof(uint32_t));
        uint32_t qh = 0, qlen = 0;
        cg_dce_mark_sym(&cg, main_sym, fn_used, q, &qlen);
        while (qh < qlen) {
            uint32_t fid = q[qh++];
            cg_dce_walk(&cg, cg.fns[fid].node, fn_used, q, &qlen);
        }
        free(q);
    }
    for (uint32_t i = 0; i < cg.fn_count; i++) {
        if (fn_used && !fn_used[i]) continue;
        cg_compile_fn(&cg, &cg.fns[i], opts->incremental && !opts->jit_run);
    }
    free(fn_used);
    if (diag && diag->count > 0) goto cleanup_fail;

    // 5. Patch call relocations
    x_patch_rel32(cb, call_main_pos, main_fn->code_off);

    for (uint32_t i = 0; i < cg.call_reloc_count; i++) {
        uint32_t tsym = cg.call_relocs[i].target_sym;
        uint32_t target_off = 0;
        if (tsym == SYM_RT_ALLOC) {
            target_off = cg.rt_alloc_off;
        } else if (tsym == SYM_RT_DS_ALLOC) {
            target_off = cg.rt_ds_alloc_off;
        } else if (tsym == SYM_RT_DL_QUERY) {
            target_off = cg.rt_datalog_query_off;
        } else {
            CgFn *tf = cg_find_fn(&cg, tsym);
            if (!tf) {
                char msg[160];
                snprintf(msg, sizeof(msg), "undefined function '%s'",
                         strpool_get(ast->sp, tsym));
                diag_error(diag, ast->filename, 1, "undefined_fn", msg);
                goto cleanup_fail;
            }
            target_off = tf->code_off;
        }
        x_patch_rel32(cb, cg.call_relocs[i].call_disp_pos, target_off);
    }

    for (uint32_t i = 0; i < cg.fn_addr_reloc_count; i++) {
        CgFn *tf = cg_find_fn(&cg, cg.fn_addr_relocs[i].target_sym);
        if (!tf) {
            char msg[160];
            snprintf(msg, sizeof(msg), "undefined function of an `impl` '%s'",
                     strpool_get(ast->sp, cg.fn_addr_relocs[i].target_sym));
            diag_error(diag, ast->filename, 1, "undefined_fn", msg);
            goto cleanup_fail;
        }
        x_patch_rel32(cb, cg.fn_addr_relocs[i].lea_disp_pos, tf->code_off);
    }

    // 6. Patch string literal RIP-relative LEA offsets (rodata sits right after 16-byte aligned code!)
    uint32_t rodata_rel_off = (cb->len + 15U) & ~15U;
    for (uint32_t i = 0; i < cg.str_reloc_count; i++) {
        uint32_t target = rodata_rel_off + cg.str_offs[cg.str_relocs[i].str_idx];
        x_patch_rel32(cb, cg.str_relocs[i].lea_disp_pos, target);
    }

    if (cstats) {
        cstats->codegen_ns = rama_now_ns() - t_cg_start;
        cstats->fns_recompiled = cg.fn_count;
    }

    uint64_t t_emit_start = rama_now_ns();

    if (opts->jit_run) {
        // In-memory JIT execution with W^X discipline: mmap(RW) -> copy -> mprotect(RX)!
        size_t total_sz = rodata_rel_off + cg.rodata.len + 4096;
        uint8_t *mem = (uint8_t *)mmap(NULL, total_sz, PROT_READ | PROT_WRITE,
                                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mem == MAP_FAILED) {
            diag_error(diag, ast->filename, 1, "jit_mmap", "mmap failed for JIT execution");
            goto cleanup_fail;
        }
        memcpy(mem, cb->buf, cb->len);
        if (cg.rodata.len > 0) memcpy(mem + rodata_rel_off, cg.rodata.buf, cg.rodata.len);
        if (mprotect(mem, total_sz, PROT_READ | PROT_EXEC) != 0) {
            munmap(mem, total_sz);
            diag_error(diag, ast->filename, 1, "jit_mprotect", "mprotect(RX) failed for JIT execution");
            goto cleanup_fail;
        }

        uint8_t *bss = (uint8_t *)calloc(1, BSS_TOTAL_SIZE);
        int64_t r_argc = opts->run_argc;
        char **r_argv = opts->run_argv;
        memcpy(bss + BSS_ARGC, &r_argc, 8);
        memcpy(bss + BSS_ARGV, &r_argv, 8);
        int64_t p_gpu = (int64_t)(intptr_t)&jit_bridge_gpu_dispatch;
        int64_t p_dev = (int64_t)(intptr_t)&jit_bridge_gpu_devname;
        int64_t p_spv = (int64_t)(intptr_t)&jit_bridge_compile_spirv;
        int64_t p_cpu = (int64_t)(intptr_t)&jit_bridge_cpu_dispatch;
        memcpy(bss + BSS_GPU_DISPATCH, &p_gpu, 8);
        memcpy(bss + BSS_GPU_DEVNAME, &p_dev, 8);
        memcpy(bss + BSS_COMPILE_SPV, &p_spv, 8);
        memcpy(bss + BSS_CPU_DISPATCH, &p_cpu, 8);

        for (uint32_t ei = 0; ei < cg.extern_count; ei++) {
            const char *lib = strpool_get(ast->sp, cg.externs[ei].lib_sym);
            const char *fnm = strpool_get(ast->sp, cg.externs[ei].fn_sym);
            void *h = dlopen(lib, RTLD_LAZY);
            void *sym = h ? dlsym(h, fnm) : NULL;
            if (!sym) {
                char msg[256];
                snprintf(msg, sizeof(msg), "extern FFI symbol '%s' not found in '%s'", fnm, lib);
                diag_error(diag, ast->filename, 1, "extern_not_found", msg);
                free(bss);
                munmap(mem, total_sz);
                goto cleanup_fail;
            }
            int64_t p_ext = (int64_t)(intptr_t)sym;
            memcpy(bss + BSS_EXTERN_TABLE + ei * 8U, &p_ext, 8);
        }

        if (cstats) cstats->emit_ns = rama_now_ns() - t_emit_start;

        typedef int64_t (*JitEntry)(void *);
        JitEntry entry = (JitEntry)(void *)mem;
        int64_t rc = entry(bss);
        if (out_jit_exit) *out_jit_exit = (int)rc;

        // Unmap every mmap'd heap & data-stack arena chunk tracked in BSS_CHUNK_LIST!
        uint64_t chunk_addr = 0;
        memcpy(&chunk_addr, bss + BSS_CHUNK_LIST, 8);
        while (chunk_addr != 0) {
            uint64_t *hdr = (uint64_t *)(uintptr_t)chunk_addr;
            uint64_t next_addr = hdr[0];
            uint64_t chunk_sz = hdr[1];
            munmap((void *)(uintptr_t)chunk_addr, (size_t)chunk_sz);
            chunk_addr = next_addr;
        }
        free(bss);
        munmap(mem, total_sz);
    } else {
        uint32_t elf_size = 0;
        if (cg.extern_count > 0) {
            uint32_t dyn_text_off = 512U;
            uint32_t dyn_ro_off = (dyn_text_off + cb->len + 15U) & ~15U;
            uint32_t dyn_ro_rel = dyn_ro_off - dyn_text_off;
            for (uint32_t i = 0; i < cg.str_reloc_count; i++) {
                uint32_t target = dyn_ro_rel + cg.str_offs[cg.str_relocs[i].str_idx];
                x_patch_rel32(cb, cg.str_relocs[i].lea_disp_pos, target);
            }
            if (!write_dynamic_elf64(opts->output_path, cb->buf, cb->len, bss_imm_pos,
                                     cg.rodata.buf, cg.rodata.len, entry_off,
                                     cg.rt_alloc_off, cg.rt_ds_alloc_off,
                                     cg.fns, cg.fn_count, cg.externs, cg.extern_count,
                                     ast->sp, &elf_size)) {
                diag_error(diag, opts->output_path, 0, "elf_write", "failed to write dynamic ELF64 executable");
                goto cleanup_fail;
            }
        } else {
            // Compute exact bss_vaddr and patch movabs r15, bss_vaddr BEFORE writing ELF!
            uint32_t elf_rodata_off = (ELF_TEXT_OFF + cb->len + 15U) & ~15U;
            uint32_t rx_size = elf_rodata_off + cg.rodata.len;
            uint64_t bss_vaddr = (ELF_BASE_VADDR + rx_size + 4095ULL) & ~4095ULL;
            memcpy(cb->buf + bss_imm_pos, &bss_vaddr, 8);

            // Re-patch rodata relocs using exact ELF rodata offset relative to ELF_TEXT_OFF
            uint32_t elf_rodata_rel = elf_rodata_off - ELF_TEXT_OFF;
            for (uint32_t i = 0; i < cg.str_reloc_count; i++) {
                uint32_t target = elf_rodata_rel + cg.str_offs[cg.str_relocs[i].str_idx];
                x_patch_rel32(cb, cg.str_relocs[i].lea_disp_pos, target);
            }

            if (!write_static_elf64(opts->output_path, cb->buf, cb->len,
                                    cg.rodata.buf, cg.rodata.len, entry_off,
                                    cg.rt_alloc_off, cg.rt_ds_alloc_off,
                                    cg.fns, cg.fn_count, ast->sp, NULL, &elf_size)) {
                diag_error(diag, opts->output_path, 0, "elf_write", "failed to write ELF64 executable");
                goto cleanup_fail;
            }
        }
        if (cstats) cstats->emit_ns = rama_now_ns() - t_emit_start;

        // Save persistent incremental cache (unlink stale cache for dynamic FFI ELFs whose .text is at offset 512)
        if (opts->cache_path && (!opts->incremental || cg.extern_count > 0)) {
            unlink(opts->cache_path);
        } else if (opts->incremental && opts->cache_path && cg.extern_count == 0) {
            CacheHeader ch;
            memset(&ch, 0, sizeof(ch));
            ch.magic = RAMA_CACHE_MAGIC;
            ch.rt_hash = ((uint64_t)cg.rt_ds_alloc_off << 32) | (uint64_t)cg.rt_alloc_off;
            ch.layout_hash = layout_hash;
            ch.entry_count = cg.fn_count;
            ch.elf_size = elf_size;
            ch.text_vaddr = ELF_BASE_VADDR + ELF_TEXT_OFF;
            ch.text_file_off = ELF_TEXT_OFF;
            CacheEntry *ents = (CacheEntry *)calloc(cg.fn_count ? cg.fn_count : 1, sizeof(CacheEntry));
            for (uint32_t i = 0; i < cg.fn_count; i++) {
                ents[i].name_hash = rama_hash64(strpool_get(ast->sp, cg.fns[i].name),
                                                strpool_len(ast->sp, cg.fns[i].name));
                ents[i].sig_hash = cg.fns[i].sig_hash;
                ents[i].body_hash = cg.fns[i].body_hash;
                ents[i].elf_code_off = ELF_TEXT_OFF + cg.fns[i].code_off;
                ents[i].slot_cap = cg.fns[i].slot_cap;
                ents[i].code_len = cg.fns[i].code_len;
            }
            cache_save(opts->cache_path, &ch, ents, cg.fn_count);
            free(ents);
        }
    }

    cb_free(&cg.code);
    cb_free(&cg.rodata);
    free(cg.fns);
    free(cg.fn_ht);
    free(cg.structs);
    free(cg.variants);
    free(cg.call_relocs);
    free(cg.str_relocs);
    free(cg.str_syms);
    free(cg.str_offs);
    return true;

cleanup_fail:
    cb_free(&cg.code);
    cb_free(&cg.rodata);
    free(cg.fns);
    free(cg.fn_ht);
    free(cg.structs);
    free(cg.variants);
    free(cg.call_relocs);
    free(cg.str_relocs);
    free(cg.str_syms);
    free(cg.str_offs);
    return false;
}
