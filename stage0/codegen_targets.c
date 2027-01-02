#include "rama.h"
#include <fcntl.h>
#include <unistd.h>

// =============================================================================
// Rama Multi-Architecture Direct Emitters (Zero External Toolchains)
// Targets:
//   1. `aarch64-linux`    — Direct ARM64 (AArch64) static Linux ELF64 executable
//   2. `riscv64-embedded` — Direct bare-metal RISC-V RV64I embedded ELF64 (zero OS/heap)
//   3. `wasm32`           — Direct binary WebAssembly (.wasm) module
//   4. `ptx`              — Direct NVIDIA PTX compute kernel (from homoiconic AST)
// =============================================================================

typedef struct {
    uint8_t *buf;
    uint32_t len, cap;
} TBuf;

static void tb_init(TBuf *b) { b->cap = 4096; b->len = 0; b->buf = (uint8_t *)malloc(b->cap); }
static void tb_free(TBuf *b) { free(b->buf); }
static void tb_u8(TBuf *b, uint8_t v) {
    if (b->len + 1 > b->cap) { b->cap *= 2; b->buf = (uint8_t *)realloc(b->buf, b->cap); }
    b->buf[b->len++] = v;
}
static void tb_u32(TBuf *b, uint32_t v) {
    if (b->len + 4 > b->cap) { b->cap *= 2; b->buf = (uint8_t *)realloc(b->buf, b->cap); }
    memcpy(b->buf + b->len, &v, 4);
    b->len += 4;
}
static void tb_uleb(TBuf *b, uint32_t v) {
    do {
        uint8_t byte = v & 0x7FU;
        v >>= 7;
        if (v) byte |= 0x80U;
        tb_u8(b, byte);
    } while (v);
}
static void tb_sleb(TBuf *b, int64_t v) {
    bool more = true;
    while (more) {
        uint8_t byte = (uint8_t)(v & 0x7F);
        v >>= 7;
        if ((v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0)) more = false;
        else byte |= 0x80U;
        tb_u8(b, byte);
    }
}

static bool write_all_bytes(const char *path, const void *data, size_t len, int mode) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, mode);
    if (fd < 0) return false;
    size_t done = 0;
    const uint8_t *p = (const uint8_t *)data;
    while (done < len) {
        ssize_t w = write(fd, p + done, len - done);
        if (w <= 0) { close(fd); return false; }
        done += (size_t)w;
    }
    close(fd);
    return true;
}

static bool write_generic_elf64(const char *path, uint16_t e_machine, uint64_t base_vaddr,
                                const uint8_t *code, uint32_t code_len) {
    uint32_t text_off = 256;
    uint32_t total = text_off + code_len;
    uint8_t *img = (uint8_t *)calloc(1, total);
    img[0] = 0x7F; img[1] = 'E'; img[2] = 'L'; img[3] = 'F';
    img[4] = 2; img[5] = 1; img[6] = 1;
    uint16_t e_type = 2;
    uint32_t e_ver = 1;
    uint64_t e_entry = base_vaddr + text_off;
    uint64_t e_phoff = 64;
    uint16_t e_ehsize = 64, e_phentsize = 56, e_phnum = 1;
    memcpy(img + 16, &e_type, 2);
    memcpy(img + 18, &e_machine, 2);
    memcpy(img + 20, &e_ver, 4);
    memcpy(img + 24, &e_entry, 8);
    memcpy(img + 32, &e_phoff, 8);
    memcpy(img + 52, &e_ehsize, 2);
    memcpy(img + 54, &e_phentsize, 2);
    memcpy(img + 56, &e_phnum, 2);

    uint32_t p_type = 1, p_flags = 5; // PT_LOAD RX
    uint64_t p_off = 0, p_vaddr = base_vaddr, p_sz = total, p_align = 0x1000;
    memcpy(img + 64, &p_type, 4);
    memcpy(img + 68, &p_flags, 4);
    memcpy(img + 72, &p_off, 8);
    memcpy(img + 80, &p_vaddr, 8);
    memcpy(img + 88, &p_vaddr, 8);
    memcpy(img + 96, &p_sz, 8);
    memcpy(img + 104, &p_sz, 8);
    memcpy(img + 112, &p_align, 8);
    memcpy(img + text_off, code, code_len);

    bool ok = write_all_bytes(path, img, total, 0755);
    free(img);
    return ok;
}

// Set while a small backend walks `main`: the first construct it cannot compile is reported, and no
// file is written.
static Diag *tgt_diag;
static bool tgt_bad;

static void tgt_unsupported(Ast *ast, uint32_t nd, const char *target) {
    const Node *n = &ast->nodes[nd];
    const char *what = n->kind == ND_CALL ? "a function call" : n->kind == ND_STR ? "a string"
        : n->kind == ND_FLOAT ? "floating point" : n->kind == ND_BINOP || n->kind == ND_UNOP ? "this operator"
        : n->kind == ND_IDENT ? "this name" : n->kind == ND_INT ? "a number over 32 bits" : "this statement or expression";
    char msg[128];
    snprintf(msg, sizeof(msg), "%s is not supported on %s yet", what, target);
    if (!tgt_bad) diag_error(tgt_diag, ast->filename, n->line ? n->line : 1, "unsupported_on_target", msg);
    tgt_bad = true;
}

// =============================================================================
// 2. Direct Bare-Metal RISC-V RV64I Embedded ELF64 Emitter (EM_RISCV = 243)
// Zero OS, zero libc, zero heap: pure stack-only embedded machine code!
// =============================================================================

static const Node *rv_body; // the body of `main`, the only block that may return
static void rv_emit_expr(Ast *ast, uint32_t nd, TBuf *cb, const uint32_t *locals, int nloc) {
    if (!nd) { tb_u32(cb, 0x00000513U); return; } // addi a0, x0, 0
    Node *n = &ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_BOOL) {
        if (n->ival != (int32_t)n->ival) tgt_unsupported(ast, nd, "riscv64-embedded");
        int32_t v = (int32_t)n->ival;
        if (v >= -2048 && v <= 2047) {
            tb_u32(cb, (((uint32_t)v & 0xFFFU) << 20) | (10U << 7) | 0x13U); // addi a0, x0, imm
        } else {
            uint32_t hi = (uint32_t)((v + 0x800) >> 12);
            uint32_t lo = (uint32_t)(v & 0xFFF);
            tb_u32(cb, (hi << 12) | (10U << 7) | 0x37U); // lui a0, hi
            tb_u32(cb, (lo << 20) | (10U << 15) | (10U << 7) | 0x1BU); // addiw a0, a0, lo
        }
        return;
    }
    if (n->kind == ND_IDENT) {
        for (int i = nloc - 1; i >= 0; i--) {
            if (locals[i] == n->sym) {
                uint32_t off = (uint32_t)((i + 1) * 8);
                // ld a0, off(s0)  (rs1=s0=8, rd=a0=10, funct3=3, op=0x03)
                tb_u32(cb, (off << 20) | (8U << 15) | (3U << 12) | (10U << 7) | 0x03U);
                return;
            }
        }
        tgt_unsupported(ast, nd, "riscv64-embedded");
        return;
    }
    if (n->kind == ND_UNOP) {
        rv_emit_expr(ast, n->a, cb, locals, nloc);
        if (n->op == TOK_MINUS)     tb_u32(cb, 0x40A00533U); // sub a0, x0, a0
        else if (n->op == TOK_BANG) tb_u32(cb, 0x00153513U); // sltiu a0, a0, 1
        else tgt_unsupported(ast, nd, "riscv64-embedded");
        return;
    }
    if (n->kind == ND_BINOP) {
        rv_emit_expr(ast, n->a, cb, locals, nloc);
        tb_u32(cb, 0xFF010113U); // addi sp, sp, -16
        tb_u32(cb, 0x00A13023U); // sd a0, 0(sp)
        rv_emit_expr(ast, n->b, cb, locals, nloc);
        tb_u32(cb, 0x00050593U); // addi a1, a0, 0
        tb_u32(cb, 0x00013503U); // ld a0, 0(sp)
        tb_u32(cb, 0x01010113U); // addi sp, sp, 16
        if (n->op == TOK_PLUS)         tb_u32(cb, 0x00B50533U); // add a0, a0, a1
        else if (n->op == TOK_MINUS)   tb_u32(cb, 0x40B50533U); // sub a0, a0, a1
        else if (n->op == TOK_STAR)    tb_u32(cb, 0x02B50533U); // mul a0, a0, a1 (RV64M)
        else if (n->op == TOK_SLASH)   tb_u32(cb, 0x02B54533U); // div a0, a0, a1
        else if (n->op == TOK_PERCENT) tb_u32(cb, 0x02B56533U); // rem a0, a0, a1
        else if (n->op == TOK_AMP)     tb_u32(cb, 0x00B57533U); // and a0, a0, a1
        else if (n->op == TOK_PIPE)    tb_u32(cb, 0x00B56533U); // or a0, a0, a1
        else if (n->op == TOK_CARET)   tb_u32(cb, 0x00B54533U); // xor a0, a0, a1
        else tgt_unsupported(ast, nd, "riscv64-embedded");
        return;
    }
    if (n->kind == ND_BLOCK) {
        uint32_t loc_buf[64];
        int nl = nloc < 64 ? nloc : 64;
        if (nl > 0) memcpy(loc_buf, locals, (size_t)nl * sizeof(uint32_t));
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = ast->kids[n->kids_off + i];
            Node *sn = &ast->nodes[st];
            if (sn->kind == ND_LET && nl < 64) {
                rv_emit_expr(ast, sn->a, cb, loc_buf, nl);
                loc_buf[nl++] = sn->sym;
                uint32_t off = (uint32_t)(nl * 8);
                // sd a0, off(s0) (rs1=s0=8)
                uint32_t imm11_5 = (off >> 5) & 0x7FU;
                uint32_t imm4_0 = off & 0x1FU;
                tb_u32(cb, (imm11_5 << 25) | (10U << 20) | (8U << 15) | (3U << 12) | (imm4_0 << 7) | 0x23U);
            } else if (sn->kind == ND_RETURN) {
                if (n != rv_body) tgt_unsupported(ast, st, "riscv64-embedded");
                rv_emit_expr(ast, sn->a, cb, loc_buf, nl);
                return;
            } else if (sn->kind == ND_EXPR_STMT) {
                rv_emit_expr(ast, sn->a, cb, loc_buf, nl);
            } else {
                tgt_unsupported(ast, st, "riscv64-embedded");
            }
        }
        return;
    }
    tgt_unsupported(ast, nd, "riscv64-embedded");
}

static bool emit_riscv64_embedded(Ast *ast, uint32_t root, const char *out_path, Diag *diag) {
    uint32_t main_sym = strpool_intern_cstr(ast->sp, "main");
    uint32_t main_nd = 0;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_FN && ast->nodes[nd].sym == main_sym) main_nd = nd;
    }
    if (!main_nd) { diag_error(diag, ast->filename, 1, "missing_main", "no main function"); return false; }

    TBuf cb; tb_init(&cb);
    // Bare-metal embedded entry at 0x80000000 (standard QEMU virt / SiFive SRAM base):
    //   addi sp, sp, -528; addi s0, sp, 0; <eval main -> a0>; ebreak; j . (halt loop)
    tb_u32(&cb, 0xDF010113U); // addi sp, sp, -528 (supports all 64 locals * 8B + 16B)
    tb_u32(&cb, 0x00010413U); // addi s0, sp, 0 (stable frame base independent of temp pushes)
    tgt_diag = diag; tgt_bad = false;
    rv_body = &ast->nodes[ast->nodes[main_nd].a];
    rv_emit_expr(ast, ast->nodes[main_nd].a, &cb, NULL, 0);
    if (tgt_bad) { tb_free(&cb); return false; }
    tb_u32(&cb, 0x00100073U); // ebreak (embedded semihost/debug trap)
    tb_u32(&cb, 0x0000006FU); // jal x0, 0 (bare-metal halt)

    bool ok = write_generic_elf64(out_path, 243 /* EM_RISCV */, 0x80000000ULL, cb.buf, cb.len);
    tb_free(&cb);
    return ok;
}

// =============================================================================
// 3. Direct Binary WebAssembly 1.0 (`wasm32`) Emitter
// =============================================================================

static void wasm_emit_expr(Ast *ast, uint32_t nd, TBuf *body, uint32_t *locals, int *nloc) {
    if (!nd) { tb_u8(body, 0x42); tb_sleb(body, 0); return; } // i64.const 0
    Node *n = &ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_BOOL) {
        tb_u8(body, 0x42); tb_sleb(body, n->ival); // i64.const
        return;
    }
    if (n->kind == ND_IDENT) {
        for (int i = *nloc - 1; i >= 0; i--) {
            if (locals[i] == n->sym) { tb_u8(body, 0x20); tb_uleb(body, (uint32_t)i); return; } // local.get
        }
        tgt_unsupported(ast, nd, "wasm32");
        return;
    }
    if (n->kind == ND_BINOP) {
        wasm_emit_expr(ast, n->a, body, locals, nloc);
        wasm_emit_expr(ast, n->b, body, locals, nloc);
        if (n->op == TOK_PLUS)       tb_u8(body, 0x7C); // i64.add
        else if (n->op == TOK_MINUS) tb_u8(body, 0x7D); // i64.sub
        else if (n->op == TOK_STAR)  tb_u8(body, 0x7E); // i64.mul
        else if (n->op == TOK_SLASH) tb_u8(body, 0x7F); // i64.div_s
        else if (n->op == TOK_PERCENT) tb_u8(body, 0x81); // i64.rem_s
        else if (n->op == TOK_AMP)   tb_u8(body, 0x83); // i64.and
        else if (n->op == TOK_PIPE)  tb_u8(body, 0x84); // i64.or
        else if (n->op == TOK_CARET) tb_u8(body, 0x85); // i64.xor
        else tgt_unsupported(ast, nd, "wasm32");
        return;
    }
    if (n->kind == ND_BLOCK) {
        uint32_t outer[64];
        int n_outer = *nloc; // names bound in the block end with it, but their slots stay in use
        memcpy(outer, locals, (size_t)n_outer * sizeof(uint32_t));
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = ast->kids[n->kids_off + i];
            Node *sn = &ast->nodes[st];
            if (sn->kind == ND_LET && *nloc < 64) {
                wasm_emit_expr(ast, sn->a, body, locals, nloc);
                uint32_t idx = (uint32_t)(*nloc);
                locals[(*nloc)++] = sn->sym;
                tb_u8(body, 0x21); tb_uleb(body, idx); // local.set
            } else if (sn->kind == ND_RETURN) {
                wasm_emit_expr(ast, sn->a, body, locals, nloc);
                tb_u8(body, 0x0F); // return
                return;
            } else if (sn->kind == ND_EXPR_STMT) {
                wasm_emit_expr(ast, sn->a, body, locals, nloc);
                if (i + 1 < n->kids_len) tb_u8(body, 0x1A); // drop
            } else {
                tgt_unsupported(ast, st, "wasm32");
            }
        }
        // A block that ends without a value still has to leave one
        if (!n->kids_len || ast->nodes[ast->kids[n->kids_off + n->kids_len - 1]].kind != ND_EXPR_STMT) {
            tb_u8(body, 0x42); tb_sleb(body, 0);
        }
        for (int i = n_outer; i < *nloc; i++) locals[i] = 0;
        return;
    }
    tgt_unsupported(ast, nd, "wasm32");
}

static void wasm_push_section(TBuf *out, uint8_t sec_id, const TBuf *sec) {
    tb_u8(out, sec_id);
    tb_uleb(out, sec->len);
    for (uint32_t i = 0; i < sec->len; i++) tb_u8(out, sec->buf[i]);
}

static bool emit_wasm32(Ast *ast, uint32_t root, const char *out_path, Diag *diag) {
    uint32_t main_sym = strpool_intern_cstr(ast->sp, "main");
    uint32_t main_nd = 0;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_FN && ast->nodes[nd].sym == main_sym) main_nd = nd;
    }
    if (!main_nd) { diag_error(diag, ast->filename, 1, "missing_main", "no main function"); return false; }

    TBuf expr; tb_init(&expr);
    uint32_t locals[64];
    int nloc = 0;
    tgt_diag = diag; tgt_bad = false;
    wasm_emit_expr(ast, ast->nodes[main_nd].a, &expr, locals, &nloc);
    if (tgt_bad) { tb_free(&expr); return false; }
    tb_u8(&expr, 0x0B); // end

    // Assemble binary WebAssembly module
    TBuf out; tb_init(&out);
    tb_u8(&out, 0x00); tb_u8(&out, 'a'); tb_u8(&out, 's'); tb_u8(&out, 'm');
    tb_u32(&out, 1); // version 1

    // Type section (1): 1 func () -> i64
    TBuf s_ty; tb_init(&s_ty);
    tb_uleb(&s_ty, 1); tb_u8(&s_ty, 0x60); tb_uleb(&s_ty, 0); tb_uleb(&s_ty, 1); tb_u8(&s_ty, 0x7E);
    wasm_push_section(&out, 1, &s_ty);

    // Function section (3): 1 func of type 0
    TBuf s_fn; tb_init(&s_fn);
    tb_uleb(&s_fn, 1); tb_uleb(&s_fn, 0);
    wasm_push_section(&out, 3, &s_fn);

    // Export section (7): export "main" func 0
    TBuf s_ex; tb_init(&s_ex);
    tb_uleb(&s_ex, 1); tb_uleb(&s_ex, 4);
    tb_u8(&s_ex, 'm'); tb_u8(&s_ex, 'a'); tb_u8(&s_ex, 'i'); tb_u8(&s_ex, 'n');
    tb_u8(&s_ex, 0x00); tb_uleb(&s_ex, 0);
    wasm_push_section(&out, 7, &s_ex);

    // Code section (10)
    TBuf fn_body; tb_init(&fn_body);
    if (nloc > 0) { tb_uleb(&fn_body, 1); tb_uleb(&fn_body, (uint32_t)nloc); tb_u8(&fn_body, 0x7E); }
    else { tb_uleb(&fn_body, 0); }
    for (uint32_t i = 0; i < expr.len; i++) tb_u8(&fn_body, expr.buf[i]);

    TBuf s_cd; tb_init(&s_cd);
    tb_uleb(&s_cd, 1);
    tb_uleb(&s_cd, fn_body.len);
    for (uint32_t i = 0; i < fn_body.len; i++) tb_u8(&s_cd, fn_body.buf[i]);
    wasm_push_section(&out, 10, &s_cd);

    bool ok = write_all_bytes(out_path, out.buf, out.len, 0644);
    tb_free(&expr); tb_free(&s_ty); tb_free(&s_fn); tb_free(&s_ex); tb_free(&fn_body); tb_free(&s_cd); tb_free(&out);
    return ok;
}

// =============================================================================
// 4. Direct NVIDIA PTX 8.0 Compute Kernel Emitter (`--target ptx`)
// Emits standalone CUDA PTX from Rama's `@gpu` / homoiconic kernel AST!
// =============================================================================

typedef struct { uint32_t sym; int reg; } PtxLoc;

static int ptx_emit_ast(Ast *ast, uint32_t nd, TBuf *out, int *reg_id, PtxLoc *locs, int *n_locs) {
    if (!nd) { int r = (*reg_id)++; char b[64]; int n = snprintf(b, sizeof(b), "    mov.u32 %%r%d, 0;\n", r); for (int i = 0; i < n; i++) tb_u8(out, (uint8_t)b[i]); return r; }
    Node *n = &ast->nodes[nd];
    char b[128];
    if (n->kind == ND_INT) {
        int r = (*reg_id)++;
        int ln = snprintf(b, sizeof(b), "    mov.u32 %%r%d, %u;\n", r, (uint32_t)n->ival);
        for (int i = 0; i < ln; i++) tb_u8(out, (uint8_t)b[i]);
        return r;
    }
    if (n->kind == ND_IDENT) {
        for (int i = *n_locs - 1; i >= 0; i--) if (locs[i].sym == n->sym) return locs[i].reg;
        const char *nm = strpool_get(ast->sp, n->sym);
        if (strcmp(nm, "gid") == 0 || strcmp(nm, "i") == 0) return 0;
        tgt_unsupported(ast, nd, "ptx");
        return 0;
    }
    if (n->kind == ND_CALL && n->sym && strcmp(strpool_get(ast->sp, n->sym), "load") == 0 && n->kids_len == 2) {
        uint32_t a0 = ast->kids[n->kids_off];
        int buf = (ast->nodes[a0].kind == ND_INT && ast->nodes[a0].ival == 1) ? 1 : 0;
        int idx_r = ptx_emit_ast(ast, ast->kids[n->kids_off + 1], out, reg_id, locs, n_locs);
        int res = (*reg_id)++;
        int ln = snprintf(b, sizeof(b), "    mul.wide.u32 %%rd_tmp, %%r%d, 4;\n    add.u64 %%rd_addr, %%rd_in%d, %%rd_tmp;\n    ld.global.u32 %%r%d, [%%rd_addr];\n", idx_r, buf, res);
        for (int i = 0; i < ln; i++) tb_u8(out, (uint8_t)b[i]);
        return res;
    }
    if (n->kind == ND_BINOP) {
        int ra = ptx_emit_ast(ast, n->a, out, reg_id, locs, n_locs);
        int rb = ptx_emit_ast(ast, n->b, out, reg_id, locs, n_locs);
        int res = (*reg_id)++;
        const char *ins = "add.u32";
        if (n->op == TOK_PLUS) ins = "add.u32";
        else if (n->op == TOK_MINUS) ins = "sub.u32";
        else if (n->op == TOK_STAR) ins = "mul.lo.u32";
        else if (n->op == TOK_SLASH) ins = "div.s32";
        else if (n->op == TOK_PERCENT) ins = "rem.s32";
        else if (n->op == TOK_AMP) ins = "and.b32";
        else if (n->op == TOK_PIPE) ins = "or.b32";
        else if (n->op == TOK_CARET) ins = "xor.b32";
        else if (n->op == TOK_SHL) ins = "shl.b32";
        else if (n->op == TOK_SHR) ins = "shr.u32";
        else tgt_unsupported(ast, nd, "ptx");
        int ln = snprintf(b, sizeof(b), "    %s %%r%d, %%r%d, %%r%d;\n", ins, res, ra, rb);
        for (int i = 0; i < ln; i++) tb_u8(out, (uint8_t)b[i]);
        return res;
    }
    if (n->kind == ND_QUOTE) return ptx_emit_ast(ast, n->a, out, reg_id, locs, n_locs);
    if (n->kind == ND_BLOCK) {
        int saved = *n_locs, last_r = -1;
        for (uint32_t i = 0; i < n->kids_len; i++) {
            uint32_t st = ast->kids[n->kids_off + i];
            Node *sn = &ast->nodes[st];
            if (sn->kind == ND_LET) {
                int lr = ptx_emit_ast(ast, sn->a, out, reg_id, locs, n_locs);
                if (*n_locs < 128) { locs[*n_locs].sym = sn->sym; locs[*n_locs].reg = lr; (*n_locs)++; }
            } else if (sn->kind == ND_ASSIGN && ast->nodes[sn->a].kind == ND_IDENT) {
                int vr = ptx_emit_ast(ast, sn->b, out, reg_id, locs, n_locs);
                uint32_t sm = ast->nodes[sn->a].sym;
                for (int k = *n_locs - 1; k >= 0; k--) if (locs[k].sym == sm) { locs[k].reg = vr; break; }
            } else if (sn->kind == ND_RETURN) {
                int rr = ptx_emit_ast(ast, sn->a, out, reg_id, locs, n_locs);
                *n_locs = saved;
                return rr;
            } else if (sn->kind == ND_EXPR_STMT) {
                last_r = ptx_emit_ast(ast, sn->a, out, reg_id, locs, n_locs);
            } else {
                tgt_unsupported(ast, st, "ptx");
            }
        }
        *n_locs = saved;
        return last_r >= 0 ? last_r : 0;
    }
    tgt_unsupported(ast, nd, "ptx");
    return 0;
}

static bool emit_ptx(Ast *ast, uint32_t root, const char *out_path, Diag *diag, bool blackwell) {
    uint32_t knd = 0;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_FN) {
            if (ast->nodes[nd].flags & FN_FLAG_GPU) { knd = nd; break; }
            const char *nm = strpool_get(ast->sp, ast->nodes[nd].sym);
            if (strcmp(nm, "kernel") == 0 || strcmp(nm, "main") == 0) knd = nd;
        }
    }
    if (!knd) { diag_error(diag, ast->filename, 1, "missing_kernel", "no @gpu or kernel fn found"); return false; }

    TBuf body; tb_init(&body);
    PtxLoc locs[128]; int n_locs = 0;
    int reg_id = 1;
    tgt_diag = diag; tgt_bad = false;
    int res_r = ptx_emit_ast(ast, ast->nodes[knd].a, &body, &reg_id, locs, &n_locs);
    if (tgt_bad) { tb_free(&body); return false; }
    if (reg_id < 2) reg_id = 2;

    FILE *f = fopen(out_path, "w");
    if (!f) { tb_free(&body); return false; }
    fprintf(f,
        ".version %s\n"
        ".target %s\n"
        ".address_size 64\n\n"
        ".visible .entry rama_kernel(\n"
        "    .param .u64 p_in0,\n"
        "    .param .u64 p_in1,\n"
        "    .param .u64 p_out,\n"
        "    .param .u32 p_n\n"
        ") {\n"
        "    .reg .pred %%p<2>;\n"
        "    .reg .u32 %%r<%d>;\n"
        "    .reg .u32 %%r_tid, %%r_bid, %%r_bdim, %%r_n;\n"
        "    .reg .u64 %%rd_in0, %%rd_in1, %%rd_out, %%rd_tmp, %%rd_addr;\n"
        "    ld.param.u64 %%rd_in0, [p_in0];\n"
        "    ld.param.u64 %%rd_in1, [p_in1];\n"
        "    ld.param.u64 %%rd_out, [p_out];\n"
        "    ld.param.u32 %%r_n, [p_n];\n"
        "    mov.u32 %%r_tid, %%tid.x;\n"
        "    mov.u32 %%r_bid, %%ctaid.x;\n"
        "    mov.u32 %%r_bdim, %%ntid.x;\n"
        "    mad.lo.u32 %%r0, %%r_bid, %%r_bdim, %%r_tid;\n"
        "    setp.ge.u32 %%p0, %%r0, %%r_n;\n"
        "    @%%p0 bra DONE;\n",
        blackwell ? "8.7" : "8.0",
        blackwell ? "sm_120" : "sm_80",
        reg_id);
    fwrite(body.buf, 1, body.len, f);
    fprintf(f,
        "    mul.wide.u32 %%rd_tmp, %%r0, 4;\n"
        "    add.u64 %%rd_addr, %%rd_out, %%rd_tmp;\n"
        "    st.global.u32 [%%rd_addr], %%r%d;\n"
        "DONE:\n"
        "    ret;\n"
        "}\n", res_r);
    fclose(f);
    tb_free(&body);
    return true;
}

// =============================================================================
// 4b. Direct NVIDIA Blackwell `f32` PTX 8.7 Emitter (`--target ptx-f32-sm120`)
// =============================================================================

static void tb_str(TBuf *b, const char *s) {
    size_t n = strlen(s);
    while (b->len + n > b->cap) { b->cap *= 2; b->buf = (uint8_t *)realloc(b->buf, b->cap); }
    memcpy(b->buf + b->len, s, n);
    b->len += (uint32_t)n;
}

static uint32_t ptx_f64_bits_to_f32_bits(int64_t bits) {
    double dv = 0.0;
    memcpy(&dv, &bits, 8);
    float fv = (float)dv;
    uint32_t fb = 0;
    memcpy(&fb, &fv, 4);
    return fb;
}

static bool ptx_eval_const_i64(const Ast *ast, uint32_t nd, int depth, int64_t *out) {
    if (!nd || depth > 24) return false;
    const Node *n = &ast->nodes[nd];
    if (n->kind == ND_INT || n->kind == ND_BOOL) { *out = n->ival; return true; }
    if (n->kind == ND_UNOP && n->op == TOK_MINUS) {
        int64_t a = 0;
        if (!ptx_eval_const_i64(ast, n->a, depth + 1, &a)) return false;
        *out = (int64_t)(-(uint64_t)a);
        return true;
    }
    if (n->kind == ND_BINOP) {
        int64_t a = 0, b = 0;
        if (!ptx_eval_const_i64(ast, n->a, depth + 1, &a)) return false;
        if (!ptx_eval_const_i64(ast, n->b, depth + 1, &b)) return false;
        if (n->op == TOK_PLUS) { *out = a + b; return true; }
        if (n->op == TOK_MINUS) { *out = a - b; return true; }
        if (n->op == TOK_STAR) { *out = a * b; return true; }
        if (n->op == TOK_SLASH && b != 0) { *out = a / b; return true; }
    }
    return false;
}

typedef struct {
    uint32_t sym;
    int reg;
    uint8_t is_loop; // 0 = %f<reg>, 1 = %rl<reg>
} PtxF32Loc;

typedef struct {
    Ast *ast;
    Diag *diag;
    TBuf *out;
    int freg_id;
    int rreg_id;
    int lreg_id;
    int lbl_id;
    PtxF32Loc locs[128];
    int n_locs;
    bool had_err;
} PtxF32Ctx;

static void ptx_f32_err(PtxF32Ctx *ctx, uint32_t line, const char *code, const char *msg) {
    if (!ctx->had_err) {
        diag_error(ctx->diag, ctx->ast->filename, line, code, msg);
        ctx->had_err = true;
    }
}

static bool ptx_f32_reg_owned(const PtxF32Ctx *ctx, int reg) {
    for (int i = 0; i < ctx->n_locs; i++) {
        if (!ctx->locs[i].is_loop && ctx->locs[i].reg == reg) return true;
    }
    return false;
}

static void ptx_f32_fmt_ureg(int tag, char *buf, size_t cap) {
    if (tag < 0) snprintf(buf, cap, "%%rl%d", -(tag + 1));
    else snprintf(buf, cap, "%%r%d", tag);
}

static int ptx_f32_emit_u32(PtxF32Ctx *ctx, uint32_t nd) {
    if (ctx->had_err || !nd) return 0;
    const Node *n = &ctx->ast->nodes[nd];
    char b[128];
    if (n->kind == ND_INT || n->kind == ND_BOOL) {
        int r = ctx->rreg_id++;
        snprintf(b, sizeof(b), "    mov.u32 %%r%d, %u;\n", r, (uint32_t)n->ival);
        tb_str(ctx->out, b);
        return r;
    }
    if (n->kind == ND_IDENT) {
        for (int i = ctx->n_locs - 1; i >= 0; i--) {
            if (ctx->locs[i].sym == n->sym) {
                if (ctx->locs[i].is_loop) return -(ctx->locs[i].reg + 1);
                ptx_f32_err(ctx, n->line, "unsupported_expr", "load index must be an integer expression");
                return 0;
            }
        }
        const char *nm = strpool_get(ctx->ast->sp, n->sym);
        if (strcmp(nm, "gid") == 0) return 0;
        ptx_f32_err(ctx, n->line, "undefined_ident", nm);
        return 0;
    }
    if (n->kind == ND_BINOP) {
        int ra = ptx_f32_emit_u32(ctx, n->a);
        int rb = ptx_f32_emit_u32(ctx, n->b);
        if (ctx->had_err) return 0;
        const char *ins = NULL;
        if (n->op == TOK_PLUS) ins = "add.u32";
        else if (n->op == TOK_MINUS) ins = "sub.u32";
        else if (n->op == TOK_STAR) ins = "mul.lo.u32";
        else if (n->op == TOK_AMP) ins = "and.b32";
        else if (n->op == TOK_PIPE) ins = "or.b32";
        else if (n->op == TOK_CARET) ins = "xor.b32";
        else if (n->op == TOK_SHL) ins = "shl.b32";
        else if (n->op == TOK_SHR) ins = "shr.u32";
        if (!ins) {
            ptx_f32_err(ctx, n->line, "unsupported_op", "unsupported integer index op for ptx-f32-sm120");
            return 0;
        }
        char sa[24], sb[24];
        ptx_f32_fmt_ureg(ra, sa, sizeof(sa));
        ptx_f32_fmt_ureg(rb, sb, sizeof(sb));
        int res = ctx->rreg_id++;
        snprintf(b, sizeof(b), "    %s %%r%d, %s, %s;\n", ins, res, sa, sb);
        tb_str(ctx->out, b);
        return res;
    }
    ptx_f32_err(ctx, n->line, "unsupported_expr", "unsupported integer index expression for ptx-f32-sm120");
    return 0;
}

static int ptx_f32_emit_expr(PtxF32Ctx *ctx, uint32_t nd);
static int ptx_f32_emit_block(PtxF32Ctx *ctx, uint32_t nd);

static int ptx_f32_emit_call(PtxF32Ctx *ctx, uint32_t nd) {
    const Node *n = &ctx->ast->nodes[nd];
    if (!n->sym) {
        ptx_f32_err(ctx, n->line, "unsupported_call", "unsupported call for ptx-f32-sm120");
        return 0;
    }
    const char *cn = strpool_get(ctx->ast->sp, n->sym);
    uint32_t na = n->kids_len;
    char b[160];
    if (strcmp(cn, "load") == 0 && na == 2) {
        uint32_t a0 = ctx->ast->kids[n->kids_off];
        int buf = (ctx->ast->nodes[a0].kind == ND_INT && ctx->ast->nodes[a0].ival == 1) ? 1 : 0;
        int idx_tag = ptx_f32_emit_u32(ctx, ctx->ast->kids[n->kids_off + 1]);
        if (ctx->had_err) return 0;
        char si[24];
        ptx_f32_fmt_ureg(idx_tag, si, sizeof(si));
        int res = ctx->freg_id++;
        snprintf(b, sizeof(b),
            "    mul.wide.u32 %%rd_tmp, %s, 4;\n"
            "    add.u64 %%rd_addr, %%rd_in%d, %%rd_tmp;\n"
            "    ld.global.f32 %%f%d, [%%rd_addr];\n", si, buf, res);
        tb_str(ctx->out, b);
        return res;
    }
    if (strcmp(cn, "to_f64") == 0 && na == 1) {
        return ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off]);
    }
    if (na == 1) {
        int rx = ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off]);
        if (ctx->had_err) return 0;
        if (strcmp(cn, "exp_approx") == 0) {
            int rt = ctx->freg_id++;
            int rd = ctx->freg_id++;
            snprintf(b, sizeof(b),
                "    mul.f32 %%f%d, %%f%d, 0f3fb8aa3b;\n"
                "    ex2.approx.f32 %%f%d, %%f%d;\n", rt, rx, rd, rt);
            tb_str(ctx->out, b);
            return rd;
        }
        const char *uop = NULL;
        if (strcmp(cn, "sqrt") == 0) uop = "sqrt.approx.f32";
        else if (strcmp(cn, "fabs") == 0) uop = "abs.f32";
        else if (strcmp(cn, "exp2_approx") == 0) uop = "ex2.approx.f32";
        else if (strcmp(cn, "rsqrt") == 0) uop = "rsqrt.approx.f32";
        if (uop) {
            int rd = ctx->freg_id++;
            snprintf(b, sizeof(b), "    %s %%f%d, %%f%d;\n", uop, rd, rx);
            tb_str(ctx->out, b);
            return rd;
        }
    }
    if (na == 2 && (strcmp(cn, "fmax") == 0 || strcmp(cn, "fmin") == 0)) {
        int rx = ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off]);
        int ry = ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off + 1]);
        if (ctx->had_err) return 0;
        int rd = ctx->freg_id++;
        snprintf(b, sizeof(b), "    %s %%f%d, %%f%d, %%f%d;\n",
            strcmp(cn, "fmax") == 0 ? "max.f32" : "min.f32", rd, rx, ry);
        tb_str(ctx->out, b);
        return rd;
    }
    if (na == 3 && strcmp(cn, "fma_f64") == 0) {
        int rx = ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off]);
        int ry = ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off + 1]);
        int rz = ptx_f32_emit_expr(ctx, ctx->ast->kids[n->kids_off + 2]);
        if (ctx->had_err) return 0;
        int rd = ctx->freg_id++;
        snprintf(b, sizeof(b), "    fma.rn.f32 %%f%d, %%f%d, %%f%d, %%f%d;\n", rd, rx, ry, rz);
        tb_str(ctx->out, b);
        return rd;
    }
    ptx_f32_err(ctx, n->line, "unsupported_call", "unsupported call for ptx-f32-sm120");
    return 0;
}

static int ptx_f32_emit_expr(PtxF32Ctx *ctx, uint32_t nd) {
    if (ctx->had_err) return 0;
    char b[128];
    if (!nd) {
        int r = ctx->freg_id++;
        snprintf(b, sizeof(b), "    mov.f32 %%f%d, 0f00000000;\n", r);
        tb_str(ctx->out, b);
        return r;
    }
    const Node *n = &ctx->ast->nodes[nd];
    if (n->kind == ND_FLOAT) {
        uint32_t fb = ptx_f64_bits_to_f32_bits(n->ival);
        int r = ctx->freg_id++;
        snprintf(b, sizeof(b), "    mov.f32 %%f%d, 0f%08x;\n", r, fb);
        tb_str(ctx->out, b);
        return r;
    }
    if (n->kind == ND_INT || n->kind == ND_BOOL) {
        double dv = (double)n->ival;
        int64_t dbits = 0;
        memcpy(&dbits, &dv, 8);
        uint32_t fb = ptx_f64_bits_to_f32_bits(dbits);
        int r = ctx->freg_id++;
        snprintf(b, sizeof(b), "    mov.f32 %%f%d, 0f%08x;\n", r, fb);
        tb_str(ctx->out, b);
        return r;
    }
    if (n->kind == ND_IDENT) {
        for (int i = ctx->n_locs - 1; i >= 0; i--) {
            if (ctx->locs[i].sym == n->sym) {
                if (!ctx->locs[i].is_loop) return ctx->locs[i].reg;
                int r = ctx->freg_id++;
                snprintf(b, sizeof(b), "    cvt.rn.f32.u32 %%f%d, %%rl%d;\n", r, ctx->locs[i].reg);
                tb_str(ctx->out, b);
                return r;
            }
        }
        const char *nm = strpool_get(ctx->ast->sp, n->sym);
        if (strcmp(nm, "gid") == 0) {
            int r = ctx->freg_id++;
            snprintf(b, sizeof(b), "    cvt.rn.f32.u32 %%f%d, %%r0;\n", r);
            tb_str(ctx->out, b);
            return r;
        }
        ptx_f32_err(ctx, n->line, "undefined_ident", nm);
        return 0;
    }
    if (n->kind == ND_UNOP) {
        if (n->op == TOK_MINUS) {
            int ra = ptx_f32_emit_expr(ctx, n->a);
            if (ctx->had_err) return 0;
            int res = ctx->freg_id++;
            snprintf(b, sizeof(b), "    neg.f32 %%f%d, %%f%d;\n", res, ra);
            tb_str(ctx->out, b);
            return res;
        }
        ptx_f32_err(ctx, n->line, "unsupported_op", "unsupported unary operator for ptx-f32-sm120");
        return 0;
    }
    if (n->kind == ND_BINOP) {
        int ra = ptx_f32_emit_expr(ctx, n->a);
        int rb = ptx_f32_emit_expr(ctx, n->b);
        if (ctx->had_err) return 0;
        const char *ins = NULL;
        if (n->op == TOK_PLUS) ins = "add.f32";
        else if (n->op == TOK_MINUS) ins = "sub.f32";
        else if (n->op == TOK_STAR) ins = "mul.f32";
        else if (n->op == TOK_SLASH) ins = "div.approx.f32";
        if (!ins) {
            ptx_f32_err(ctx, n->line, "unsupported_op", "unsupported binary operator for ptx-f32-sm120");
            return 0;
        }
        int res = ctx->freg_id++;
        snprintf(b, sizeof(b), "    %s %%f%d, %%f%d, %%f%d;\n", ins, res, ra, rb);
        tb_str(ctx->out, b);
        return res;
    }
    if (n->kind == ND_CALL) return ptx_f32_emit_call(ctx, nd);
    if (n->kind == ND_QUOTE) return ptx_f32_emit_expr(ctx, n->a);
    if (n->kind == ND_BLOCK) {
        int r = ptx_f32_emit_block(ctx, nd);
        if (ctx->had_err) return 0;
        if (r >= 0) return r;
        int z = ctx->freg_id++;
        snprintf(b, sizeof(b), "    mov.f32 %%f%d, 0f00000000;\n", z);
        tb_str(ctx->out, b);
        return z;
    }
    ptx_f32_err(ctx, n->line, "unsupported_expr", "unsupported expression for ptx-f32-sm120");
    return 0;
}

static void ptx_f32_emit_for(PtxF32Ctx *ctx, uint32_t nd) {
    const Node *n = &ctx->ast->nodes[nd];
    if (n->op != 0) {
        ptx_f32_err(ctx, n->line, "unsupported_for", "ptx-f32-sm120 only supports constant range for loops");
        return;
    }
    int64_t lo = 0, hi = 0;
    if (!ptx_eval_const_i64(ctx->ast, n->a, 0, &lo) || !ptx_eval_const_i64(ctx->ast, n->b, 0, &hi) ||
        lo < 0 || hi < 0 || lo > 4294967295LL || hi > 4294967295LL) {
        ptx_f32_err(ctx, n->line, "non_const_for_bound", "for loop bounds must be non-negative u32 constants in ptx-f32-sm120");
        return;
    }
    int lreg = ctx->lreg_id++;
    int lbl_head = ctx->lbl_id++;
    int lbl_exit = ctx->lbl_id++;
    char b[160];
    snprintf(b, sizeof(b),
        "    mov.u32 %%rl%d, %u;\n"
        "L%d:\n"
        "    setp.ge.u32 %%p1, %%rl%d, %u;\n"
        "    @%%p1 bra L%d;\n",
        lreg, (uint32_t)lo, lbl_head, lreg, (uint32_t)hi, lbl_exit);
    tb_str(ctx->out, b);
    int saved = ctx->n_locs;
    if (ctx->n_locs < 128) {
        ctx->locs[ctx->n_locs].sym = n->sym;
        ctx->locs[ctx->n_locs].reg = lreg;
        ctx->locs[ctx->n_locs].is_loop = 1;
        ctx->n_locs++;
    } else {
        ptx_f32_err(ctx, n->line, "target_limit", "ptx-f32-sm120 supports at most 128 locals");
        return;
    }
    (void)ptx_f32_emit_block(ctx, n->c);
    ctx->n_locs = saved;
    if (ctx->had_err) return;
    snprintf(b, sizeof(b),
        "    add.u32 %%rl%d, %%rl%d, 1;\n"
        "    bra L%d;\n"
        "L%d:\n",
        lreg, lreg, lbl_head, lbl_exit);
    tb_str(ctx->out, b);
}

static void ptx_f32_emit_assign(PtxF32Ctx *ctx, const Node *sn) {
    if (!sn->a || ctx->ast->nodes[sn->a].kind != ND_IDENT) {
        ptx_f32_err(ctx, sn->line, "unsupported_assign", "ptx-f32-sm120 only supports local variable assignments");
        return;
    }
    uint32_t sm = ctx->ast->nodes[sn->a].sym;
    int dst = -1;
    for (int k = ctx->n_locs - 1; k >= 0; k--) {
        if (ctx->locs[k].sym == sm && !ctx->locs[k].is_loop) { dst = ctx->locs[k].reg; break; }
    }
    if (dst < 0) {
        ptx_f32_err(ctx, sn->line, "undefined_var", "cannot assign to undeclared float local");
        return;
    }
    int vr = ptx_f32_emit_expr(ctx, sn->b);
    if (ctx->had_err) return;
    char b[96];
    if (sn->op == TOK_ASSIGN) {
        snprintf(b, sizeof(b), "    mov.f32 %%f%d, %%f%d;\n", dst, vr);
    } else if (sn->op == TOK_PLUS_EQ) {
        snprintf(b, sizeof(b), "    add.f32 %%f%d, %%f%d, %%f%d;\n", dst, dst, vr);
    } else if (sn->op == TOK_MINUS_EQ) {
        snprintf(b, sizeof(b), "    sub.f32 %%f%d, %%f%d, %%f%d;\n", dst, dst, vr);
    } else if (sn->op == TOK_STAR) {
        snprintf(b, sizeof(b), "    mul.f32 %%f%d, %%f%d, %%f%d;\n", dst, dst, vr);
    } else {
        ptx_f32_err(ctx, sn->line, "unsupported_op", "unsupported assignment operator for ptx-f32-sm120");
        return;
    }
    tb_str(ctx->out, b);
}

static int ptx_f32_emit_block(PtxF32Ctx *ctx, uint32_t nd) {
    if (ctx->had_err || !nd) return -1;
    const Node *n = &ctx->ast->nodes[nd];
    if (n->kind != ND_BLOCK) return ptx_f32_emit_expr(ctx, nd);
    int saved = ctx->n_locs;
    int last_r = -1;
    for (uint32_t i = 0; i < n->kids_len && !ctx->had_err; i++) {
        uint32_t st = ctx->ast->kids[n->kids_off + i];
        const Node *sn = &ctx->ast->nodes[st];
        if (sn->kind == ND_LET) {
            int lr = ptx_f32_emit_expr(ctx, sn->a);
            if (ctx->had_err) break;
            if (ptx_f32_reg_owned(ctx, lr)) {
                int dst = ctx->freg_id++;
                char b[64];
                snprintf(b, sizeof(b), "    mov.f32 %%f%d, %%f%d;\n", dst, lr);
                tb_str(ctx->out, b);
                lr = dst;
            }
            if (ctx->n_locs < 128) {
                ctx->locs[ctx->n_locs].sym = sn->sym;
                ctx->locs[ctx->n_locs].reg = lr;
                ctx->locs[ctx->n_locs].is_loop = 0;
                ctx->n_locs++;
            } else {
                ptx_f32_err(ctx, sn->line, "target_limit", "ptx-f32-sm120 supports at most 128 locals");
                break;
            }
        } else if (sn->kind == ND_ASSIGN) {
            ptx_f32_emit_assign(ctx, sn);
        } else if (sn->kind == ND_FOR) {
            ptx_f32_emit_for(ctx, st);
        } else if (sn->kind == ND_BLOCK) {
            int br = ptx_f32_emit_block(ctx, st);
            if (br >= 0) last_r = br;
        } else if (sn->kind == ND_RETURN) {
            int rr = ptx_f32_emit_expr(ctx, sn->a);
            ctx->n_locs = saved;
            return rr;
        } else if (sn->kind == ND_EXPR_STMT) {
            last_r = ptx_f32_emit_expr(ctx, sn->a);
        } else {
            ptx_f32_err(ctx, sn->line, "unsupported_stmt", "unsupported statement for ptx-f32-sm120");
            break;
        }
    }
    ctx->n_locs = saved;
    return last_r;
}

static bool emit_ptx_f32(Ast *ast, uint32_t root, const char *out_path, Diag *diag) {
    uint32_t knd = 0, mnd = 0;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_FN) {
            if (ast->nodes[nd].flags & FN_FLAG_GPU) { knd = nd; break; }
            const char *nm = strpool_get(ast->sp, ast->nodes[nd].sym);
            if (strcmp(nm, "kernel") == 0) knd = nd;
            else if (strcmp(nm, "main") == 0) mnd = nd;
        }
    }
    if (!knd) knd = mnd;
    if (!knd) { diag_error(diag, ast->filename, 1, "missing_kernel", "no @gpu or kernel fn found"); return false; }

    uint32_t nparams = ast->nodes[knd].kids_len;
    if (nparams > 2) {
        diag_error(diag, ast->filename, ast->nodes[knd].line, "target_limit", "ptx-f32-sm120 kernel supports at most 2 parameters");
        return false;
    }

    TBuf body; tb_init(&body);
    PtxF32Ctx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.ast = ast;
    ctx.diag = diag;
    ctx.out = &body;
    ctx.freg_id = 1;
    ctx.rreg_id = 1;

    if (nparams >= 1) {
        uint32_t p0 = ast->kids[ast->nodes[knd].kids_off];
        tb_str(&body,
            "    mul.wide.u32 %rd_tmp, %r0, 4;\n"
            "    add.u64 %rd_addr, %rd_in0, %rd_tmp;\n"
            "    ld.global.f32 %f1, [%rd_addr];\n");
        ctx.locs[ctx.n_locs].sym = ast->nodes[p0].sym;
        ctx.locs[ctx.n_locs].reg = 1;
        ctx.locs[ctx.n_locs].is_loop = 0;
        ctx.n_locs++;
        ctx.freg_id = 2;
    }
    if (nparams >= 2) {
        uint32_t p1 = ast->kids[ast->nodes[knd].kids_off + 1];
        tb_str(&body,
            "    add.u64 %rd_addr, %rd_in1, %rd_tmp;\n"
            "    ld.global.f32 %f2, [%rd_addr];\n");
        ctx.locs[ctx.n_locs].sym = ast->nodes[p1].sym;
        ctx.locs[ctx.n_locs].reg = 2;
        ctx.locs[ctx.n_locs].is_loop = 0;
        ctx.n_locs++;
        ctx.freg_id = 3;
    }

    int res_r = ptx_f32_emit_block(&ctx, ast->nodes[knd].a);
    if (ctx.had_err) { tb_free(&body); return false; }
    if (res_r < 0) {
        res_r = ctx.freg_id++;
        char z[64];
        snprintf(z, sizeof(z), "    mov.f32 %%f%d, 0f00000000;\n", res_r);
        tb_str(&body, z);
    }
    if (ctx.freg_id < 2) ctx.freg_id = 2;
    if (ctx.rreg_id < 2) ctx.rreg_id = 2;

    TBuf out; tb_init(&out);
    char hdr[1024];
    tb_str(&out,
        ".version 8.7\n"
        ".target sm_120\n"
        ".address_size 64\n\n"
        ".visible .entry rama_kernel(\n"
        "    .param .u64 p_in0,\n"
        "    .param .u64 p_in1,\n"
        "    .param .u64 p_out,\n"
        "    .param .u32 p_n\n"
        ") {\n");
    snprintf(hdr, sizeof(hdr),
        "    .reg .pred %%p<2>;\n"
        "    .reg .u32 %%r<%d>;\n", ctx.rreg_id);
    tb_str(&out, hdr);
    if (ctx.lreg_id > 0) {
        snprintf(hdr, sizeof(hdr), "    .reg .u32 %%rl<%d>;\n", ctx.lreg_id);
        tb_str(&out, hdr);
    }
    snprintf(hdr, sizeof(hdr),
        "    .reg .u32 %%r_tid, %%r_bid, %%r_bdim, %%r_n;\n"
        "    .reg .u64 %%rd_in0, %%rd_in1, %%rd_out, %%rd_tmp, %%rd_addr;\n"
        "    .reg .f32 %%f<%d>;\n"
        "    ld.param.u64 %%rd_in0, [p_in0];\n"
        "    ld.param.u64 %%rd_in1, [p_in1];\n"
        "    ld.param.u64 %%rd_out, [p_out];\n"
        "    ld.param.u32 %%r_n, [p_n];\n"
        "    mov.u32 %%r_tid, %%tid.x;\n"
        "    mov.u32 %%r_bid, %%ctaid.x;\n"
        "    mov.u32 %%r_bdim, %%ntid.x;\n"
        "    mad.lo.u32 %%r0, %%r_bid, %%r_bdim, %%r_tid;\n"
        "    setp.ge.u32 %%p0, %%r0, %%r_n;\n"
        "    @%%p0 bra DONE;\n",
        ctx.freg_id);
    tb_str(&out, hdr);
    for (uint32_t i = 0; i < body.len; i++) tb_u8(&out, body.buf[i]);
    snprintf(hdr, sizeof(hdr),
        "    mul.wide.u32 %%rd_tmp, %%r0, 4;\n"
        "    add.u64 %%rd_addr, %%rd_out, %%rd_tmp;\n"
        "    st.global.f32 [%%rd_addr], %%f%d;\n"
        "DONE:\n"
        "    ret;\n"
        "}\n", res_r);
    tb_str(&out, hdr);

    bool ok = write_all_bytes(out_path, out.buf, out.len, 0644);
    tb_free(&out);
    tb_free(&body);
    return ok;
}

#include "ir_multi.c"

bool codegen_emit_target(Ast *ast, uint32_t root, const CompileOpts *opts, Diag *diag) {
    if (!opts->target || strcmp(opts->target, "x86_64-linux") == 0) return false;
    if (strcmp(opts->target, "aarch64-linux") == 0 || strcmp(opts->target, "arm64") == 0) {
        return emit_aarch64_ir(ast, root, opts->output_path, diag);
    }
    if (strcmp(opts->target, "riscv64-linux") == 0 || strcmp(opts->target, "riscv64") == 0) {
        return emit_riscv64_linux_ir(ast, root, opts->output_path, diag);
    }
    if (strcmp(opts->target, "riscv64-embedded") == 0 || strcmp(opts->target, "embedded") == 0) {
        return emit_riscv64_embedded(ast, root, opts->output_path, diag);
    }
    if (strcmp(opts->target, "wasm32") == 0 || strcmp(opts->target, "wasm") == 0) {
        return emit_wasm32(ast, root, opts->output_path, diag);
    }
    if (strcmp(opts->target, "ptx") == 0 || strcmp(opts->target, "cuda") == 0) {
        return emit_ptx(ast, root, opts->output_path, diag, false);
    }
    if (strcmp(opts->target, "ptx-sm120") == 0 || strcmp(opts->target, "blackwell") == 0) {
        return emit_ptx(ast, root, opts->output_path, diag, true);
    }
    if (strcmp(opts->target, "ptx-f32-sm120") == 0 || strcmp(opts->target, "blackwell-f32") == 0) {
        return emit_ptx_f32(ast, root, opts->output_path, diag);
    }
    char msg[128];
    snprintf(msg, sizeof(msg), "unsupported target '%s' (supported: x86_64-linux, aarch64-linux, riscv64-embedded, wasm32, ptx, ptx-f32-sm120)",
             opts->target);
    diag_error(diag, ast->filename, 1, "unknown_target", msg);
    return false;
}
