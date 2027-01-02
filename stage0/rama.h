#ifndef RAMA_H
#define RAMA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// =============================================================================
// Rama Stage-0 Compiler (ramac0) — Core Data Structures
// Flat Struct-of-Arrays (SoA) arenas, zero per-node malloc, direct x86-64 ELF64
// & binary SPIR-V 1.3 emission, content-addressed incremental cache, fused
// native extensions, and built-in dependent proof kernel.
// =============================================================================

// Token kinds
typedef enum {
    TOK_EOF = 0,
    TOK_IDENT,
    TOK_INT,
    TOK_FLOAT,
    TOK_STR,
    TOK_CHAR,
    // Keywords
    TOK_FN,
    TOK_TOTAL,
    TOK_PROOF,
    TOK_INDUCTIVE,
    TOK_STRUCT,
    TOK_ENUM,
    TOK_LET,
    TOK_MUT,
    TOK_OWN,
    TOK_MOVE,
    TOK_GHOST,
    TOK_IF,
    TOK_ELSE,
    TOK_WHILE,
    TOK_FOR,
    TOK_IN,
    TOK_LOOP,
    TOK_BREAK,
    TOK_CONTINUE,
    TOK_RETURN,
    TOK_MATCH,
    TOK_DEFER,
    TOK_REGION,
    TOK_CHECKFREE,
    TOK_REQUIRES,
    TOK_ENSURES,
    TOK_NEEDS,
    TOK_IMPL,
    TOK_PROTO,
    TOK_PROVIDE,
    TOK_USE,
    TOK_COMPTIME,
    TOK_AS,
    TOK_MOD,
    TOK_PUB,
    TOK_FACT,
    TOK_RULE,
    TOK_QUERY,
    TOK_TRUE,
    TOK_FALSE,
    TOK_REFL,
    TOK_SYM,
    TOK_TRANS,
    TOK_CONG,
    TOK_RW,
    TOK_RW_REV,
    TOK_OMEGA,
    TOK_DECIDE,
    TOK_ABSURD,
    TOK_SORRY,
    TOK_AXIOM,
    TOK_AND_KW,
    TOK_OR_KW,
    TOK_NOT_KW,
    TOK_EQ_KW,
    // Punctuation & operators
    TOK_LPAREN,
    TOK_RPAREN,
    TOK_LBRACE,
    TOK_RBRACE,
    TOK_LBRACKET,
    TOK_RBRACKET,
    TOK_COMMA,
    TOK_COLON,
    TOK_COLONCOLON, // ::
    TOK_SEMI,
    TOK_DOT,
    TOK_DOTDOT,
    TOK_ARROW,      // ->
    TOK_FATARROW,   // =>
    TOK_PIPE_GT,    // |>
    TOK_HORN,       // :-
    TOK_QUOTE,      // '
    TOK_TILDE,      // ~
    TOK_AT,         // @
    TOK_ASSIGN,     // =
    TOK_PLUS_EQ,    // +=
    TOK_MINUS_EQ,   // -=
    TOK_EQEQ,       // ==
    TOK_NEQ,        // !=
    TOK_LT,         // <
    TOK_LE,         // <=
    TOK_GT,         // >
    TOK_GE,         // >=
    TOK_PLUS,       // +
    TOK_MINUS,      // -
    TOK_STAR,       // *
    TOK_SLASH,      // /
    TOK_PERCENT,    // %
    TOK_AMP,        // &
    TOK_PIPE,       // |
    TOK_CARET,      // ^
    TOK_SHL,        // <<
    TOK_SHR,        // >>
    TOK_ANDAND,     // &&
    TOK_OROR,       // ||
    TOK_BANG,       // !
    TOK_QUESTION,   // ?
    TOK_DSL_BLOCK,  // <ident>! { ... }
    TOK_FSTR,       // f"..." template string
    TOK_SWAP,       // <->
    TOK_DOT_PLUS,   // .+
    TOK_DOT_MINUS,  // .-
    TOK_DOT_STAR,   // .*
    TOK_DOT_SLASH,  // ./
    TOK_HASH,       // #
    TOK_IS_A,
    TOK_IS_NOT_A,
    TOK_COUNT
} TokKind;

// Interned string table (O(1) string identity via uint32_t SymId)
typedef struct {
    char *data;
    uint32_t data_len;
    uint32_t data_cap;
    uint32_t *offsets;
    uint32_t *lengths;
    uint64_t *hashes;
    uint32_t count;
    uint32_t cap;
    uint32_t *buckets; // open-addressed hash table, 0 = empty, else sym_id + 1
    uint32_t bucket_mask;
} StrPool;

// Flat SoA Token Stream
typedef struct {
    uint8_t *kind;
    uint32_t *pos;
    uint32_t *len;
    uint32_t *line;
    int64_t *ival;
    uint32_t *sym;
    uint32_t count;
    uint32_t cap;
    const char *src;
    uint32_t src_len;
    const char *filename;
} TokenBuf;

// QTT Usage Multiplicities
typedef enum {
    MULT_W = 0, // omega (unrestricted / copy)
    MULT_1 = 1, // linear / unique (own / move)
    MULT_0 = 2, // erased / ghost (proofs, type indices)
} Mult;

// Core static types (lightweight uint32_t type handle)
typedef enum {
    TY_I64 = 0,
    TY_BOOL,
    TY_UNIT,
    TY_STR,
    TY_PTR,
    TY_CODE,
    TY_PROP,
    TY_STRUCT,
    TY_ENUM,
    TY_INDUCTIVE,
    TY_FN,
    TY_ANY,
} TyKind;

typedef struct {
    TyKind kind;
    uint32_t name_sym; // for struct/enum/inductive
    uint32_t idx;      // index into type table
} TypeRef;

// AST Node Kinds (flat 32-bit indexed arena)
typedef enum {
    ND_NONE = 0,
    ND_PROGRAM,
    // Top-level declarations
    ND_FN,
    ND_STRUCT,
    ND_ENUM,
    ND_INDUCTIVE,
    ND_PROOF,
    ND_IMPL,
    ND_PROTO,
    ND_FACT,
    ND_RULE,
    ND_USE,
    ND_DSL_BLOCK,
    ND_FSTR,
    // Sub-components
    ND_PARAM,
    ND_FIELD,
    ND_VARIANT,
    ND_ARM,
    // Statements
    ND_BLOCK,
    ND_LET,
    ND_ASSIGN,
    ND_IF,
    ND_WHILE,
    ND_FOR,
    ND_LOOP,
    ND_BREAK,
    ND_CONTINUE,
    ND_RETURN,
    ND_DEFER,
    ND_REGION,
    ND_PROVIDE,
    ND_EXPR_STMT,
    // Expressions
    ND_INT,
    ND_FLOAT,
    ND_EXTERN,
    ND_BOOL,
    ND_STR,
    ND_IDENT,
    ND_BINOP,
    ND_UNOP,
    ND_CALL,
    ND_INDEX,
    ND_FIELD_GET,
    ND_STRUCT_LIT,
    ND_MATCH,
    ND_QUOTE,
    ND_SPLICE,
    ND_MOVE,
    ND_LAMBDA,
    ND_QUERY,
    // Proof terms
    ND_P_REFL,
    ND_P_SYM,
    ND_P_TRANS,
    ND_P_CONG,
    ND_P_RW,
    ND_P_RW_REV,
    ND_P_OMEGA,
    ND_P_DECIDE,
    ND_P_ABSURD,
    ND_P_SORRY,
    ND_P_PAIR,
    ND_P_FST,
    ND_P_SND,
    ND_P_INL,
    ND_P_INR,
    ND_P_EQ,
    ND_P_AND,
    ND_P_OR,
    ND_P_NOT,
    ND_P_IMPLIES,
    ND_P_FORALL,
    ND_P_LE,
    ND_P_LT,
    ND_NEEDS,
    ND_TEST,
    ND_FUZZ,
    ND_CONST,
    ND_SLICE,
    ND_VEC_LIT,
    ND_MAP_LIT,
    ND_TUPLE_LIT,
    ND_LET_TUPLE,
    ND_IS_A, // `x is_a T`: a = x, sym2 = T, flags = 1 for `is_not_a`; sema makes it a constant
    ND_RANGE, // `(lo..hi)` value: a = lo, b = hi; lowered by sema to a counting loop
} NodeKind;

enum { FIELD_FLAG_BAD_DEFAULT = 1, FIELD_FLAG_IN_CHECK = 2 }; // on a field of a struct declaration
enum { ARM_TYPE = 5 }; // the `op` of a pattern that names a type, as in `str as line`

typedef enum {
    FN_FLAG_TOTAL     = 1 << 0,
    FN_FLAG_CHECKFREE = 1 << 1,
    FN_FLAG_PUB       = 1 << 2,
    FN_FLAG_EXTERN    = 1 << 3,
    FN_FLAG_METHOD    = 1 << 4,
    FN_FLAG_GPU       = 1 << 5,
    FN_FLAG_AXIOM     = 1 << 6,
    FN_FLAG_COMPTIME  = 1 << 7,
    FN_FLAG_ABORTFREE = 1 << 8,
    FN_FLAG_PURE      = 1 << 9,
    FN_FLAG_GENERIC   = 1 << 10,
    FN_FLAG_TRUSTED   = 1 << 11,
    FN_FLAG_SAFE      = 1 << 12,
    FN_FLAG_OPAQUE    = 1 << 13,
    FN_FLAG_KEPT      = 1 << 15, // a private function of an extension that the program calls through a public one
} FnFlags;

enum {
    CALL_FLAG_FLOAT_ASSERT  = 1 << 4,
    CALL_FLAG_STR_ASSERT    = 1 << 5,
    CALL_FLAG_PROVED_ASSERT = 1 << 6,
    CALL_FLAG_INTRINSIC     = 1 << 7,
    CALL_FLAG_TRY           = 1 << 8,  // a read that belongs to `value?`
    EXPR_FLAG_MUT_ARG       = 1 << 13,
    ARM_FLAG_BOOL           = 1 << 0,
};

#define RAMA_VERSION "0.1.12" // the same as in `spec/version.rama`

typedef enum {
    VAR_FLAG_MUT   = 1 << 0,
    VAR_FLAG_OWN   = 1 << 1,
    VAR_FLAG_GHOST = 1 << 2,
    VAR_FLAG_NARROWED = 1 << 3, // the same value as the variable of this name before it, with fewer types
} VarFlags;

typedef struct {
    uint8_t kind;
    uint8_t op;       // TokKind for binop/unop, or flags
    uint16_t flags;   // FnFlags / VarFlags
    uint32_t line;
    uint32_t sym;     // primary identifier / name / string sym
    uint32_t sym2;    // secondary identifier (e.g., type name / proto name / return type)
    int64_t ival;     // int literal value or auxiliary integer
    uint32_t a;       // child 1
    uint32_t b;       // child 2
    uint32_t c;       // child 3
    uint32_t d;       // child 4 (e.g., requires/ensures/needs)
    uint32_t kids_off;
    uint32_t kids_len;
    uint64_t sig_hash;
    uint64_t body_hash;
} Node;

// Files and how they use each other (modules.c)
typedef struct {
    uint32_t target; // module number
    uint32_t prefix; // symbol after `as`, or 0
    uint32_t line;
} ModuleUse;

typedef struct {
    char *path;
    uint64_t dev, ino;
    bool has_id, loaded, is_ext;
    bool partial;       // only extensions use it: the program has only its runtime items
    uint32_t from, to;  // nodes `from..to` were parsed from this file
    uint32_t *items;
    uint32_t n_items;
    ModuleUse *uses;
    uint32_t n_uses;
} Module;

typedef struct { uint32_t from, to, ext; bool has_prefix; } ModuleGenerated; // nodes `from..to` were written by extension `ext`
typedef struct { uint32_t mod; char *code, *msg; } ModuleLate; // error of a call that is not a method after all

// `T: Show` of the generic function `fn`
typedef struct {
    uint32_t fn, param, proto;
} ModuleBound;

typedef struct Modules {
    Module *list;
    uint32_t count, cap;
    int32_t prelude;    // module number, or -1
    uint32_t main;      // the file given to the compiler
    char *main_dir;     // the folder of the main file of the program, also while one of its extensions is compiled
    uint32_t *prefixes; // every symbol after `as`
    uint32_t n_prefixes;
    bool prefixed;      // a file has a prefix to resolve
    ModuleGenerated *generated;
    uint32_t n_generated;
    uint32_t *derived;  // pairs of an `impl` whose body was generated from a type, and the module of the type
    uint32_t n_derived;
    uint32_t *type_params; // pairs of a generic function and its type parameters, such as `K,V`
    uint32_t n_type_params;
    ModuleBound *bounds;
    uint32_t n_bounds;
    ModuleLate *late;
    uint32_t n_late;
} Modules;

typedef struct {
    Node *nodes;
    uint32_t count;
    uint32_t cap;
    uint32_t *kids;
    uint32_t kids_count;
    uint32_t kids_cap;
    StrPool *sp;
    const char *filename;
    Modules *mods;
} Ast;

// Diagnostics
typedef struct {
    uint32_t count;
    uint32_t max_errors;
    bool had_error;
} Diag;

// Pure-Rama Compile-Time Extension Registry (zero C/.so plugins!)
// Each extension is a normal `.rama` library whose formal proofs are verified
// with 0 axioms/0 holes and whose `comptime fn` hooks compile to content-addressed
// cached native executables invoked directly at compile time.
typedef struct {
    char name[128];
    char version[64];
    char src_path[1024];
    char bin_path[1024];
    bool has_check;
    bool has_dsl;
    char dsl_name[64];
} PureExtEntry;

typedef struct {
    PureExtEntry exts[32];
    uint32_t count;
    struct { uint32_t sym, ext; } prefixes[64]; // `use ext/x as m`: symbol `m`, index of the extension
    uint32_t n_prefixes;
} ExtRegistry;

// Proof Kernel Statistics
typedef struct {
    uint32_t theorems_checked;
    uint32_t theorems_cached;
    uint32_t axioms_count;
    uint32_t holes_count;
    bool strict;
    const char *emit_cert_path;
} ProofStats;

// Incremental Cache (persistent binary item-level Merkle cache + ELF slot map)
#define RAMA_CACHE_MAGIC 0x414D415254434832ULL // "RAMATCH2"

typedef struct {
    uint64_t name_hash;
    uint64_t sig_hash;
    uint64_t body_hash;
    uint32_t elf_code_off; // offset in ELF file for function code
    uint32_t slot_cap;     // padded slot size in ELF
    uint32_t code_len;     // actual emitted bytes
    uint32_t is_proof;
} CacheEntry;

typedef struct {
    uint64_t magic;
    uint64_t rt_hash;
    uint64_t layout_hash;
    uint32_t entry_count;
    uint32_t elf_size;
    uint64_t text_vaddr;
    uint32_t text_file_off;
    uint32_t pad;
} CacheHeader;

// Compiler options
typedef struct {
    const char *input_path;
    const char *main_dir; // folder of the main file, when `input_path` is an extension of it
    const char *output_path;
    const char *cache_path;
    const char *target; // "x86_64-linux" (default), "aarch64-linux", "riscv64-embedded", "wasm32", "ptx"
    int opt_level;      // 0 or 2
    bool incremental;
    bool strict_proofs;
    const char *emit_cert_path;
    bool check_only;
    bool prove_only;
    bool jit_run;
    bool stats;
    bool no_prelude;
    bool allow_unformatted;
    bool test_mode;
    const char *test_filter;
    int64_t test_seed;
    bool has_test_seed;
    int64_t fuzz_runs;
    bool has_fuzz_runs;
    bool test_json;
    bool test_list;
    int run_argc;
    char **run_argv;
} CompileOpts;

// Compile timing breakdown (nanoseconds)
typedef struct {
    uint64_t lex_ns;
    uint64_t parse_ns;
    uint64_t ext_ns;
    uint64_t sema_ns;
    uint64_t proof_ns;
    uint64_t codegen_ns;
    uint64_t emit_ns;
    uint64_t total_ns;
    uint32_t lines;
    uint32_t tokens;
    uint32_t fns_total;
    uint32_t fns_cached;
    uint32_t fns_recompiled;
    bool patched_in_place;
} CompileStats;

// =============================================================================
// Function Prototypes across stage0 modules
// =============================================================================

// Utility & String Pool (lex.c)
uint64_t rama_now_ns(void);
uint64_t rama_hash64(const void *data, size_t len);
uint64_t rama_hash_mix(uint64_t h, uint64_t v);
void strpool_init(StrPool *sp);
void strpool_free(StrPool *sp);
uint32_t strpool_intern(StrPool *sp, const char *s, uint32_t len);
uint32_t strpool_intern_cstr(StrPool *sp, const char *s);
const char *strpool_get(const StrPool *sp, uint32_t id);
uint32_t strpool_len(const StrPool *sp, uint32_t id);
void diag_error(Diag *d, const char *file, uint32_t line, const char *code, const char *msg);

// Lexer (lex.c)
uint32_t dsl_brace_pos(const char *s, uint32_t n, uint32_t j);
void lex_init(TokenBuf *tb, const char *src, uint32_t src_len, const char *filename);
void lex_free(TokenBuf *tb);
bool lex_all(TokenBuf *tb, StrPool *sp, Diag *diag);

// Parser & AST (parse.c)
void *reserve_memory(size_t bytes); // memory that never moves; only the part in use takes space
void ast_init(Ast *ast, StrPool *sp, const char *filename);
void ast_free(Ast *ast);
uint32_t ast_new(Ast *ast, NodeKind kind, uint32_t line);
void ast_set_kids(Ast *ast, uint32_t parent, const uint32_t *kids, uint32_t n);
bool ast_takes_self(const Ast *ast, uint32_t fn);
uint32_t parse_program(Ast *ast, const TokenBuf *tb, Diag *diag);
bool resolve_imports(Ast *ast, uint32_t root, const char *root_src, const char *main_dir,
                     bool no_prelude, Diag *diag, uint32_t *out_lines, uint32_t *out_tokens);

// Modules and prefixes (modules.c)
Modules *modules_new(void);
void modules_free(Modules *m);
uint32_t modules_find(Modules *m, const char *path);
void modules_add_use(Modules *m, uint32_t from, uint32_t target, uint32_t prefix, uint32_t line);
void modules_set_items(Modules *m, uint32_t mod, const uint32_t *items, uint32_t n);
void modules_add_prefix(Modules *m, uint32_t sym);
bool modules_is_prefix(const Modules *m, uint32_t sym);
void modules_mark_generated(Modules *m, const char *ext_path, const char *text, uint32_t from, uint32_t to);
bool modules_resolve(Ast *ast, uint32_t root, Diag *diag);
bool derive_impls(Ast *ast, uint32_t root, Diag *diag); // derive.c
enum { IMPL_NO_BODY = 1 }; // `op` of an `impl` that the compiler completes
uint32_t sema_clone_ast_subst(Ast *ast, uint32_t nd, const uint32_t *tp, const uint32_t *ta, uint32_t nt);

// Pure-Rama Versioned, File-Scoped Compile-Time Extension & DSL Engine (ext.c)
void ext_derive_name(const char *src_path, const char *hint, char *out, size_t sz);
void ext_init(ExtRegistry *reg);
void ext_free(ExtRegistry *reg);
bool rama_sha256_hex(const uint8_t *data, size_t len, char out_hex[65]);
bool rama_resolve_use(const char *spec, const char *dir, const char *main_dir, char *out_path, size_t out_sz,
                      char *out_ver, size_t ver_sz, Diag *diag, const char *file, uint32_t line);
void rama_dirname(const char *path, char *out, size_t out_sz);
bool rama_find_std(const char *rel, const char *dir, const char *main_dir, char *out_path, size_t out_sz);
bool ext_register_from_file(ExtRegistry *reg, const char *src_path, const char *main_dir, const char *dsl_hint,
                            const char *req_version, Diag *diag, const char *file, uint32_t line);
bool ext_process_file_ast(Ast *ast, uint32_t mod, uint32_t root, const char *user_src, const char *filename, Diag *diag);
bool rama_compile_source_buffer(const char *src, uint32_t src_len, const char *filename,
                                const CompileOpts *opts, int *out_exit);

// Semantic / Ownership / Linearity / Trait / Capability / BCE Checker (sema.c)
bool sema_check_and_elaborate(Ast *ast, uint32_t root, Diag *diag);

// Built-in Dependent Proof Kernel (proof.c)
bool proof_check_program(Ast *ast, uint32_t root, ProofStats *stats, Diag *diag);

// Incremental Cache (cache.c)
typedef struct {
    CacheHeader hdr;
    CacheEntry *entries;
    uint32_t *ht;
    uint32_t ht_mask;
    uint32_t count;
    bool loaded;
} IncCache;

void cache_load(IncCache *c, const char *path);
void cache_free(IncCache *c);
const CacheEntry *cache_find(const IncCache *c, uint64_t name_hash);
bool cache_save(const char *path, const CacheHeader *hdr, const CacheEntry *entries, uint32_t count);

// Direct x86-64 Code Generator, Static ELF64 Emitter & In-Memory JIT (codegen_x64.c)
bool codegen_compile_and_emit(
    Ast *ast, uint32_t root, const CompileOpts *opts, IncCache *cache,
    CompileStats *cstats, Diag *diag, int *out_jit_exit);

// Homoiconic Code AST, Direct Binary SPIR-V 1.3 Emitter & Headless Vulkan GPU Runner (codegen_spirv.c & gpu_vk.c)
typedef enum {
    CK_INT = 0,
    CK_GID,
    CK_VAR,
    CK_LOAD,
    CK_ADD,
    CK_SUB,
    CK_MUL,
    CK_DIV,
    CK_MOD,
    CK_BITAND,
    CK_BITOR,
    CK_BITXOR,
    CK_SHL,
    CK_SHR,
    CK_LT,
    CK_EQ,
    CK_IF,
} CodeKind;

typedef struct {
    int64_t kind;
    int64_t val;  // literal value or buffer id or var index
    int64_t a;    // child Code* handle (stored as int64_t)
    int64_t b;    // child Code* handle
    int64_t c;    // child Code* handle (for CK_IF)
} CodeNode;

uint32_t *spirv_compile_kernel(const CodeNode *root, uint32_t *out_word_count);
int64_t rama_code_eval_cpu_one(const CodeNode *node, const uint32_t *in0, const uint32_t *in1,
                               uint32_t n, uint32_t gid);
void rama_cpu_dispatch(const CodeNode *node, uint32_t n, const uint32_t *in0,
                       const uint32_t *in1, uint32_t *out);
bool rama_gpu_dispatch(const CodeNode *node, uint32_t n, const uint32_t *in0,
                       const uint32_t *in1, uint32_t *out, char *dev_name_buf, size_t dev_name_sz);
const char *rama_gpu_device_name(void);
void rama_gpu_shutdown(void);

// Multi-Architecture Target Emitters: AArch64, RISC-V Embedded, WASM32, NVIDIA PTX (codegen_targets.c)
bool codegen_emit_target(Ast *ast, uint32_t root, const CompileOpts *opts, Diag *diag);

// Canonical Formatter (fmt.c)
char *rama_format_source(const char *src, uint32_t len, uint32_t *out_len);
bool rama_check_formatted(const char *src, uint32_t len, const char *filename, Diag *diag);
int rama_cmd_fmt(int argc, char **argv);

#endif // RAMA_H
