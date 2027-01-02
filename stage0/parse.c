#include "rama.h"
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

// =============================================================================
// Flat 32-Bit Indexed SoA AST Arena & Single-Pass LL(1) + Pratt Parser
// =============================================================================

void ast_init(Ast *ast, StrPool *sp, const char *filename) {
    memset(ast, 0, sizeof(*ast));
    ast->sp = sp;
    ast->filename = filename;
    ast->mods = modules_new();
    ast->cap = 1u << 26;
    ast->nodes = (Node *)reserve_memory(ast->cap * sizeof(Node));
    ast->kids_cap = 1u << 27;
    ast->kids = (uint32_t *)reserve_memory(ast->kids_cap * sizeof(uint32_t));
    // Node 0 is always ND_NONE
    ast->count = 1;
}

void ast_free(Ast *ast) {
    munmap(ast->nodes, ast->cap * sizeof(Node));
    munmap(ast->kids, ast->kids_cap * sizeof(uint32_t));
    modules_free(ast->mods);
    memset(ast, 0, sizeof(*ast));
}

uint32_t ast_new(Ast *ast, NodeKind kind, uint32_t line) {
    if (__builtin_expect(ast->count >= ast->cap, 0)) { fprintf(stderr, "error: the program is too large\n"); exit(1); }
    uint32_t id = ast->count++;
    ast->nodes[id].kind = (uint8_t)kind;
    ast->nodes[id].line = line;
    return id;
}

// Is the first parameter of this function called `self`?
bool ast_takes_self(const Ast *ast, uint32_t fn) {
    return ast->nodes[fn].kids_len > 0 && strcmp(strpool_get(ast->sp, ast->nodes[ast->kids[ast->nodes[fn].kids_off]].sym), "self") == 0;
}

void ast_set_kids(Ast *ast, uint32_t parent, const uint32_t *kids, uint32_t n) {
    if (n == 0) {
        ast->nodes[parent].kids_off = 0;
        ast->nodes[parent].kids_len = 0;
        return;
    }
    if (ast->kids_count + n > ast->kids_cap) { fprintf(stderr, "error: the program is too large\n"); exit(1); }
    uint32_t off = ast->kids_count;
    memcpy(ast->kids + off, kids, n * sizeof(uint32_t));
    ast->kids_count += n;
    ast->nodes[parent].kids_off = off;
    ast->nodes[parent].kids_len = n;
}

typedef struct {
    Ast *ast;
    const TokenBuf *tb;
    Diag *diag;
    uint32_t cur;
    uint32_t no_struct_lit; // 0, or 1 + the first token after `if`, `match`, or `with`: a `{` there starts the block
    uint8_t pending_gt;
} Parser;

static inline TokKind peek(const Parser *p) { return (TokKind)p->tb->kind[p->cur]; }
static inline TokKind peek2(const Parser *p) {
    return (p->cur + 1 < p->tb->count) ? (TokKind)p->tb->kind[p->cur + 1] : TOK_EOF;
}
static inline TokKind peek3(const Parser *p) {
    return (p->cur + 2 < p->tb->count) ? (TokKind)p->tb->kind[p->cur + 2] : TOK_EOF;
}
static inline uint32_t cur_line(const Parser *p) { return p->tb->line[p->cur]; }
static inline uint32_t cur_sym(const Parser *p) { return p->tb->sym[p->cur]; }
static inline int64_t cur_ival(const Parser *p) { return p->tb->ival[p->cur]; }

// Is the parser inside of brackets that were opened after `if`, `match`, or `with`?
static bool in_brackets(const Parser *p) {
    int depth = 0;
    for (uint32_t i = p->no_struct_lit - 1; i < p->cur; i++) {
        TokKind k = (TokKind)p->tb->kind[i];
        if (k == TOK_LPAREN || k == TOK_LBRACKET || k == TOK_LBRACE) depth++;
        else if (k == TOK_RPAREN || k == TOK_RBRACKET || k == TOK_RBRACE) depth--;
    }
    return depth > 0;
}

static inline bool is_with_clause(const Parser *p) {
    if (peek(p) != TOK_IDENT) return false;
    if (strcmp(strpool_get(p->ast->sp, cur_sym(p)), "with") != 0) return false;
    if (p->cur + 1 >= p->tb->count || p->tb->line[p->cur + 1] != cur_line(p)) return false;
    TokKind k2 = peek2(p);
    if (k2 == TOK_LBRACE) return true;
    uint32_t at = p->cur + (peek3(p) == TOK_DOT ? 4 : 2); // `with Clock = ...` or `with m.Clock = ...`
    return k2 == TOK_IDENT && at < p->tb->count && p->tb->line[at] == cur_line(p) && p->tb->kind[at] == TOK_ASSIGN;
}

static bool is_with_resource(const Parser *p) {
    if (peek(p) != TOK_IDENT) return false;
    if (strcmp(strpool_get(p->ast->sp, cur_sym(p)), "with") != 0) return false;
    uint32_t ln = cur_line(p);
    if (peek2(p) == TOK_IDENT && p->tb->line[p->cur + 1] == ln) return true; // no other statement has a name after a name
    int depth = 0;
    for (uint32_t j = p->cur + 1; j < p->tb->count && p->tb->line[j] == ln; j++) {
        TokKind tk = (TokKind)p->tb->kind[j];
        if (tk == TOK_LPAREN || tk == TOK_LBRACKET) { depth++; continue; }
        if (tk == TOK_RPAREN || tk == TOK_RBRACKET) { if (depth > 0) depth--; continue; }
        if (depth == 0 && tk == TOK_LBRACE) return false;
        if (depth == 0 && tk == TOK_AS &&
            j + 1 < p->tb->count && p->tb->line[j + 1] == ln &&
            (TokKind)p->tb->kind[j + 1] == TOK_IDENT) {
            return true;
        }
    }
    return false;
}

static inline void advance(Parser *p) {
    if (p->cur + 1 < p->tb->count) p->cur++;
}

static inline bool match_tok(Parser *p, TokKind k) {
    if (peek(p) == k) {
        advance(p);
        return true;
    }
    return false;
}

static bool expect(Parser *p, TokKind k, const char *what) {
    if (peek(p) == k) {
        advance(p);
        return true;
    }
    char msg[128];
    snprintf(msg, sizeof(msg), "expected %s", what);
    diag_error(p->diag, p->tb->filename, cur_line(p), "parse_expected", msg);
    return false;
}

static void skip_semis(Parser *p) {
    while (peek(p) == TOK_SEMI) advance(p);
}

// The text `prefix.name`, which modules.c resolves
static uint32_t prefixed_sym(Parser *p, uint32_t prefix, uint32_t name) {
    char buf[512];
    snprintf(buf, sizeof(buf), "%s.%s", strpool_get(p->ast->sp, prefix), strpool_get(p->ast->sp, name));
    p->ast->mods->prefixed = true;
    return strpool_intern_cstr(p->ast->sp, buf);
}

// The name of a type after its first word `sym`: `Page` or `web.Page`
static uint32_t parse_dotted(Parser *p, uint32_t sym) {
    if (peek(p) != TOK_DOT || peek2(p) != TOK_IDENT) return sym;
    advance(p);
    sym = prefixed_sym(p, sym, cur_sym(p));
    advance(p);
    return sym;
}

// Is the parameter type at the parser just `T` or `m.T`?
static bool at_plain_type(const Parser *p) {
    uint32_t at = p->cur + (peek2(p) == TOK_DOT && peek3(p) == TOK_IDENT ? 3 : 1);
    return at < p->tb->count && (p->tb->kind[at] == TOK_COMMA || p->tb->kind[at] == TOK_RPAREN);
}

// Parse a type name (including simple generics like Vec<i64> or [i64], flattened to primary sym)
static uint32_t parse_type_name(Parser *p);

static uint32_t parse_one_type(Parser *p) {
    if (match_tok(p, TOK_LPAREN)) {
        if (match_tok(p, TOK_RPAREN)) return strpool_intern_cstr(p->ast->sp, "unit");
        char tbuf[1024];
        size_t pos = (size_t)snprintf(tbuf, sizeof(tbuf), "Tuple<");
        int cnt = 0;
        bool overflow = false;
        while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
            uint32_t arg = parse_type_name(p);
            const char *as = strpool_get(p->ast->sp, arg);
            if (cnt > 0) {
                if (pos + 1 < sizeof(tbuf)) tbuf[pos++] = ',';
                else overflow = true;
            }
            size_t al = strlen(as);
            if (pos + al + 2 < sizeof(tbuf)) { memcpy(tbuf + pos, as, al); pos += al; }
            else overflow = true;
            cnt++;
            if (!match_tok(p, TOK_COMMA)) break;
        }
        expect(p, TOK_RPAREN, "')' in tuple type");
        if (overflow || pos + 2 >= sizeof(tbuf)) {
            diag_error(p->diag, p->tb->filename, cur_line(p), "parse_type_too_long",
                       "tuple type name exceeds 1024-byte limit");
            return strpool_intern_cstr(p->ast->sp, "");
        }
        tbuf[pos++] = '>';
        tbuf[pos] = '\0';
        return strpool_intern_cstr(p->ast->sp, tbuf);
    }
    if (match_tok(p, TOK_LBRACKET)) {
        uint32_t inner = parse_type_name(p);
        match_tok(p, TOK_RBRACKET);
        return inner;
    }
    uint32_t sym = 0;
    if (peek(p) == TOK_IDENT) {
        sym = cur_sym(p);
        advance(p);
    } else if (peek(p) == TOK_EQ_KW) {
        sym = strpool_intern_cstr(p->ast->sp, "Eq");
        advance(p);
    } else if (peek(p) == TOK_AND_KW) {
        sym = strpool_intern_cstr(p->ast->sp, "And");
        advance(p);
    } else if (peek(p) == TOK_OR_KW) {
        sym = strpool_intern_cstr(p->ast->sp, "Or");
        advance(p);
    } else if (peek(p) == TOK_NOT_KW) {
        sym = strpool_intern_cstr(p->ast->sp, "Not");
        advance(p);
    } else {
        sym = strpool_intern_cstr(p->ast->sp, "i64");
        advance(p);
    }
    sym = parse_dotted(p, sym);
    // Optional generic args <T, U, ...> preserved in canonical type name (e.g. "Vec<str>")
    if (match_tok(p, TOK_LT)) {
        char tbuf[1024];
        size_t pos = (size_t)snprintf(tbuf, sizeof(tbuf), "%s<", strpool_get(p->ast->sp, sym));
        int cnt = 0;
        bool overflow = (pos >= sizeof(tbuf));
        while (!p->pending_gt && peek(p) != TOK_GT && peek(p) != TOK_SHR && peek(p) != TOK_EOF) {
            uint32_t arg = parse_type_name(p);
            const char *as = strpool_get(p->ast->sp, arg);
            if (cnt > 0) {
                if (pos + 1 < sizeof(tbuf)) tbuf[pos++] = ',';
                else overflow = true;
            }
            size_t al = strlen(as);
            if (pos + al + 2 < sizeof(tbuf)) { memcpy(tbuf + pos, as, al); pos += al; }
            else overflow = true;
            cnt++;
            if (p->pending_gt || !match_tok(p, TOK_COMMA)) break;
        }
        if (p->pending_gt) {
            p->pending_gt--;
        } else if (peek(p) == TOK_SHR) {
            advance(p);
            p->pending_gt++;
        } else {
            match_tok(p, TOK_GT);
        }
        if (overflow || pos + 2 >= sizeof(tbuf)) {
            diag_error(p->diag, p->tb->filename, cur_line(p), "parse_type_too_long",
                       "generic type name exceeds 1024-byte limit");
            return strpool_intern_cstr(p->ast->sp, "");
        }
        tbuf[pos++] = '>';
        tbuf[pos] = '\0';
        sym = strpool_intern_cstr(p->ast->sp, tbuf);
    }
    return sym;
}

// A type, or several of them as in `str | IoError`. Where a `|` after the type means something else, use `parse_one_type`.
static uint32_t parse_type_name(Parser *p) {
    uint32_t ty = parse_one_type(p);
    while (!p->pending_gt && match_tok(p, TOK_PIPE)) {
        uint32_t next = parse_one_type(p);
        const char *x = strpool_get(p->ast->sp, ty), *y = strpool_get(p->ast->sp, next);
        size_t cap = strlen(x) + strlen(y) + 4;
        char *buf = (char *)malloc(cap);
        snprintf(buf, cap, "%s | %s", x, y);
        ty = strpool_intern_cstr(p->ast->sp, buf);
        free(buf);
    }
    return ty;
}

static uint32_t parse_expr(Parser *p, int min_prec);
static uint32_t parse_block(Parser *p);
static uint32_t parse_stmt(Parser *p);
static uint32_t parse_prop(Parser *p);

#define MAX_LIST 256

// Adds a parameter or a passed value to a list with room for MAX_LIST nodes.
static void list_add(Parser *p, uint32_t *list, uint32_t *n, uint32_t node) {
    if (*n < MAX_LIST) list[(*n)++] = node;
    else diag_error(p->diag, p->tb->filename, cur_line(p), "too_many", "more than 256 parameters or values");
}

static uint32_t parse_ident_sym(Parser *p) {
    if (peek(p) == TOK_IDENT) {
        uint32_t s = cur_sym(p);
        advance(p);
        return s;
    }
    diag_error(p->diag, p->tb->filename, cur_line(p), "parse_ident", "expected identifier");
    if (peek(p) != TOK_EOF) advance(p);
    return 0;
}

// Parse proposition / proof type:
//   Eq(a, b) | And(A, B) | Or(A, B) | Not(A) | a <= b | a < b | P -> Q | (x: T) -> P | Ident
static uint32_t parse_prop_atom(Parser *p) {
    uint32_t line = cur_line(p);
    if (match_tok(p, TOK_EQ_KW)) {
        expect(p, TOK_LPAREN, "'(' after Eq");
        uint32_t a = parse_expr(p, 0);
        expect(p, TOK_COMMA, "',' in Eq");
        uint32_t b = parse_expr(p, 0);
        expect(p, TOK_RPAREN, "')' after Eq");
        uint32_t nd = ast_new(p->ast, ND_P_EQ, line);
        p->ast->nodes[nd].a = a;
        p->ast->nodes[nd].b = b;
        return nd;
    }
    if (match_tok(p, TOK_AND_KW)) {
        expect(p, TOK_LPAREN, "'(' after And");
        uint32_t a = parse_prop(p);
        expect(p, TOK_COMMA, "',' in And");
        uint32_t b = parse_prop(p);
        expect(p, TOK_RPAREN, "')' after And");
        uint32_t nd = ast_new(p->ast, ND_P_AND, line);
        p->ast->nodes[nd].a = a;
        p->ast->nodes[nd].b = b;
        return nd;
    }
    if (match_tok(p, TOK_OR_KW)) {
        expect(p, TOK_LPAREN, "'(' after Or");
        uint32_t a = parse_prop(p);
        expect(p, TOK_COMMA, "',' in Or");
        uint32_t b = parse_prop(p);
        expect(p, TOK_RPAREN, "')' after Or");
        uint32_t nd = ast_new(p->ast, ND_P_OR, line);
        p->ast->nodes[nd].a = a;
        p->ast->nodes[nd].b = b;
        return nd;
    }
    if (match_tok(p, TOK_NOT_KW)) {
        expect(p, TOK_LPAREN, "'(' after Not");
        uint32_t a = parse_prop(p);
        expect(p, TOK_RPAREN, "')' after Not");
        uint32_t nd = ast_new(p->ast, ND_P_NOT, line);
        p->ast->nodes[nd].a = a;
        return nd;
    }
    if (peek(p) == TOK_IDENT && strcmp(strpool_get(p->ast->sp, cur_sym(p)), "Exists") == 0 && peek2(p) == TOK_LPAREN) {
        advance(p); // Exists
        advance(p); // (
        uint32_t var = parse_ident_sym(p);
        expect(p, TOK_COLON, "':' in Exists");
        uint32_t ty = parse_type_name(p);
        expect(p, TOK_COMMA, "',' in Exists");
        uint32_t body = parse_prop(p);
        expect(p, TOK_RPAREN, "')' after Exists");
        uint32_t nd = ast_new(p->ast, ND_P_FORALL, line);
        p->ast->nodes[nd].op = 1; // 1 = Exists, 0 = Forall
        p->ast->nodes[nd].sym = var;
        p->ast->nodes[nd].sym2 = ty;
        p->ast->nodes[nd].a = body;
        return nd;
    }
    if (peek(p) == TOK_LPAREN) {
        // Check for dependent forall `(x: T) -> P` vs parenthesized prop `(P)` vs parenthesized expr LHS `(x & 7) < 8`
        if (peek2(p) == TOK_IDENT && p->cur + 2 < p->tb->count && p->tb->kind[p->cur + 2] == TOK_COLON) {
            advance(p); // (
            uint32_t var = parse_ident_sym(p);
            expect(p, TOK_COLON, "':'");
            uint32_t ty = parse_type_name(p);
            expect(p, TOK_RPAREN, "')'");
            expect(p, TOK_ARROW, "'->'");
            uint32_t body = parse_prop(p);
            uint32_t nd = ast_new(p->ast, ND_P_FORALL, line);
            p->ast->nodes[nd].sym = var;
            p->ast->nodes[nd].sym2 = ty;
            p->ast->nodes[nd].a = body;
            return nd;
        }
        // Scan to matching ')' to see if followed by an arithmetic/bitwise/comparison binary op
        uint32_t scan = p->cur + 1;
        int depth = 1;
        while (scan < p->tb->count && depth > 0) {
            TokKind sk = p->tb->kind[scan];
            if (sk == TOK_LPAREN) depth++;
            else if (sk == TOK_RPAREN) depth--;
            scan++;
        }
        bool is_expr_lhs = false;
        if (depth == 0 && scan < p->tb->count) {
            TokKind ak = p->tb->kind[scan];
            if (ak == TOK_PLUS || ak == TOK_MINUS || ak == TOK_STAR || ak == TOK_SLASH || ak == TOK_PERCENT ||
                ak == TOK_AMP || ak == TOK_PIPE || ak == TOK_CARET || ak == TOK_SHL || ak == TOK_SHR ||
                ak == TOK_LT || ak == TOK_LE || ak == TOK_GT || ak == TOK_GE || ak == TOK_EQEQ) {
                is_expr_lhs = true;
            }
        }
        if (!is_expr_lhs) {
            advance(p); // (
            uint32_t inner = parse_prop(p);
            expect(p, TOK_RPAREN, "')'");
            return inner;
        }
    }
    // Comparison expression or predicate call (e.g. x <= y, a + 1 < b, HasType(g, e, t))
    uint32_t e = parse_expr(p, 0);
    if (p->ast->nodes[e].kind == ND_BINOP &&
        (p->ast->nodes[e].op == TOK_LE || p->ast->nodes[e].op == TOK_LT ||
         p->ast->nodes[e].op == TOK_GE || p->ast->nodes[e].op == TOK_GT ||
         p->ast->nodes[e].op == TOK_EQEQ)) {
        if (p->ast->nodes[e].op == TOK_EQEQ) {
            uint32_t nd = ast_new(p->ast, ND_P_EQ, line);
            p->ast->nodes[nd].a = p->ast->nodes[e].a;
            p->ast->nodes[nd].b = p->ast->nodes[e].b;
            return nd;
        }
        if (p->ast->nodes[e].op == TOK_LE || p->ast->nodes[e].op == TOK_GE) {
            uint32_t nd = ast_new(p->ast, ND_P_LE, line);
            p->ast->nodes[nd].a = (p->ast->nodes[e].op == TOK_LE) ? p->ast->nodes[e].a : p->ast->nodes[e].b;
            p->ast->nodes[nd].b = (p->ast->nodes[e].op == TOK_LE) ? p->ast->nodes[e].b : p->ast->nodes[e].a;
            return nd;
        }
        uint32_t nd = ast_new(p->ast, ND_P_LT, line);
        p->ast->nodes[nd].a = (p->ast->nodes[e].op == TOK_LT) ? p->ast->nodes[e].a : p->ast->nodes[e].b;
        p->ast->nodes[nd].b = (p->ast->nodes[e].op == TOK_LT) ? p->ast->nodes[e].b : p->ast->nodes[e].a;
        return nd;
    }
    return e;
}

static uint32_t parse_prop(Parser *p) {
    uint32_t line = cur_line(p);
    uint32_t lhs = parse_prop_atom(p);
    if (match_tok(p, TOK_ARROW)) {
        uint32_t rhs = parse_prop(p);
        uint32_t nd = ast_new(p->ast, ND_P_IMPLIES, line);
        p->ast->nodes[nd].a = lhs;
        p->ast->nodes[nd].b = rhs;
        return nd;
    }
    return lhs;
}

static int binop_prec(TokKind k) {
    switch (k) {
    case TOK_PIPE_GT: return 1;
    case TOK_OROR:    return 2;
    case TOK_ANDAND:  return 3;
    case TOK_PIPE:    return 4;
    case TOK_CARET:   return 5;
    case TOK_AMP:     return 6;
    case TOK_EQEQ:
    case TOK_NEQ:
    case TOK_IS_A:
    case TOK_IS_NOT_A:     return 7;
    case TOK_LT:
    case TOK_LE:
    case TOK_GT:
    case TOK_GE:      return 8;
    case TOK_SHL:
    case TOK_SHR:     return 9;
    case TOK_PLUS:
    case TOK_MINUS:
    case TOK_DOT_PLUS:
    case TOK_DOT_MINUS: return 10;
    case TOK_STAR:
    case TOK_SLASH:
    case TOK_PERCENT:
    case TOK_DOT_STAR:
    case TOK_DOT_SLASH: return 11;
    default:          return -1;
    }
}

// Does a pattern such as `str as line`, `Vec<u8>`, or `()` start here?
static bool at_type_pat(Parser *p) {
    if (peek(p) == TOK_LPAREN) return true;
    if (peek(p) != TOK_IDENT) return false;
    const uint8_t *k = p->tb->kind;
    uint32_t j = p->cur + 1;
    while (k[j] == TOK_DOT && k[j + 1] == TOK_IDENT) j += 2;
    return k[j] == TOK_LT || k[j] == TOK_AS;
}

static void parse_match_pat(Parser *p, uint32_t arm, uint32_t *binds, uint32_t *n_binds) {
    if (at_type_pat(p)) {
        uint32_t ty = parse_one_type(p);
        p->ast->nodes[arm].op = ARM_TYPE;
        p->ast->nodes[arm].sym = ty;
        if (match_tok(p, TOK_AS)) {
            uint32_t bnd = ast_new(p->ast, ND_IDENT, cur_line(p));
            p->ast->nodes[bnd].sym = parse_ident_sym(p);
            binds[(*n_binds)++] = bnd;
        }
        return;
    }
    if (peek(p) == TOK_INT || peek(p) == TOK_MINUS) {
        int64_t sign = 1;
        if (match_tok(p, TOK_MINUS)) sign = -1;
        p->ast->nodes[arm].op = 1; // int pattern
        p->ast->nodes[arm].ival = sign * cur_ival(p);
        expect(p, TOK_INT, "integer pattern");
    } else if (peek(p) == TOK_TRUE || peek(p) == TOK_FALSE) {
        p->ast->nodes[arm].op = 1;
        p->ast->nodes[arm].flags |= ARM_FLAG_BOOL;
        p->ast->nodes[arm].ival = (peek(p) == TOK_TRUE) ? 1 : 0;
        advance(p);
    } else if (peek(p) == TOK_STR) {
        p->ast->nodes[arm].op = 2; // string pattern
        p->ast->nodes[arm].sym = cur_sym(p);
        advance(p);
    } else {
        uint32_t pat_sym = parse_ident_sym(p);
        // Optional Enum.Variant
        if (match_tok(p, TOK_DOT)) {
            p->ast->nodes[arm].sym2 = pat_sym;
            pat_sym = parse_ident_sym(p);
            if (match_tok(p, TOK_DOT)) { // `web.Color.Red`
                uint32_t ty = prefixed_sym(p, p->ast->nodes[arm].sym2, pat_sym);
                p->ast->nodes[arm].sym2 = ty;
                pat_sym = parse_ident_sym(p);
            }
        }
        p->ast->nodes[arm].sym = pat_sym;
        if (match_tok(p, TOK_LPAREN)) {
            while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                uint32_t bnd = ast_new(p->ast, ND_IDENT, cur_line(p));
                p->ast->nodes[bnd].sym = parse_ident_sym(p);
                if (*n_binds < 24) {
                    binds[(*n_binds)++] = bnd;
                } else {
                    diag_error(p->diag, p->ast->filename, cur_line(p), "invalid_pattern",
                               "match pattern supports at most 24 bindings");
                }
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RPAREN, "')' in match pattern");
        }
    }
}

static uint32_t wrap_single_stmt(Parser *p, uint32_t stmt, uint32_t line) {
    uint32_t blk = ast_new(p->ast, ND_BLOCK, line);
    ast_set_kids(p->ast, blk, &stmt, 1);
    return blk;
}

static uint32_t parse_match_arm_body(Parser *p) {
    uint32_t line = cur_line(p);
    TokKind k = peek(p);
    if (k == TOK_LBRACE) return parse_block(p);
    if (k == TOK_BREAK) {
        advance(p);
        return wrap_single_stmt(p, ast_new(p->ast, ND_BREAK, line), line);
    }
    if (k == TOK_CONTINUE) {
        advance(p);
        return wrap_single_stmt(p, ast_new(p->ast, ND_CONTINUE, line), line);
    }
    if (k == TOK_RETURN) {
        advance(p);
        uint32_t nd = ast_new(p->ast, ND_RETURN, line);
        if (cur_line(p) == line && peek(p) != TOK_RBRACE && peek(p) != TOK_SEMI &&
            peek(p) != TOK_COMMA && peek(p) != TOK_EOF) {
            uint32_t rv = parse_expr(p, 0);
            p->ast->nodes[nd].a = rv;
        }
        return wrap_single_stmt(p, nd, line);
    }
    uint32_t e = parse_expr(p, 0);
    if (peek(p) == TOK_ASSIGN || peek(p) == TOK_PLUS_EQ || peek(p) == TOK_MINUS_EQ) {
        TokKind aop = peek(p);
        advance(p);
        uint32_t rhs = parse_expr(p, 0);
        uint32_t nd = ast_new(p->ast, ND_ASSIGN, line);
        p->ast->nodes[nd].op = (uint8_t)aop;
        p->ast->nodes[nd].a = e;
        p->ast->nodes[nd].b = rhs;
        return wrap_single_stmt(p, nd, line);
    }
    return e;
}

static bool is_type_name(const Parser *p, uint32_t sym) {
    char c = strpool_get(p->ast->sp, sym)[0];
    return c >= 'A' && c <= 'Z';
}

// Is the parser at the fields of `Name { field: value, short }`?
static bool at_struct_lit(const Parser *p, uint32_t sym) {
    return is_type_name(p, sym) && peek(p) == TOK_LBRACE && (!p->no_struct_lit || in_brackets(p)) &&
           (peek2(p) == TOK_RBRACE || (peek2(p) == TOK_IDENT && (peek3(p) == TOK_COLON || peek3(p) == TOK_COMMA || peek3(p) == TOK_RBRACE)));
}

static uint32_t parse_struct_lit(Parser *p, uint32_t sym, uint32_t line) {
    advance(p); // {
    uint32_t flds[128];
    uint32_t nf = 0;
    while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
        uint32_t fline = cur_line(p);
        uint32_t fsym = parse_ident_sym(p);
        uint32_t fval;
        if (peek(p) == TOK_COMMA || peek(p) == TOK_RBRACE) { // `x` is short for `x: x`
            fval = ast_new(p->ast, ND_IDENT, fline);
            p->ast->nodes[fval].sym = fsym;
        } else {
            expect(p, TOK_COLON, "':' in struct literal");
            fval = parse_expr(p, 0);
        }
        uint32_t fn = ast_new(p->ast, ND_FIELD, fline);
        p->ast->nodes[fn].sym = fsym;
        p->ast->nodes[fn].a = fval;
        if (nf < 128) flds[nf++] = fn;
        if (!match_tok(p, TOK_COMMA)) break;
    }
    expect(p, TOK_RBRACE, "'}' after struct literal");
    uint32_t nd = ast_new(p->ast, ND_STRUCT_LIT, line);
    p->ast->nodes[nd].sym = sym;
    ast_set_kids(p->ast, nd, flds, nf);
    return nd;
}

// `name! { body }`; `prefix` is the `m` of `m.name! { body }`, or 0.
static uint32_t parse_dsl_block(Parser *p, uint32_t prefix, uint32_t line) {
    uint32_t dsl_name = cur_sym(p);
    advance(p);
    uint32_t body_sym = 0;
    if (peek(p) == TOK_STR) {
        body_sym = cur_sym(p);
        advance(p);
    }
    uint32_t nd = ast_new(p->ast, ND_DSL_BLOCK, line);
    p->ast->nodes[nd].sym = dsl_name;
    p->ast->nodes[nd].sym2 = body_sym;
    p->ast->nodes[nd].op = 1; // expression-position DSL block
    p->ast->nodes[nd].ival = prefix;
    return nd;
}

static uint32_t parse_primary(Parser *p) {
    uint32_t line = cur_line(p);
    TokKind k = peek(p);

    if (k == TOK_INT) {
        uint32_t nd = ast_new(p->ast, ND_INT, line);
        p->ast->nodes[nd].ival = cur_ival(p);
        advance(p);
        return nd;
    }
    if (k == TOK_FLOAT) {
        uint32_t nd = ast_new(p->ast, ND_FLOAT, line);
        p->ast->nodes[nd].ival = cur_ival(p);
        advance(p);
        return nd;
    }
    if (k == TOK_TRUE || k == TOK_FALSE) {
        uint32_t nd = ast_new(p->ast, ND_BOOL, line);
        p->ast->nodes[nd].ival = (k == TOK_TRUE) ? 1 : 0;
        advance(p);
        return nd;
    }
    if (k == TOK_STR) {
        uint32_t nd = ast_new(p->ast, ND_STR, line);
        p->ast->nodes[nd].sym = cur_sym(p);
        p->ast->nodes[nd].ival = cur_ival(p);
        advance(p);
        return nd;
    }
    if (k == TOK_FSTR) {
        uint32_t fsym = cur_sym(p);
        advance(p);
        uint32_t tlen = strpool_len(p->ast->sp, fsym);
        // Copy template string out of StrPool so subsequent strpool_intern calls never dangle `ts`
        char *ts = (char *)malloc(tlen + 1);
        memcpy(ts, strpool_get(p->ast->sp, fsym), tlen);
        ts[tlen] = '\0';
        char *lbuf = (char *)malloc(tlen + 1);
        uint32_t parts[64];
        uint32_t np = 0;
        uint32_t i = 0;
        while (i < tlen && np < 64) {
            uint32_t ll = 0;
            while (i < tlen) {
                if (ts[i] == '{' && i + 1 < tlen && ts[i + 1] == '{') {
                    lbuf[ll++] = '{';
                    i += 2;
                } else if (ts[i] == '}' && i + 1 < tlen && ts[i + 1] == '}') {
                    lbuf[ll++] = '}';
                    i += 2;
                } else if (ts[i] == '{') {
                    break;
                } else {
                    lbuf[ll++] = ts[i];
                    i++;
                }
            }
            if (ll > 0) {
                uint32_t sn = ast_new(p->ast, ND_STR, line);
                p->ast->nodes[sn].sym = strpool_intern(p->ast->sp, lbuf, ll);
                p->ast->nodes[sn].ival = (int64_t)ll;
                parts[np++] = sn;
            }
            if (i < tlen && ts[i] == '{') {
                i++;
                uint32_t estart = i;
                int dep = 1;
                while (i < tlen && dep > 0) {
                    if (ts[i] == '"') {
                        i++;
                        while (i < tlen && ts[i] != '"') {
                            if (ts[i] == '\\' && i + 1 < tlen) i++;
                            i++;
                        }
                        if (i < tlen) i++;
                        continue;
                    }
                    if (ts[i] == '{') dep++;
                    else if (ts[i] == '}') { dep--; if (dep == 0) break; }
                    i++;
                }
                uint32_t elen = i - estart;
                if (i < tlen && ts[i] == '}') i++;
                if (elen > 0 && np < 64) {
                    TokenBuf etb;
                    lex_init(&etb, ts + estart, elen, p->tb->filename);
                    lex_all(&etb, p->ast->sp, p->diag);
                    for (uint32_t t = 0; t < etb.count; t++) etb.line[t] += line - 1;
                    Parser ep = { .ast = p->ast, .tb = &etb, .diag = p->diag, .cur = 0 };
                    uint32_t ex = parse_expr(&ep, 0);
                    lex_free(&etb);
                    parts[np++] = ex;
                }
            }
        }
        free(lbuf);
        free(ts);
        if (np == 0) {
            uint32_t sn = ast_new(p->ast, ND_STR, line);
            p->ast->nodes[sn].sym = strpool_intern(p->ast->sp, "", 0);
            return sn;
        }
        uint32_t fnd = ast_new(p->ast, ND_FSTR, line);
        ast_set_kids(p->ast, fnd, parts, np);
        return fnd;
    }
    if (k == TOK_DSL_BLOCK) return parse_dsl_block(p, 0, line);
    // Proof term primitives
    if (k == TOK_REFL) { advance(p); return ast_new(p->ast, ND_P_REFL, line); }
    if (k == TOK_OMEGA) { advance(p); return ast_new(p->ast, ND_P_OMEGA, line); }
    if (k == TOK_DECIDE) { advance(p); return ast_new(p->ast, ND_P_DECIDE, line); }
    if (k == TOK_SORRY) { advance(p); return ast_new(p->ast, ND_P_SORRY, line); }
    if (k == TOK_SYM || k == TOK_ABSURD) {
        NodeKind nk = (k == TOK_SYM) ? ND_P_SYM : ND_P_ABSURD;
        advance(p);
        expect(p, TOK_LPAREN, "'('");
        uint32_t a = parse_expr(p, 0);
        expect(p, TOK_RPAREN, "')'");
        uint32_t nd = ast_new(p->ast, nk, line);
        p->ast->nodes[nd].a = a;
        return nd;
    }
    if (k == TOK_TRANS || k == TOK_CONG || k == TOK_RW || k == TOK_RW_REV) {
        NodeKind nk = (k == TOK_TRANS) ? ND_P_TRANS :
                      (k == TOK_CONG)  ? ND_P_CONG :
                      (k == TOK_RW)    ? ND_P_RW : ND_P_RW_REV;
        advance(p);
        expect(p, TOK_LPAREN, "'('");
        uint32_t a = parse_expr(p, 0);
        expect(p, TOK_COMMA, "','");
        uint32_t b = parse_expr(p, 0);
        expect(p, TOK_RPAREN, "')'");
        uint32_t nd = ast_new(p->ast, nk, line);
        p->ast->nodes[nd].a = a;
        p->ast->nodes[nd].b = b;
        return nd;
    }
    // Compiler intrinsic call: #alloc(n), #ds_alloc(n), #load8(p, i), #syscall3(...)
    if (k == TOK_AT && peek2(p) == TOK_IDENT) {
        char msg[160];
        snprintf(msg, sizeof(msg), "raw primitives are written '#%s(..)'; '@' only labels declarations",
                 strpool_get(p->ast->sp, p->tb->sym[p->cur + 1]));
        diag_error(p->diag, p->tb->filename, line, "at_primitive", msg);
    }
    if (k == TOK_AT || k == TOK_HASH) {
        advance(p);
        uint32_t name = parse_ident_sym(p);
        // `same` is a name that programs use, so this primitive keeps its `#`
        if (name == strpool_intern_cstr(p->ast->sp, "same")) name = strpool_intern_cstr(p->ast->sp, "#same");
        expect(p, TOK_LPAREN, "'(' after '#primitive'");
        uint32_t args[MAX_LIST];
        uint32_t nargs = 0;
        while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
            list_add(p, args, &nargs, parse_expr(p, 0));
            if (!match_tok(p, TOK_COMMA)) break;
        }
        expect(p, TOK_RPAREN, "')' after intrinsic arguments");
        uint32_t nd = ast_new(p->ast, ND_CALL, line);
        p->ast->nodes[nd].sym = name;
        p->ast->nodes[nd].op = 0;
        p->ast->nodes[nd].flags = CALL_FLAG_INTRINSIC;
        ast_set_kids(p->ast, nd, args, nargs);
        return nd;
    }
    // Homoiconic quotation: '(expr) or 'ident
    if (k == TOK_QUOTE) {
        advance(p);
        uint32_t inner = 0;
        if (match_tok(p, TOK_LPAREN)) {
            inner = parse_expr(p, 0);
            expect(p, TOK_RPAREN, "')' after quote");
        } else {
            inner = parse_primary(p);
        }
        uint32_t nd = ast_new(p->ast, ND_QUOTE, line);
        p->ast->nodes[nd].a = inner;
        return nd;
    }
    // Homoiconic splice: ~expr
    if (k == TOK_TILDE) {
        advance(p);
        uint32_t inner = parse_primary(p);
        uint32_t nd = ast_new(p->ast, ND_SPLICE, line);
        p->ast->nodes[nd].a = inner;
        return nd;
    }
    // Move ownership transfer: move x
    if (k == TOK_MOVE) {
        advance(p);
        uint32_t inner = parse_primary(p);
        uint32_t nd = ast_new(p->ast, ND_MOVE, line);
        p->ast->nodes[nd].a = inner;
        return nd;
    }
    // Mut argument marker at call site: mut x
    if (k == TOK_MUT) {
        advance(p);
        uint32_t inner = parse_primary(p);
        p->ast->nodes[inner].flags |= EXPR_FLAG_MUT_ARG;
        return inner;
    }
    // Unary operators
    if (k == TOK_MINUS || k == TOK_BANG) {
        advance(p);
        uint32_t rhs = parse_expr(p, 12);
        uint32_t nd = ast_new(p->ast, ND_UNOP, line);
        p->ast->nodes[nd].op = (uint8_t)k;
        p->ast->nodes[nd].a = rhs;
        return nd;
    }
    // Parenthesized expression
    if (k == TOK_LPAREN) {
        advance(p);
        if (match_tok(p, TOK_RPAREN)) {
            uint32_t nd = ast_new(p->ast, ND_INT, line);
            p->ast->nodes[nd].ival = 0;
            return nd;
        }
        uint32_t e = parse_expr(p, 0);
        if (match_tok(p, TOK_COMMA)) {
            uint32_t els[16];
            uint32_t ne = 0;
            els[ne++] = e;
            while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                uint32_t nx = parse_expr(p, 0);
                if (ne < 16) els[ne++] = nx;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RPAREN, "')' after tuple literal");
            uint32_t nd = ast_new(p->ast, ND_TUPLE_LIT, line);
            ast_set_kids(p->ast, nd, els, ne);
            return nd;
        }
        if (match_tok(p, TOK_DOTDOT)) {
            uint32_t hi = parse_expr(p, 0);
            uint32_t nd = ast_new(p->ast, ND_RANGE, line);
            p->ast->nodes[nd].a = e;
            p->ast->nodes[nd].b = hi;
            e = nd;
        }
        expect(p, TOK_RPAREN, "')'");
        return e;
    }
    // Lambda expression: `|x| expr`, `|a: T, b: U| expr`, `|x| { ... }`, `|| expr`
    if (k == TOK_PIPE || k == TOK_OROR) {
        uint32_t params[16];
        uint32_t np = 0;
        if (k == TOK_OROR) {
            advance(p);
        } else {
            advance(p); // '|'
            while (peek(p) != TOK_PIPE && peek(p) != TOK_EOF) {
                uint32_t pline = cur_line(p);
                uint32_t pn = parse_ident_sym(p);
                uint32_t pnd = ast_new(p->ast, ND_PARAM, pline);
                p->ast->nodes[pnd].sym = pn;
                if (match_tok(p, TOK_COLON)) p->ast->nodes[pnd].sym2 = parse_one_type(p);
                if (np < 16) params[np++] = pnd;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_PIPE, "'|' closing lambda parameters");
        }
        uint32_t body = (peek(p) == TOK_LBRACE) ? parse_block(p) : parse_expr(p, 0);
        uint32_t nd = ast_new(p->ast, ND_LAMBDA, line);
        p->ast->nodes[nd].a = body;
        ast_set_kids(p->ast, nd, params, np);
        return nd;
    }
    // Vec literal: `[e0, e1, ...]`
    if (k == TOK_LBRACKET) {
        advance(p);
        uint32_t cap = 16, nv = 0;
        uint32_t *elems = (uint32_t *)malloc(cap * sizeof(uint32_t));
        while (peek(p) != TOK_RBRACKET && peek(p) != TOK_EOF) {
            uint32_t el = parse_expr(p, 0);
            if (nv >= cap) { cap *= 2; elems = (uint32_t *)realloc(elems, cap * sizeof(uint32_t)); }
            elems[nv++] = el;
            if (!match_tok(p, TOK_COMMA)) break;
        }
        expect(p, TOK_RBRACKET, "']' after vec literal");
        uint32_t nd = ast_new(p->ast, ND_VEC_LIT, line);
        ast_set_kids(p->ast, nd, elems, nv);
        free(elems);
        return nd;
    }
    // Map literal `{"k": v, ...}` or block expression `{ ... }`
    if (k == TOK_LBRACE) {
        if (peek2(p) == TOK_STR && p->cur + 2 < p->tb->count && (TokKind)p->tb->kind[p->cur + 2] == TOK_COLON) {
            advance(p);
            uint32_t cap = 16, nk = 0;
            uint32_t *kv = (uint32_t *)malloc(cap * sizeof(uint32_t));
            while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
                uint32_t ke = parse_expr(p, 0);
                expect(p, TOK_COLON, "':' in map literal");
                uint32_t ve = parse_expr(p, 0);
                if (nk + 2 > cap) { cap *= 2; kv = (uint32_t *)realloc(kv, cap * sizeof(uint32_t)); }
                kv[nk++] = ke;
                kv[nk++] = ve;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RBRACE, "'}' after map literal");
            uint32_t nd = ast_new(p->ast, ND_MAP_LIT, line);
            ast_set_kids(p->ast, nd, kv, nk);
            free(kv);
            return nd;
        }
        return parse_block(p);
    }
    // If expression
    if (k == TOK_IF) {
        advance(p);
        uint32_t prev_nsl = p->no_struct_lit;
        p->no_struct_lit = p->cur + 1;
        uint32_t cond = parse_expr(p, 0);
        p->no_struct_lit = prev_nsl;
        uint32_t then_b = parse_block(p);
        uint32_t else_b = 0;
        if (match_tok(p, TOK_ELSE)) {
            if (peek(p) == TOK_IF) else_b = parse_primary(p);
            else else_b = parse_block(p);
        }
        uint32_t nd = ast_new(p->ast, ND_IF, line);
        p->ast->nodes[nd].a = cond;
        p->ast->nodes[nd].b = then_b;
        p->ast->nodes[nd].c = else_b;
        return nd;
    }
    // Match expression
    if (k == TOK_MATCH) {
        advance(p);
        uint32_t scrut = parse_expr(p, 0);
        expect(p, TOK_LBRACE, "'{' after match scrutinee");
        uint32_t arms[128];
        uint32_t n_arms = 0;
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            uint32_t aline = cur_line(p);
            uint32_t arm = ast_new(p->ast, ND_ARM, aline);
            uint32_t binds[24];
            uint32_t n_binds = 0;
            parse_match_pat(p, arm, binds, &n_binds);
            uint32_t tail = arm;
            uint32_t alt_count = 1;
            while (match_tok(p, TOK_PIPE)) {
                uint32_t alt_line = cur_line(p);
                uint32_t alt = ast_new(p->ast, ND_ARM, alt_line);
                uint32_t alt_binds[24];
                uint32_t n_alt_binds = 0;
                parse_match_pat(p, alt, alt_binds, &n_alt_binds);
                if (n_binds > 0 || n_alt_binds > 0) {
                    diag_error(p->diag, p->ast->filename, alt_line, "invalid_pattern",
                               "or-pattern cannot bind variables");
                }
                if (alt_count == 64) {
                    diag_error(p->diag, p->ast->filename, alt_line, "invalid_pattern",
                               "too many alternatives in match or-pattern (max 64)");
                }
                if (alt_count < 64) {
                    p->ast->nodes[tail].c = alt;
                    tail = alt;
                }
                alt_count++;
            }
            if (match_tok(p, TOK_IF)) {
                uint32_t gnd = parse_expr(p, 0);
                p->ast->nodes[arm].b = gnd;
            }
            expect(p, TOK_FATARROW, "'=>' in match arm");
            uint32_t body = parse_match_arm_body(p);
            p->ast->nodes[arm].a = body;
            ast_set_kids(p->ast, arm, binds, n_binds);
            if (n_arms < 128) arms[n_arms++] = arm;
            match_tok(p, TOK_COMMA);
            skip_semis(p);
        }
        expect(p, TOK_RBRACE, "'}' after match");
        uint32_t nd = ast_new(p->ast, ND_MATCH, line);
        p->ast->nodes[nd].a = scrut;
        ast_set_kids(p->ast, nd, arms, n_arms);
        return nd;
    }
    // Declarative query expression: query rel(a, b)
    if (k == TOK_QUERY) {
        advance(p);
        uint32_t rel = parse_ident_sym(p);
        expect(p, TOK_LPAREN, "'(' after query relation");
        uint32_t a = parse_expr(p, 0);
        uint32_t b = 0;
        if (match_tok(p, TOK_COMMA)) {
            if (match_tok(p, TOK_QUESTION)) {
                // wildcard ?x -> count mode
                if (peek(p) == TOK_IDENT) advance(p);
                b = 0;
            } else {
                b = parse_expr(p, 0);
            }
        }
        expect(p, TOK_RPAREN, "')'");
        uint32_t nd = ast_new(p->ast, ND_QUERY, line);
        p->ast->nodes[nd].sym = rel;
        p->ast->nodes[nd].a = a;
        p->ast->nodes[nd].b = b;
        return nd;
    }
    // Identifier, Call, or Struct literal
    if (k == TOK_IDENT) {
        uint32_t sym = cur_sym(p);
        advance(p);
        if (at_struct_lit(p, sym)) return parse_struct_lit(p, sym, line);
        uint32_t nd = ast_new(p->ast, ND_IDENT, line);
        p->ast->nodes[nd].sym = sym;
        return nd;
    }

    diag_error(p->diag, p->tb->filename, line, "parse_expr", "expected expression");
    if (peek(p) != TOK_EOF) advance(p);
    return ast_new(p->ast, ND_INT, line);
}

// Is this the name of a module, as after `use .. as`? Generated code calls the extension behind it `__ext`.
static bool is_prefix(const Parser *p, uint32_t sym) {
    return modules_is_prefix(p->ast->mods, sym) || (sym && strcmp(strpool_get(p->ast->sp, sym), "__ext") == 0);
}

// Is this node `m.name`, where this file has `use ... as m`?
static bool is_prefixed(const Parser *p, uint32_t nd) {
    const Node *n = &p->ast->nodes[nd];
    return n->kind == ND_FIELD_GET && p->ast->nodes[n->a].kind == ND_IDENT &&
           is_prefix(p, p->ast->nodes[n->a].sym);
}

// Is this `x.name` before a type, as in `x.read<Hut>(y)`? Otherwise, `<` compares.
static bool at_method_type(const Parser *p, uint32_t nd) {
    if (p->ast->nodes[nd].kind != ND_FIELD_GET || p->tb->kind[p->cur + 1] != TOK_IDENT) return false;
    const char *name = strpool_get(p->ast->sp, p->tb->sym[p->cur + 1]);
    return is_type_name(p, p->tb->sym[p->cur + 1]) || !strcmp(name, "str") || !strcmp(name, "i64") || !strcmp(name, "f64") || !strcmp(name, "bool");
}

static uint32_t parse_postfix(Parser *p) {
    uint32_t lhs = parse_primary(p);
    for (;;) {
        uint32_t line = cur_line(p);
        bool same_line = (p->cur == 0 || p->tb->line[p->cur] == p->tb->line[p->cur - 1]);
        if (same_line && peek(p) == TOK_LT && (p->ast->nodes[lhs].kind == ND_IDENT || is_prefixed(p, lhs) || at_method_type(p, lhs))) {
            // Look ahead for generic type args: `Vec<str>.with_cap(8)` or `qsort<str>(a)`
            uint32_t j = p->cur + 1;
            int gd = 1;
            bool ok_gen = true;
            bool is_method = p->ast->nodes[lhs].kind == ND_FIELD_GET && !is_prefixed(p, lhs); // `x.read<T>(y)`
            while (j < p->tb->count && gd > 0) {
                TokKind tk = (TokKind)p->tb->kind[j];
                if (tk == TOK_LT) gd++;
                else if (tk == TOK_GT) gd--;
                else if (tk == TOK_SHR) gd -= 2; // closes two lists, as in `Vec<Vec<i64>>.with_cap(8)`
                else if (tk == TOK_IDENT || (tk == TOK_COMMA && !is_method) || tk == TOK_PIPE) { /* ok */ }
                else if (tk == TOK_DOT && j + 1 < p->tb->count && p->tb->kind[j + 1] == TOK_IDENT &&
                         is_prefix(p, p->tb->sym[j - 1]) && is_type_name(p, p->tb->sym[j + 1])) { /* `Vec<web.Page>` */ }
                else { ok_gen = false; break; }
                j++;
            }
            if (ok_gen && gd == 0 && j < p->tb->count &&
                ((TokKind)p->tb->kind[j] == TOK_DOT || (TokKind)p->tb->kind[j] == TOK_LPAREN)) {
                advance(p); // '<'
                char targs[256];
                size_t tpos = 0;
                int tcnt = 0;
                while (!p->pending_gt && peek(p) != TOK_GT && peek(p) != TOK_EOF) {
                    uint32_t ta = parse_type_name(p);
                    const char *tas = strpool_get(p->ast->sp, ta);
                    if (tcnt > 0 && tpos + 1 < sizeof(targs)) targs[tpos++] = ',';
                    size_t tal = strlen(tas);
                    if (tpos + tal + 1 < sizeof(targs)) { memcpy(targs + tpos, tas, tal); tpos += tal; }
                    tcnt++;
                    if (!match_tok(p, TOK_COMMA)) break;
                }
                targs[tpos] = '\0';
                if (p->pending_gt) p->pending_gt = 0;
                else expect(p, TOK_GT, "'>' after generic type arguments");
                if (peek(p) == TOK_DOT) {
                    char full[300];
                    snprintf(full, sizeof(full), "%s<%s>", strpool_get(p->ast->sp, p->ast->nodes[lhs].sym), targs);
                    p->ast->nodes[lhs].sym = strpool_intern_cstr(p->ast->sp, full);
                    continue;
                } else {
                    advance(p); // '('
                    uint32_t args[MAX_LIST];
                    uint32_t na = 0;
                    if (is_method) list_add(p, args, &na, p->ast->nodes[lhs].a);
                    while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                        uint32_t arg = parse_expr(p, 0);
                        list_add(p, args, &na, arg);
                        if (!match_tok(p, TOK_COMMA)) break;
                    }
                    expect(p, TOK_RPAREN, "')'");
                    uint32_t nd = ast_new(p->ast, ND_CALL, line);
                    p->ast->nodes[nd].sym = p->ast->nodes[lhs].sym;
                    p->ast->nodes[nd].sym2 = strpool_intern_cstr(p->ast->sp, targs);
                    if (is_method) { p->ast->nodes[nd].op = 1; p->ast->nodes[nd].a = p->ast->nodes[lhs].a; }
                    else if (p->ast->nodes[lhs].kind == ND_FIELD_GET) p->ast->nodes[nd].a = lhs; // `m.name<T>(x)`
                    ast_set_kids(p->ast, nd, args, na);
                    lhs = nd;
                    continue;
                }
            }
        }
        if (same_line && match_tok(p, TOK_LPAREN)) {
            uint32_t stack_args[32];
            uint32_t *args = stack_args;
            uint32_t cap = 32;
            uint32_t na = 0;
            while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                uint32_t arg = parse_expr(p, 0);
                if (na >= cap) {
                    uint32_t ncap = cap * 2;
                    uint32_t *nb = (uint32_t *)malloc(ncap * sizeof(uint32_t));
                    memcpy(nb, args, na * sizeof(uint32_t));
                    if (args != stack_args) free(args);
                    args = nb;
                    cap = ncap;
                }
                args[na++] = arg;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RPAREN, "')' after call arguments");
            uint32_t nd = ast_new(p->ast, ND_CALL, line);
            p->ast->nodes[nd].a = lhs;
            if (p->ast->nodes[lhs].kind == ND_IDENT) {
                p->ast->nodes[nd].sym = p->ast->nodes[lhs].sym;
            }
            ast_set_kids(p->ast, nd, args, na);
            if (args != stack_args) free(args);
            lhs = nd;
        } else if (same_line && match_tok(p, TOK_LBRACKET)) {
            if (match_tok(p, TOK_DOTDOT)) {
                uint32_t hi = 0;
                uint8_t has_hi = 0;
                if (peek(p) != TOK_RBRACKET) { hi = parse_expr(p, 0); has_hi = 1; }
                expect(p, TOK_RBRACKET, "']'");
                uint32_t nd = ast_new(p->ast, ND_SLICE, line);
                p->ast->nodes[nd].a = lhs;
                p->ast->nodes[nd].b = 0;
                p->ast->nodes[nd].c = hi;
                p->ast->nodes[nd].op = has_hi;
                lhs = nd;
            } else {
                uint32_t idx = parse_expr(p, 0);
                if (match_tok(p, TOK_DOTDOT)) {
                    uint32_t hi = 0;
                    uint8_t has_hi = 0;
                    if (peek(p) != TOK_RBRACKET) { hi = parse_expr(p, 0); has_hi = 1; }
                    expect(p, TOK_RBRACKET, "']'");
                    uint32_t nd = ast_new(p->ast, ND_SLICE, line);
                    p->ast->nodes[nd].a = lhs;
                    p->ast->nodes[nd].b = idx;
                    p->ast->nodes[nd].c = hi;
                    p->ast->nodes[nd].op = has_hi;
                    lhs = nd;
                } else {
                    expect(p, TOK_RBRACKET, "']'");
                    uint32_t nd = ast_new(p->ast, ND_INDEX, line);
                    p->ast->nodes[nd].a = lhs;
                    p->ast->nodes[nd].b = idx;
                    lhs = nd;
                }
            }
        } else if (same_line && match_tok(p, TOK_QUESTION)) {
            char tbuf[32];
            snprintf(tbuf, sizeof(tbuf), "__try_%u", lhs);
            uint32_t tsym = strpool_intern_cstr(p->ast->sp, tbuf);
            uint32_t lsym = strpool_intern_cstr(p->ast->sp, "load64");
            // let __try_N = lhs
            uint32_t lt = ast_new(p->ast, ND_LET, line);
            p->ast->nodes[lt].sym = tsym;
            p->ast->nodes[lt].a = lhs;
            // load64(__try_N, 0) != 0
            uint32_t id1 = ast_new(p->ast, ND_IDENT, line);
            p->ast->nodes[id1].sym = tsym;
            uint32_t z0 = ast_new(p->ast, ND_INT, line);
            p->ast->nodes[z0].ival = 0;
            uint32_t ld0 = ast_new(p->ast, ND_CALL, line);
            p->ast->nodes[ld0].sym = lsym;
            uint32_t a0[2] = { id1, z0 };
            ast_set_kids(p->ast, ld0, a0, 2);
            p->ast->nodes[ld0].flags = CALL_FLAG_TRY;
            uint32_t z1 = ast_new(p->ast, ND_INT, line);
            p->ast->nodes[z1].ival = 0;
            uint32_t cmp = ast_new(p->ast, ND_BINOP, line);
            p->ast->nodes[cmp].op = (uint8_t)TOK_NEQ;
            p->ast->nodes[cmp].a = ld0;
            p->ast->nodes[cmp].b = z1;
            // { return __try_N }
            uint32_t id2 = ast_new(p->ast, ND_IDENT, line);
            p->ast->nodes[id2].sym = tsym;
            uint32_t ret = ast_new(p->ast, ND_RETURN, line);
            p->ast->nodes[ret].a = id2;
            p->ast->nodes[ret].flags = CALL_FLAG_TRY;
            uint32_t rblk = ast_new(p->ast, ND_BLOCK, line);
            ast_set_kids(p->ast, rblk, &ret, 1);
            uint32_t ifn = ast_new(p->ast, ND_IF, line);
            p->ast->nodes[ifn].a = cmp;
            p->ast->nodes[ifn].b = rblk;
            // load64(__try_N, 8)
            uint32_t id3 = ast_new(p->ast, ND_IDENT, line);
            p->ast->nodes[id3].sym = tsym;
            uint32_t c8 = ast_new(p->ast, ND_INT, line);
            p->ast->nodes[c8].ival = 8;
            uint32_t ld8 = ast_new(p->ast, ND_CALL, line);
            p->ast->nodes[ld8].sym = lsym;
            uint32_t a8[2] = { id3, c8 };
            ast_set_kids(p->ast, ld8, a8, 2);
            p->ast->nodes[ld8].flags = CALL_FLAG_TRY;
            uint32_t ex = ast_new(p->ast, ND_EXPR_STMT, line);
            p->ast->nodes[ex].a = ld8;
            uint32_t blk = ast_new(p->ast, ND_BLOCK, line);
            uint32_t kids[3] = { lt, ifn, ex };
            ast_set_kids(p->ast, blk, kids, 3);
            p->ast->nodes[blk].flags = CALL_FLAG_TRY; // sema checks the types, see `check_try`
            lhs = blk;
        } else if (peek(p) == TOK_DOT && peek2(p) == TOK_DSL_BLOCK && p->ast->nodes[lhs].kind == ND_IDENT) {
            advance(p);
            lhs = parse_dsl_block(p, p->ast->nodes[lhs].sym, line);
        } else if (match_tok(p, TOK_DOT)) {
            uint32_t field = parse_ident_sym(p);
            if (p->ast->nodes[lhs].kind == ND_IDENT && at_struct_lit(p, field)) { // `web.Page { ... }`
                lhs = parse_struct_lit(p, prefixed_sym(p, p->ast->nodes[lhs].sym, field), line);
            } else if (match_tok(p, TOK_LPAREN)) {
                // Method call or Service.op(args) -> desugar!
                uint32_t args[MAX_LIST];
                uint32_t na = 0;
                args[na++] = lhs; // receiver as arg 0 (sema handles Service.op static calls too)
                while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                    uint32_t arg = parse_expr(p, 0);
                    list_add(p, args, &na, arg);
                    if (!match_tok(p, TOK_COMMA)) break;
                }
                expect(p, TOK_RPAREN, "')' after method args");
                uint32_t nd = ast_new(p->ast, ND_CALL, line);
                p->ast->nodes[nd].sym = field;
                p->ast->nodes[nd].op = 1; // method / qualified call flag
                p->ast->nodes[nd].a = lhs;
                ast_set_kids(p->ast, nd, args, na);
                lhs = nd;
            } else {
                uint32_t nd = ast_new(p->ast, ND_FIELD_GET, line);
                p->ast->nodes[nd].a = lhs;
                p->ast->nodes[nd].sym = field;
                lhs = nd;
            }
        } else {
            break;
        }
    }
    return lhs;
}

static uint32_t parse_binary(Parser *p, int min_prec);

// `value else { .. }`: the block runs when the value is an error. Sema fills in the condition, see `try_alts`.
static uint32_t parse_expr(Parser *p, int min_prec) {
    uint32_t value = parse_binary(p, min_prec);
    if (min_prec > 0 || peek(p) != TOK_ELSE || p->tb->kind[p->cur + 1] != TOK_LBRACE) return value;
    uint32_t line = cur_line(p);
    advance(p);
    char name[32];
    snprintf(name, sizeof(name), "__try_%u", value);
    uint32_t keep = ast_new(p->ast, ND_LET, line);
    p->ast->nodes[keep].sym = strpool_intern_cstr(p->ast->sp, name);
    p->ast->nodes[keep].a = value;
    uint32_t cond = ast_new(p->ast, ND_BOOL, line), body = parse_block(p), none = ast_new(p->ast, ND_INT, line);
    uint32_t step = ast_new(p->ast, ND_IF, line);
    p->ast->nodes[step].a = cond;
    p->ast->nodes[step].b = body;
    p->ast->nodes[step].c = none;
    uint32_t last = ast_new(p->ast, ND_EXPR_STMT, line), stmts[2] = { keep, last };
    p->ast->nodes[last].a = step;
    uint32_t out = ast_new(p->ast, ND_BLOCK, line);
    ast_set_kids(p->ast, out, stmts, 2);
    p->ast->nodes[out].flags = CALL_FLAG_TRY;
    return out;
}

static uint32_t parse_binary(Parser *p, int min_prec) {
    uint32_t lhs = parse_postfix(p);
    for (;;) {
        TokKind op = peek(p);
        int prec = binop_prec(op);
        if (prec < min_prec) break;
        uint32_t line = cur_line(p);
        advance(p);
        if (op == TOK_IS_A || op == TOK_IS_NOT_A) {
            uint8_t of = p->ast->nodes[lhs].kind;
            if (of != ND_IDENT && of != ND_FIELD_GET) {
                diag_error(p->diag, p->tb->filename, line, "is_a_value",
                           "`is_a` asks for the type of a variable or a field: give the value a name first");
            }
            uint32_t ty = parse_one_type(p);
            uint32_t nd = ast_new(p->ast, ND_IS_A, line);
            p->ast->nodes[nd].a = lhs;
            p->ast->nodes[nd].sym2 = ty;
            p->ast->nodes[nd].flags = op == TOK_IS_NOT_A;
            lhs = nd;
            continue;
        }
        uint32_t rhs = parse_expr(p, prec + 1);
        // Pipe operator desugaring: `x |> f` -> `f(x)`, `x |> f(y)` -> `f(x, y)`
        if (op == TOK_PIPE_GT) {
            if (p->ast->nodes[rhs].kind == ND_IDENT) {
                uint32_t call = ast_new(p->ast, ND_CALL, line);
                p->ast->nodes[call].a = rhs;
                p->ast->nodes[call].sym = p->ast->nodes[rhs].sym;
                ast_set_kids(p->ast, call, &lhs, 1);
                lhs = call;
            } else if (p->ast->nodes[rhs].kind == ND_CALL) {
                uint32_t old_n = p->ast->nodes[rhs].kids_len;
                uint32_t *args = (uint32_t *)malloc((old_n + 1) * sizeof(uint32_t));
                args[0] = lhs;
                for (uint32_t i = 0; i < old_n; i++) {
                    args[i + 1] = p->ast->kids[p->ast->nodes[rhs].kids_off + i];
                }
                ast_set_kids(p->ast, rhs, args, old_n + 1);
                free(args);
                lhs = rhs;
            } else if (p->ast->nodes[rhs].kind == ND_LAMBDA && p->ast->nodes[rhs].kids_len == 1) {
                uint32_t pnd = p->ast->kids[p->ast->nodes[rhs].kids_off];
                uint32_t letnd = ast_new(p->ast, ND_LET, line);
                p->ast->nodes[letnd].sym = p->ast->nodes[pnd].sym;
                p->ast->nodes[letnd].a = lhs;
                uint32_t blk = ast_new(p->ast, ND_BLOCK, line);
                uint32_t stmts[2] = { letnd, p->ast->nodes[rhs].a };
                ast_set_kids(p->ast, blk, stmts, 2);
                lhs = blk;
            } else {
                uint32_t call = ast_new(p->ast, ND_CALL, line);
                p->ast->nodes[call].a = rhs;
                ast_set_kids(p->ast, call, &lhs, 1);
                lhs = call;
            }
            continue;
        }
        uint32_t nd = ast_new(p->ast, ND_BINOP, line);
        p->ast->nodes[nd].op = (uint8_t)op;
        p->ast->nodes[nd].a = lhs;
        p->ast->nodes[nd].b = rhs;
        lhs = nd;
    }
    return lhs;
}

static void parse_single_provide_bind(Parser *p, uint32_t *binds, uint32_t *nb, uint32_t cap) {
    uint32_t srv = parse_dotted(p, parse_ident_sym(p));
    uint32_t impl_sym = srv;
    if (match_tok(p, TOK_ASSIGN)) impl_sym = parse_dotted(p, parse_ident_sym(p));
    uint32_t bnd = ast_new(p->ast, ND_FIELD, cur_line(p));
    p->ast->nodes[bnd].sym = srv;
    p->ast->nodes[bnd].sym2 = impl_sym;
    if (*nb < cap) binds[(*nb)++] = bnd;
    else diag_error(p->diag, p->ast->filename, cur_line(p), "too_many_provides",
                    "too many bindings in provide/with clause");
}

static void parse_provide_bindings(Parser *p, uint32_t *binds, uint32_t *nb, uint32_t cap) {
    if (match_tok(p, TOK_LBRACE)) {
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            parse_single_provide_bind(p, binds, nb, cap);
            match_tok(p, TOK_COMMA);
        }
        expect(p, TOK_RBRACE, "'}' after provide/with bindings");
        return;
    }
    for (;;) {
        parse_single_provide_bind(p, binds, nb, cap);
        if (!match_tok(p, TOK_COMMA)) break;
    }
}

static bool match_provide_or_with(Parser *p) {
    if (match_tok(p, TOK_PROVIDE)) return true;
    if (is_with_clause(p)) { advance(p); return true; }
    return false;
}

static bool parse_is_lvalue(const Ast *ast, uint32_t nd) {
    if (!nd) return false;
    uint8_t k = ast->nodes[nd].kind;
    if (k == ND_IDENT) return true;
    if (k == ND_FIELD_GET || k == ND_INDEX) return parse_is_lvalue(ast, ast->nodes[nd].a);
    return false;
}

static uint32_t parse_clone_lvalue(Ast *ast, uint32_t nd, uint32_t line) {
    Node orig = ast->nodes[nd];
    uint32_t cp = ast_new(ast, orig.kind, line);
    ast->nodes[cp].sym = orig.sym;
    ast->nodes[cp].sym2 = orig.sym2;
    ast->nodes[cp].ival = orig.ival;
    ast->nodes[cp].op = orig.op;
    if (orig.kind == ND_FIELD_GET) {
        ast->nodes[cp].a = parse_clone_lvalue(ast, orig.a, line);
    } else if (orig.kind == ND_INDEX) {
        ast->nodes[cp].a = parse_clone_lvalue(ast, orig.a, line);
        ast->nodes[cp].b = parse_clone_lvalue(ast, orig.b, line);
    }
    return cp;
}

static uint32_t parse_fn_decl(Parser *p, uint16_t flags);

static uint32_t parse_stmt(Parser *p) {
    uint32_t line = cur_line(p);
    TokKind k = peek(p);
    if (k == TOK_FN) return parse_fn_decl(p, 0);

    if (k == TOK_LET || k == TOK_MUT) {
        uint16_t flags = k == TOK_MUT ? VAR_FLAG_MUT : 0;
        advance(p);
        if (k == TOK_LET && match_tok(p, TOK_MUT)) {
            diag_error(p->diag, p->tb->filename, line, "let_mut", "write 'mut x = ...' instead of 'let mut x = ...'");
            flags |= VAR_FLAG_MUT;
        }
        if (match_tok(p, TOK_LPAREN)) {
            uint32_t bnds[16];
            uint32_t nb = 0;
            while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                uint16_t bf = flags;
                if (match_tok(p, TOK_MUT)) bf |= VAR_FLAG_MUT;
                uint32_t bn = parse_ident_sym(p);
                uint32_t bp = ast_new(p->ast, ND_PARAM, line);
                p->ast->nodes[bp].sym = bn;
                p->ast->nodes[bp].flags = bf;
                if (nb < 16) bnds[nb++] = bp;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RPAREN, "')' in tuple destructuring");
            expect(p, TOK_ASSIGN, "'=' in tuple destructuring");
            uint32_t rhs = parse_expr(p, 0);
            uint32_t nd = ast_new(p->ast, ND_LET_TUPLE, line);
            p->ast->nodes[nd].a = rhs;
            ast_set_kids(p->ast, nd, bnds, nb);
            return nd;
        }
        if (match_tok(p, TOK_OWN)) flags |= VAR_FLAG_OWN;
        if (match_tok(p, TOK_GHOST)) flags |= VAR_FLAG_GHOST;
        uint32_t name = parse_ident_sym(p);
        uint32_t ty = 0;
        if (match_tok(p, TOK_COLON)) ty = parse_type_name(p);
        expect(p, TOK_ASSIGN, "'=' in binding");
        uint32_t init = parse_expr(p, 0);
        uint32_t nd = ast_new(p->ast, ND_LET, line);
        p->ast->nodes[nd].sym = name;
        p->ast->nodes[nd].sym2 = ty;
        p->ast->nodes[nd].flags = flags;
        p->ast->nodes[nd].a = init;
        return nd;
    }
    if (k == TOK_WHILE) {
        advance(p);
        uint32_t prev_nsl = p->no_struct_lit;
        p->no_struct_lit = p->cur + 1;
        uint32_t cond = parse_expr(p, 0);
        p->no_struct_lit = prev_nsl;
        uint32_t body = parse_block(p);
        uint32_t nd = ast_new(p->ast, ND_WHILE, line);
        p->ast->nodes[nd].a = cond;
        p->ast->nodes[nd].b = body;
        return nd;
    }
    if (k == TOK_FOR || (k == TOK_IDENT && strcmp(strpool_get(p->ast->sp, cur_sym(p)), "simd") == 0 && peek2(p) == TOK_FOR)) {
        uint16_t fflags = 0;
        if (k == TOK_IDENT) { fflags = 1; advance(p); }
        advance(p);
        uint32_t var = parse_ident_sym(p);
        expect(p, TOK_IN, "'in' in for loop");
        uint32_t start = parse_expr(p, 0);
        uint32_t end = 0;
        uint8_t op = 1;
        if (match_tok(p, TOK_DOTDOT)) {
            end = parse_expr(p, 0);
            op = 0;
        } else if (p->ast->nodes[start].kind == ND_RANGE) { // `for i in (lo..hi)`
            end = p->ast->nodes[start].b;
            start = p->ast->nodes[start].a;
            op = 0;
        }
        uint32_t body = parse_block(p);
        uint32_t nd = ast_new(p->ast, ND_FOR, line);
        p->ast->nodes[nd].sym = var;
        p->ast->nodes[nd].op = op;
        p->ast->nodes[nd].flags = fflags;
        p->ast->nodes[nd].a = start;
        p->ast->nodes[nd].b = end;
        p->ast->nodes[nd].c = body;
        return nd;
    }
    if (k == TOK_LOOP) {
        advance(p);
        uint32_t body = parse_block(p);
        uint32_t nd = ast_new(p->ast, ND_LOOP, line);
        p->ast->nodes[nd].a = body;
        return nd;
    }
    if (k == TOK_BREAK) {
        advance(p);
        uint32_t nd = ast_new(p->ast, ND_BREAK, line);
        return nd;
    }
    if (k == TOK_CONTINUE) {
        advance(p);
        return ast_new(p->ast, ND_CONTINUE, line);
    }
    if (k == TOK_RETURN) {
        advance(p);
        uint32_t nd = ast_new(p->ast, ND_RETURN, line);
        if (peek(p) != TOK_RBRACE && peek(p) != TOK_SEMI && peek(p) != TOK_EOF) {
            p->ast->nodes[nd].a = parse_expr(p, 0);
        }
        return nd;
    }
    if (k == TOK_DEFER) {
        advance(p);
        diag_error(p->diag, p->ast->filename, line, "no_defer", "`defer` does not exist: a type with `fn close(self)` closes itself in `with open(path) as f { .. }`");
        return peek(p) == TOK_LBRACE ? parse_block(p) : parse_expr(p, 0);
    }
    if (k == TOK_REGION) {
        advance(p);
        uint32_t rname = (peek(p) == TOK_IDENT) ? parse_ident_sym(p) : 0;
        uint32_t body = parse_block(p);
        uint32_t nd = ast_new(p->ast, ND_REGION, line);
        p->ast->nodes[nd].sym = rname;
        p->ast->nodes[nd].a = body;
        return nd;
    }
    if (k == TOK_PROVIDE || is_with_clause(p)) {
        advance(p);
        uint32_t binds[64];
        uint32_t nb = 0;
        parse_provide_bindings(p, binds, &nb, 64);
        uint32_t body = parse_block(p);
        uint32_t nd = ast_new(p->ast, ND_PROVIDE, line);
        p->ast->nodes[nd].a = body;
        ast_set_kids(p->ast, nd, binds, nb);
        return nd;
    }
    if (is_with_resource(p)) {
        advance(p); // consume 'with'
        uint32_t *stmts = NULL;
        uint32_t nst = 0;
        uint32_t close_sym = strpool_intern_cstr(p->ast->sp, "close");
        for (;;) {
            // The value to close has a name of its own, so that an inner `with .. as f` does not hide it
            uint32_t let_nd = ast_new(p->ast, ND_LET, line);
            char hidden[32];
            snprintf(hidden, sizeof(hidden), "__with_%u", let_nd);
            uint32_t vname = strpool_intern_cstr(p->ast->sp, hidden);
            uint32_t prev_nsl = p->no_struct_lit;
            p->no_struct_lit = p->cur + 1;
            uint32_t init = parse_expr(p, 0);
            p->no_struct_lit = prev_nsl;
            p->ast->nodes[let_nd].sym = vname;
            p->ast->nodes[let_nd].a = init;
            uint32_t recv_nd = ast_new(p->ast, ND_IDENT, line);
            p->ast->nodes[recv_nd].sym = vname;
            uint32_t call_nd = ast_new(p->ast, ND_CALL, line);
            p->ast->nodes[call_nd].op = 1;
            p->ast->nodes[call_nd].sym = close_sym;
            p->ast->nodes[call_nd].a = recv_nd;
            ast_set_kids(p->ast, call_nd, &recv_nd, 1);
            uint32_t def_nd = ast_new(p->ast, ND_DEFER, line);
            p->ast->nodes[def_nd].op = 1; // synthetic auto-close from `with ... as name`
            p->ast->nodes[def_nd].a = call_nd;
            uint32_t as_nd = 0;
            if (match_tok(p, TOK_AS)) {
                uint32_t name = parse_ident_sym(p), value = ast_new(p->ast, ND_IDENT, line);
                p->ast->nodes[value].sym = vname;
                as_nd = ast_new(p->ast, ND_LET, line);
                p->ast->nodes[as_nd].sym = name;
                p->ast->nodes[as_nd].a = value;
            }
            stmts = (uint32_t *)realloc(stmts, (nst + 4) * sizeof(uint32_t)); // these, and the block
            stmts[nst++] = let_nd;
            stmts[nst++] = def_nd;
            if (as_nd) stmts[nst++] = as_nd;
            if (!match_tok(p, TOK_COMMA)) break;
        }
        uint32_t body = parse_block(p);
        stmts[nst++] = body;
        uint32_t blk = ast_new(p->ast, ND_BLOCK, line);
        ast_set_kids(p->ast, blk, stmts, nst);
        free(stmts);
        return blk;
    }

    uint32_t e = parse_expr(p, 0);
    if (peek(p) == TOK_COMMA || peek(p) == TOK_SWAP) {
        uint32_t lhs[16], rhs[16];
        uint32_t nl = 0, nr = 0;
        lhs[nl++] = e;
        while (match_tok(p, TOK_COMMA)) {
            uint32_t nx = parse_expr(p, 0);
            if (nl < 16) lhs[nl++] = nx;
        }
        bool is_swap = match_tok(p, TOK_SWAP);
        if (!is_swap) expect(p, TOK_ASSIGN, "'=' in parallel assignment");
        rhs[nr++] = parse_expr(p, 0);
        while (match_tok(p, TOK_COMMA)) {
            uint32_t nx = parse_expr(p, 0);
            if (nr < 16) rhs[nr++] = nx;
        }
        if (nl != nr) {
            diag_error(p->diag, p->ast->filename, line,
                       is_swap ? "swap_arity" : "multi_assign_arity",
                       is_swap ? "swap '<->' requires the same number of left and right operands"
                               : "parallel assignment requires the same number of left and right operands");
            return ast_new(p->ast, ND_NONE, line);
        }
        for (uint32_t i = 0; i < nl; i++) {
            if (!parse_is_lvalue(p->ast, lhs[i]) || (is_swap && !parse_is_lvalue(p->ast, rhs[i]))) {
                diag_error(p->diag, p->ast->filename, line,
                           is_swap ? "invalid_swap" : "invalid_multi_assign",
                           is_swap ? "swap '<->' operands must be assignable lvalues (variable, field, or index)"
                                   : "parallel assignment targets must be assignable lvalues (variable, field, or index)");
                return ast_new(p->ast, ND_NONE, line);
            }
        }
        uint32_t stmts[96];
        uint32_t nst = 0;
        if (is_swap) {
            uint32_t lsyms[16], rsyms[16];
            for (uint32_t i = 0; i < nl; i++) {
                if (p->ast->nodes[lhs[i]].kind == ND_INDEX) {
                    uint8_t ik = p->ast->nodes[p->ast->nodes[lhs[i]].b].kind;
                    if (ik != ND_IDENT && ik != ND_INT) {
                        char ibuf[32];
                        snprintf(ibuf, sizeof(ibuf), "__swp_li%u", i);
                        uint32_t isym = strpool_intern_cstr(p->ast->sp, ibuf);
                        uint32_t li = ast_new(p->ast, ND_LET, line);
                        p->ast->nodes[li].sym = isym;
                        p->ast->nodes[li].a = p->ast->nodes[lhs[i]].b;
                        stmts[nst++] = li;
                        uint32_t id = ast_new(p->ast, ND_IDENT, line);
                        p->ast->nodes[id].sym = isym;
                        p->ast->nodes[lhs[i]].b = id;
                    }
                }
                if (p->ast->nodes[rhs[i]].kind == ND_INDEX) {
                    uint8_t ik = p->ast->nodes[p->ast->nodes[rhs[i]].b].kind;
                    if (ik != ND_IDENT && ik != ND_INT) {
                        char ibuf[32];
                        snprintf(ibuf, sizeof(ibuf), "__swp_ri%u", i);
                        uint32_t isym = strpool_intern_cstr(p->ast->sp, ibuf);
                        uint32_t li = ast_new(p->ast, ND_LET, line);
                        p->ast->nodes[li].sym = isym;
                        p->ast->nodes[li].a = p->ast->nodes[rhs[i]].b;
                        stmts[nst++] = li;
                        uint32_t id = ast_new(p->ast, ND_IDENT, line);
                        p->ast->nodes[id].sym = isym;
                        p->ast->nodes[rhs[i]].b = id;
                    }
                }
            }
            for (uint32_t i = 0; i < nl; i++) {
                char lb[32], rb[32];
                snprintf(lb, sizeof(lb), "__swp_l%u", i);
                snprintf(rb, sizeof(rb), "__swp_r%u", i);
                lsyms[i] = strpool_intern_cstr(p->ast->sp, lb);
                rsyms[i] = strpool_intern_cstr(p->ast->sp, rb);
                uint32_t ll = ast_new(p->ast, ND_LET, line);
                p->ast->nodes[ll].sym = lsyms[i];
                p->ast->nodes[ll].a = parse_clone_lvalue(p->ast, lhs[i], line);
                stmts[nst++] = ll;
                uint32_t lr = ast_new(p->ast, ND_LET, line);
                p->ast->nodes[lr].sym = rsyms[i];
                p->ast->nodes[lr].a = parse_clone_lvalue(p->ast, rhs[i], line);
                stmts[nst++] = lr;
            }
            for (uint32_t i = 0; i < nl; i++) {
                uint32_t rid = ast_new(p->ast, ND_IDENT, line);
                p->ast->nodes[rid].sym = rsyms[i];
                uint32_t as1 = ast_new(p->ast, ND_ASSIGN, line);
                p->ast->nodes[as1].op = (uint8_t)TOK_ASSIGN;
                p->ast->nodes[as1].a = parse_clone_lvalue(p->ast, lhs[i], line);
                p->ast->nodes[as1].b = rid;
                stmts[nst++] = as1;
                uint32_t lid = ast_new(p->ast, ND_IDENT, line);
                p->ast->nodes[lid].sym = lsyms[i];
                uint32_t as2 = ast_new(p->ast, ND_ASSIGN, line);
                p->ast->nodes[as2].op = (uint8_t)TOK_ASSIGN;
                p->ast->nodes[as2].a = parse_clone_lvalue(p->ast, rhs[i], line);
                p->ast->nodes[as2].b = lid;
                stmts[nst++] = as2;
            }
        } else {
            uint32_t tsyms[16];
            for (uint32_t i = 0; i < nl; i++) {
                char tbuf[32];
                snprintf(tbuf, sizeof(tbuf), "__ma_t%u", i);
                tsyms[i] = strpool_intern_cstr(p->ast->sp, tbuf);
                uint32_t lt = ast_new(p->ast, ND_LET, line);
                p->ast->nodes[lt].sym = tsyms[i];
                p->ast->nodes[lt].a = rhs[i];
                stmts[nst++] = lt;
            }
            for (uint32_t i = 0; i < nl; i++) {
                uint32_t tid = ast_new(p->ast, ND_IDENT, line);
                p->ast->nodes[tid].sym = tsyms[i];
                uint32_t as = ast_new(p->ast, ND_ASSIGN, line);
                p->ast->nodes[as].op = (uint8_t)TOK_ASSIGN;
                p->ast->nodes[as].a = lhs[i];
                p->ast->nodes[as].b = tid;
                stmts[nst++] = as;
            }
        }
        uint32_t blk = ast_new(p->ast, ND_BLOCK, line);
        ast_set_kids(p->ast, blk, stmts, nst);
        return blk;
    }
    if (peek(p) == TOK_ASSIGN || peek(p) == TOK_PLUS_EQ || peek(p) == TOK_MINUS_EQ) {
        TokKind aop = peek(p);
        advance(p);
        uint32_t rhs = parse_expr(p, 0);
        uint32_t nd = ast_new(p->ast, ND_ASSIGN, line);
        p->ast->nodes[nd].op = (uint8_t)aop;
        p->ast->nodes[nd].a = e;
        p->ast->nodes[nd].b = rhs;
        return nd;
    }
    uint32_t nd = ast_new(p->ast, ND_EXPR_STMT, line);
    p->ast->nodes[nd].a = e;
    return nd;
}

static uint32_t parse_block(Parser *p) {
    uint32_t line = cur_line(p);
    expect(p, TOK_LBRACE, "'{'");
    uint32_t stmts_stack[128];
    uint32_t *stmts = stmts_stack;
    uint32_t n = 0, cap = 128;
    while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
        skip_semis(p);
        if (peek(p) == TOK_RBRACE || peek(p) == TOK_EOF) break;
        uint32_t st = parse_stmt(p);
        if (n >= cap) {
            cap *= 2;
            if (stmts == stmts_stack) {
                stmts = (uint32_t *)malloc(cap * sizeof(uint32_t));
                memcpy(stmts, stmts_stack, n * sizeof(uint32_t));
            } else {
                stmts = (uint32_t *)realloc(stmts, cap * sizeof(uint32_t));
            }
        }
        stmts[n++] = st;
        skip_semis(p);
    }
    expect(p, TOK_RBRACE, "'}'");
    uint32_t nd = ast_new(p->ast, ND_BLOCK, line);
    ast_set_kids(p->ast, nd, stmts, n);
    if (stmts != stmts_stack) free(stmts);
    return nd;
}

// Compute fast structural token-range hash for incremental compilation
static uint64_t hash_token_range(const TokenBuf *tb, uint32_t start, uint32_t end) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint32_t i = start; i < end && i < tb->count; i++) {
        h = rama_hash_mix(h, tb->kind[i]);
        h = rama_hash_mix(h, rama_hash64(tb->src + tb->pos[i], tb->len[i]));
    }
    return h;
}

// `<T: Show, U>`: the names are one text, such as `T,U`.
typedef struct {
    uint32_t names, n_bounds;
    ModuleBound bounds[16];
} TypeParams;

static TypeParams parse_type_params(Parser *p) {
    TypeParams out = { 0 };
    if (!match_tok(p, TOK_LT)) return out;
    char names[256] = "";
    size_t len = 0;
    while (peek(p) != TOK_GT && peek(p) != TOK_EOF) {
        uint32_t tp = parse_ident_sym(p);
        len += (size_t)snprintf(names + len, sizeof(names) - len, "%s%s", len ? "," : "", strpool_get(p->ast->sp, tp));
        if (len >= sizeof(names)) len = sizeof(names) - 1;
        if (match_tok(p, TOK_COLON)) {
            uint32_t proto = parse_type_name(p);
            if (out.n_bounds < 16) out.bounds[out.n_bounds++] = (ModuleBound){ 0, tp, proto };
        }
        if (!match_tok(p, TOK_COMMA)) break;
    }
    expect(p, TOK_GT, "'>' after generic type parameters");
    if (len) out.names = strpool_intern_cstr(p->ast->sp, names);
    return out;
}

static void set_type_params(Ast *ast, uint32_t nd, const TypeParams *tp) {
    if (!tp->names) return;
    Modules *mods = ast->mods;
    mods->type_params = (uint32_t *)realloc(mods->type_params, (mods->n_type_params + 2) * sizeof(uint32_t));
    mods->type_params[mods->n_type_params++] = nd;
    mods->type_params[mods->n_type_params++] = tp->names;
    mods->bounds = (ModuleBound *)realloc(mods->bounds, (mods->n_bounds + tp->n_bounds + 1) * sizeof(ModuleBound));
    for (uint32_t i = 0; i < tp->n_bounds; i++) mods->bounds[mods->n_bounds++] = (ModuleBound){ nd, tp->bounds[i].param, tp->bounds[i].proto };
}

static uint32_t parse_fn_decl(Parser *p, uint16_t flags) {
    uint32_t line = cur_line(p);
    uint32_t sig_start = p->cur;
    expect(p, TOK_FN, "'fn'");
    uint32_t name = parse_ident_sym(p);
    // Optional Type.method syntax
    uint32_t recv_type = 0;
    if (match_tok(p, TOK_DOT)) {
        recv_type = name;
        name = parse_ident_sym(p);
        flags |= FN_FLAG_METHOD;
    }
    TypeParams tparams = parse_type_params(p);
    if (tparams.names) flags |= FN_FLAG_GENERIC;
    expect(p, TOK_LPAREN, "'(' after fn name");
    uint32_t params[MAX_LIST];
    uint32_t np = 0;
    while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
        uint32_t pline = cur_line(p);
        uint16_t pflags = 0;
        if (match_tok(p, TOK_MUT)) pflags |= VAR_FLAG_MUT;
        if (match_tok(p, TOK_OWN)) pflags |= VAR_FLAG_OWN;
        if (match_tok(p, TOK_GHOST)) pflags |= VAR_FLAG_GHOST;
        uint32_t pname = parse_ident_sym(p);
        uint32_t pty = 0;
        if (match_tok(p, TOK_COLON)) pty = parse_type_name(p);
        uint32_t pn = ast_new(p->ast, ND_PARAM, pline);
        p->ast->nodes[pn].sym = pname;
        p->ast->nodes[pn].sym2 = pty;
        p->ast->nodes[pn].flags = pflags;
        list_add(p, params, &np, pn);
        if (!match_tok(p, TOK_COMMA)) break;
    }
    expect(p, TOK_RPAREN, "')' after params");
    uint32_t ret_ty = 0;
    if (match_tok(p, TOK_ARROW)) ret_ty = parse_type_name(p);

    // Optional `needs { S1, S2 }`, `requires cond`, `ensures cond`
    uint32_t needs_kids[32];
    uint32_t needs_cnt = 0;
    bool saw_needs = false;
    uint32_t req_expr = 0;
    uint32_t ens_expr = 0;
    for (;;) {
        if (match_tok(p, TOK_NEEDS)) {
            saw_needs = true;
            expect(p, TOK_LBRACE, "'{' after needs");
            while (peek(p) == TOK_IDENT) {
                uint32_t sl = cur_line(p);
                uint32_t ssym = parse_dotted(p, parse_ident_sym(p));
                uint32_t sn = ast_new(p->ast, ND_IDENT, sl);
                p->ast->nodes[sn].sym = ssym;
                if (needs_cnt < 32) needs_kids[needs_cnt++] = sn;
                else diag_error(p->diag, p->ast->filename, sl, "too_many_needs",
                                "function exceeds 32 declared needs");
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RBRACE, "'}' after needs");
        } else if (match_tok(p, TOK_REQUIRES)) {
            req_expr = parse_expr(p, 0);
        } else if (match_tok(p, TOK_ENSURES)) {
            ens_expr = parse_expr(p, 0);
        } else {
            break;
        }
    }
    uint32_t needs_node = 0;
    if (needs_cnt > 0) {
        if (flags & FN_FLAG_PURE) {
            diag_error(p->diag, p->ast->filename, line, "pure_with_needs",
                       "@pure function cannot declare non-empty needs");
        }
        needs_node = ast_new(p->ast, ND_NEEDS, line);
        p->ast->nodes[needs_node].sym = p->ast->nodes[needs_kids[0]].sym;
        ast_set_kids(p->ast, needs_node, needs_kids, needs_cnt);
    } else if (saw_needs) {
        flags |= FN_FLAG_PURE;
    }
    uint32_t sig_end = p->cur;
    uint32_t body_start = p->cur;
    uint32_t body = 0;
    if (peek(p) == TOK_LBRACE) {
        body = parse_block(p);
    } else if (match_tok(p, TOK_ASSIGN)) {
        uint32_t expr = parse_expr(p, 0);
        uint32_t ret = ast_new(p->ast, ND_RETURN, line);
        p->ast->nodes[ret].a = expr;
        body = ast_new(p->ast, ND_BLOCK, line);
        ast_set_kids(p->ast, body, &ret, 1);
    } else {
        match_tok(p, TOK_SEMI);
    }
    uint32_t body_end = p->cur;

    uint32_t nd = ast_new(p->ast, ND_FN, line);
    p->ast->nodes[nd].sym = name;
    p->ast->nodes[nd].sym2 = ret_ty ? ret_ty : recv_type;
    p->ast->nodes[nd].flags = flags;
    p->ast->nodes[nd].ival = (int64_t)needs_node;
    p->ast->nodes[nd].a = body;
    p->ast->nodes[nd].b = req_expr;
    p->ast->nodes[nd].c = ens_expr;
    p->ast->nodes[nd].d = tparams.names ? tparams.names : recv_type;
    set_type_params(p->ast, nd, &tparams);
    p->ast->nodes[nd].sig_hash = hash_token_range(p->tb, sig_start, sig_end);
    p->ast->nodes[nd].body_hash = hash_token_range(p->tb, body_start, body_end);
    ast_set_kids(p->ast, nd, params, np);
    return nd;
}

static uint16_t parse_fn_modifiers(Parser *p) {
    uint16_t flags = 0;
    for (;;) {
        if (match_tok(p, TOK_PUB)) {
            flags |= FN_FLAG_PUB;
        } else if (match_tok(p, TOK_AT)) {
            if (match_tok(p, TOK_CHECKFREE)) {
                flags |= FN_FLAG_CHECKFREE;
            } else {
                uint32_t an = parse_ident_sym(p);
                const char *as = strpool_get(p->ast->sp, an);
                if (strcmp(as, "checkfree") == 0) flags |= FN_FLAG_CHECKFREE;
                else if (strcmp(as, "gpu") == 0) flags |= FN_FLAG_GPU;
                else if (strcmp(as, "abortfree") == 0) flags |= FN_FLAG_ABORTFREE;
                else if (strcmp(as, "pure") == 0) flags |= FN_FLAG_PURE;
                else if (strcmp(as, "safe") == 0) flags |= FN_FLAG_SAFE;
                else if (strcmp(as, "opaque") == 0) flags |= FN_FLAG_OPAQUE;
                else {
                    char msg[160];
                    snprintf(msg, sizeof(msg), "unknown attribute '@%s'", as);
                    diag_error(p->diag, p->ast->filename, cur_line(p), "unknown_attr", msg);
                }
            }
        } else if (match_tok(p, TOK_COMPTIME)) {
            flags |= FN_FLAG_COMPTIME;
        } else if (match_tok(p, TOK_TOTAL)) {
            flags |= FN_FLAG_TOTAL;
        } else if (match_tok(p, TOK_CHECKFREE)) {
            flags |= FN_FLAG_CHECKFREE;
        } else if (peek(p) == TOK_IDENT && strcmp(strpool_get(p->ast->sp, cur_sym(p)), "trusted") == 0 &&
                   (peek2(p) == TOK_FN || peek2(p) == TOK_TOTAL ||
                    peek2(p) == TOK_CHECKFREE || peek2(p) == TOK_COMPTIME ||
                    peek2(p) == TOK_AT || peek2(p) == TOK_PUB)) {
            advance(p);
            flags |= FN_FLAG_TRUSTED;
        } else {
            break;
        }
    }
    return flags;
}

static uint32_t wrap_body_provide(Parser *p, uint32_t body, const uint32_t *binds, uint32_t nb, uint32_t line) {
    if (nb == 0) return body;
    uint32_t pnd = ast_new(p->ast, ND_PROVIDE, line);
    p->ast->nodes[pnd].a = body;
    ast_set_kids(p->ast, pnd, binds, nb);
    uint32_t blk = ast_new(p->ast, ND_BLOCK, line);
    ast_set_kids(p->ast, blk, &pnd, 1);
    return blk;
}

static uint32_t parse_param_list_node(Parser *p, uint32_t line) {
    expect(p, TOK_LPAREN, "'(' for parameter list");
    uint32_t params[64];
    uint32_t np = 0;
    while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
        uint32_t pline = cur_line(p);
        uint32_t pname = parse_ident_sym(p);
        uint32_t pty = 0;
        if (match_tok(p, TOK_COLON)) pty = parse_type_name(p);
        uint32_t pnd = ast_new(p->ast, ND_PARAM, pline);
        p->ast->nodes[pnd].sym = pname;
        p->ast->nodes[pnd].sym2 = pty;
        if (np < 64) params[np++] = pnd;
        else diag_error(p->diag, p->ast->filename, pline, "too_many_params",
                        "parameter list exceeds 64 parameters");
        if (!match_tok(p, TOK_COMMA)) break;
    }
    expect(p, TOK_RPAREN, "')' after parameters");
    uint32_t plist = ast_new(p->ast, ND_BLOCK, line);
    ast_set_kids(p->ast, plist, params, np);
    return plist;
}

static uint32_t parse_test_decl(Parser *p, uint32_t line) {
    advance(p);
    uint32_t tname = cur_sym(p);
    advance(p);
    uint32_t binds[64];
    uint32_t nb = 0;
    if (match_provide_or_with(p)) parse_provide_bindings(p, binds, &nb, 64);
    uint32_t plist = 0;
    uint32_t *rows = NULL;
    uint32_t nrows = 0, rcap = 0;
    if (match_tok(p, TOK_FOR)) {
        plist = parse_param_list_node(p, line);
        uint32_t pcnt = p->ast->nodes[plist].kids_len;
        expect(p, TOK_IN, "'in' after parameterized test parameters");
        expect(p, TOK_LBRACKET, "'[' for test table rows");
        while (peek(p) != TOK_RBRACKET && peek(p) != TOK_EOF) {
            uint32_t rline = cur_line(p);
            uint32_t rargs[64];
            uint32_t nra = 0;
            if (pcnt != 1 && match_tok(p, TOK_LPAREN)) {
                while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                    uint32_t e = parse_expr(p, 0);
                    if (nra < 64) rargs[nra++] = e;
                    else diag_error(p->diag, p->ast->filename, rline, "too_many_row_args",
                                    "test table row exceeds 64 arguments");
                    if (!match_tok(p, TOK_COMMA)) break;
                }
                expect(p, TOK_RPAREN, "')' after test row");
            } else {
                rargs[nra++] = parse_expr(p, 0);
            }
            uint32_t row_nd = ast_new(p->ast, ND_BLOCK, rline);
            ast_set_kids(p->ast, row_nd, rargs, nra);
            if (nrows >= rcap) {
                rcap = rcap ? rcap * 2 : 16;
                rows = (uint32_t *)realloc(rows, rcap * sizeof(uint32_t));
            }
            rows[nrows++] = row_nd;
            if (!match_tok(p, TOK_COMMA)) break;
        }
        expect(p, TOK_RBRACKET, "']' after test table");
    }
    if (match_provide_or_with(p)) parse_provide_bindings(p, binds, &nb, 64);
    uint32_t body = wrap_body_provide(p, parse_block(p), binds, nb, line);
    uint32_t nd = ast_new(p->ast, ND_TEST, line);
    p->ast->nodes[nd].sym = tname;
    p->ast->nodes[nd].a = body;
    p->ast->nodes[nd].b = plist;
    if (nrows > 0) ast_set_kids(p->ast, nd, rows, nrows);
    free(rows);
    return nd;
}

static uint32_t parse_fuzz_decl(Parser *p, uint32_t line) {
    advance(p);
    uint32_t fname = cur_sym(p);
    advance(p);
    uint32_t binds[64];
    uint32_t nb = 0;
    if (match_provide_or_with(p)) parse_provide_bindings(p, binds, &nb, 64);
    uint32_t plist = parse_param_list_node(p, line);
    if (match_provide_or_with(p)) parse_provide_bindings(p, binds, &nb, 64);
    uint32_t body = wrap_body_provide(p, parse_block(p), binds, nb, line);
    uint32_t nd = ast_new(p->ast, ND_FUZZ, line);
    p->ast->nodes[nd].sym = fname;
    p->ast->nodes[nd].a = body;
    p->ast->nodes[nd].b = plist;
    return nd;
}

static uint32_t parse_item(Parser *p);

static uint32_t parse_top_item(Parser *p) {
    uint32_t start = p->cur, nd = parse_item(p);
    NodeKind k = p->ast->nodes[nd].kind;
    // functions have hashes of their own; an incremental build compares these for everything that functions depend on
    if (k == ND_CONST || k == ND_STRUCT || k == ND_ENUM || k == ND_INDUCTIVE) p->ast->nodes[nd].body_hash = hash_token_range(p->tb, start, p->cur);
    return nd;
}

static uint32_t parse_item(Parser *p) {
    uint32_t line = cur_line(p);
    uint16_t flags = parse_fn_modifiers(p);

    TokKind k = peek(p);
    if (k == TOK_FN) return parse_fn_decl(p, flags);

    // Contextual top-level `test "name" ... { ... }` and `fuzz "name" (...) { ... }`
    if (k == TOK_IDENT && peek2(p) == TOK_STR) {
        const char *kw = strpool_get(p->ast->sp, cur_sym(p));
        if (strcmp(kw, "test") == 0) return parse_test_decl(p, line);
        if (strcmp(kw, "fuzz") == 0) return parse_fuzz_decl(p, line);
    }

    if (k == TOK_USE) {
        advance(p);
        uint32_t nd = ast_new(p->ast, ND_USE, line);
        if (peek(p) == TOK_STR) {
            p->ast->nodes[nd].sym = cur_sym(p);
            advance(p);
        } else {
            p->ast->nodes[nd].sym = parse_ident_sym(p);
        }
        if (match_tok(p, TOK_AS)) {
            uint32_t prefix = parse_ident_sym(p);
            p->ast->nodes[nd].sym2 = prefix;
            modules_add_prefix(p->ast->mods, prefix);
        }
        return nd;
    }
    if (k == TOK_DSL_BLOCK || (k == TOK_IDENT && peek2(p) == TOK_DOT && peek3(p) == TOK_DSL_BLOCK)) {
        uint32_t prefix = 0;
        if (k == TOK_IDENT) { prefix = cur_sym(p); advance(p); advance(p); }
        uint32_t nd = parse_dsl_block(p, prefix, line);
        p->ast->nodes[nd].op = 0; // top-level DSL declaration block
        return nd;
    }
    if (k == TOK_IDENT && strcmp(strpool_get(p->ast->sp, cur_sym(p)), "extern") == 0) {
        advance(p);
        uint32_t lib_sym = 0;
        if (peek(p) == TOK_STR) { lib_sym = cur_sym(p); advance(p); }
        else diag_error(p->diag, p->ast->filename, line, "parse_error", "expected shared library string after 'extern'");
        expect(p, TOK_LBRACE, "'{' after extern library name");
        uint32_t *fns = NULL;
        uint32_t nf = 0, fcap = 0;
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            uint16_t efl = FN_FLAG_EXTERN;
            if (match_tok(p, TOK_PUB)) efl |= FN_FLAG_PUB;
            expect(p, TOK_FN, "'fn' inside extern block");
            uint32_t fline = cur_line(p);
            uint32_t fnm = parse_ident_sym(p);
            expect(p, TOK_LPAREN, "'(' in extern fn");
            uint32_t *ps = NULL;
            uint32_t np = 0, pcap = 0;
            while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                uint32_t pline = cur_line(p);
                uint32_t pnm = parse_ident_sym(p);
                expect(p, TOK_COLON, "':' in extern fn param");
                uint32_t pty = parse_type_name(p);
                uint32_t pn = ast_new(p->ast, ND_PARAM, pline);
                p->ast->nodes[pn].sym = pnm;
                p->ast->nodes[pn].sym2 = pty;
                if (np >= pcap) { pcap = pcap ? pcap * 2 : 16; ps = (uint32_t *)realloc(ps, pcap * sizeof(uint32_t)); }
                ps[np++] = pn;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RPAREN, "')' in extern fn");
            uint32_t rty = 0;
            if (match_tok(p, TOK_ARROW)) rty = parse_type_name(p);
            match_tok(p, TOK_SEMI);
            uint32_t fnd = ast_new(p->ast, ND_FN, fline);
            p->ast->nodes[fnd].sym = fnm;
            p->ast->nodes[fnd].sym2 = rty;
            p->ast->nodes[fnd].flags = efl;
            p->ast->nodes[fnd].d = lib_sym;
            ast_set_kids(p->ast, fnd, ps, np);
            free(ps);
            if (nf >= fcap) { fcap = fcap ? fcap * 2 : 16; fns = (uint32_t *)realloc(fns, fcap * sizeof(uint32_t)); }
            fns[nf++] = fnd;
        }
        expect(p, TOK_RBRACE, "'}' after extern block");
        uint32_t nd = ast_new(p->ast, ND_EXTERN, line);
        p->ast->nodes[nd].sym = lib_sym;
        p->ast->nodes[nd].flags = flags;
        ast_set_kids(p->ast, nd, fns, nf);
        free(fns);
        return nd;
    }
    if (k == TOK_IDENT && strcmp(strpool_get(p->ast->sp, cur_sym(p)), "const") == 0) {
        advance(p);
        uint32_t name = parse_ident_sym(p);
        uint32_t ty = 0;
        if (match_tok(p, TOK_COLON)) ty = parse_type_name(p);
        expect(p, TOK_ASSIGN, "'=' in const declaration");
        uint32_t expr = parse_expr(p, 0);
        uint32_t nd = ast_new(p->ast, ND_CONST, line);
        p->ast->nodes[nd].sym = name;
        p->ast->nodes[nd].sym2 = ty;
        p->ast->nodes[nd].a = expr;
        p->ast->nodes[nd].flags = flags;
        return nd;
    }
    if (k == TOK_MOD) {
        advance(p);
        parse_ident_sym(p);
        return ast_new(p->ast, ND_NONE, line);
    }
    if (k == TOK_STRUCT) {
        advance(p);
        uint32_t name = parse_ident_sym(p);
        if (peek(p) != TOK_LBRACE) { // `struct NotFound` has no fields
            uint32_t nd = ast_new(p->ast, ND_STRUCT, line);
            p->ast->nodes[nd].sym = name;
            return nd;
        }
        expect(p, TOK_LBRACE, "'{' after struct name");
        if (peek(p) == TOK_RBRACE) {
            char msg[300];
            snprintf(msg, sizeof(msg), "a struct without fields has no braces: write `struct %s`", strpool_get(p->ast->sp, name));
            diag_error(p->diag, p->ast->filename, line, "empty_braces", msg);
        }
        uint32_t *flds = NULL;
        uint32_t nf = 0, fcap = 0;
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            match_tok(p, TOK_PUB);
            uint32_t fline = cur_line(p);
            uint32_t fname = parse_ident_sym(p);
            expect(p, TOK_COLON, "':' in struct field");
            uint32_t fty = parse_type_name(p);
            uint32_t fn = ast_new(p->ast, ND_FIELD, fline);
            p->ast->nodes[fn].sym = fname;
            p->ast->nodes[fn].sym2 = fty;
            if (match_tok(p, TOK_ASSIGN)) { // the value when a struct literal leaves the field out
                uint32_t value = parse_expr(p, 0);
                p->ast->nodes[fn].a = value;
            }
            if (nf >= fcap) {
                fcap = fcap ? fcap * 2 : 64;
                flds = (uint32_t *)realloc(flds, fcap * sizeof(uint32_t));
            }
            flds[nf++] = fn;
            match_tok(p, TOK_COMMA);
            skip_semis(p);
        }
        expect(p, TOK_RBRACE, "'}' after struct");
        uint32_t nd = ast_new(p->ast, ND_STRUCT, line);
        p->ast->nodes[nd].sym = name;
        ast_set_kids(p->ast, nd, flds, nf);
        free(flds);
        return nd;
    }
    if (k == TOK_ENUM || k == TOK_INDUCTIVE) {
        NodeKind nk = (k == TOK_INDUCTIVE) ? ND_INDUCTIVE : ND_ENUM;
        advance(p);
        uint32_t name = parse_ident_sym(p);
        uint32_t idx_nd = 0;
        uint32_t sort_sym = 0;
        if (nk == ND_INDUCTIVE && match_tok(p, TOK_LPAREN)) {
            uint32_t iparams[16];
            uint32_t nip = 0;
            while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                uint32_t pline = cur_line(p);
                uint32_t pn = ast_new(p->ast, ND_PARAM, pline);
                uint32_t pname = parse_ident_sym(p);
                expect(p, TOK_COLON, "':' in inductive index parameter");
                uint32_t pty = parse_type_name(p);
                p->ast->nodes[pn].sym = pname;
                p->ast->nodes[pn].sym2 = pty;
                if (nip < 16) iparams[nip++] = pn;
                if (!match_tok(p, TOK_COMMA)) break;
            }
            expect(p, TOK_RPAREN, "')' after inductive index parameters");
            idx_nd = ast_new(p->ast, ND_BLOCK, line);
            ast_set_kids(p->ast, idx_nd, iparams, nip);
        }
        if (nk == ND_INDUCTIVE && match_tok(p, TOK_COLON)) {
            sort_sym = parse_type_name(p);
        }
        expect(p, TOK_LBRACE, "'{' after enum/inductive name");
        uint32_t *vars = NULL;
        uint32_t nv = 0, vcap = 0;
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            uint32_t vline = cur_line(p);
            uint32_t vname = parse_ident_sym(p);
            uint32_t vparams[MAX_LIST];
            uint32_t vp = 0;
            if (match_tok(p, TOK_LPAREN)) {
                while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
                    uint32_t pline = cur_line(p);
                    uint32_t pn = ast_new(p->ast, ND_PARAM, pline);
                    if (peek(p) == TOK_IDENT && peek2(p) == TOK_COLON) {
                        p->ast->nodes[pn].sym = parse_ident_sym(p);
                        advance(p);
                        bool is_fn_ty = (peek(p) == TOK_IDENT &&
                                         strcmp(strpool_get(p->ast->sp, cur_sym(p)), "Fn") == 0 &&
                                         peek2(p) == TOK_LT);
                        if (nk == ND_INDUCTIVE && !is_fn_ty &&
                            (peek(p) == TOK_EQ_KW || peek(p) == TOK_AND_KW || peek(p) == TOK_OR_KW ||
                             peek(p) == TOK_NOT_KW || peek(p) == TOK_LPAREN || peek(p) == TOK_INT ||
                             peek(p) == TOK_MINUS ||
                             (peek(p) == TOK_IDENT && !at_plain_type(p)))) {
                            p->ast->nodes[pn].a = parse_prop(p);
                        } else {
                            p->ast->nodes[pn].sym2 = parse_type_name(p);
                        }
                    } else {
                        p->ast->nodes[pn].sym2 = parse_type_name(p);
                    }
                    list_add(p, vparams, &vp, pn);
                    if (vp > 24 && nk == ND_INDUCTIVE) {
                        diag_error(p->diag, p->ast->filename, pline, "proof_limit",
                                   "inductive constructor supports at most 24 fields");
                    }
                    if (!match_tok(p, TOK_COMMA)) break;
                }
                expect(p, TOK_RPAREN, "')'");
            }
            uint32_t ret_idx = 0;
            if (nk == ND_INDUCTIVE && match_tok(p, TOK_COLON)) {
                ret_idx = parse_prop(p);
            }
            uint32_t vn = ast_new(p->ast, ND_VARIANT, vline);
            p->ast->nodes[vn].sym = vname;
            p->ast->nodes[vn].ival = (int64_t)nv;
            p->ast->nodes[vn].a = ret_idx;
            ast_set_kids(p->ast, vn, vparams, vp);
            if (nv >= vcap) {
                vcap = vcap ? vcap * 2 : 64;
                vars = (uint32_t *)realloc(vars, vcap * sizeof(uint32_t));
            }
            vars[nv++] = vn;
            match_tok(p, TOK_COMMA);
            skip_semis(p);
        }
        expect(p, TOK_RBRACE, "'}'");
        uint32_t nd = ast_new(p->ast, nk, line);
        p->ast->nodes[nd].sym = name;
        p->ast->nodes[nd].sym2 = sort_sym;
        p->ast->nodes[nd].a = idx_nd;
        ast_set_kids(p->ast, nd, vars, nv);
        free(vars);
        return nd;
    }
    if (k == TOK_PROOF || k == TOK_AXIOM) {
        bool is_ax = (k == TOK_AXIOM);
        uint32_t sig_start = p->cur;
        advance(p);
        uint32_t name = parse_ident_sym(p);
        expect(p, TOK_LPAREN, "'(' after proof name");
        uint32_t params[MAX_LIST];
        uint32_t np = 0;
        while (peek(p) != TOK_RPAREN && peek(p) != TOK_EOF) {
            uint32_t pline = cur_line(p);
            uint32_t pname = parse_ident_sym(p);
            expect(p, TOK_COLON, "':' in proof parameter");
            uint32_t pty = 0;
            uint32_t pprop = 0;
            // Parameter can be a type `a: Nat` / `f: Fn<A,B>` OR a hypothesis `h: Eq(a, b)` / `h: HasType(g, e, t)`
            bool is_fn_ty = (peek(p) == TOK_IDENT &&
                             strcmp(strpool_get(p->ast->sp, cur_sym(p)), "Fn") == 0 &&
                             peek2(p) == TOK_LT);
            if (!is_fn_ty && (peek(p) == TOK_EQ_KW || peek(p) == TOK_AND_KW || peek(p) == TOK_OR_KW ||
                peek(p) == TOK_NOT_KW || peek(p) == TOK_LPAREN || peek(p) == TOK_INT ||
                peek(p) == TOK_MINUS ||
                (peek(p) == TOK_IDENT && !at_plain_type(p)))) {
                pprop = parse_prop(p);
            } else {
                pty = parse_type_name(p);
            }
            uint32_t pn = ast_new(p->ast, ND_PARAM, pline);
            p->ast->nodes[pn].sym = pname;
            p->ast->nodes[pn].sym2 = pty;
            p->ast->nodes[pn].a = pprop;
            list_add(p, params, &np, pn);
            if (!match_tok(p, TOK_COMMA)) break;
        }
        expect(p, TOK_RPAREN, "')'");
        expect(p, TOK_COLON, "':' before proof goal");
        uint32_t goal = parse_prop(p);
        uint32_t sig_end = p->cur;
        uint32_t body_start = p->cur;
        uint32_t body = 0;
        if (!is_ax) {
            if (match_tok(p, TOK_ASSIGN)) {
                body = parse_expr(p, 0);
            } else {
                body = parse_block(p);
            }
        }
        uint32_t body_end = p->cur;
        uint32_t nd = ast_new(p->ast, ND_PROOF, line);
        p->ast->nodes[nd].sym = name;
        p->ast->nodes[nd].flags = is_ax ? FN_FLAG_AXIOM : 0;
        p->ast->nodes[nd].a = goal;
        p->ast->nodes[nd].b = body;
        p->ast->nodes[nd].sig_hash = hash_token_range(p->tb, sig_start, sig_end);
        p->ast->nodes[nd].body_hash = hash_token_range(p->tb, body_start, body_end);
        ast_set_kids(p->ast, nd, params, np);
        return nd;
    }
    if (k == TOK_IMPL) {
        advance(p);
        TypeParams tparams = parse_type_params(p);
        uint32_t first_ty = parse_type_name(p);
        uint32_t proto_name = 0;
        uint32_t target_ty = first_ty;
        if (match_tok(p, TOK_FOR)) {
            proto_name = first_ty;
            target_ty = parse_type_name(p);
        }
        if (proto_name && !tparams.names && peek(p) != TOK_LBRACE) {
            uint32_t nd = ast_new(p->ast, ND_IMPL, line);
            p->ast->nodes[nd].sym = proto_name;
            p->ast->nodes[nd].sym2 = target_ty;
            p->ast->nodes[nd].op = IMPL_NO_BODY;
            return nd;
        }
        expect(p, TOK_LBRACE, "'{' after the type of an impl");
        uint32_t *methods = NULL;
        uint32_t nm = 0, mcap = 0;
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            uint16_t mflags = parse_fn_modifiers(p) | FN_FLAG_METHOD;
            uint32_t m = parse_fn_decl(p, mflags);
            if (tparams.names) p->ast->nodes[m].d = tparams.names;
            else if (!(p->ast->nodes[m].flags & FN_FLAG_GENERIC)) p->ast->nodes[m].d = target_ty;
            if (tparams.names) p->ast->nodes[m].flags |= FN_FLAG_GENERIC;
            set_type_params(p->ast, m, &tparams);
            if (nm >= mcap) {
                mcap = mcap ? mcap * 2 : 16;
                methods = (uint32_t *)realloc(methods, mcap * sizeof(uint32_t));
            }
            methods[nm++] = m;
            skip_semis(p);
        }
        expect(p, TOK_RBRACE, "'}'");
        uint32_t nd = ast_new(p->ast, ND_IMPL, line);
        p->ast->nodes[nd].sym = proto_name;
        p->ast->nodes[nd].sym2 = target_ty;
        if (tparams.names) {
            const char *names = strpool_get(p->ast->sp, tparams.names);
            char want[300], msg[700];
            snprintf(want, sizeof(want), "Vec<%s>", names);
            snprintf(msg, sizeof(msg), "`impl<%s>` can only be for `%s`", names, want);
            if (strcmp(strpool_get(p->ast->sp, target_ty), want) != 0) diag_error(p->diag, p->ast->filename, line, "generic_impl", msg);
            p->ast->nodes[nd].flags = FN_FLAG_GENERIC;
            set_type_params(p->ast, nd, &tparams);
        }
        if (nm > 0) ast_set_kids(p->ast, nd, methods, nm);
        free(methods);
        return nd;
    }
    if (k == TOK_PROTO) {
        advance(p);
        uint32_t name = parse_ident_sym(p);
        expect(p, TOK_LBRACE, "'{' after the name of a proto");
        uint32_t *methods = NULL;
        uint32_t nm = 0, cap = 0;
        while (peek(p) != TOK_RBRACE && peek(p) != TOK_EOF) {
            uint32_t m = parse_fn_decl(p, 0);
            if (nm >= cap) {
                cap = cap ? cap * 2 : 16;
                methods = (uint32_t *)realloc(methods, cap * sizeof(uint32_t));
            }
            methods[nm++] = m;
            skip_semis(p);
        }
        expect(p, TOK_RBRACE, "'}'");
        uint32_t nd = ast_new(p->ast, ND_PROTO, line);
        p->ast->nodes[nd].sym = name;
        if (nm > 0) ast_set_kids(p->ast, nd, methods, nm);
        free(methods);
        return nd;
    }
    if (k == TOK_FACT) {
        advance(p);
        uint32_t rel = parse_ident_sym(p);
        expect(p, TOK_LPAREN, "'('");
        uint32_t a = parse_expr(p, 0);
        expect(p, TOK_COMMA, "','");
        uint32_t b = parse_expr(p, 0);
        expect(p, TOK_RPAREN, "')'");
        uint32_t nd = ast_new(p->ast, ND_FACT, line);
        p->ast->nodes[nd].sym = rel;
        p->ast->nodes[nd].a = a;
        p->ast->nodes[nd].b = b;
        return nd;
    }
    if (k == TOK_RULE) {
        advance(p);
        uint32_t head_rel = parse_ident_sym(p);
        expect(p, TOK_LPAREN, "'('");
        uint32_t hx = parse_ident_sym(p);
        expect(p, TOK_COMMA, "','");
        uint32_t hy = parse_ident_sym(p);
        expect(p, TOK_RPAREN, "')'");
        expect(p, TOK_HORN, "':-' in rule");
        uint32_t atoms[8];
        uint32_t na = 0;
        for (;;) {
            uint32_t aline = cur_line(p);
            uint32_t arel = parse_ident_sym(p);
            expect(p, TOK_LPAREN, "'('");
            uint32_t ax = parse_ident_sym(p);
            expect(p, TOK_COMMA, "','");
            uint32_t ay = parse_ident_sym(p);
            expect(p, TOK_RPAREN, "')'");
            uint32_t at = ast_new(p->ast, ND_FIELD, aline);
            p->ast->nodes[at].sym = arel;
            p->ast->nodes[at].a = ax;
            p->ast->nodes[at].b = ay;
            if (na < 8) atoms[na++] = at;
            if (!match_tok(p, TOK_COMMA)) break;
        }
        uint32_t nd = ast_new(p->ast, ND_RULE, line);
        p->ast->nodes[nd].sym = head_rel;
        p->ast->nodes[nd].a = hx;
        p->ast->nodes[nd].b = hy;
        ast_set_kids(p->ast, nd, atoms, na);
        return nd;
    }
    // Allow top-level scripting statements (zero-boilerplate JS/TS-style scripts!)
    return parse_stmt(p);
}

static bool is_top_decl_kind(uint8_t k) {
    return k == ND_FN || k == ND_STRUCT || k == ND_ENUM || k == ND_INDUCTIVE ||
           k == ND_PROOF || k == ND_IMPL || k == ND_PROTO ||
           k == ND_FACT || k == ND_RULE || k == ND_USE ||
           k == ND_DSL_BLOCK || k == ND_TEST || k == ND_FUZZ || k == ND_CONST || k == ND_EXTERN;
}

// `fn main(args: Vec<str>) { .. }` becomes `fn main() { let args: Vec<str> = __rama_args(); .. }`
static void take_main_args(Ast *ast, uint32_t fn) {
    uint32_t body = ast->nodes[fn].a;
    if (ast->nodes[fn].kids_len != 1 || body == 0) return;
    uint32_t arg = ast->kids[ast->nodes[fn].kids_off];
    uint32_t call = ast_new(ast, ND_CALL, ast->nodes[arg].line);
    ast->nodes[call].sym = strpool_intern_cstr(ast->sp, "__rama_args");
    uint32_t first = ast_new(ast, ND_LET, ast->nodes[arg].line);
    ast->nodes[first].sym = ast->nodes[arg].sym;
    ast->nodes[first].sym2 = ast->nodes[arg].sym2;
    ast->nodes[first].a = call;
    uint32_t n = ast->nodes[body].kids_len;
    uint32_t *all = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    all[0] = first;
    memcpy(all + 1, ast->kids + ast->nodes[body].kids_off, n * sizeof(uint32_t));
    ast_set_kids(ast, body, all, n + 1);
    ast_set_kids(ast, fn, all, 0);
    free(all);
}

uint32_t parse_program(Ast *ast, const TokenBuf *tb, Diag *diag) {
    Parser p = { .ast = ast, .tb = tb, .diag = diag, .cur = 0 };
    uint32_t cap = 256, n = 0;
    uint32_t *items = (uint32_t *)malloc(cap * sizeof(uint32_t));
    uint32_t scap = 64, ns = 0;
    uint32_t *script_stmts = (uint32_t *)malloc(scap * sizeof(uint32_t));
    bool has_main = false;
    uint32_t main_sym = strpool_intern_cstr(ast->sp, "main");

    while (peek(&p) != TOK_EOF) {
        skip_semis(&p);
        if (peek(&p) == TOK_EOF) break;
        uint32_t before = p.cur;
        uint32_t it = parse_top_item(&p);
        if (p.cur == before && peek(&p) != TOK_EOF) advance(&p);
        uint8_t ik = ast->nodes[it].kind;
        if (ik != ND_NONE) {
            if (is_top_decl_kind(ik)) {
                if (ik == ND_FN && ast->nodes[it].sym == main_sym) { has_main = true; take_main_args(ast, it); }
                if (n >= cap) { cap *= 2; items = (uint32_t *)realloc(items, cap * sizeof(uint32_t)); }
                items[n++] = it;
            } else {
                if (ns >= scap) { scap *= 2; script_stmts = (uint32_t *)realloc(script_stmts, scap * sizeof(uint32_t)); }
                script_stmts[ns++] = it;
            }
        }
        skip_semis(&p);
    }

    // Auto-wrap top-level script statements into implicit `fn main() -> i64` when no explicit `main` exists!
    if (ns > 0 && !has_main) {
        uint32_t ret0 = ast_new(ast, ND_RETURN, 1);
        uint32_t z = ast_new(ast, ND_INT, 1);
        ast->nodes[z].ival = 0;
        ast->nodes[ret0].a = z;
        if (ns >= scap) { scap *= 2; script_stmts = (uint32_t *)realloc(script_stmts, scap * sizeof(uint32_t)); }
        script_stmts[ns++] = ret0;

        uint32_t blk = ast_new(ast, ND_BLOCK, 1);
        ast_set_kids(ast, blk, script_stmts, ns);

        uint32_t mfn = ast_new(ast, ND_FN, 1);
        ast->nodes[mfn].sym = main_sym;
        ast->nodes[mfn].sym2 = strpool_intern_cstr(ast->sp, "i64");
        ast->nodes[mfn].a = blk;
        if (n >= cap) { cap *= 2; items = (uint32_t *)realloc(items, cap * sizeof(uint32_t)); }
        items[n++] = mfn;
    }

    uint32_t root = ast_new(ast, ND_PROGRAM, 1);
    ast_set_kids(ast, root, items, n);
    free(items);
    free(script_stmts);
    return root;
}

static char *read_file_text(const char *path, uint32_t *out_len) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0) { close(fd); return NULL; }
    size_t sz = (size_t)st.st_size;
    char *buf = (char *)malloc(sz + 64);
    size_t done = 0;
    while (done < sz) {
        ssize_t r = read(fd, buf + done, sz - done);
        if (r <= 0) break;
        done += (size_t)r;
    }
    close(fd);
    memset(buf + done, 0, 64);
    *out_len = (uint32_t)done;
    return buf;
}

typedef struct {
    uint32_t *v;
    uint32_t n, cap;
} NodeList;

static void nodes_push(NodeList *l, uint32_t nd) {
    if (l->n >= l->cap) {
        l->cap = l->cap ? l->cap * 2 : 256;
        l->v = (uint32_t *)realloc(l->v, l->cap * sizeof(uint32_t));
    }
    l->v[l->n++] = nd;
}

typedef struct {
    Ast *ast;
    Diag *diag;
    uint32_t *lines, *tokens;
    uint32_t in_ext; // how many extensions are being loaded
} Loader;

static void load_uses(Loader *ld, uint32_t mod, uint32_t froot, const char *fsrc, NodeList *out);

// Items that a program gets from an extension. Its hooks, its proofs, and the private functions that only these call
// run only in the compiler.
static bool is_runtime_item(const Node *n) {
    return n->kind == ND_STRUCT || n->kind == ND_PROTO || n->kind == ND_ENUM || n->kind == ND_IMPL || n->kind == ND_EXTERN || n->kind == ND_CONST ||
           (n->kind == ND_FN && (n->flags & (FN_FLAG_PUB | FN_FLAG_KEPT)) && !(n->flags & FN_FLAG_COMPTIME));
}

static void keep_named(Ast *ast, uint32_t nd, const NodeList *fns) {
    if (!nd) return;
    Node n = ast->nodes[nd];
    if (n.kind == ND_CALL || n.kind == ND_IDENT) {
        for (uint32_t i = 0; i < fns->n; i++) {
            Node *fn = &ast->nodes[fns->v[i]];
            if (fn->sym != n.sym || is_runtime_item(fn)) continue;
            fn->flags |= FN_FLAG_KEPT;
            keep_named(ast, fns->v[i], fns);
        }
    }
    keep_named(ast, n.a, fns);
    keep_named(ast, n.b, fns);
    keep_named(ast, n.c, fns);
    for (uint32_t i = 0; i < n.kids_len; i++) {
        uint32_t kid = ast->kids[n.kids_off + i];
        if (i > 0 || kid != n.a) keep_named(ast, kid, fns);
    }
}

// Keeps the private functions that the runtime items call, directly or through each other.
static void keep_called(Ast *ast, const NodeList *items) {
    NodeList fns = { 0 };
    for (uint32_t i = 0; i < items->n; i++) {
        const Node *n = &ast->nodes[items->v[i]];
        if (n->kind == ND_FN && !is_runtime_item(n) && !(n->flags & FN_FLAG_COMPTIME)) nodes_push(&fns, items->v[i]);
    }
    for (uint32_t i = 0; i < items->n && fns.n; i++) {
        const Node *n = &ast->nodes[items->v[i]];
        if (is_runtime_item(n) && !(n->flags & FN_FLAG_KEPT)) keep_named(ast, items->v[i], &fns);
    }
    free(fns.v);
}

// Adds the other items of a module that only extensions used so far, and of the modules it uses.
static void load_rest(Loader *ld, uint32_t mod, NodeList *out) {
    Module *m = &ld->ast->mods->list[mod];
    if (!m->partial) return;
    m->partial = false;
    for (uint32_t i = 0; i < m->n_uses; i++) load_rest(ld, m->uses[i].target, out);
    for (uint32_t i = 0; i < m->n_items; i++) {
        if (!is_runtime_item(&ld->ast->nodes[m->items[i]])) nodes_push(out, m->items[i]);
    }
}

// Loads the module in a file once. Returns false when the file cannot be read.
static bool load_module(Loader *ld, uint32_t mod, NodeList *out) {
    Ast *ast = ld->ast;
    Module *m = &ast->mods->list[mod];
    if (m->loaded) {
        if (ld->in_ext == 0) load_rest(ld, mod, out);
        return true;
    }
    uint32_t len = 0;
    char *src = read_file_text(m->path, &len);
    if (!src) return false;
    m->loaded = true;
    TokenBuf tb;
    lex_init(&tb, src, len, m->path);
    lex_all(&tb, ast->sp, ld->diag);
    if (ld->lines) *ld->lines += tb.line[tb.count ? tb.count - 1 : 0];
    if (ld->tokens) *ld->tokens += tb.count;
    m->from = ast->count;
    uint32_t root = parse_program(ast, &tb, ld->diag);
    m->to = ast->count;
    for (uint32_t i = 0; i < ast->nodes[root].kids_len; i++) {
        const Node *n = &ast->nodes[ast->kids[ast->nodes[root].kids_off + i]];
        if (n->kind == ND_FN && (n->flags & FN_FLAG_COMPTIME)) m->is_ext = true;
    }
    bool is_ext = m->is_ext; // the list of modules can move
    NodeList all = { 0 };
    ld->in_ext += is_ext;
    load_uses(ld, mod, root, src, &all);
    ld->in_ext -= is_ext;
    if (ld->in_ext > 0 && !is_ext) ast->mods->list[mod].partial = true;
    if (is_ext) keep_called(ast, &all);
    for (uint32_t i = 0; i < all.n; i++) {
        if (!is_ext || is_runtime_item(&ast->nodes[all.v[i]])) nodes_push(out, all.v[i]);
    }
    free(all.v);
    lex_free(&tb);
    free(src);
    return true;
}

// Loads what a parsed file uses, runs its extensions, and appends all items to `out`, its own items last.
static void load_uses(Loader *ld, uint32_t mod, uint32_t froot, const char *fsrc, NodeList *out) {
    Ast *ast = ld->ast;
    const char *fpath = ast->mods->list[mod].path; // stays in place when the list of modules moves
    char dir[1024], full[1024], req_ver[64];
    rama_dirname(fpath, dir, sizeof(dir));

    NodeList own = { 0 };
    for (uint32_t i = 0; i < ast->nodes[froot].kids_len; i++) {
        uint32_t nd = ast->kids[ast->nodes[froot].kids_off + i];
        if (ast->nodes[nd].kind != ND_USE) { nodes_push(&own, nd); continue; }
        uint32_t line = ast->nodes[nd].line;
        req_ver[0] = '\0';
        if (!rama_resolve_use(strpool_get(ast->sp, ast->nodes[nd].sym), dir, ast->mods->main_dir, full, sizeof(full), req_ver, sizeof(req_ver),
                              ld->diag, fpath, line)) continue;
        uint32_t target = modules_find(ast->mods, full);
        if (!load_module(ld, target, out)) {
            char msg[1100];
            snprintf(msg, sizeof(msg), "cannot read `%s`", full);
            diag_error(ld->diag, fpath, line, "unresolved_use", msg);
            continue;
        }
        modules_add_use(ast->mods, mod, target, ast->nodes[nd].sym2, line);
        if (!ast->mods->list[target].is_ext) continue;
        // Keep ND_USE in THIS file's local scope only (op=1, sym=path, sym2=prefix, d=req_ver_sym)
        ast->nodes[nd].sym = strpool_intern_cstr(ast->sp, ast->mods->list[target].path);
        ast->nodes[nd].d = req_ver[0] ? strpool_intern_cstr(ast->sp, req_ver) : 0;
        ast->nodes[nd].op = 1;
        nodes_push(&own, nd);
    }

    // Run THIS file's own versioned extensions (`dsl!` expansion + `ext_check`) before its items join the program
    ast_set_kids(ast, froot, own.v, own.n);
    free(own.v);
    if (!ld->diag->had_error) ext_process_file_ast(ast, mod, froot, fsrc, fpath, ld->diag);
    uint32_t n = ast->nodes[froot].kids_len;
    const uint32_t *items = ast->kids + ast->nodes[froot].kids_off;
    modules_set_items(ast->mods, mod, items, n);
    for (uint32_t i = 0; i < n; i++) nodes_push(out, items[i]);
}

bool resolve_imports(Ast *ast, uint32_t root, const char *root_src, const char *main_dir,
                     bool no_prelude, Diag *diag, uint32_t *out_lines, uint32_t *out_tokens) {
    Loader ld = { ast, diag, out_lines, out_tokens, 0 };
    NodeList all = { 0 };
    uint32_t main_mod = modules_find(ast->mods, ast->filename ? ast->filename : ".");
    ast->mods->main = main_mod;
    ast->mods->main_dir = strdup(main_dir);
    ast->mods->list[main_mod].loaded = true;
    ast->mods->list[main_mod].to = ast->count; // the main file is parsed before any other

    // Optionally prepend std/prelude.rama if found
    char prelude[1024], dir[1024];
    rama_dirname(ast->mods->list[main_mod].path, dir, sizeof(dir));
    if (!no_prelude && rama_find_std("std/prelude.rama", dir, main_dir, prelude, sizeof(prelude))) {
        uint32_t pre = modules_find(ast->mods, prelude);
        if (pre != main_mod) ast->mods->prelude = (int32_t)pre;
        load_module(&ld, pre, &all);
        strcpy(strrchr(prelude, '/') + 1, "float.rama"); // text of fractions
        load_module(&ld, modules_find(ast->mods, prelude), &all);
    }

    load_uses(&ld, main_mod, root, root_src, &all);
    ast_set_kids(ast, root, all.v, all.n);
    free(all.v);
    return !diag->had_error;
}
