// Writes the body of `impl Data for Hut`, which has none in the source. Twin of stage1/derive.rama.
#include "rama.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint32_t decl; int32_t module; } Found;

static const char *name_of(const Ast *ast, uint32_t sym) { return strpool_get(ast->sp, sym); }

static uint32_t module_of(const Ast *ast, uint32_t item) {
    for (uint32_t m = 0; m < ast->mods->count; m++) {
        for (uint32_t i = 0; i < ast->mods->list[m].n_items; i++) if (ast->mods->list[m].items[i] == item) return m;
    }
    return ast->mods->main;
}

static Found search(const Ast *ast, uint32_t m, uint32_t sym, uint8_t *seen) {
    if (seen[m]) return (Found){ 0, -1 };
    seen[m] = 1;
    const Module *mod = &ast->mods->list[m];
    for (uint32_t i = 0; i < mod->n_items; i++) {
        const Node *n = &ast->nodes[mod->items[i]];
        if (n->sym == sym && (n->kind == ND_STRUCT || n->kind == ND_ENUM || n->kind == ND_PROTO)) return (Found){ mod->items[i], (int32_t)m };
    }
    for (uint32_t i = 0; i < mod->n_uses; i++) {
        if (mod->uses[i].prefix) continue;
        Found f = search(ast, mod->uses[i].target, sym, seen);
        if (f.decl) return f;
    }
    return (Found){ 0, -1 };
}

// The type `name`, which can have a prefix, as module `from` sees it
static Found find_type(Ast *ast, uint32_t from, const char *name) {
    uint8_t *seen = (uint8_t *)calloc(ast->mods->count + 1, 1);
    const char *dot = strchr(name, '.');
    Found out = { 0, -1 };
    if (!dot) {
        out = search(ast, from, strpool_intern_cstr(ast->sp, name), seen);
    } else {
        uint32_t prefix = strpool_intern(ast->sp, name, (uint32_t)(dot - name)), sym = strpool_intern_cstr(ast->sp, dot + 1);
        const Module *mod = &ast->mods->list[from];
        for (uint32_t i = 0; i < mod->n_uses; i++) {
            if (mod->uses[i].prefix == prefix) { out = search(ast, mod->uses[i].target, sym, seen); break; }
        }
    }
    free(seen);
    return out;
}

static void write_struct(FILE *out, const Ast *ast, Node decl, const char *name) {
    const uint32_t *kids = &ast->kids[decl.kids_off];
    fprintf(out, "impl __ext.Data for %s { fn to_data(self) -> __ext.Value = __ext.Record([", name);
    for (uint32_t i = 0; i < decl.kids_len; i++) fprintf(out, "%s\"%s\"", i ? ", " : "", name_of(ast, ast->nodes[kids[i]].sym));
    fprintf(out, "], [");
    for (uint32_t i = 0; i < decl.kids_len; i++) fprintf(out, "%sself.%s.to_data()", i ? ", " : "", name_of(ast, ast->nodes[kids[i]].sym));
    fprintf(out, "]); fn from_data(v: __ext.Value) -> %s | __ext.DataError { __ext.check_record(v)?; return %s", name, name);
    for (uint32_t i = 0; i < decl.kids_len; i++) {
        const Node *f = &ast->nodes[kids[i]];
        const char *field = name_of(ast, f->sym), *type = name_of(ast, f->sym2);
        fprintf(out, "%s%s: __ext.read_field%s<%s>(v, \"%s\"%s)?", i ? ", " : " { ", field, f->a ? "_or" : "", type, field, f->a ? ", __default" : "");
    }
    fprintf(out, "%s } }", decl.kids_len ? " }" : "");
}

// `Closed` is written as `"Closed"`, `Circle(r)` as `{"Circle": r}`, and `Box(w, h)` as `{"Box": [w, h]}`.
static void write_enum(FILE *out, const Ast *ast, Node decl, const char *name) {
    fprintf(out, "impl __ext.Data for %s { fn to_data(self) -> __ext.Value { return match self { ", name);
    for (uint32_t i = 0; i < decl.kids_len; i++) {
        Node v = ast->nodes[ast->kids[decl.kids_off + i]];
        const char *variant = name_of(ast, v.sym);
        if (!v.kids_len) { fprintf(out, "%s => __ext.Text(\"%s\"),\n", variant, variant); continue; }
        fprintf(out, "%s(", variant);
        for (uint32_t j = 0; j < v.kids_len; j++) fprintf(out, "%sa%u", j ? ", " : "", j);
        fprintf(out, ") => __ext.Record([\"%s\"], [%s", variant, v.kids_len > 1 ? "__ext.List([" : "");
        for (uint32_t j = 0; j < v.kids_len; j++) fprintf(out, "%sa%u.to_data()", j ? ", " : "", j);
        fprintf(out, "%s]),\n", v.kids_len > 1 ? "])" : "");
    }
    fprintf(out, "} }\nfn from_data(v: __ext.Value) -> %s | __ext.DataError { let name = __ext.variant_name(v)\n", name);
    for (uint32_t i = 0; i < decl.kids_len; i++) {
        Node v = ast->nodes[ast->kids[decl.kids_off + i]];
        const char *variant = name_of(ast, v.sym);
        fprintf(out, "if name == \"%s\" { __ext.check_variant(v, name, %u)?; return %s", variant, v.kids_len, variant);
        for (uint32_t j = 0; j < v.kids_len; j++) {
            fprintf(out, "%s__ext.read_as<%s>(__ext.variant_value(v)", j ? ", " : "(", name_of(ast, ast->nodes[ast->kids[v.kids_off + j]].sym2));
            if (v.kids_len > 1) fprintf(out, ".at(%u)", j);
            fprintf(out, ")?");
        }
        fprintf(out, "%s }\n", v.kids_len ? ")" : "");
    }
    fprintf(out, "return __ext.wrong(\"");
    for (uint32_t i = 0; i < decl.kids_len; i++) {
        fprintf(out, "%s`%s`", i == 0 ? "" : i + 1 == decl.kids_len ? " or " : ", ", name_of(ast, ast->nodes[ast->kids[decl.kids_off + i]].sym));
    }
    fprintf(out, "\", v) } }");
}

// Puts the default values of the fields where the generated text says `__default`.
static void fill_defaults(Ast *ast, Node decl, uint32_t first) {
    uint32_t mark = strpool_intern_cstr(ast->sp, "__default"), end = ast->count, at = first;
    for (uint32_t i = 0; decl.kind == ND_STRUCT && i < decl.kids_len; i++) {
        uint32_t value = ast->nodes[ast->kids[decl.kids_off + i]].a;
        if (!value) continue;
        while (at < end && !(ast->nodes[at].kind == ND_IDENT && ast->nodes[at].sym == mark)) at++;
        if (at == end) return;
        uint32_t copy = sema_clone_ast_subst(ast, value, NULL, NULL, 0);
        ast->nodes[at++] = ast->nodes[copy];
    }
}

static void derive_impl(Ast *ast, uint32_t nd, Diag *diag) {
    ast->nodes[nd].op = 0;
    const char *proto = name_of(ast, ast->nodes[nd].sym), *type = name_of(ast, ast->nodes[nd].sym2), *end = "std/data.rama";
    uint32_t line = ast->nodes[nd].line, from = module_of(ast, nd);
    Found home = find_type(ast, from, proto), decl = find_type(ast, from, type);
    const char *path = home.decl ? ast->mods->list[home.module].path : "";
    bool is_data = strlen(path) >= strlen(end) && strcmp(path + strlen(path) - strlen(end), end) == 0;
    char msg[600];
    if (!is_data || !decl.decl || ast->nodes[decl.decl].kind == ND_PROTO) {
        int n = snprintf(msg, sizeof(msg), "`impl %s for %s` needs its functions in `{ .. }`: ", proto, type);
        if (!is_data) snprintf(msg + n, sizeof(msg) - (size_t)n, "only those of `Data` in `std/data` follow from the fields");
        else snprintf(msg + n, sizeof(msg) - (size_t)n, "`%s` is neither a struct nor an enum", type);
        diag_error(diag, ast->filename, line, "missing_body", msg);
        return;
    }
    char *text = NULL;
    size_t len = 0;
    FILE *out = open_memstream(&text, &len);
    Node d = ast->nodes[decl.decl];
    if (d.kind == ND_STRUCT) write_struct(out, ast, d, name_of(ast, d.sym));
    else write_enum(out, ast, d, name_of(ast, d.sym));
    fclose(out);
    TokenBuf tb;
    lex_init(&tb, text, (uint32_t)len, ast->filename);
    lex_all(&tb, ast->sp, diag);
    uint32_t first = ast->count, root = parse_program(ast, &tb, diag);
    lex_free(&tb);
    fill_defaults(ast, d, first);
    for (uint32_t i = first; i < ast->count; i++) ast->nodes[i].line = line;
    modules_mark_generated(ast->mods, path, text, first, ast->count);
    free(text);
    if (diag->had_error) return;
    Node made = ast->nodes[ast->kids[ast->nodes[root].kids_off]];
    ast->nodes[nd].kids_off = made.kids_off;
    ast->nodes[nd].kids_len = made.kids_len;
    Modules *m = ast->mods;
    m->derived = (uint32_t *)realloc(m->derived, (m->n_derived + 2) * sizeof(uint32_t));
    m->derived[m->n_derived++] = nd;
    m->derived[m->n_derived++] = (uint32_t)decl.module; // names in the body mean what they mean there
}

// Completes every `impl` without a body. Returns false after an error.
bool derive_impls(Ast *ast, uint32_t root, Diag *diag) {
    uint32_t n = ast->nodes[root].kids_len;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t nd = ast->kids[ast->nodes[root].kids_off + i];
        if (ast->nodes[nd].kind == ND_IMPL && ast->nodes[nd].op == IMPL_NO_BODY) derive_impl(ast, nd, diag);
    }
    return !diag->had_error;
}
