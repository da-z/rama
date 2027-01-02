#include "rama.h"
#include <ctype.h>
#include <dirent.h>
#include <fcntl.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

// =============================================================================
// Rama Lean Stage-0 Bootstrap Compiler (`rama` / `ramac0`)
// Strictly minimal core compiler:
//   - Instant-JIT scripting:  rama <script.rama> [args...]  |  rama -e '<expr|stmts>'
//   - AOT / Incremental:      rama build <file.rama> [-o out] [--target T] [--incremental]
//   - Verification & Proofs:  rama check | verify | prove <file.rama>
//   - Canonical Formatting:   rama fmt [--check] [path...]
// All higher-level tools (Git, SQL, JSON/jq, XML, Docs, Spec Fuzzer, Syntax Gen)
// are specified and implemented in pure Rama!
// =============================================================================

static char *slurp_file(const char *path, uint32_t *out_len) {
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

static bool ends_with(const char *s, const char *suf) {
    size_t sl = strlen(s), sufl = strlen(suf);
    return sl >= sufl && strcmp(s + sl - sufl, suf) == 0;
}

static bool is_bare_expr(const char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    if (!*s) return false;
    static const char *const stmts[] = {
        "fn ", "pub ", "total ", "checkfree ", "comptime ", "trusted ", "struct ", "enum ",
        "inductive ", "proof ", "impl ", "proto ", "fact ", "rule ",
        "use ", "let ", "mut ", "while ", "for ", "loop ", "return ", "region ",
        "provide ", "print(", "println(", "eprint(", "eprintln(", "print_int(", NULL
    };
    for (int i = 0; stmts[i]; i++) {
        if (strncmp(s, stmts[i], strlen(stmts[i])) == 0) return false;
    }
    bool in_str = false;
    bool in_chr = false;
    for (const char *p = s; *p; p++) {
        if (in_str) {
            if (*p == '\\' && p[1]) { p++; continue; }
            if (*p == '"') in_str = false;
            continue;
        }
        if (in_chr) {
            if (*p == '\\' && p[1]) { p++; continue; }
            if (*p == '\'') in_chr = false;
            continue;
        }
        if (*p == '"') { in_str = true; continue; }
        if (*p == '\'') { in_chr = true; continue; }
        if (*p == ';' || *p == '\n') return false;
    }
    return true;
}

static int eval_snippet(const char *code, int run_argc, char **run_argv) {
    size_t clen = strlen(code);
    char *src = (char *)malloc(clen + 96);
    uint32_t slen = is_bare_expr(code)
        ? (uint32_t)snprintf(src, clen + 96, "let __rama_eval = (%s)\nprintln(f\"{__rama_eval}\")\n", code)
        : (uint32_t)snprintf(src, clen + 96, "%s\n", code);
    CompileOpts opts;
    memset(&opts, 0, sizeof(opts));
    opts.input_path = "<eval>";
    opts.opt_level = 2;
    opts.strict_proofs = true;
    opts.jit_run = true;
    opts.allow_unformatted = true;
    opts.run_argc = run_argc;
    opts.run_argv = run_argv;
    int rc = 0;
    bool ok = rama_compile_source_buffer(src, slen, "<eval>", &opts, &rc);
    free(src);
    return ok ? rc : 1;
}

static void print_usage(void) {
    fprintf(stderr,
            "rama " RAMA_VERSION " (lean stage0 bootstrap compiler)\n"
            "Usage:\n"
            "  rama <script.rama> [args...]                  Run script via instant JIT\n"
            "  rama -e '<expr|stmts>' [-- args...]           Evaluate expression or script via JIT\n"
            "  rama build <file.rama> [-o out] [--target T] [-O0|-O2] [--incremental] [--allow-unformatted] [--stats]\n"
            "  rama run <file.rama> [--no-prelude] [--stats] [-- args...]\n"
            "  rama check | verify <file.rama> [--allow-unformatted] [--no-prelude] [--stats]\n"
            "  rama prove <file.rama> [--allow-sorry] [--no-prelude] [--stats]\n"
            "  rama test <file.rama> [--filter S] [--seed N] [--fuzz-runs N] [--json] [--list] [--allow-unformatted]\n"
            "  rama fmt [--check] [path...]\n"
            "  rama version\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { print_usage(); return 2; }
    const char *cmd = argv[1];

    if (strcmp(cmd, "version") == 0 || strcmp(cmd, "--version") == 0 || strcmp(cmd, "-V") == 0) {
        printf("rama " RAMA_VERSION " (lean stage0 C23, targets: x86_64-linux, aarch64-linux, riscv64-embedded, wasm32, spirv, ptx)\n");
        return 0;
    }
    if (strcmp(cmd, "help") == 0 || strcmp(cmd, "--help") == 0 || strcmp(cmd, "-h") == 0) {
        print_usage();
        return 0;
    }
    if (strcmp(cmd, "-e") == 0 || strcmp(cmd, "--eval") == 0) {
        if (argc < 3) { fprintf(stderr, "error: -e requires an expression or script\n"); return 2; }
        char *jit_av[128];
        int jit_ac = 0;
        jit_av[jit_ac++] = (char *)"<eval>";
        for (int i = 3; i < argc && jit_ac < 127; i++) {
            if (strcmp(argv[i], "--") == 0) continue;
            jit_av[jit_ac++] = argv[i];
        }
        jit_av[jit_ac] = NULL;
        int rc = eval_snippet(argv[2], jit_ac, jit_av);
        rama_gpu_shutdown();
        return rc;
    }
    if (strcmp(cmd, "fmt") == 0) return rama_cmd_fmt(argc, argv);

    CompileOpts opts;
    memset(&opts, 0, sizeof(opts));
    opts.opt_level = 2;
    opts.strict_proofs = true;

    char default_out[1024] = "a.out";
    char default_cache[1060];
    int run_arg_start = argc;

    if (strcmp(cmd, "build") == 0) {
        /* enforces canonical formatting by default */
    } else if (strcmp(cmd, "run") == 0) {
        opts.jit_run = true;
        opts.allow_unformatted = true;
    } else if (strcmp(cmd, "check") == 0 || strcmp(cmd, "verify") == 0) {
        opts.check_only = true;
    } else if (strcmp(cmd, "prove") == 0) {
        opts.prove_only = true;
        opts.check_only = true;
        opts.allow_unformatted = true;
    } else if (strcmp(cmd, "test") == 0) {
        opts.test_mode = true;
        opts.jit_run = true;
        opts.allow_unformatted = true;
        opts.test_seed = 1337;
        opts.fuzz_runs = 1000;
    } else {
        struct stat cmd_st;
        bool is_direct_script = (cmd[0] != '-' && (ends_with(cmd, ".rama") || (stat(cmd, &cmd_st) == 0 && S_ISREG(cmd_st.st_mode))));
        if (is_direct_script) {
            opts.jit_run = true;
            opts.allow_unformatted = true;
            opts.input_path = cmd;
            run_arg_start = 2;
        } else {
            fprintf(stderr, "unknown command: '%s'\n", cmd);
            print_usage();
            return 2;
        }
    }
    bool is_direct_script = (opts.input_path != NULL);

    if (!is_direct_script) {
        for (int i = 2; i < argc; i++) {
            if (strcmp(argv[i], "--") == 0) { run_arg_start = i + 1; break; }
            else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) opts.output_path = argv[++i];
            else if (strcmp(argv[i], "--target") == 0 && i + 1 < argc) opts.target = argv[++i];
            else if (strcmp(argv[i], "-O0") == 0) opts.opt_level = 0;
            else if (strcmp(argv[i], "-O2") == 0 || strcmp(argv[i], "-O3") == 0) opts.opt_level = 2;
            else if (strcmp(argv[i], "--incremental") == 0 || strcmp(argv[i], "-i") == 0) opts.incremental = true;
            else if (strcmp(argv[i], "--no-prelude") == 0) opts.no_prelude = true;
            else if (strcmp(argv[i], "--stats") == 0) opts.stats = true;
            else if (strcmp(argv[i], "--allow-sorry") == 0) opts.strict_proofs = false;
            else if (strcmp(argv[i], "--emit-cert") == 0 && i + 1 < argc) opts.emit_cert_path = argv[++i];
            else if (strncmp(argv[i], "--emit-cert=", 12) == 0) opts.emit_cert_path = argv[i] + 12;
            else if (strcmp(argv[i], "--allow-unformatted") == 0) opts.allow_unformatted = true;
            else if (strcmp(argv[i], "--filter") == 0 && i + 1 < argc) opts.test_filter = argv[++i];
            else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) { opts.test_seed = strtoll(argv[++i], NULL, 10); opts.has_test_seed = true; }
            else if (strcmp(argv[i], "--fuzz-runs") == 0 && i + 1 < argc) { opts.fuzz_runs = strtoll(argv[++i], NULL, 10); opts.has_fuzz_runs = true; }
            else if (strcmp(argv[i], "--json") == 0) opts.test_json = true;
            else if (strcmp(argv[i], "--list") == 0) opts.test_list = true;
            else if (argv[i][0] != '-' && !opts.input_path) opts.input_path = argv[i];
            else if (opts.jit_run && !opts.test_mode && opts.input_path) { run_arg_start = i; break; }
            else { fprintf(stderr, "unknown option: %s\n", argv[i]); return 2; }
        }
    }

    if (opts.test_mode && opts.no_prelude) {
        fprintf(stderr, "error: --no-prelude is not supported with 'rama test'\n");
        return 2;
    }
    if (!opts.input_path) { fprintf(stderr, "error: missing input .rama file\n"); return 2; }
    if (!opts.output_path) opts.output_path = default_out;
    snprintf(default_cache, sizeof(default_cache), "%s.ramacache", opts.output_path);
    opts.cache_path = default_cache;

    char *jit_argv[128];
    int jit_argc = 0;
    jit_argv[jit_argc++] = (char *)opts.input_path;
    for (int i = run_arg_start; i < argc && jit_argc < 127; i++) jit_argv[jit_argc++] = argv[i];
    jit_argv[jit_argc] = NULL;
    opts.run_argc = jit_argc;
    opts.run_argv = jit_argv;

    struct stat in_st;
    if (opts.test_mode && stat(opts.input_path, &in_st) == 0 && S_ISDIR(in_st.st_mode)) {
        DIR *dir = opendir(opts.input_path);
        if (!dir) { fprintf(stderr, "error: cannot open directory '%s'\n", opts.input_path); return 1; }
        char **paths = NULL;
        int np = 0, pcap = 0;
        struct dirent *de;
        while ((de = readdir(dir)) != NULL) {
            if (de->d_name[0] == '.' || !ends_with(de->d_name, ".rama")) continue;
            char full[1024];
            snprintf(full, sizeof(full), "%s/%s", opts.input_path, de->d_name);
            uint32_t sl = 0;
            char *s = slurp_file(full, &sl);
            if (s) {
                bool has_t = false;
                const char *cur = s;
                while (*cur) {
                    while (*cur == ' ' || *cur == '\t') cur++;
                    if (strncmp(cur, "test", 4) == 0 && (cur[4] == ' ' || cur[4] == '\t')) {
                        const char *q = cur + 4;
                        while (*q == ' ' || *q == '\t') q++;
                        if (*q == '"') { has_t = true; break; }
                    } else if (strncmp(cur, "fuzz", 4) == 0 && (cur[4] == ' ' || cur[4] == '\t')) {
                        const char *q = cur + 4;
                        while (*q == ' ' || *q == '\t') q++;
                        if (*q == '"') { has_t = true; break; }
                    }
                    while (*cur && *cur != '\n') cur++;
                    if (*cur == '\n') cur++;
                }
                free(s);
                if (has_t) {
                    if (np >= pcap) {
                        pcap = pcap ? pcap * 2 : 32;
                        paths = (char **)realloc(paths, (size_t)pcap * sizeof(char *));
                    }
                    paths[np++] = strdup(full);
                }
            }
        }
        closedir(dir);
        for (int a = 0; a < np; a++) {
            for (int b = a + 1; b < np; b++) {
                if (strcmp(paths[a], paths[b]) > 0) {
                    char *tmp = paths[a]; paths[a] = paths[b]; paths[b] = tmp;
                }
            }
        }
        int any_fail = 0;
        for (int a = 0; a < np; a++) {
            uint32_t sl = 0;
            char *s = slurp_file(paths[a], &sl);
            if (!s) { any_fail = 1; free(paths[a]); continue; }
            if (!opts.test_json && !opts.test_list) {
                printf("=== %s ===\n", paths[a]);
                fflush(stdout);
            }
            CompileOpts fopts = opts;
            fopts.input_path = paths[a];
            int rc = 0;
            bool ok = rama_compile_source_buffer(s, sl, paths[a], &fopts, &rc);
            free(s);
            free(paths[a]);
            if (!ok || rc != 0) any_fail = 1;
        }
        free(paths);
        rama_gpu_shutdown();
        return any_fail ? 1 : 0;
    }

    uint32_t src_len = 0;
    char *src = slurp_file(opts.input_path, &src_len);
    if (!src) { fprintf(stderr, "error: cannot read '%s'\n", opts.input_path); return 1; }

    int exit_code = 0;
    bool ok = rama_compile_source_buffer(src, src_len, opts.input_path, &opts, &exit_code);
    free(src);
    rama_gpu_shutdown();
    return ok ? exit_code : 1;
}
