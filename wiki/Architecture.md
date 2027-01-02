# Rama architecture

Rama has a small C compiler (`stage0/`) that only builds the real compiler, which is written in Rama (`stage1/`), and versioned pure-Rama extensions (`ext/`).

## Compilation pipeline

Each source file moves through five stages before code emission:

1. Lexing and parsing tokenize standard, raw (`r"..."`, `r#"..."#`), template (`f"..."`), and multiline (`"""..."""`) strings alongside core expressions and raw `<name>! { ... }` DSL blocks.
2. File-scoped import resolution loads any `use ext/<name>@<ver>` declarations for that file, verifies the extension's proofs with zero axioms and zero holes, checks its declared `ext_version()`, expands that file's DSL blocks into core Rama, and runs its `ext_check` pass before merging into the caller's AST.
3. Semantic analysis enforces quantitative multiplicities, affine move tracking, non-aliasing mutable borrows, stack-region escape rules, capability `needs`/`provide` obligations, and static bounds-check elimination.
4. The dependent proof kernel checks `inductive`, `total fn`, and `proof` items using structural termination checks, normalization, rewriting, the `omega` linear arithmetic solver, and the multivariate polynomial `ring` tactic.
5. Direct backends emit native x86-64 machine code (JIT or static ELF64 with zero libc), WebAssembly modules (WASI preview 1 and Cloudflare Workers), SPIR-V 1.3 Vulkan compute shaders from homoiconic quoted expressions, or PTX. AArch64 and RISC-V 64 outputs cover a subset of the language so far.

## Storage and verification guarantees

| Subsystem | Format | Integrity mechanism |
| --- | --- | --- |
| Self-hosted Git (`apps/git/main.rama`) | Standard zlib loose objects, canonical trees, v2 index | Verified by `git fsck --full` and `apps/git/spec.rama` |
| Proof soundness (`tools/spec_fuzz.rama`) | Witness check, static lint, operator/literal mutation fuzzer | Fails if any proof has axioms/holes or any mutant survives |
| Editor grammars (`tools/syntax_gen.rama`) | Tree-sitter, TextMate, Zed, Neovim, Emacs | Generated from proved `spec/grammar_spec.rama` |
