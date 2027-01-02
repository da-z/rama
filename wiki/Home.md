# Rama wiki home

This wiki documents the architecture, extension model, and self-hosted tools in the Rama repository.

## Pages

- [Architecture](Architecture.md) documents the compiler pipeline, proof kernel, versioned extension lifecycle, and storage formats.
- [Extensions](Extensions.md) explains how to write, prove, version, and import pure-Rama compile-time extensions.

## Core commands

| Command | Purpose |
| --- | --- |
| `rama build <file> -o <out>` | Compile a static x86-64 ELF64 binary (plus WebAssembly/WASI, Cloudflare Workers, PTX, and a subset of the language on AArch64 and RISC-V 64) |
| `rama run <file> [-- args]` | Compile and execute a Rama program or script |
| `rama -e '<expr>'` | Run a line of code, or show the value of an expression |
| `rama check <file>` | Verify canonical format, QTT/ownership semantics, extensions, and proofs |
| `rama prove <file>` | Strictly verify all proofs with zero axioms and zero holes |
| `rama fmt [--check] [path]` | Format `.rama` files or enforce canonical formatting |
| `rama doc [file] [-s sym] [--html] [--serve]` | Render literate `//!`/`///` Markdown (defaults to `spec/rama_spec.rama`) or serve docs over HTTP in `stage1` |
| `rama git <subcmd>` | Run the clean-room pure-Rama Git implementation (`apps/git/rama-git`) |
| `rama wiki list \| show <page>` | Read wiki pages directly from `stage1` |
| `rama ticket list \| show <id>` | Read repository tickets from `tickets/` |
