<p align="center">
  <img src="art/rama_wordmark.svg" alt="Rama logo" width="420">
</p>

# Rama

> [!WARNING]
> **Rama is an alpha project.** Expect bugs, missing pieces, and programs that stop compiling: syntax, type rules, the standard library, proof certificates, and the compiler change without notice. Do not use it in production or for anything you cannot afford to rewrite. Bug reports and ideas are welcome.

Rama wants to be a self-hosted, memory-safe, formally verified systems programming language. It compiles directly to native machine code without an external assembler, linker, or C compiler, and lets ordinary versioned libraries add domain-specific syntax and static checks per file.

Read [spec/rama_spec.rama](spec/rama_spec.rama) for the language specification, [apps/site/](apps/site/) for the Rama Book and tutorials, and [skills/rama/SKILL.md](skills/rama/SKILL.md) for the syntax and standard library reference.

## A quick taste

```rama
use ext/json@0.1.0 as json

@json.Data
struct Hut { name: str, price: i64 }
struct Missing


// The result says that there may be no hut.
fn cheapest(huts: Vec<Hut>) -> Hut | Missing {
    mut best: Hut | Missing = Missing
    for hut in huts {
        if !best || hut.price < best.price { best = hut }
    }
    return best
}

total fn discount(price: Int, off: Int) -> Int = if off > price { 0 } else { price - off }

// Checked for all numbers, and no byte of it is in the program
proof never_negative(price: Int, off: Int) : 0 <= discount(price, off) { grind }

test "no huts, no answer" {
    assert(!cheapest([]))
}

fn main() {
    let huts = [Hut { name: "Alma", price: 42 }, Hut { name: "Brisa", price: 35 }]
    let hut = cheapest(huts)
    if hut { println(f"{hut.name} costs {hut.price}") } // without the `if`, this does not compile
    println(json.write(huts))
}
```

```text
Brisa costs 35
[{"name":"Alma","price":42},{"name":"Brisa","price":35}]
```

`rama run` starts it, `rama test` runs the tests, and `rama prove` checks the proofs. There is no null and no garbage collector, and the program is one small file without any library.

Other languages fit inside. `ml!` is OCaml, `clj!` is Clojure, and both become plain Rama functions before the compiler checks the types:

```rama
use ext/ml@0.1.0

ml! {
    let rec factorial n =
        if n <= 1 then 1 else n * factorial (n - 1)
}

fn main() { println(f"{factorial(10)}") }
```

```text
3628800
```

## Five pillars

1. **Small, uniform core.** Rama keeps syntax noise low with one canonical formatter (`rama fmt`), inferred local types, slices (`a[lo..hi]`), parallel assignment (`a, b = b, a`), tuples, `?` error propagation, inline lambdas, and a small reusable standard library (`len()`, `str`, `Vec<u8>`, `Vec`, `Map`).
2. **Formal correctness in proofs.** Inductive types, indexed families, `total fn`, and `proof` declarations live beside production code and erase to zero bytes at compile time. The proof kernel provides structural induction, `refl`, `omega` (128-bit LIA with overflow checks), `ring`, 64-bit `bv_decide`, `simp`, and `grind`, exporting `.ramacert` certificates replayed by the independent checker in [tools/rama_core.rama](tools/rama_core.rama).
3. **Memory safety and effects without a GC.** Outside of a `trusted fn`, a program cannot reach memory that does not belong to it: raw pointers and C calls stay in `trusted fn`, tasks receive deep copies of values, `Mutex<T>` owns its data, and indexes and small integers are checked. This combines with linear ownership (`own` and `move`), non-aliasing `mut` borrows, O(1) data-stack `region` arenas, `@checkfree` bounds-check elimination, and static capability services (`proto`, `needs`, `with`).
4. **Versioned extensions.** They are written in Rama and apply per file. Domain tools such as `sql!`, `html!`, `xml!`, `json!`, and `flow!` live outside the core in `ext/<name>/<ver>/ext.rama`. Each extension is verified with zero axioms and zero holes before AST merge, and two files in one binary can pin different major versions (`@1.0.0` alongside `@2.0.0`).
5. **Direct native compilation and self-hosting.** The compiler writes machine code itself, without LLVM. Linux on x86-64 is complete. FreeBSD on x86-64 (13.1+, tested on 15.2) and Windows on x86-64 (10 1809+ / Server 2019+, tested on 1809 and Wine 11) build standalone binaries without a linker or libc, still without `rama profile`, `--static` C libraries, `--incremental`, or GPU (and without the `rama lsp` memory limit on FreeBSD). WebAssembly (WASI preview 1, `--target wasm32`) compiles whole programs, still without C libraries, facts and rules, and `@simd fn`. `--target worker` packages `apps/web` services for Cloudflare Workers with D1, KV, and `fetch` (tested locally with `workerd` and miniflare, not yet deployed to Cloudflare). ARM64 and RISC-V on Linux compile integer code, loops, and system calls, and GPU kernels compile to SPIR-V and PTX. macOS comes next. The self-hosted compiler (`stage1/rama`) compiles itself to a bit-identical 3-stage fixed point (`ramac2 == ramac3`) with zero libc dependency.

## Measured baseline

200,000-element `i64` quicksort (`python3 benchmarks/bench_qsort.py --check`):

| Target | Compile (ms) | Sort (ms) | Peak RSS (KiB) | Binary (KiB) | LOC |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Rama (`-O2`)** | **2.6** | **4.58** | **1,604** | **5.4** | **30** |
| Goose (v2026.8) | 82.5 | 8.38 | 3,996 | 96.2 | 38 |
| C (`clang -O3`) | 29.9 | 8.92 | 3,528 | 15.9 | 38 |
| Blood (`-O3`) | 437.1 | 8.99 | 3,636 | 138.3 | 46 |
| Rust (`rustc -O`) | 148.7 | 9.26 | 4,048 | 4,397.1 | 31 |

JSON (`python3 benchmarks/json_suite/run.py`, 200,000 records, 18 MB, best of five, MB/s): Rama writes at 870, reads records at 725, and reads any data at 350; Rust with `serde_json` does 1,650, 640, and 230, and Node does 630 for writing and 335 for reading any data.

## Quick start

Tell your coding agent:

```text
Set up Rama from https://github.com/da-z/rama and read its skill.
```

Or do it yourself. On Linux x86-64, the compiler is in the repository:

```sh
git clone --depth 1 https://github.com/da-z/rama ~/.rama
mkdir -p ~/.local/bin && ln -sf ~/.rama/stage1/rama ~/.local/bin/rama
rama new huts && cd huts && rama run
```

On FreeBSD x86-64 (13.1+, tested on 15.2), fetch the FreeBSD binary from the site:

```sh
git clone --depth 1 https://github.com/da-z/rama ~/.rama
fetch -o ~/.rama/stage1/rama-freebsd https://da-z.github.io/rama/rama-freebsd
chmod +x ~/.rama/stage1/rama-freebsd
mkdir -p ~/.local/bin && ln -sf ~/.rama/stage1/rama-freebsd ~/.local/bin/rama
```

On Windows x86-64 (10 1809+ / Server 2019+, tested on 1809 and Wine 11), in PowerShell:

```powershell
git clone https://github.com/da-z/rama $HOME\.rama
curl.exe -fLo $HOME\.rama\stage1\rama.exe https://da-z.github.io/rama/rama.exe
[Environment]::SetEnvironmentVariable("PATH", "$HOME\.rama\stage1;" + [Environment]::GetEnvironmentVariable("PATH", "User"), "User")
```

Open a new terminal and run `rama version`.

To build the compiler from nothing and check everything:

```sh
# Build stage0 and verify the 3-stage bit-identical self-hosting bootstrap
make -B -C stage0
./stage0/rama build -O2 stage1/compiler.rama -o stage1/ramac1
./stage1/ramac1 build -O2 stage1/compiler.rama -o stage1/ramac2
./stage1/ramac2 build -O2 stage1/compiler.rama -o stage1/ramac3
cmp stage1/ramac2 stage1/ramac3 && mv -f stage1/ramac2 stage1/rama

# Verify proofs, run tests, and serve or export the Rama Book website
./stage1/rama prove spec/rama_spec.rama
./stage1/rama prove spec-self/metatheory.rama
./stage1/rama prove spec-self/inliner.rama
python3 tests/run_tests.py
./stage1/rama build -O2 apps/site/site.rama -o ./rama-site
./rama-site --port 8080
./rama-site --export ./dist --base-path /rama
```

## Repository layout

| Path | Role |
| --- | --- |
| `stage0/` | Small C compiler that only builds `stage1/` |
| `stage1/` | Self-hosted pure-Rama compiler, formatter, profiler, LSP, and `rama doc` |
| `std/` | Zero-libc standard library (`prelude`, `os/system`, `sys`, `process`, `encoding`, `math`, `linalg`, `df`, `sync`, `stm`, `pds`, `gpu`, `cli`, `clock`) |
| `ext/` | Versioned pure-Rama extensions (`flow`, `sql`, `html`, `xml`, `json`, `atelier`, `clj`, `ml`, `quantum`, `accel`) |
| `spec/`, `spec-self/` | Literate specification, canonical proofs, AnTT spec, and 109-theorem QTT metatheory |
| `tools/` | Independent `rama_core.rama` certificate rechecker, `spec_fuzz.rama` mutation auditor, and `syntax_gen.rama` editor generator |
| `apps/` | `web` (`rama-web`), `site` (Rama Book and tutorials), `git`, `forge`, `pkg`, `notebook`, `rune`, `sql` |
| `examples/` | Tutorials (`examples/tutorials/`) and 51 scientific programs (`examples/verified/`). Their proofs cover the checks of sizes and ranges, and facts of arithmetic. The calculations themselves are tested, not proved |
| `benchmarks/` | Reproducible CPU, STM/PDS, and GPU benchmark suites |

## Current limitations

Memory safety outside of `trusted fn` is tested with about 200 attack programs and about 10,000 generated random programs, not formally proved or reviewed by outside auditors yet, and heap data is freed only when its thread ends. Non-proof frontend type checking is being upgraded to full bidirectional structural checking. Standalone proofs inside extensions verify inductive models of their invariants rather than equivalence against imperative byte-level parsers. Contracts (`requires` and `ensures`) are enforced at runtime with exit codes 101 and 102 while static contract elision expands. Native self-hosting currently targets x86-64 Linux, FreeBSD, and Windows; ARM64 and RISC-V 64 backends compile ahead of time.

## License

Licensed under the [Apache License, Version 2.0](LICENSE). `apps/rune/` is a port of [Rune](https://github.com/anomalyco/rune), which is licensed under the [MIT license](apps/rune/LICENSE-rune).
