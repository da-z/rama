---
name: rama
description: Idiomatic Rama programming language reference (0.1.20), compiler CLI and targets, memory safety and effects, standard library modules, OpenCode oc-2 web UI shell, AVX2+FMA SIMD and Blackwell f32 PTX builtins, 51-package verified scientific suite, versioned extensions, dependent proofs, and testing workflow. Use whenever writing, reviewing, proving, testing, or formatting `.rama` files.
---

# Rama language skill (0.1.20)

Rama is a minimal-core, self-hosting, memory-safe, formally verified systems and scientific programming language. It compiles directly to native machine code without an external assembler, linker, or C compiler in the build loop. Keep this skill updated in lockstep whenever syntax, compiler flags, targets, standard library modules, or extensions change.

## Setup

Rama runs on Linux x86-64, FreeBSD x86-64 (13.1+, tested on 15.2), and Windows x86-64 (10 1809+ / Server 2019+, tested on 1809 and Wine 11). On Linux, the compiler is part of the repository, so nothing has to be built:

```sh
git clone --depth 1 https://github.com/da-z/rama ~/.rama
mkdir -p ~/.local/bin && ln -sf ~/.rama/stage1/rama ~/.local/bin/rama   # ~/.local/bin must be in PATH
rama new hello && cd hello && rama check && rama test && rama run
```

On FreeBSD x86-64, fetch the FreeBSD compiler from the site:

```sh
git clone --depth 1 https://github.com/da-z/rama ~/.rama
fetch -o ~/.rama/stage1/rama-freebsd https://da-z.github.io/rama/rama-freebsd
chmod +x ~/.rama/stage1/rama-freebsd
mkdir -p ~/.local/bin && ln -sf ~/.rama/stage1/rama-freebsd ~/.local/bin/rama
```

On Windows x86-64, in PowerShell (then open a new terminal and run `rama version`):

```powershell
git clone https://github.com/da-z/rama $HOME\.rama
curl.exe -fLo $HOME\.rama\stage1\rama.exe https://da-z.github.io/rama/rama.exe
[Environment]::SetEnvironmentVariable("PATH", "$HOME\.rama\stage1;" + [Environment]::GetEnvironmentVariable("PATH", "User"), "User")
```

If `~/.rama` exists, update it with `git -C ~/.rama pull --ff-only` (and re-fetch `rama-freebsd` on FreeBSD or `rama.exe` on Windows). On another system, say so and stop: there is no compiler for it yet (macOS comes next). Rama is an alpha project, so do not use it in production. `CHANGES.md` in the repository lists what each version changes.

After an edit, run `rama fmt`, `rama check`, and `rama test`; each works on the whole project without a file name. `rama fmt` also sorts the `use` lines (`std`, `ext`, `apps`, own files).

## Compiler commands and targets

The commands below start with `./stage1/rama`, for work inside the repository of Rama. With the link, write `rama`. `stage0/rama` is a small C compiler whose only task is to build `stage1/` from nothing:

```sh
./stage1/rama new NAME                              # create a project: project.rama (const NAME, VERSION, RAMA, MAIN), main.rama
./stage1/rama build                                 # inside a project, build|run|check|test|fmt need no file; writes build/NAME
./stage1/rama fmt .                                  # format all .rama files in place
./stage1/rama fmt --check .                          # fail if any .rama file is unformatted
./stage1/rama build -O2 app.rama -o app              # compile native x86-64 ELF64 binary
./stage1/rama build --incremental app.rama -o app    # content-addressed ELF slot patching
./stage1/rama run app.rama -- arg1 arg2              # compile and execute immediately
./stage1/rama -e '2 + 2'                             # show the value of an expression
./stage1/rama check app.rama                         # format, sema, and proof check
./stage1/rama test app.rama --seed 42 --json         # run tests, tables, and shrinking fuzzers
./stage1/rama profile app.rama -- arg1               # time by function, line, and call; waiting; memory; GPU kernels and memory
./stage1/rama profile --live -o report.html server.rama # a report every two seconds while the program runs; without -o in the terminal
./stage1/rama profile --against old.rama app.rama     # both in turns: which is faster, and which functions changed
./stage1/rama profile -o report.html app.rama        # the same as a page (flame graph, time line, source), or -o report.json; --cpu, --memory, --gpu, --rate N
./stage1/rama prove spec/memory_safety.rama          # strict proof check (0 axioms, 0 holes)
./stage1/rama prove file.rama --emit-cert=out.ramacert # emit self-contained proof certificate
./stage1/rama lsp                                    # language server for editors; setup in the book, chapter 1.4
./stage1/rama doc spec/rama_spec.rama                # render literate spec (or ext/flow, ext/atelier, --serve --port 8080)
./stage1/rama run tools/spec_fuzz.rama -- --strict-lint spec.rama
./stage1/rama run tools/rama_core.rama -- out.ramacert # independent zero-tactic certificate verifier
./stage1/rama run tools/syntax_gen.rama -- editors
python3 benchmarks/goose_antt_suite/run_suite.py --verify-only   # check the proofs of the 51 programs in examples/verified/
```

### Supported `--target` values

| Target flag | Output | Notes |
| --- | --- | --- |
| `x86_64-linux` (default on Linux) | Static or dynamic Linux ELF64 (or JIT) | Linear-scan regalloc at `-O2`, SSE2 scalar `f64`, SSE2 `vec_add4`, `extern` dynamic FFI |
| `x86_64-freebsd` / `freebsd` | Static or dynamic FreeBSD ELF64 (default on FreeBSD) | Zero-libc static ELF, `kqueue`, `std/os/freebsd.rama`, system C libraries (`libc.so.6`, `libm.so.6`, `libpthread.so.0` translated). Cross-compiles from Linux with nothing extra. Tested on 15.2 (for 13.1+); no `rama profile`, `--static` C libraries (`unsupported_on_target`), `--incremental`, GPU, or `rama lsp` memory limit yet |
| `x86_64-windows` / `windows` | Standalone Windows x86-64 `.exe` (default on Windows) | No linker, libc, or Visual Studio; `std/os/windows.rama`; UTF-8 everywhere, `/` paths, `env_get("HOME")`, `extern "NAME.dll"` (`libc.so.6`/`libm.so.6` -> `ucrtbase.dll`, `libsqlite3.so.0` -> `sqlite3.dll`). Tested on 10 1809 and Wine 11 (for 10 1809+ / Server 2019+). No `rama profile`, `--static` C libraries (`unsupported_on_target`), `--incremental`, tested GPU, or ARM64; links need admin or developer mode |
| `aarch64-linux` / `arm64` | Static Linux ARM64 ELF64 | Partial: integer functions, `if`, loops, `syscall0` to `syscall6`, `vec_add4`. Strings, floats, `Vec`, structs, and `#alloc` are reported as `unsupported_on_target` |
| `riscv64-linux` / `riscv64` | Static Linux RV64IM LP64 ELF64 | Partial: the same subset as ARM64 |
| `riscv64-embedded` | Bare-metal RISC-V 64 binary | Partial: straight-line integer code in `main` only |
| `wasm32` / `wasm` | WebAssembly WASI preview 1 module (`memory`, `_start`) | Compiles whole programs (tested on Node `node:wasi`; `-O0` keeps function names). Refuses C libraries, `#gpu_code`, `fact`/`rule`/`query`, `@simd fn`, and quoted code (`unsupported_on_target`). Tasks run one after the other (deadlock exits with 107) |
| `worker` | Cloudflare Workers folder (`app.wasm`, `index.js`, `worker.js`, `wrangler.toml`) | Packages `apps/web/web` services (`-o folder`, default `worker`; keeps existing `wrangler.toml`). Tested locally with `workerd` and miniflare D1/KV, not yet deployed to Cloudflare |
| `spirv` | Vulkan SPIR-V 1.3 compute shader | Portable GPU compute via `libvulkan.so.1` (`gpu_dispatch`) |
| `ptx` | NVIDIA PTX 8.0 (`sm_80`) | Ampere, Ada, and Hopper GPUs via `std/gpu.rama` (`libcuda.so.1`, zero `nvcc`) |
| `ptx-sm120` / `blackwell` | NVIDIA PTX 8.7 (`sm_120`, `u32`) | Blackwell GPUs (such as RTX 5080) via `std/gpu.rama` (`cuLaunchKernelEx`) |
| `ptx-f32-sm120` / `blackwell-f32` | NVIDIA PTX 8.7 (`sm_120`, `f32`) | Blackwell `f32` compute kernels (`fma.rn.f32`, `sqrt`, `ex2`, `rsqrt`, `for` loops) |

### Cloudflare Workers (`--target worker`, `apps/web/workers.rama`)

- Build a Worker folder with `rama build --target worker app.rama -o folder` (default folder `worker`). It writes `app.wasm`, `index.js`, `worker.js`, and `wrangler.toml` (leaving an existing `wrangler.toml` untouched), ready for `npx wrangler dev` and `npx wrangler deploy`.
- Any `apps/web/web` service (`web.listen`, `web.serve`, `proto HttpHandler`, `cx.stream`) runs without changes; `apps/web/examples/express_rest.rama` runs on both Linux and Workers. Each request starts with fresh memory, so requests stay isolated, memory is freed after every request, and a failing handler returns status 500 without harming others.
- `use apps/web/workers as workers`: `workers.fetch(url)` and `workers.send(method, url, headers, body)` return `Answer | WorkersError`; `workers.kv("NAME")` offers `get`, `put`, `put_for(key, value, seconds)` (at least 60 s), `delete`, and `keys(prefix)`; `workers.d1("NAME")` works with `sql!(db) { .. }` (`use ext/sqlite@0.1.0`, atomic multi-statement blocks, refuses integers beyond `9,007,199,254,740,991`). Settings and secrets come from `env_get("NAME")`. Calls look synchronous via host JSPI while other requests keep running; on Linux they return `WorkersError`. Complete example: `apps/web/examples/huts_worker.rama`.

### Self-hosting 3-stage bootstrap check

After modifying `stage0/` or `stage1/`, verify bit-identical convergence between generations 2 and 3 before committing `stage1/rama`:

```sh
make -B -C stage0 -j2
./stage0/rama build -O2 stage1/compiler.rama -o /tmp/s1_g1
/tmp/s1_g1 build -O2 stage1/compiler.rama -o /tmp/s1_g2
/tmp/s1_g2 build -O2 stage1/compiler.rama -o /tmp/s1_g3
cmp /tmp/s1_g2 /tmp/s1_g3 && cp /tmp/s1_g3 stage1/rama
```

## Core syntax and idioms

Rama uses minimal syntax with inferred local types and one canonical formatter (`rama fmt`):

- Expression-body functions: `fn double(x: i64) = x * 2`
- A program starts with `fn main()`, or with `fn main(args: Vec<str>)` when it takes arguments. `args[0]` is the first argument, not the name of the program. A script without `main` has `args` too. `return 2` ends the program with the exit code 2, if `main` is `-> i64`
- Inner helper functions, bare `self` parameters inside `impl` blocks, and compile-time `const` bindings
- Lists: `[0]` is a `Vec<i64>` and `[""]` a `Vec<str>`; an empty list needs a type from its place (`let out: Vec<u8> = []`, a result, field, or argument). All items have one type: `[1, "x"]` is an error, `let m: Vec<i64 | str> = [1, "x"]` is not. There is no `Vec.new()`; `Vec<str>.with_cap(n)` sets space aside. Outside of `trusted fn`, a bare `Vec` means `Vec<i64>`, `Vec.zeros(n)` is only for numbers and `bool`, and `pop()` on an empty list stops the program (exit code 104)
- Collection literals and slices: `[1, 2, 3]`, `{"k": "v"}`, `a[..p]`, `a[p..]`
- In-place swaps and parallel assignment: `a[i] <-> a[j]`, `lo, hi = hi, lo`
- Struct values and generic structs: `Point { x, y, z: 5 }` (a field `x` takes the variable `x`, and `rama fmt` shortens `x: x`); generic structs use `struct Stack<T> { items: Vec<T> }`, `impl<T> Stack<T> { .. }`, `Stack<str> { .. }`, `Stack<str>.new(..)` (inferred from fields, arguments, or annotations)
- Default values of fields: `struct Retry { times: i64, wait_ms: i64 = 100 }`, then `Retry { times: 3 }`. They must be known while compiling (`default_value`). Leaving out a field without one is an error (`missing_field`)
- Enum variants: two enums can share variant names (in one file or across modules); the expected type picks the variant in bindings, calls, returns, fields, lists, and `match`, and `Event.Start` or `Event.Move(3)` always work as values and patterns
- Tuples and destructuring: `let (l, r) = a.split_at(i)` (checks that the count matches)
- Function values: `Fn<i64, i64>` takes one parameter and returns a result; call via `f(x)`, `(point.f)(x)`, or `list[0](x)` (only single-parameter functions so far)
- `Result`, `Option`, `Ok`, `Err`, `Some`, and `None` are not in the prelude: return union types such as `i64 | FileError` or `i64 | Missing` (your own `enum` with those names still works; `value?` also unwraps the first variant of an enum)
- `with open(path) as f { .. }` calls `f.close()` on every way out of the block; for a `Mutex<T>`, write `with visits.lock() as held { held.value += 1 }` (`lock()` outside `with` is `needs_with`). There is no `defer`
- A struct without fields has no braces: `struct NotFound`, `return NotFound`
- A function that clearly belongs to one type is a method: put it into `impl Hut`. A function outside of an `impl` can be called both ways, `describe(hut)` and `hut.describe()`; one inside needs the dot or the type, `Hut.describe(hut)`. This allows chains (`nums.qsort()`), and inline underscore lambdas (`nums.filter(_ % 2 == 0).map(_ * 10)`)
- An `impl` can hold constants: `impl Hut { pub const most_beds = 12 }`, used as `Hut.most_beds`. An `impl` with a lowercase name needs no type and is a group: `impl prices { pub fn with_tax(..) }`, called as `prices.with_tax(200)`; it can go on in other files.
- Repetition, bitwise NOT, and broadcasting: `"Ho! " * 3`, `n.times(...)`, `~x` (flips all bits of an integer, `~5 == -6`, binds as tightly as `-x`, e.g. `flags & ~4`; inside `'( .. )`, `~` still inserts a value), and Julia-style dotted broadcasting (`a .+ b .* 2.0`)

### Checked types

- A call with too many or too few values is an error (`arg_count`).
- A value of the wrong type is an error (`type_mismatch`) when it is passed, returned, stored in a variable, a field, or a variant, or put into a `Vec<T>`. `i64` does not turn into `f64`: write `twice(3.0)`, not `twice(3)`.
- `==` and `!=` compare what two values hold: enums by variant and values, structs field by field, `Vec`s element by element; `assert_eq` does the same. `#same(a, b)` asks whether both are the same object. Two values of different types cannot be compared.
- `+` does not join text: write `f"{a}{b}"`.
- No hidden nothing: `0` is never a list, struct, or string; values of unknown type cannot become a list, string, or struct; unknown type names are errors; enum variants with fields require values; arithmetic works only on numbers (`list += 1`, `true + true`, `1.5 % 2.0` are errors; `"ab" * 3` still repeats a string).
- Small integers (`u8`, `i8`, `u16`, `i16`, `u32`, `i32`): out-of-range constants fail at compile time (`out_of_range`); out-of-range computed values stop the program with exit code `106` (no check when the compiler sees it fits, such as `x & 255` or `bytes[i]`). `Vec<u8>` elements keep the low 8 bits of a computed number; `i64` wraps around.

### Errors and values of several types

- `fn read(path: str) -> str | IoError | BadText` gives one of these types. `return text` and `return IoError { path }` need no wrapper. A type with `impl Error for T { fn message(self) -> str = .. }` is an error.
- `match read(p) { str as s => .., IoError as e => .., BadText => .. }` needs an arm for every type, or `_`. `Error as e` stands for all errors, and `e.message()` works when every type it can be has `message`.
- `read(p)?` returns every error to the caller, which must list them, and goes on with the other types.
- `let s = read(p) else { return }` and `read(p) else { "default" }` handle all errors in one place. `save(x) else { }` ignores them; a call whose errors nobody looks at does not compile (`unhandled_error`).
- `() | IoError` is the result of a function without a value.
- `if r is_a IoError { .. } else { .. }` narrows `r` in both blocks, unless it is `mut`. So does leaving early, `if r is_not_a str { return }`, for the rest of the block, and `match r { str => r.len(), .. }` without `as`.
- A condition is a `bool`. `if n`, `if text`, and `if list` are the error `not_a_condition`: write `n != 0`, `!text.is_empty()`, `list.len() > 0`. `a & b == 0` is an error too: write `(a & b) == 0`.
- `if hut { hut.name }` works for `hut: Hut | Missing`, where `Missing` is a struct without fields and no error. So do `!hut`, `hut && hut.price < 30`, and leaving early with `if !hut { return }`.
- Parameters, fields, and `Vec`s can hold such values too: `Vec<str | i64>`.

### String literal forms

| Form | Example | Escapes | Interpolation | Multiline |
| --- | --- | --- | --- | --- |
| Standard | `"hello\n"` | Yes | No | No |
| Multiline | `"""\nline 1\nline 2"""` | Yes | No | Yes |
| Template f-string | `f"count={n}, {names.join(", ")}"` | Yes | `{expr}`, also with texts inside | No |
| Multiline f-string | `f"""\nval={x}"""` | Yes | `{expr}` | Yes |
| Raw string | `r"C:\new"`, `r#"has "quotes""#` | No | No | No |
| Raw multiline | `r"""\nraw\nline"""`, `r#"""..."""#` | No | No | Yes |
| Raw f-string | `rf#"{{"k":"{v}"}}"#` | No | `{expr}` | No |

Escapes: `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`, `\x1B` (up to `7F`), and `\u{1F600}`; any other is the error `bad_escape`. `'A'` is the number 65, `'€'` is 8364.

Opening `"""` strips one immediately following newline (`\n` or `\r\n`). Use `r#` / `rf#` with enough `#` delimiters so quotes inside the literal do not close it early.

### Typing rule for `f"..."` interpolations

Rama inspects expression types inside `f"{expr}"` to choose between direct string emission and `int_to_str`. Untyped accessors such as `#load64` return `i64` by default. Bind a string value with `: str` before interpolating it:

```rama
trusted fn print_user(names: ptr, i: i64) {
    let name: str = #load64(names, i * 8)
    println(f"user={name}")
}
```

## Memory safety, contracts, and capabilities

Rama enforces memory safety and side-effect boundaries without a garbage collector:

- **Ownership and arenas**: `buf: T` lends a value, `mut buf: T` lends it for changes (`mark(mut b)`), and `own buf: T` keeps it; the call must write `consume(move b)`, and `b` cannot be used afterwards (`use_after_move`). Non-aliasing `mut` borrows prevent conflicting mutation. `region` arenas reclaim temporary allocations in O(1) time.
- **Function safety attributes**:
  - `@pure`: forbids side effects, capabilities, and FFI.
  - `@checkfree`: proves array accesses stay within bounds with static bounds-check elimination (BCE).
  - `@noheap`: the function takes no memory, nor does anything that it calls (`takes_memory` shows the way there). Lists, texts, structs, tuples, `push`, C code, and `Fn` values are refused.
  - `@abortfree`: forbids panics, assertions, division traps, and contracts that can abort.
  - `trusted fn`: the only place for raw operations (`#alloc`, `#ds_alloc`, `#load8`..`#load64`, `#store8`..`#store64`, `#syscall0`..`#syscall6`, `#bss_get`, atomics, the `simd_*` functions on pointers, and `f32x16.load(p, ..)` or `v.store(p, ..)` in a `@simd trusted fn`), `extern` C calls, calling functions with a `ptr` parameter, turning values to or from `ptr`, and building or changing `trusted struct` values or structs holding a `ptr`; elsewhere they fail with `unsafe_op` or `type_mismatch`. Keep it small, and give callers a safe function.
  - `@safe fn`: also rejects slices that leave the function (`slice_escape`) and changes to a container while a slice of it is in use (`slice_invalidation`).
- **Tasks, locks, and deep copies (`std/sync`, `copy`)**: values given to `Task.spawn`, `Scope.spawn`, `ThreadPool.submit`, `Channel.send`, `Mutex.new`, and `Mutex.set` are deep-copied (`copy(x)` / `#copy(x)` makes a deep copy; numbers and strings are not copied; `Mutex<T>`, `Channel<T>`, and `AtomicInt` are shared; structs holding `ptr` fail with `not_copied` unless `trusted struct`). `Task<T>.join()` returns `T`. `Mutex<T>` owns its value (`Mutex.new(0)`, `with m.lock() as held { held.value += 1 }`, `m.get()`, `m.set(x)`); values cannot escape `with` (`leaves_lock`), shared values cannot enter (`enters_lock`), `lock()` requires `with` (`needs_with`), and `copy(held.value)` takes a copy out. `Channel<T>` has `send`, `recv() -> T | Closed`, `recv_or(x)`, `try_recv() -> T | Nothing`, and `close()`. `ParPool` and `par_for` need a `trusted fn` for now.
- **Unused names** are warnings: a variable, parameter, loop variable, or pattern name that nothing reads. Start the name with `_` when that is intended (`for _ in 0..3`, `_reason`). Assigning to a variable does not count as reading it.
- **Runtime trap exit codes**: `requires` violation exits with status `101`, `ensures` violation exits with `102`, `assert` failure exits with `103`, out-of-bounds access or `pop()` on an empty list exits with `104`, invalid or failed allocation exits with `105`, small integer out of range exits with `106`, and on WebAssembly a task waiting on a task that waits on it exits with `107`. Each prints `FAIL ...` with the reason.
- **C libraries**: `extern "libm.so.6" { fn hypot(x: f64, y: f64) -> f64 }` loads the library of the system; calling any `extern` function requires a `trusted fn` (wrap it in a small `trusted fn` helper, or mark `trusted fn main`). On FreeBSD, `libc.so.6`, `libm.so.6`, and `libpthread.so.0` are translated to FreeBSD's own libraries, and system libraries such as `libsqlite3.so.0` work (`pkg install sqlite3`). On Windows, `extern "NAME.dll"` loads a DLL, `libc.so.6` and `libm.so.6` map to `ucrtbase.dll`, and `libsqlite3.so.0` maps to `sqlite3.dll` (in the program folder or `PATH`). `rama build --static` links `NAME.o` for `libNAME.so` from the folder of the file or `~/.cache/rama/c` (Linux x86-64 only, built with `-ffreestanding -fno-pic`, no missing functions; `unsupported_on_target` on FreeBSD and Windows). SQLite: run `sh tools/sqlite/build.sh` once. Libraries of the system hang or crash when several `Task`s call them.
- **Capabilities and FFI**: Declare interfaces with `proto P { fn f(self) -> str }` and implement them with `impl P for T { .. }` for any type, also `str` or a type of another module. A function in a `proto` can have a default body (including functions without `self`, generic functions, and generic `impl<T: P> P for Box<T>`); an `impl` takes that body unless it writes its own, and otherwise must define every remaining function of its `proto`. `impl T { .. }` adds functions to an existing type. `fn f<T: P>(x: T)` takes only types with an `impl P`, and methods can have type parameters too, called as `x.f(y)` or `x.f<T>(y)`. `impl<T: P> P for Vec<T> { .. }` covers all lists, and `Self` in a `proto` is the implementing type. Put `@json.Data` above a struct or enum (or `impl json.Data for m.T` without a body for a type from another module; bodyless `impl json.Data for T` on a local type is `missing_body`) so the compiler generates `to_data(self) -> Value` and `from_data(v: Value) -> Self | DataError`; `u8`..`i32` and `Vec<u8>` implement `Data`, and fields with a default value may be missing. `x is_a T` and `x is_not_a T` ask for a type or a proto at compile time, and the branch that does not apply is left out. When a method of a `proto` says what it `needs`, an `impl` that needs more is the error `extra_need`. List requirements with `needs { ... }`, and bind providers lexically with `with Proto = Type { ... }` or `with resource as r { ... }` (which invokes `close()` on scope exit). Declare external C libraries with `extern "libname.so" { fn ... }`; calls to them add the `Ffi` capability, which is inferred everywhere, including `main`, so do not write it. `needs` is an optional promise: a written list (`needs {}` or `needs { Clock }`) rejects anything beyond it. C calls are rejected in `@pure`, `@checkfree`, and `@abortfree` functions.

## Standard library modules (`std/`)

Import standard modules with `use std/name` (`std/prelude.rama` loads automatically unless `--no-prelude` is passed):

| Module | Contents |
| --- | --- |
| `std/prelude.rama` | Core types (`Vec<T>`, `Vec<f64>`, `Vec<i32>`, `Vec<u8>`, `Map`), polymorphic `len(x)` / `.len()`, ASCII/scalar helpers (`hex_val`, `is_alnum`, `is_hex_digit`, `to_lower_ascii`, `min`, `max`, `abs`), `impl str` / `Vec<u8>` / `Vec` / `Map` methods, file/dir syscalls, subprocess capture |
| `std/encoding.rama` | Pure-Rama zero-libc codecs (`hex_encode`, `hex_decode`, `pct_encode`, `pct_decode`, `base64_encode`, `base64_decode`, `base64url_encode`, `base64url_decode`) with 14 zero-axiom proofs |
| `std/unicode.rama` | Characters as readers see them (Unicode 18): `text.chars()`, `.count_chars()`, `.first_chars(n)`, `.codes()` and `text_of(codes)`, `.is_emoji()`, `.columns()` in a terminal. `text.len()` counts bytes |
| `std/process.rama` | `process.run(path, args, most)` gives `Finished { code, printed }`; `process.find("git")` looks in `PATH` |
| `std/hash.rama` | `sha256(bytes)`, `hmac_sha256(key, message)`, `pbkdf2_sha256(password, salt, rounds)`; `sys_random(n)` of `std/sys` gives random bytes |
| `std/sync.rama` | Zero-libc Linux, FreeBSD, and Windows OS threads (`Task<T>.spawn`, `join`), deep-copied values, bounded MPMC `Channel<T>` (`send`, `recv`, `recv_or`, `try_recv`, `close`), `Scope`, `Mutex<T>` (`with m.lock() as held`, `get`, `set`), `AtomicInt`, `ThreadPool`, and `ParPool`/`par_for` (in `trusted fn`) |
| `std/math.rama` | Pure-Rama zero-libc IEEE-754 scientific math (`fabs`, `fmin`, `fmax`, `floor_f64`, `exp_f64`, `log_f64`, `sin_f64`, `cos_f64`, `atan2_f64`, `tanh_f64`, `erfc_f64`, `pow_f64`, `f32_to_bits`, `bits_to_f32`) with 19 proofs |
| `std/stm.rama` | Clojure-style optimistic MVCC `StmRef`, `StmTx`, deadlock-free address-ordered `stm_transfer`, 10 zero-axiom proofs |
| `std/pds.rama` | Flat-arena persistent collections (`PdsArena`, 4-way radix `PVec`, hash-trie `PMap`) with O(1) snapshots and 13 proofs |
| `std/deflate.rama` | `deflate(bytes)`, `inflate(bytes, most)`, and `PackedFile`: `#embed("ui/page.html").text()` is a file of the project inside of the program, `.bytes()` for others |
| `std/gpu.rama` | Runs `@gpu fn` kernels on NVIDIA GPUs through the driver (`libcuda.so.1`), without C: `Gpu.open`, `load(#gpu_code())`, `kernel(name)`, `queue.run`, recorded graphs (`record`, `finish`, `replay`), copies between host and GPU memory (`queue.write`, `queue.read`, `queue.copy`), pinned host memory |
| `std/linalg.rama` | Row-major `Mat` over packed `Vec<f64>` (`zeros`, `eye`, `add`, `scale`, `transpose`, `matmul`, `matvec`, `frobenius`, `solve_linear`) with 13 proofs |
| `std/df.rama` | Columnar SoA `DataFrame` (`add_col`, `col`, `sum`, `mean`, `min_val`, `max_val`, `filter_gt`) with 9 proofs |
| `std/data.rama` | `proto Data` (with `write_to`, `read_from`, `u8`..`i32`, `Vec<u8>`), `proto Writer`, `proto Reader`, `Value` (`Null`, `Bool`, `Number`, `Text`, `List`, `Record`), `DataError`, and `@json.` / `@data.` annotations (`Name`, `Names`, `Alias`, `OmitEmpty`, `Skip`, `Flatten`, `Convert`, `Strict`, `Tag`) for JSON and other formats |
| `std/float.rama` | `f64_read(text) -> f64 \| NotANumber`, exact. `f"{x}"` writes the shortest exact text of an `f64` (`0.1`, `5.0`, `1e+300`), `f"{x:.2}"` two digits after the point, and `text.to_float()` reads a number from the start of a text. Loaded without `use` |
| `std/clock.rama` | `Clock` proto with `SystemClock` and deterministic `MockClock` |
| `std/cli.rama` | Command-line flag parsing, `.env` loading, and `CliError`-based validation |
| `std/os/system.rama` | All operating system calls in one file (`os_read`, `os_write`, `os_open`, `os_take`, `os_start`, `os_wait_while`/`os_wake`, sockets, `os_watcher`, and `OS_*` constants and errors); `#syscallN` lives only here (`std/os/freebsd.rama` and `std/os/windows.rama` override what differs on FreeBSD and Windows) |
| `std/sys.rama` / `std/test_rt.rama` | Files, processes, sockets, and watchers with Rama types (`sys_close`, `sys_wait`, `sys_watcher`, `sys_watch`, `sys_watch_wait`, `SysEvent`, `OS_*` constants) and `rama test` runtime |
| `apps/web/ui_shell.rama` | Shared OpenCode `oc-2`-inspired web UI shell (dark/light tokens, 0.5px micro-elevation, resizable left rail, 44px header, theme-adaptive `RAMA` wordmark, 6 layout proofs) |
| `apps/web/chart.rama` | Presentation-layer inline SVG bar chart renderer (`chart_bar_svg`) decoupled from `std/df.rama` |
| `apps/web/workers.rama` | Cloudflare Workers bindings (`workers.fetch`, `workers.send`, `workers.kv`, `workers.d1`) with host JSPI |

### Idiomatic core API in `std/prelude.rama` and `std/encoding.rama`

Prefer universal `len(x)` / `.len()`, `let out: Vec<u8> = []` + `.append()` / `.push()` / `.to_str()`, `s[i]` / `s[a..b]`, and methods over legacy C-style `str_*` / `vec_*` / `bytes_*` wrappers:

| API | Purpose |
| --- | --- |
| `len(x)` / `x.len()`, `x.is_empty()` | Polymorphic length (and BCE bound) on `str`, `Vec<u8>`, `Vec<T>`, `Map`, and any `impl T { fn len(self) }` |
| `[]` for a `Vec<u8>`, `Vec<u8>.with_cap(n)`, `Vec<u8>.from_str(s)` | Growable byte buffer with `.push(b)`, `.append(s)`, `.append_bytes(o)`, `.clear()`, `.truncate(n)`, `.to_str()` |
| `[]`, `Vec.with_cap(n)`, `Map.new()` | Collections with `.push(x)`, `.pop()`, `.clear()`, `v[i]`, `v[lo..hi]`, `m.set/get/has` |
| `is_ws`, `is_digit`, `is_alpha`, `is_alnum`, `is_hex_digit`, `hex_val`, `to_lower_ascii`, `to_upper_ascii` | ASCII classification, hex decoding (`0..15` or `-1`), and case conversion |
| `min(a, b)`, `max(a, b)`, `abs(x)` | Core `i64` scalar operations |
| `s[i]`, `s[a..b]`, `s.trim()`, `s.split(sep)`, `s.split_once(sep)`, `s.replace(old, new)`, `s.to_lower()`, `s.to_upper()`, `s.is_uint()`, `s.to_int()` | String slicing, splitting, normalization, and parsing |
| `s.starts_with(p)`, `s.ends_with(p)`, `s.contains(sub)`, `s.find(sub)`, `s.find_byte(ch)`, `s.eq_ci(o)`, `s.starts_with_ci(p)`, `s.ends_with_ci(p)`, `s.contains_ci(sub)`, `s.find_ci(sub)` | Exact and ASCII case-insensitive search and matching |
| `hex_encode`/`hex_decode`, `pct_encode`/`pct_decode`, `base64_encode`/`base64_decode`, `base64url_encode`/`base64url_decode` | Codecs in `std/encoding.rama` (never duplicate local hex or percent encoders) |
| `str_skip_quoted`, `str_find_unquoted`, `str_skip_ws`, `str_skip_ws_and_comments`, `str_match_word_at`, `str_read_ident`, `str_find_matching`, `str_escape_rama` | Lexer/DSL scanning helpers for extensions |
| `read_file(p)`, `write_file(p, b)`, `list_dir(p)`, `file_exists(p)`, `file_size(p)`, `is_dir(p)`, `mkdir_all(p)`, `remove_file(p)` | File and directory operations: `read_file`, `write_file`, and `list_dir` return `Vec<u8>`, `unit`, or `Vec<str>` or `FileError` (`task`, `path`, `code`, `message()`, `is_missing()`, `is_forbidden()`); handle with `?`, `else`, or `match` (`unhandled_error`) |
| `exec_capture(bin, a1, a2, a3)`, `exec_capture_rc(...)` (text and exit code), `exec_status(...)`, `env_get(key)`, `getpid()` | Subprocess execution, environment lookup, process ID |

### Vector functions (`@simd fn`, Stage 1 compiler, AVX-512)

```rama
@simd trusted fn dot(a: ptr, b: ptr, n: i64) -> f64 {
    mut acc = f32x16.zero()
    for i in 0..n / 16 {
        acc = acc.add_mul(f32x16.load(a, i * 64), f32x16.load(b, i * 64))
    }
    return acc.sum()
}
```

- Every value stays in a register (32 vectors, 13 integers); needing more is the error `simd`. There are no calls except the vector methods, `#load*`, `#store*`, and another `@simd fn` that returns a vector, which is expanded in place.
- A loop with at most 8 rounds known at compile time is unrolled.
- At most 6 parameters: `i64`, `ptr`, `f64`, or a struct whose 8-byte fields are read with `job.field`. Results are `i64` or `f64`. Shifts and integer division need a constant on the right.
- Create: `T.load(p, off)`, `T.zero()`, `T.splat(x)`, `T.splat_at(p, off)` (one 32-bit value in all lanes), `f32x16.load_f16`, `i32x16.load_i8`, `i32x16.load_u8`. Store: `v.store(p, off)`, `.store_f16`, `.store_i8` (saturates), `.store_one` (lane 0).
- `f32x16`: `+ - * /`, `.add_mul(a, b)` (`v + a * b`, one rounding), `.sub_mul`, `.max`, `.min`, `.abs()`, `.sqrt()`, `.round()`, `.scale2(y)` (`v * 2^floor(y)`), `.to_i32()`, `.sum()`. `.sum_all()` and `.max_all()` put the result in every lane.
- `i32x16`: `+ - * & | ^ << >>`, `.max`, `.min`, `.to_f32()`, `.sum()`, `.add_dot(u, s)` (adds the four `u8 * i8` products of each lane; AVX-512 VNNI). `u8x64` and `i8x64`: `+ - & | ^ <<`, and `>>` on `u8x64`. `.as_i8x64()`, `.as_u8x64()`, `.as_i32x16()` reinterpret the same bytes.
- `table.pick(lanes)` looks up values: lane `i` of the result is lane `lanes[i] & 15` of the `f32x16` or `i32x16` table. An `i8x64` table has the same 16 bytes four times, and takes 64 lanes from 0 to 15 as `u8x64`. `i32x16 >> i32x16` and `<<` shift each lane by its own number of bits. `.as_f32x16()` and `.as_i32x16()` see the same bits as the other type.
- A number next to a vector means that number in every lane: `x * 0.5`, `b & 15`.

### GPU kernels (`@gpu fn`, Stage 1 compiler, NVIDIA)

```rama
use std/gpu

@gpu fn scaled(x: Vec<f32>, i: i32, k: f32) -> f32 { return x[i] * k }

@gpu fn norm(x: Vec<f32>, out: Vec<f32>, n: i32) {
    let sums = Vec<f32>.shared(32)
    mut s = 0.0
    mut i = gpu.thread
    while i < n {
        s = s.add_mul(x[i], x[i])
        i += gpu.threads
    }
    sums[gpu.warp] = gpu.sum(s)
    gpu.barrier()
    mut all = 0.0
    for w in 0..gpu.threads / 32 { all += sums[w] }
    if gpu.thread < n { out[gpu.thread] = scaled(x, gpu.thread, all.fast_rsqrt()) }
}

fn main() {
    let gpu = Gpu.open(0)
    let norm = gpu.load(#gpu_code()).kernel("norm")
    let x = gpu.alloc(4096)
    let out = gpu.alloc(4096)
    gpu.queue.run(norm, 1, 256, [x, out, 256]) // 1 group of 256 threads
    gpu.queue.wait()
}
```

- `#gpu_code()` is the text of every kernel in the program, packed; `.text()` with `use std/deflate` shows it. A `@gpu fn` without a result is a kernel, unless another `@gpu fn` calls it. A call to another `@gpu fn` is expanded in place, so a fused kernel is a function that calls its stages. Constant arguments stay constants there, and an `if` on a constant compiles only the chosen branch.
- `let (a, b) = (x, y)` binds several names.
- Values: `i32`, `i64`, `f32`, `bool`, and groups with a fixed size (`[0.0, 0.0]`, `i32x4`, `f32x4`, and `Vec<f32>.zeros(64)` or `Vec<i32>.zeros(64)` with up to 256 numbers in registers), indexed by constants. A `@gpu fn` can return a group such as `i32x4`. Nothing converts on its own except constants: `.to_f32()`, `.to_i32()` (nearest), `.to_i64()`, `.bits()`, `.as_f32()`.
- A `Vec<T>` parameter is the address of its first element, and indexes are not checked. Elements: `f32`, `f16`, `i64`, `i32`, `i16`, `u16`, `i8`, `u8`, `i32x2`, `i32x4`, `f32x2`, `f32x4`. `x[from..]` is a slice, `Vec<i32x4>.of(x)` is the same memory with other elements, and `Vec<f32>.shared(64)` is memory shared by one group.
- `gpu.lane` (0 to 31), `gpu.warp`, `gpu.thread`, `gpu.threads`, `gpu.group`, `gpu.groups`; `gpu.barrier()`, `gpu.sum(x)` and `gpu.max(x)` over a warp, `gpu.shuffle(x, lane)`; `gpu.registers(128)` limits the registers of a thread, so that more warps run at once (512 registers of a lane are shared by them: 4 warps with 128, 3 with 168), which can change the speed of a kernel a lot; `x.atomic_add(i, v)`, `x.atomic_max(i, v)`.
- `flags.atomic_store(i, v)` and `flags.atomic_load(i)` hand over work between threads, between kernels of two queues, and between a kernel and the CPU (memory from `gpu.alloc_host`, where the CPU uses `atomic_load(p, off)` and `atomic_store(p, off, v)`). Who loads the new value sees everything that was written before it was stored; when all threads of a group wrote something, they meet at `gpu.barrier()` first, and one of them stores the flag. A loop that waits for a flag needs an end, because nothing can stop a kernel.
- `gpu.range(most, GPU_PIECE)` is memory that can grow and shrink at its end without changing its address `at`: `range.resize(bytes)`, then `range.free()` before the program closes the GPU.
- One program runs on every NVIDIA GPU from the A100 and RTX 30 on, up to the newest: `Gpu.load` takes instructions out that an older one does not have, such as the early start of `gpu.wait()`. Without products of matrices it also runs on an RTX 20. `gpu.generation` is 86 for RTX 30, 89 for RTX 40, 90 for the H100, and 120 for RTX 50. To try the code of an older one on a new one, set `RAMA_GPU_GENERATION=86`.
- Kernels of a queue run one after another. One with `gpu.wait()` may start before the one in front of it is done, and waits there until all of that one's results can be read. Before the wait it may only read what no earlier kernel writes, such as weights. `gpu.start_next()` allows the next kernel to start, as early as possible; without it, that one starts when this one is done. A short kernel has both lines at its start. This needs an RTX 50 or a data center GPU from the H100 on.
- Matrix units, used by a whole warp: `gpu.multiply(a, b)` multiplies 16 rows of 32 signed bytes (`a: i32x4`, two rows per thread) with 8 columns (`b: i32x2`) into an `i32x4`, and `gpu.multiply(a, b, sums)` adds to an `i32x4`. With other sums it takes 16 half floats per row and column and adds to an `f32x4`, or to an `i32x2` of packed half floats, which is less exact and twice as fast on GeForce cards. `gpu.pack_f16(x, y)` packs two half floats, and `gpu.multiply_f16(a, b)` multiplies both halves of two words. `tests/gpu_multiply.rama` shows which thread holds which values.
- `f32`: `.add_mul(a, b)`, `.sub_mul`, `.max`, `.min`, `.abs()`, `.sqrt()`, `.round()`, `.floor()`. Approximations have `fast` in their name: `.fast_rsqrt()`, `.fast_exp2()`, `.fast_log2()`, `.fast_sin()`, `.fast_cos()`. `i32`: `.add_dot(u, s)` adds four `u8 * i8` products; `.low_f16()` and `.high_f16()` read packed halves. `>>` is an unsigned shift.
- A `for` with at most 64 rounds known at compile time is unrolled. That is fast for work that repeats, but a program that runs many different kernels needs short ones, because a processor of the GPU keeps only the code of a few: use `while` there.
- Constants in an index (`x[i * 8 + 3]`) cost nothing, and neither do shifts for `/` and `%` by a power of two when the number cannot be negative (`gpu.lane`, `gpu.group`, and sums or products of these). Indexes must not overflow an `i32`.

### Cross-architecture SIMD and hardware math builtins

- `vec_add4(dst, a, b)` adds four packed 32-bit integers from `a` and `b`, stores the 16-byte result at `dst`, and returns `dst` (x86-64 SSE2 `paddd`, AArch64 NEON `add v0.4s`, RV64 RVV 1.0 `vadd.vv`). Requires a `trusted fn`.
- Safe scalar bit/FMA builtins: `popcnt64(x)`, `clz64(x)`, `ctz64(x)`, `fma_f64(a, b, c)` (`vfmadd213sd`).
- Packed `f32` memory and AVX2+FMA vector builtins (require a `trusted fn`): `load_f32(p, off)`, `store_f32(p, off, val)`, `simd_f64_sum(a, n)`, `simd_f64_axpy(dst, x, alpha, n)`, `simd_f32_dot(a, b, n)`, `simd_f32_axpy(dst, x, alpha, n)`, `simd_f32_sum(a, n)`.

## First-class testing (`rama test`)

Write unit tests, parameterized tables, and shrinking property fuzzers directly in `.rama` files:

```rama
fn clamp(x: i64, lo: i64, hi: i64) -> i64 = max(lo, min(x, hi))

test "clamp stays within bounds" {
    assert_eq(clamp(15, 0, 10), 10)
}
```

- Every test executes in an isolated forked child process so contract traps (`101`/`102`), assertion failures (`103`), and signals (`SIGFPE`, `SIGSEGV`) do not abort later tests.
- `rama test` supports `--filter <substr>`, `--seed <n>`, `--fuzz-runs <n>`, `--json`, `--list`, and directory traversal (`rama test dir/`).
- Production `rama build` erases `test` blocks to 0 bytes, and `-O2` erases assertions statically proven by the verifier.

## Modules and prefixes

Each `.rama` file is a module. `use` makes its names visible in the importing file, and `as` puts them behind a prefix. The path starts at the root of the project, the nearest folder above the file that contains `project.rama` (without one, the folder of the main file), and has no quotes, `..`, or `.rama`. `std/` and `ext/` come from the project when it has them, otherwise from the compiler:

```rama
use apps/web/web as web
use ext/json@0.1.0 as json

fn answer(cx: web.Cx) { cx.json(json! { "path": cx.path() }) }
```

- Only `pub` functions and methods can be called from other files (`private_name`); methods of an `impl Proto for T` always can. A name defined twice in one file is `defined_twice`.
- `m.name` is a function or constant of the module that is `pub`, or a type or enum variant (`m.Color`, `m.Red`). It also finds what the module imports with a plain `use`, so an umbrella file such as `apps/web/web.rama` works. It works in calls, function values (`.map(json.write)`), f-strings, patterns, types, `impl m.Trait for T`, `needs { m.Service }`, and `with m.Service = ...`.
- With `as`, the names of that module need the prefix. Methods do not (`cx.json(...)`), and the prelude is always visible.
- A local variable or parameter with the same name hides the prefix.
- Modules may define the same names. Inside a file, its own definition is used first. An unprefixed name that two plain imports define, or that a plain import and the prelude define, is an `ambiguous` error; add `as` to fix it.
- Two versions of an extension can share a file: `use ext/sql@0.1.0 as old`, `use ext/sql@0.2.0 as sql`, then `old.sql! { ... }` and `sql.sql! { ... }`. A plain `sql!` means the extension imported without `as`.
- Write short names in a module (`parse`, not `json_parse`) and import it with `as`.

## Versioned file-scoped extensions (`ext/`)

Extensions live under `ext/<name>/<semver>/ext.rama` and are scoped to the importing file before AST merge. Different files in the same binary can pin different versions (`@0.1.0` alongside `@0.2.0`). The repository keeps only the newest version of each extension, and all start at 0.1.0.

```rama
use ext/atelier@0.1.0       // declarative vector graphics & Bezier path DSL (canvas, paper ->, palette, layer, path { M .. -- ~ -- cycle }, #hex@op%, deg, polar)
use ext/flow@0.1.0          // zero-alloc CPS stream fusion (`Vec<i64>` parameters and results), Clojure Reducers `par N [chunk C]` / `fold(..., combine=...)` / `monoid` / order-preserving `foldcat` / `remove` / short-circuiting `take`/`drop`/`take_while`, and event-sourced `depot -> state -> on -> derive -> replay` services
use ext/json@0.1.0 as json  // json! with Rama values, jq!, json.write(x), json.read<T>(text), json.parse(text); `@json.Data` above a struct or enum (or `impl json.Data for m.T` for another module) supports `u8`..`i32`, `Vec<u8>`, `T | Missing` (`null` or absent reads as `Missing`), and `@json.` / `@data.` annotations (`Name`, `Names`, `Alias`, `OmitEmpty`, `Skip`, `Flatten`, `Convert`, `Strict`, `Tag`); values: v.get("name"), v.at(0), v.items(), v.text_or(""), v.int_or(0)
use ext/xml@0.1.0           // quasi-quoted xml!, xml_str!, xml_query! with {expr} auto-escaping, {!raw}, {?cond => val}, fragments
use ext/html@0.1.0          // checked, auto-escaped HTML: html! { <ul>{for x in xs { <li>{x}</li> }}</ul> }, html_into!(out) { .. }
use ext/haml@0.1.0          // the same as an outline in the style of Ruby's Haml: haml! { .. }
use ext/pug@0.1.0           // the same in the style of Pug: pug! { .. }
use ext/sqlite@0.1.0        // typed, atomic sql!(db) { ... } blocks for SQLite; mark tables once with `@sql.Table` (prefix stays `@sql.`; optional `@sql.Table("NAME")`, `@sql.Column("COL")`, `T | Missing` for NULL; `CREATE TABLE` must agree on NULL, and in SQLite only `INTEGER PRIMARY KEY` is non-null); `SELECT *` / `RETURNING *` return `Vec<T>` (except nullable join sides; `T.from_rows(db.query(q))` for `SqlQuery`); `$name`, `$a.b[0]`, `$(expr)` take their type from the column (`$x:INT` where no column shows it); `with db.begin() as tx { ...; return tx.commit() }` rolls back otherwise; `sql! { ... }` returns a `SqlQuery`. `use ext/sql@0.1.0` for `fn f<D: SqlDb>(db: D)` on any database
use ext/postgres@0.1.0      // the same for PostgreSQL: `with postgres_open("postgres://user:password@host:5432/db") as db { .. }`; `= ANY($ids)` takes a `Vec`, `db.code` is the SQLSTATE; TLS and DNS are missing
use ext/clj@0.1.0          // Clojure: clj! { (defn f ^str [^str name n] ..) }, let, cond, loop/recur, ->>, map/filter/reduce, (:field x), (.method x); (ns shop.prices (:require [shop.shapes :as s])) is `impl shop_prices { .. }`
use ext/ml@0.1.0            // OCaml in `ml! { .. }`: `let`, `type`, `match .. with`, `|>`; types are hints, without one a value is `int`
```

Additional domain modules live under `ext/quantum/` (quantum circuit simulator, OpenQASM 3.0, 7 proofs) and `ext/accel/` (`tt_metal.rama`, `csl.rama`, `dgx_nccl.rama`).

Each versioned extension splits by visibility into three layers:
1. Formal proofs (`inductive`, `total fn`, `proof`), verified with zero axioms and zero holes before hooks execute.
2. Compile-time hooks (`pub comptime fn`): `ext_version() -> str`, `ext_dsl_name() -> str`, `ext_dsl(name: str, body: str, types: Vec<TypeDecl>) -> str` (`types` optional), `ext_type(t: TypeDecl) -> str` (for `std/annotation` structs), and `ext_check(src: str) -> str`. Return `"ERR:<message>\n"` from `ext_dsl` or `ext_type`, or `"ERR:<line>:<code>:<message>\n"` from `ext_check`, to raise a compile error.
3. Optional runtime library API (`pub fn`, `struct`, `enum` without `comptime`), imported once into callers while private helpers stay compile-time-only. Code that `ext_dsl` returns calls the runtime functions as `__ext.name(...)`, which works for every way a file can import the extension.

## Dependent proofs, mutation fuzzing, and `rama-core`

Write formal specifications using plain inductives, indexed inductive families, stratified universes (`Prop`, `Type0`, `Type1`, `Type2`), higher-order function types (`Fn<A, B>` with `app(f, x)`), `total fn`, and `proof`:

```rama
inductive Nat { Z, S(n: Nat) }

total fn add(a: Nat, b: Nat) -> Nat {
    match a {
        Z => b,
        S(k) => S(add(k, b))
    }
}

proof add_zero_right(a: Nat) : Eq(add(a, Z), a) {
    match a {
        Z => refl,
        S(k) => rw(add_zero_right(k), refl)
    }
}

inductive Even(n: Nat) : Prop {
    EvZ() : Even(Z),
    EvSS(k: Nat, h: Even(k)) : Even(S(S(k)))
}

proof one_not_even(h: Even(S(Z))) : False {
    match h {}
}
```

Soundness guarantees enforced by the compiler and independently re-verified by `tools/rama_core.rama`:

- **Integer domains:** Use `Int` for unbounded mathematical integers in `omega` and `ring`. Bounded `i64` arithmetic in `omega` requires explicit bounds proving no 64-bit signed overflow, or use `bv_decide` for bit-exact two's-complement 64-bit proofs.
- **Stratified universes and strict positivity:** Inductives live in `Prop < Type0 < Type1 < Type2` (default `Type0` for plain inductives, `Prop` for `: Prop` families). Self-referential types (`Type0 : Type0`) and negative recursive occurrences (`Fn<Bad, i64>`, `Not(Bad)`) are rejected.
- **Indexed inductive families:** Constructors take value and hypothesis parameters and return `: Family(idx0, ...)`. Dependent `match d { ... }` performs syntactic index unification, discharges provably impossible constructors (including empty `match d {}`), and requires exhaustiveness over all remaining cases.
- **Multi-parameter totality and opacity:** `total fn` checks purity, typing, and structural termination across any fixed inductive parameter. Mark definitions `@opaque total fn` to keep them folded until explicitly opened with `unfolding(f); body`.

Built-in proof terms and tactics:

- `refl` and `decide`: definitional equality and ground arithmetic or boolean decision
- `omega`: general linear integer arithmetic with Fourier-Motzkin elimination and GCD floor cuts (emits Farkas and division certificates)
- `ring`: multivariate polynomial ideal reduction over equality hypotheses (emits monomial-multiplier certificates; note `^` is bitwise XOR in core Rama)
- `bv_decide`: bit-exact 64-bit two's-complement SMT via Tseitin bit-blasting and CDCL with RUP certificates and concrete counterexamples
- `simp` and `simp(h1, ...)`: kernel-checked equational simplifier elaborating to primitive `rw`, `rw_rev`, `refl`, and `decide` steps
- `grind`: combines the others, and tries both cases of every `if` and number `match` inside the `total fn`s of the goal
- `if c { proof } else { proof }`: both cases by hand; in each, `c` or its opposite is a hypothesis
- `rw(h, body)` and `rw_rev(h, body)`: forward and reverse rewriting along an equality proof
- `subst(eq, h)` and `subst_rev(eq, h)`: transport a hypothesis along an equality proof
- `sym(h)`, `trans(p, q)`, `cong(Ctor, h)`, `inj(h)` / `inj(h, idx)`: equality and constructor injectivity combinators
- `pair(a, b)`, `fst(p)`, `snd(p)`, `inl(p)`, `inr(p)`, `match_or(p, |a| ..., |b| ...)`: conjunction and disjunction
- `(x: T) -> P`, `Exists(x: T, P)`, `exists(w, body)`, `elim_exists(h, |w, hw| body)`, `|x| body`: quantifiers, implications, and negations
- `absurd(h)` and `absurd(omega)`: discharge contradictory hypotheses or infeasible arithmetic contexts

See `spec-self/metatheory.rama` for Rama's self-hosted 109-theorem Core-Rama metatheory (open-context quantitative substitution, 23-rule preservation, canonical forms, progress, multi-step type safety, proof erasure, stack-IR lowering, and CPU/GPU SPIR-V equivalence). Use `tools/rama_core.rama --receipt <file>` for an independent de Bruijn replay receipt with `spec_digest`, `cert_digest`, and trust-waiver counts.

Verify every new specification or extension with three checks:

1. `./stage1/rama prove <file>` (`0 axiom(s), 0 hole(s)`).
2. `./stage1/rama run tools/spec_fuzz.rama -- --strict-lint <file>` (`lint_warnings=0` and `100% killed` mutants).
3. `./stage1/rama prove <file> --emit-cert=/tmp/out.ramacert` followed by `./stage1/rama run tools/rama_core.rama -- /tmp/out.ramacert` (independent zero-tactic de Bruijn certificate verifier).

## DRY style rules and pitfalls

Follow these rules in every `.rama` file:

1. Write `-1`, never `0 - 1`. Unary negation is built into both compilers.
2. Use `==` and `!=` on `str` values (for example, `name == "app"`), never `str_eq(a, b)`. Use typed lists such as `Vec<str>` and `v[i]` instead of `ptr` and `vec_get`.
3. Use character literals (`'"'`, `'\n'`, `':'`, `'{'`, `'}'`) instead of raw ASCII integers.
4. Do not call `#load8` outside `std/prelude.rama` or compiler internals. Use `s[i]` and `std/prelude.rama` string helpers.
5. Reuse `std/prelude.rama` instead of reimplementing string search, trimming, splitting, or file helpers.
6. Keep functions small (target under 60 lines) and format with `rama fmt` before checking or committing.
7. Function parameters are immutable. Declare bindings with `let x = ...` (immutable) or `mut x = ...` (mutable); `let mut` is an error. Ranges in parentheses support `(lo..hi).sum()`, `.fold(init, |a, x| ...)`, `.map(...)`, and `.filter(...)`; they cannot be stored in a variable. Copy a parameter into `mut x = param` if you need to reassign it locally.
8. Postfix `(` and `[` attach only on the same line as the callee expression. Never put a newline between a function name and `(`.
9. `str` values are NUL-terminated. Keep arbitrary binary payloads in `Vec<u8>` (for example, return `Vec<u8>` and call `cx.send_bytes(...)` in `apps/web/` handlers) rather than converting through `bytes_to_str`.
10. `str_find(s, start, sub)` and `str_find_byte(s, start, ch)` take `start` as the second argument and the needle as the third.

### Reserved words

`fn`, `struct`, `enum`, `impl`, `is_a`, `is_not_a`, `use`, `as`, `pub`, `let`, `mut`, `if`, `else`, `match`, `while`, `for`, `in`, `loop`, `return`, `break`, `continue`, `needs`, `requires`, `ensures`, `true`, `false`, `Eq`, `And`, `Or`, `Not`.

Words such as `total`, `own`, `region`, `query`, `proof`, `rule`, `sym`, and `move` are keywords only where they mean something (`total fn`, `region { .. }`), and ordinary names elsewhere: `let total = 5`. Names starting with `__with_` belong to the compiler (`reserved_name`).

## Keeping the skill and editor grammars in sync

Whenever keywords, operators, string forms, compiler flags, targets, standard library modules, or extensions change:

1. Update `skills/rama/SKILL.md` in the same milestone so the reference stays accurate.
2. When syntax changes, update `spec/grammar_spec.rama` and verify it with `tools/spec_fuzz.rama --strict-lint`.
3. Regenerate all editor definitions with `./stage1/rama run tools/syntax_gen.rama -- editors`.
4. Rebuild Tree-sitter and Zed WASM (`cd editors/tree-sitter && bunx tree-sitter-cli generate --abi 14 && bunx tree-sitter-cli build --wasm -o ../zed/grammars/rama.wasm`) and check that `bunx tree-sitter-cli parse -q` succeeds across all `.rama` files.
5. Sync `editors/zed/` into `$XDG_DATA_HOME/zed/extensions/installed/rama/` on Linux.
6. Update `apps/site/` (`book_data.rama`, `tutorials_data.rama`, `site.rama`) and re-export the static site (`./stage1/rama build -O2 apps/site/site.rama -o /tmp/rama-site && /tmp/rama-site --export <dir> --base-path /rama`) so the website stays in sync with the language. Author all HTML in Rama apps via `ext/html@0.1.0` (`html!` / `html_into!`).
