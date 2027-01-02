# What is new

Rama is an alpha project: every version can change the language. Updates count up the last number: 0.1.1, 0.1.2, and so on. Each version below lists what is new and, under "Upgrade", what to change in your code. `rama --version` prints the version you have.

## 0.1.20

- **JSON goes straight between your types and text:** `json.write(x)` and `json.read<T>(text)` for types with `@json.Data` no longer build a `json.Value` in between, while keeping the same results and error messages; `json.parse` is faster too. In `benchmarks/json_suite/run.py` (200,000 records, 18 MB of text, MB/s, best of five), Rama writes at 870, reads records at 725, and reads any data at 350, up from 176, 88, and 120 in 0.1.19. On the same test, Rust with `serde_json` does 1,650, 640, and 230, and Node does 630 for writing and 335 for reading any data. Rama is faster than `serde_json` at reading and about half as fast at writing. JSON strictly follows RFC 8259, and the public JSONTestSuite is now a permanent test; the only known gap is that a text containing `\u0000` is refused because a Rama string cannot hold a zero byte yet.
- **Direct streaming formats (`std/data`):** `std/data` now provides `proto Writer` and `proto Reader`, and `proto Data` gains `write_to` and `read_from` with default bodies so existing `impl Data` blocks need no changes. A new format such as CBOR or YAML can implement `Writer` and `Reader` so every `@data.Data` type works with it at full speed without building a `Value`.
- **Shared enum variant names:** two enums can now share variant names in the same file or across modules, such as `Start` in both `Event` and `Trip`. The expected type picks the variant in variables (`let e: Event = Start`), arguments, return values, struct fields, list items, and `match` patterns, and `Event.Start` or `Event.Move(3)` works everywhere as a value or pattern. When no type decides, the compiler reports the ambiguity and names both qualified forms.
- **Passing type parameters on:** calling `twice<i64, W>(a, b)` inside a generic function or method now works, and a generic method in an `impl` may name its type parameters differently from the `proto`.
- **Faster programs and compiler:** the optimizer now runs on almost all functions (up from about a third), handling fields, struct literals, `match`, `loop`, and methods, and inlining small functions with early returns. Text length, comparison, and copying now process eight bytes at a time: joining 30 million short texts takes 200 ms instead of 416 ms. The compiler itself is 4% faster and uses 10% less memory than in 0.1.19, although it now does more.

### Fixed

- With `-O2`, a function call inside a comparison whose result was stored, such as `let is_done = step(x) == 2`, ran twice, repeating any side effects. Random test programs compared against Python caught the mistake.
- `rama profile` counted time from a second thread under the function that spawned it, and reported a wrong status for some programs that ended through a signal.

### Upgrade

- Nothing needs to change in your code.

## 0.1.19

- **`@json.Data` replaces `impl json.Data for Hut` without a body:** put `@json.Data` above a struct or enum to make it readable and writable with `json.write` and `json.read`. Annotations for names and fields can now use the format prefix too, such as `@json.Name("price_eur")`, `@json.Names("camelCase")`, and `@json.OmitEmpty`; they mean the same as `@data.Name` and the other `@data` annotations, which still work. Writing `impl json.Data for Hut` without a body is now an error (`missing_body`) whose message suggests `@json.Data`, except for a type from another module (`impl json.Data for m.Hut`), which stays valid because a file cannot annotate a type it does not define. For full control, write `impl json.Data for Hut { fn to_data(..) .. fn from_data(..) .. }`.
- **Small number types as data:** `u8`, `i8`, `u16`, `i16`, `u32`, `i32`, and `Vec<u8>` now implement `Data`. A number outside its range fails with its place, such as `g[1]: expected a whole number from 0 to 255, found 300`.
- **Default function bodies in a `proto`:** a function in a `proto` can now have a body, which an `impl` inherits unless it writes its own. This works for methods, functions without `self` (`fn free() -> Self = Self.of(0)`), generic functions, and generic types (`impl<T: Priced> Priced for Box<T>`). A mistake inside a default body is reported at that body.
- **Multi-value and union results stay in registers:** functions returning `(a, b)` or `Hut | NotFound` now return them in registers instead of taking 16 bytes of heap memory per call until the thread ends. In 200 million calls in a loop, memory dropped from 3 GB to 11 MB and time dropped from 850 ms to 280 ms.

### Upgrade

- Replace `impl json.Data for Hut` (without a body) with `@json.Data` above the struct or enum. Keep the short `impl json.Data for m.Hut` only for types from another module.

## 0.1.18

- **Windows on x86-64 (`--target x86_64-windows` / `windows`):** `rama build` on any system now writes a standalone `.exe` with no linker, C library, or Visual Studio (Hello world is 5,632 bytes). On Windows, `rama build` targets Windows by default with `.exe` names (`a.exe`, or `build/NAME.exe` in a project), and `--target x86_64-linux` builds for Linux. The compiler itself runs on Windows and compiles itself in about 0.27 s, byte-for-byte identical to the Linux build. Every release of the site hosts `https://da-z.github.io/rama/rama.exe`, and `std/os/windows.rama` holds what differs from `std/os/system.rama`. Programs need Windows 10 version 1809, Server 2019, or later; tested on Windows Server 2019 (version 1809) and in Wine 11. macOS comes next.
- **What works on Windows:** files, folders, processes, tasks, channels, locks, sockets, the web server, `rama run`, `rama test`, `rama fmt`, `rama check`, `rama prove`, `rama lsp`, extensions, Cloudflare Workers, WebAssembly, and system libraries through `extern "NAME.dll" { .. }`. Linux library names work too: `libc.so.6` and `libm.so.6` become `ucrtbase.dll`, and `libsqlite3.so.0` becomes `sqlite3.dll` (which must be in the program's folder or in `PATH`). Paths use `/` in Rama (Windows accepts both), text is UTF-8 everywhere (console, arguments, and file names), `env_get("HOME")` returns the user folder, and setting names ignore case.
- **Processes and scripts on Windows:** `process.run` starts `.bat` and `.cmd` files through `cmd.exe` and refuses arguments that `cmd.exe` would read as commands (with `"`, `%`, `&`, `|`, `<`, `>`, `^`, or a line break). The console shows and reads every character, whatever its code page, and the page stays as it was.
- **Not yet on Windows:** `rama profile` (reports an error), `--static` with C libraries (`unsupported_on_target`), `--incremental` (builds everything instead), GPU (untested), and ARM64. Symbolic links need administrator rights or developer mode, and the web server checks all connections on each wait, so many idle connections cost more than on Linux.
- **Bitwise NOT operator (`~x`):** on every system, `~x` flips all bits of an integer (`~5` is `-6`) and binds as tightly as `-x`, so `flags & ~4` clears a bit. Inside quoted code `'( .. )`, `~` still inserts a value.

## 0.1.17

- **FreeBSD on x86-64 (`--target x86_64-freebsd` / `freebsd`):** `rama build` and `rama check` now support FreeBSD on x86-64, writing static ELF binaries with zero libc (Hello world is 2,888 bytes). Cross-compiling from Linux needs nothing extra, and the compiler itself runs on FreeBSD, where FreeBSD is the default target and `--target x86_64-linux` builds for Linux. The compiler built on FreeBSD from the same source is byte-for-byte identical to the Linux build and compiles itself there in 0.23 s. Every release of the site hosts the FreeBSD binary at `https://da-z.github.io/rama/rama-freebsd`, and `std/os/freebsd.rama` holds only the functions that differ from `std/os/system.rama`. Windows and macOS come next.
- **What works on FreeBSD:** files, folders, processes, threads, channels, locks, sockets, the web server (`kqueue` in place of `epoll`), `rama test`, `rama run`, `rama lsp`, extensions, and proofs work, with about 235 checks of the test suite passing. System C libraries work (`extern "libsqlite3.so.0"` after `pkg install sqlite3`), and `libc.so.6`, `libm.so.6`, and `libpthread.so.0` are translated to FreeBSD's own libraries so the same source works on both systems. Tested on FreeBSD 15.2 amd64 in a virtual machine; written for FreeBSD 13.1 or later, though 13.1 and 14 have not been tested.
- **Not yet on FreeBSD:** `rama profile` (reports an error), `--static` with C libraries (`unsupported_on_target`), `--incremental` (builds everything instead), GPU, and the memory limit of `rama lsp` (only its 10-second processor time limit applies there).
- **Fixes on all systems:** a C function returning `i32`, `i16`, `i8`, `u32`, `u16`, `u8`, or `bool` now gives the right value; previously `-1` from C became `4294967295` because C leaves the upper bits of the register undefined. Starting more tasks than the system allows now stops the program with the message `"the system has no room for another task"` and exit code 105 instead of waiting forever in `join`. Repeating a text past available memory, such as `"ab" * (1 << 62)`, now stops at once with exit code 105 and a message instead of filling memory. `rama run` and `rama profile` now report an error when given `--target` instead of ignoring it or failing later.

### Upgrade

- If your code compared an `i32` result from a C function with `4294967295` or used `& 4294967295` to work around the old register behavior, compare with the negative number instead.

## 0.1.16

- **Faster floating-point code (`f64`):** at `-O2` on x86-64, the compiler now keeps up to the 8 most used `f64` variables of each function in floating-point registers (`xmm8` to `xmm15`), also across calls, and computes directly in `xmm0` to `xmm7`. Before, every step went through a general register or memory. These registers are saved around calls to C functions, which may overwrite them, and `@simd fn` saves the ones it uses. On this machine, n-body dropped from 457 ms to 105 ms (`gcc -O2` takes 98 ms), and multiplying two 300 by 300 matrices five times dropped from 302 ms to 107 ms (`gcc -O2` takes 24 ms, so a gap remains). Compiling the compiler itself still takes about 210 ms.
- **Random tests for floating-point code:** a new generator (`tests/fuzz_floats.py`) ran about 900 random programs mixing `f64` arithmetic, loops, calls, C functions, and `@simd fn`, verifying that `-O0` and `-O2` produce the exact same bits. 60 of those programs are now a permanent part of the test suite.

## 0.1.15

- **Whole programs compile to WebAssembly (`--target wasm32`):** `rama build --target wasm32 app.rama -o app.wasm` now compiles whole programs to a WebAssembly module with WASI preview 1 (exporting `memory` and `_start`), implemented in `stage1/wasm.rama`, `std/os/wasi.rama`, and `std/plain.rama`. Before, it compiled only straight-line integer code. Hello world is 2,280 bytes, and `-O0` keeps function names in the module. The test suite compares 91 programs (the 51 in `examples/verified` and 40 random ones) against x86-64 under Node's `node:wasi`; other WASI hosts such as `wasmtime` have not been tested yet. Tasks run one after the other when waited on (`ParPool` and `ThreadPool` use one worker, a full `Channel` grows instead of waiting, and a cycle of tasks waiting on each other stops with exit code 107). Out of memory exits with 105, and division by zero or endless recursion ends in a host trap. C libraries (including SQLite), `#gpu_code`, `fact`/`rule`/`query`, `@simd fn`, and quoted code are refused with `unsupported_on_target`.
- **Cloudflare Workers (`--target worker` and `apps/web/workers`):** `rama build --target worker app.rama -o folder` (default folder `worker`) writes `app.wasm`, `index.js`, `worker.js`, and `wrangler.toml` (keeping an existing `wrangler.toml`), ready for `npx wrangler dev` and `npx wrangler deploy`. Any web service written with `apps/web/web` (`web.listen`, `web.serve`, `proto HttpHandler`, `cx.stream`), including `apps/web/examples/express_rest.rama`, runs without changes. Each request starts the program anew with its own memory, so requests stay isolated, memory is freed after every request, and a failing handler returns status 500 without harming others. `apps/web/workers.rama` adds `workers.fetch`, `workers.send`, `workers.kv` (`get`, `put`, `put_for`, `delete`, `keys`), and `workers.d1` (for `sql!(db) { .. }` in the SQLite dialect, rejecting whole numbers beyond 9,007,199,254,740,991 because D1 would change them), while `env_get("NAME")` reads settings and secrets. Calls look like ordinary functions with no `async` or `await` and use host JSPI so other requests run while one waits (40 requests waiting 200 ms each finish together); on Linux they return `WorkersError`. `apps/web/examples/huts_worker.rama` compiles to about 40 KB. Tested locally with Cloudflare's `workerd` and miniflare's D1 and KV; not yet deployed to Cloudflare, and `wrangler` itself has not been run yet.
- **Tuple destructuring takes no memory:** `let (a, b) = (x, y)` no longer allocates memory on the heap. 30 million destructurings dropped from 457 MB to 11 MB and ran 10 times faster (0.129 s down to 0.012 s).

## 0.1.14

- **Memory safety outside of `trusted fn`:** outside of a `trusted fn`, a program cannot reach memory that does not belong to it. The compiler rejects unsafe code, or a runtime check stops the program with a message. About 200 attack programs are now a permanent part of the test suite, and about 10,000 generated random programs ran without a crash and with the same output at `-O0` and `-O2`. Honest limits remain: this is tested rather than formally proved, there has been no outside review yet, `trusted fn`, C functions, and trusted library code sit outside these checks, division by zero and endless recursion still end the program without a message (without damaging memory), and data is still freed only when its thread ends (so a program making 20 million short lists uses 2.9 GB).
- **Raw memory and C calls stay in `trusted fn`:** outside of a `trusted fn`, nothing turns into a `ptr` or comes from one, functions taking a `ptr` and `extern` C functions can only be called from a `trusted fn`, and `trusted struct` values or structs holding a `ptr` can only be built and changed there (`unsafe_op`, `type_mismatch`).
- **Tasks copy values and `Mutex<T>` owns its data:** values given to `Task.spawn`, `Scope.spawn`, `ThreadPool.submit`, `Channel.send`, `Mutex.new`, and `Mutex.set` are copied with everything in them so two tasks never change the same data by accident. Numbers and strings are not copied since they never change, and `Mutex<T>`, `Channel<T>`, and `AtomicInt` are shared. Types holding a `ptr` cannot cross to a task (`not_copied`) unless marked `trusted struct`. `Task<T>.join()` returns `T`, and `copy(x)` (built on `#copy`) makes a deep copy. `Mutex<T>` owns its value (`with visits.lock() as held { held.value += 1 }`, `visits.get()`, `visits.set(x)`), rejecting values that escape (`leaves_lock`), shared values entering (`enters_lock`), and `lock()` outside `with` (`needs_with`). `Channel<T>` adds `recv() -> T | Closed`, `recv_or(x)`, `try_recv() -> T | Nothing`, and `close()`.
- **No hidden nothing and stricter checks:** `0` is no longer a list, struct, or string. A value of unknown type cannot become a list, string, or struct, unknown type names are errors, a bare `Vec` outside of `trusted fn` means `Vec<i64>`, `Vec.zeros(n)` works only for numbers and `bool`, enum variants with fields require values, `pop()` on an empty list stops the program with exit code 104, arithmetic works only on numbers (`"ab" * 3` still repeats a string), and tuple destructuring checks the length.
- **Small numbers stay in range:** places of type `u8`, `i8`, `u16`, `i16`, `u32`, and `i32` reject constants that do not fit at compile time (`out_of_range`, such as `` `n` is `u8`, which holds 0 to 255, not 300 ``) and stop the program with exit code 106 when a computed value does not fit (skipped when the compiler sees it fits, as in `x & 255` or `bytes[i]`). Elements of `Vec<u8>` keep the lowest 8 bits of a computed number, and `i64` still wraps around.
- **File functions return `FileError`:** `read_file(path)` returns `Vec<u8> | FileError`, `write_file(path, data)` returns `unit | FileError`, and `list_dir(path)` returns `Vec<str> | FileError`. `struct FileError { task, path, code }` provides `message()`, `is_missing()`, and `is_forbidden()`. Ignoring the error is a compile error (`unhandled_error`); previously, a missing file looked like an empty one.
- **Generic structs and function values:** structs and `impl` blocks can take type parameters (`struct Stack<T> { items: Vec<T> }`, `impl<T> Stack<T> { .. }`, `Stack<str> { .. }`, `Stack<str>.new(..)`), with types inferred from fields, arguments, or annotations. Function values have type `Fn<A, B>` and can be called from variables (`f(x)`), fields (`(point.f)(x)`), or lists (`list[0](x)`) for single-parameter functions.
- **Compile speed:** compiling the compiler itself takes the same time as before; a tiny program takes about 4.4 ms instead of 3.9 ms because the prelude grew.

### Upgrade

- **`read_file`, `write_file`, and `list_dir`:** handle the `FileError` with `?`, `else { .. }`, or `match` (`unhandled_error`).
- **C calls and raw memory:** wrap `extern` C calls and `ptr` code in a small `trusted fn` (or mark `trusted fn main`), and replace `vec_get`, `vec_len`, and `vec_push` on `ptr` with `list[i]`, `list.len()`, and `list.push(x)`.
- **Tasks, locks, and channels:** move shared data inside `Mutex<T>` (`let visits = Mutex.new(0)`, `with visits.lock() as held { held.value += 1 }`) instead of keeping a `Mutex` next to data, give `Task<T>` and `Channel<T>` their type, remove `free()` calls on `Channel`, `AtomicInt`, and `StmRef`, and mark callers of `ParPool` and `par_for` as `trusted fn` for now.
- **Removed names and small changes:** `Result`, `Option`, `Ok`, `Err`, `Some`, and `None` are no longer in the prelude (write union types like `i64 | MyError` or `i64 | Missing`, or define your own `enum`); `stack_vec_*` is gone; `flow!` uses `Vec<i64>` instead of `ptr`; `query reach(1, 4)` is a `bool`, while `query reach(1, ?x)` still counts the answers.
- **Small integers:** fix constants or computed values outside the range of `u8`, `i8`, `u16`, `i16`, `u32`, or `i32` (`out_of_range` at compile time, exit code 106 at runtime).

## 0.1.13

- **One file for the operating system (`std/os/system.rama`):** everything Rama asks of the operating system now lives in `std/os/system.rama` and nowhere else, including `os_read`, `os_write`, `os_open`, `os_take` for memory, `os_start` for programs, `os_wait_while` and `os_wake`, sockets, and `os_watcher`. Errors are the same negative numbers on every system, such as `OS_MISSING` and `OS_TRY_AGAIN`. Programs started with `exec_status`, `exec_capture`, and `exec_capture_rc` no longer get the other open files of the program that starts them. This is groundwork for FreeBSD, Windows, and macOS, where each system will get a file with the same functions; Rama still builds for Linux x86-64 only. Programs normally use `std/prelude`, `std/sys`, `std/process`, `std/sync`, and the other standard modules rather than calling `std/os/system` directly.
- **Smaller programs:** Hello world is now 1,824 bytes, down from 2,008 bytes. A system call with a fixed number now puts its values straight into registers, and a function is written into the program only when code that is itself written calls it.

### Upgrade

If your code uses `std/sys`, update the renamed constants, functions, and struct:

| Old name | New name |
| --- | --- |
| `SYS_AT_FDCWD` | `OS_HERE` |
| `SYS_O_NONBLOCK` | `OS_NO_WAIT` |
| `SYS_O_DIRECTORY` | `OS_FOLDER` |
| `SYS_O_NOFOLLOW` | `OS_NO_LINK` |
| `SYS_O_CLOEXEC` | `OS_PRIVATE` |
| `SYS_EPOLL_ADD`, `SYS_EPOLL_DEL`, `SYS_EPOLL_MOD` | `OS_WATCH_ADD`, `OS_WATCH_REMOVE`, `OS_WATCH_CHANGE` |
| `SYS_EPOLLIN`, `SYS_EPOLLOUT`, `SYS_EPOLLERR`, `SYS_EPOLLHUP` | `OS_CAN_READ`, `OS_CAN_WRITE`, `OS_FAILED`, `OS_HUNG_UP` |
| `SYS_EINTR`, `SYS_EAGAIN` | `OS_INTERRUPTED`, `OS_TRY_AGAIN` |
| `sys_epoll_create`, `sys_epoll_ctl`, `sys_epoll_wait` | `sys_watcher`, `sys_watch`, `sys_watch_wait` |
| `SysEpollEvent` | `SysEvent` |
| `sys_waitpid_status` | `sys_wait` (returns the exit code, or 128 plus the signal that stopped the program, instead of the raw status) |

## 0.1.12

- **GPU programs run on older NVIDIA GPUs:** the same program works from the A100 and the RTX 30 series up to the newest models. `Gpu.load` removes the few instructions that an older GPU does not have. Without matrix products it also runs on the RTX 20 series. So far this is tested only on an RTX 5080 acting as an older card by setting `RAMA_GPU_GENERATION=86`. `gpu.generation` tells a program which generation it runs on.
- **Groundwork for other GPUs:** the compiler turns kernels into a small form of their own (`stage1/kernel.rama`), and one file writes the NVIDIA code from it. AMD, Apple, and Vulkan will each need one more file like that.
- **Correctness fixes in `@gpu fn`:** `+=` and `-=` on an element ran the index twice, so `s[c.atomic_add(0, 1)] += 5` counted up by 2; the index now runs once, as on the CPU. Constants passed to an `i64` parameter dropped to 32 bits after `mut s = n`, and large constants such as `3000000000.to_i64()` through a `const` turned negative; both now keep all 64 bits, and `i64` values also have `.to_f32()` in kernels. `high_f16()` on a number read from a `Vec<u16>` or `Vec<i16>` returned the low half because of a mistake in NVIDIA's compiler, which Rama now avoids while leaving other kernels unchanged.
- **Long `if`/`else if` chains in `@gpu fn`:** a long chain such as `if n == 0 { 0.0 } else if n == 1 { 1.0 } else ..` used as a value doubled compiler work with every branch (18 branches took 392 MB); a chain of any length now compiles at once.

## 0.1.11

- **SQL tables come from structs:** mark a struct with `@sql.Table`, and every `sql!` block that can see it knows its table and columns without repeating a `schema` line. `SELECT *`, `SELECT h.*`, and `INSERT .. RETURNING *` return `Vec<Hut>` directly, expanding `*` to the columns of the struct by name. `@sql.Table("TBL_HUT")` and `@sql.Column("PRICE_EUR")` set database names that differ from Rama names, `price: f64 | Missing` reads `NULL` as `Missing`, and `CREATE TABLE` is checked against the struct.
- **Annotations for data:** mark structs, enums, fields, or variants with `@data` annotations (`@data.Name`, `@data.Names`, `@data.Alias`, `@data.OmitEmpty`, `@data.Skip`, `@data.Flatten`, `@data.Convert`, `@data.Strict`, and `@data.Tag`) to shape how `impl json.Data` (and any later format) writes and reads them. A field such as `guide: str | Missing` now writes `null` and reads `null` or a missing field as `Missing` without any annotation.
- **Annotations for extensions:** an extension can define its own `@EXTENSION.Name` annotations on structs and fields by implementing `Annotation` from `std/annotation`, and read them in `ext_type` and the new third parameter of `ext_dsl`.
- **A language server that knows your code:** `rama lsp` used to offer all names it knew at every place, and not one field or method. Now it completes the members of a value by its type, also in half-written code, and shows the types of variables, the parameters of a call, and every use of a name. It renames variables, functions, types, fields, and variants in all files of a project, and repairs some mistakes. Before renaming, the server compiles every file that can see the name, before and after; when the new name would change what the program does or the server cannot be sure, it refuses and names the line. Names used in `haml!` and `pug!` blocks, and fields that `impl json.Data` writes into data, are refused; a field with `@data.Name` can still be renamed since its name in the data stays. The book has the setup for [editors](https://da-z.github.io/rama/book/ch01-04-tooling/#editors).
- **It works inside of extensions:** in `html! { <li>{hut.` you get the fields of `hut`, and a new name for `hut` also changes the code in `html!`, `xml!`, `json!`, and `sql!` blocks, but not the words in the markup.
- **It stays small and quick:** the server kept up to 116 MB more after every change of a large file. Now it stays at about 1 MB for files of normal size, because a process of its own answers each question and then ends. Colors for a file of 236 KB take 18 ms instead of 440 ms. Completion takes about 10 ms in a small project, and 30 to 70 ms in the source of the compiler (1 MB).
- **Columns are right after characters such as `ü`:** most editors count columns in UTF-16. The server answered in bytes, whatever the editor asked for.
- **Files for Sublime Text** in `editors/sublime`, and setups of the language server for Neovim and Emacs.

### Upgrade

- `schema` lines inside `sql!` blocks are gone. Replace each one with a `@sql.Table` struct that describes the table once, such as `@sql.Table struct Hut { id: i64, name: str }`, and import it with `use` in files that query it.

## 0.1.10

- **Equal names in expanded functions:** with `-O2`, the default, the compiler puts small functions in the place of their call. Names could mix up there. `fn a(x: i64) -> i64 { let x = x + 1; return x }` gave 3 for `a(3)`, `inc(inc(10))` could use a value from the function around it, and in a loop `for i in ..`, the remainder of a negative number could come out positive when its name was also `i`. All earlier versions have this mistake, so please update. `spec-self/inliner.rama` proves the new rule for all programs of its model, and the test suite compares random programs at `-O0` and `-O2` with results from Python.
- **The type of a `mut` variable is known until the variable changes:** `if !best || hut.price < best.price { best = hut }` and `while node { sum += node.x; node = node.next }` compile. Before, such a variable needed a copy with `let`.
- **Proofs look into `if` and `match`:** `grind` tries both cases of a condition, so `limit(x, lo, hi) <= hi` is proved in one word. By hand it is `if x < lo { omega } else { .. }` inside a proof. The independent checker `rama_core` knows the step too. `omega` and `bv_decide` now say when such a split is missing; `bv_decide` used to name a counterexample that was none.
- **A proof that never ends stops:** some goals, such as `least` inside of itself 15 times, made `rama prove` take all memory of the computer. Now a proof may calculate 5,000,000 steps, 400 times as many as the longest one in this repository needs, and then fails with `proof_too_long`.
- **Numbers in a `total fn` must fit in 64 bits:** `if (9223372036854775807 + 1) < 0 { .. }` was calculated without limit in proofs, while the program wraps around, so a false statement about the program could be proved. It is an error now (`total_fn_literal`), and so is such a calculation with names without a type: write `let k: i64 = ..`.
- **Forged proof certificates are tested again:** the 45 forgeries in the test suite had a wrong first line and were refused for that alone. With the right one, all are still refused, each for its own reason, and 21 new ones are too.
- **README:** a quick taste of Rama, whose examples the test suite runs.

### Upgrade

- `ext/prover` is gone, because `cubical! { theorem .. by ring }` only repeated what `proof` does: write `proof name(..) : .. { ring }`. Its proofs about an interval and about paths are in `examples/paths.rama`.

## 0.1.9

- **`@noheap`:** a function with this annotation takes no memory, and neither does anything that it calls. The error shows the way: "it calls `report`, which calls `table`, which has a new list". It replaces the extension `ext/noheap`, which read only the text of a function and missed most cases.
- **`println`, `clock_ns`, and `unix_time_sec` take no memory:** each call kept 16 bytes for good. `@noheap` found it. The smallest program went from 2,088 to 2,008 bytes.
- **A `match` covers every value:** `match n { 0 => 1, 1 => 5 }` is an error (`non_exhaustive_match`) until it has a last arm such as `_ => 0`. Before, every other number silently gave 0. Texts and truth values follow the same rule, and so do enums with more than 64 variants.
- **A value that you use is always there:** a function with a result has to `return` on every way (`missing_return`), an `if` whose value is used needs an `else`, a function without a result cannot be used as a value (`no_value`), and `fn f(..) = value` needs its type (`missing_type`). Before, such places gave 0, a null pointer, or whatever a register held.
- **A `total fn` gives at run time what its proofs say:** `total fn next(a: i64) -> i64 { let b = a; b + 1 }` was proved correctly but returned 0 when the program called it.
- **`ml!` is OCaml, and it tells you what it does not know:** the old version dropped type hints, gave 0 for a missing case, and turned words that it did not know into 0. The new one has `type` (a Rama enum or struct), cases with values and `when`, records, groups, `float` with `+.`, texts with `^`, `List.map`, `List.filter`, `List.fold_left`, and colors in editors.
- **`x.to_f64()` and `x.to_i64()`** work on every number. `to_f64` of a value that is an `f64` already is an error; it used to read the bits as a whole number.
- Messages of extensions no longer start with `ERR:`.

### Upgrade

- A `match` on numbers, texts, or truth values needs a last arm `_ => ..`.
- Write `return` before the last value of a function, or `fn name(..) -> T = value` when it is the only one. `main` can still end without `return 0`.
- `ml!`: comments are `(* .. *)`, not `--`. Compare with `=`, not `==`. Call a function with `f a b`, not `f(a, b)`. `let limit = 30` is a constant, and a function without parameters is `let limit () = 30`.
- `ext/noheap` is gone: delete its `use` line and write `@noheap` above the function. `@checkfree` keeps its own meaning, which is that every index is proved.

## 0.1.8

- **Conditions are a `bool`:** `if n` with a number, `if text`, and `if list` do not compile any more, and the error says what to write. Before, `0` was false, but `""` and `[]` were true, and `-0.0` was true although it equals `0.0`. The same holds in `match` arms with `if`, in `requires`, and in `ensures`. The rule also finds `a & b == 0`, which compared first. It found such a mistake in `std/process`: a program that crashed by dividing by zero was reported as finished without an error.
- **Is there a value?** `if hut { println(hut.name) }` works for `hut: Hut | Missing`, and so do `!hut`, `hut && hut.price < 30`, and `if !hut { return }`. In both blocks, on the right of `&&` and `||`, and after leaving early, the compiler knows what `hut` is.
- **Characters and emoji:** `std/unicode` splits a text into characters as readers see them. 👩‍🚀, 👍🏽, and 🇷🇴 are one character each. `text.chars()`, `.count_chars()`, `.first_chars(20)`, `.codes()`, `.is_emoji()`, and `.columns()` follow Unicode 18 and pass its official tests.
- **An `impl` keeps the promise of its `proto`:** when a method of a `proto` says `needs { Clock }`, an `impl` that also uses the network is an error, even if only its code shows it.
- **`clj!`:** in conditions, `0` and `""` are true, as in Clojure. Only `false` and a missing value are not.

### Upgrade

- `ext/blood_traits` is gone: delete its `use` line. The compiler checks the same: a missing method is `missing_method`, and needing more than the `proto` allows is `extra_need`.
- `n += 1.5` for a whole number `n`, and `x += 1` for a fraction `x`, are errors. Before, they gave wrong numbers. Write `x += 1.0`.
- Conditions: write `n != 0` for `n`, `!text.is_empty()` for `text`, `list.len() > 0` for `list`, and `(a & b) == 0` for `a & b == 0`.
- Comparing or adding a whole number and a fraction held in variables is an error, since `1 >= 1.0` was false: write `to_f64(n) >= x`, or `1.0` for `1`.

## 0.1.7

- **Files inside of a program:** `#embed("ui/page.html")` puts a file of the project into the program, so that an app with a web page is one file. `.text()` and `.bytes()` of `std/deflate` give it back.
- **Smaller GPU programs:** with `-O2`, embedded files and GPU code are packed. `llama.rama` went from 10.2 MB to 3.0 MB with its web page inside. Kernels are also compiled only once for each build, which then takes 0.4 seconds instead of 0.7.
- **`std/deflate`:** `deflate` and `inflate`, the compression of gzip, zlib, and PNG, written in Rama. Packing runs at about 75 MB/s, unpacking at 400 MB/s.
- **Book:** code in headings has the font and size of the heading, and only its own color.

### Upgrade

- `#gpu_code()` gives a `PackedFile` instead of a text. `gpu.load(#gpu_code())` stays as it is. To see the text, add `use std/deflate` and write `#gpu_code().text()`.

## 0.1.6

- **Long texts decode fast:** `base64_decode`, `hex_decode`, `pct_encode`, and `pct_decode` of `std/encoding`, and `url_decode` of `apps/web`, took time with the square of the length. A base64 text of 530 KB needs 2 milliseconds instead of 27 seconds.

## 0.1.5

- **The profiler shows running programs:** `rama profile --live server.rama` renews its report every two seconds, in the terminal, or with `-o report.html` as a page that follows by itself. Use the program meanwhile and see what each step costs.

## 0.1.4

- **Sorted imports:** `rama fmt` sorts the `use` lines at the start of a file: first `std`, then `ext`, then `apps`, then the files of the project, each by name. Two people who add the same import now add the same line at the same place. A comment stays where it is and divides the imports into blocks. Empty lines between imports and repeated imports go.
- **Running other programs:** `process.run(path, args, most)` of `std/process` takes any number of arguments, which no shell reads, and returns what the program printed and its exit code. `process.find("git")` finds a program in the folders of `PATH`.
- **Answers from another task keep zero bytes:** after `cx.later()`, a picture or another binary body was cut at its first zero byte.

**Upgrade:** run `rama fmt` once, because `rama build` refuses files in the old order.

## 0.1.3

- **GPU memory that grows:** `gpu.range(most, piece)` reserves addresses, and `range.resize(bytes)` gives them memory or takes it back at the end. The address stays the same, so kernels and recorded work can go on using it. `gpu.free_host` frees what `gpu.alloc_host` reserved.

## 0.1.2

- **Methods on values from a `match`:** a function that calls them no longer has to repeat what they need. `match engine { Small(e) => e.close(), Large(e) => e.close() }` was an error when `close` calls a C library.
- **Proofs are checked much faster:** `tools/rama_core.rama`, the independent checker, needs 0.02 seconds instead of 2.9 for the largest certificate.

## 0.1.1

- **Clearer messages about ownership:** reading a value that was given away names it and the line, as in `` `bag` has no value here: it was given away in line 5 ``. Passing one value twice to a function that changes it names the value and the function.
- **Questions in the book:** the page about [ownership](/book/ch03-01-move-semantics) ends with five programs. Say what the compiler does with them, then look.

## 0.1.0

The first version.
