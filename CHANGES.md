# What is new

Rama is an alpha project: every version can change the language. Updates count up the last number: 0.1.1, 0.1.2, and so on. Each version below lists what is new and, under "Upgrade", what to change in your code. `rama --version` prints the version you have.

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
