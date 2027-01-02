# What is new

Rama is an alpha project: every version can change the language. Updates count up the last number: 0.1.1, 0.1.2, and so on. Each version below lists what is new and, under "Upgrade", what to change in your code. `rama --version` prints the version you have.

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
