# Writing versioned pure-Rama extensions

Every Rama language extension is an ordinary `.rama` library stored at `ext/<name>/<version>/ext.rama` and loaded with `use`. There is no C plugin ABI and no dynamic `.so` loader.

## Versioning and file isolation

A source file requests a specific version using `@<semver>`:

```rama
use ext/json@0.1.0 as json
use ext/sql@0.1.0
```

With `as`, the functions of the extension need the prefix, as in `json.parse(text)`. Blocks work with or without it: `json! { ... }` and `json.json! { ... }` are the same. A file can import two versions with different prefixes and write `old.sql! { ... }` and `new.sql! { ... }`. Without a prefix, a block that both versions handle is an `ambiguous` error.

Extension registration, DSL expansion, and static checks are scoped to the file containing the `use` statement. Two files in the same binary can import different versions of the same extension (`@0.1.0` in one module and `@0.2.0` in another) with incompatible DSL syntax and compile-time behavior. If an extension's `ext_version()` does not match the version requested by `@<ver>`, compilation fails with `ext_version_mismatch`.

## Extension hooks

An extension file combines formal proofs, compile-time hooks, and optional runtime library code in one file:

1. Every `inductive`, `total fn`, and `proof` declaration is verified strictly with zero axioms and zero holes before the extension executes.
2. `pub comptime fn ext_version() -> str` returns the exact semver string verified against `@<ver>`.
3. `pub comptime fn ext_dsl_name() -> str` returns a DSL name or comma-separated list of DSL names (such as `"json,jq"` or `"xml,xml_query"`).
4. `pub comptime fn ext_dsl(name: str, body: str) -> str` validates and elaborates `<name>! { ... }` into core Rama source, or returns `"ERR:<message>\n"` to fail compilation.
5. `pub comptime fn ext_check(src: str) -> str` runs static checks over the importing file and returns `"ERR:<line>:<code>:<message>\n"` diagnostics.
6. Non-`comptime` `pub fn`, `struct`, and `enum` declarations are imported once as the extension's runtime API, while private `fn` helpers stay compile-time-only.

Code returned by `ext_dsl` is placed in the file of the caller, which may have functions with the same names as the extension. Write `__ext.name(...)` to call a function of the extension. For example, `json! { [n] }` becomes `__ext.List([(n).to_data()])`. Generated code can contain blocks of other extensions, so blocks can be nested.

## Shipped extensions

| Extension | Import | Role |
| --- | --- | --- |
| Prover | `use ext/prover@0.1.0` | `cubical! { ... }` paths and theorems, checked by the kernel of the compiler |
| No heap | `use ext/noheap@0.1.0` | Proved region invariants and zero-heap check inside `checkfree fn` |
| Blood traits | `use ext/blood_traits@0.1.0` | Proved effect-subset boundaries and trait implementation checks |
| Clojure | `use ext/clj@0.1.0` | `clj! { ... }` with `defn`, `let`, `loop`, `->>`, `map`, `filter`, and `reduce` |
| OCaml / Haskell | `use ext/ml@0.1.0` | Proved ML let/pipe soundness and `ml! { ... }` functional DSL |
| JSON and jq | `use ext/json@0.1.0 as json` | `json!` with Rama expressions as values, `jq!(value) { ... }` queries, `json.read<T>` and `json.write` for types with `impl json.Data` |
| HTML | `use ext/html@0.1.0` | `html! { ... }` with escaped values, checked URLs, and Rama code between tags |
| Haml | `use ext/haml@0.1.0` | `haml! { ... }` templates written as an outline, like Ruby's Haml |
| Pug | `use ext/pug@0.1.0` | `pug! { ... }` templates written as an outline, like Pug |
| Native XML | `use ext/xml@0.1.0` | `xml! { ... }` with escaped values, and `xml_query! { ... }` |
| Typed SQL | `use ext/sqlite@0.1.0` | `sql!(db) { ... }` for SQLite, with types checked at compile time and blocks that save everything or nothing |
| PostgreSQL | `use ext/postgres@0.1.0` | The same for PostgreSQL, over the network and without a library |
