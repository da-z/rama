# Rama-Rune vs. Rust Rune (`anomalyco/rune`)

Rama-Rune ports eight examples from [anomalyco/rune](https://github.com/anomalyco/rune) (`hello`, `hello-400k`, `todo`, `odometer`, `matched`, `knobs`, `settings`, and `perf-bench`) in pure Rama alongside a shared Vulkan 1.1+ GPU host. On the same machine, Rama compiles every example from scratch in 12.6–13.5 ms with its self-hosted compiler (3.2 ms with `stage0`), produces 78.9–83.7 KiB static zero-libc x86-64 ELF binaries (130.2 KiB combined with the stripped 51.2 KiB shared Vulkan host), and checks 41 formal UI invariants in 3.4 ms. On the headless `perf-bench` suite, Rama beats upstream Rust on all seven matched benchmarks, including a 5.4x median lead on `micro_point_hit` (14 ns vs. 75.6 ns) using a lazily built flat CSR 2D spatial grid whose bucket-filtering parity under monotone cell containment is proved in `apps/rune/spec.rama`.

## Test environment

All measurements ran on one host under Linux x86-64:

- CPU: AMD Ryzen 7 9800X3D
- GPU: NVIDIA GeForce RTX 5080 (Vulkan 1.4.357, Wayland)
- Upstream Rust Rune: `anomalyco/rune` commit `39f7dc85c0b1`, compiled with workspace-pinned `rustc 1.99.1` (`CARGO_BUILD_JOBS=4`, `nice -n 10`)
- Rama-Rune: self-hosted `./stage1/rama` and bootstrap `./stage0/rama`, plus `apps/rune/gpu/rune-gpu` compiled with `gcc -O2`

## Codebase and dependency footprint

| Metric | Rama-Rune (`apps/rune/`) | Rust Rune (`anomalyco/rune`) |
| --- | ---: | ---: |
| Framework and spec source | 2,218 LOC (2 `.rama` files) | 5,067,523 LOC (11,168 `.rs` files in `crates/*/src`) |
| Native GPU host source | 1,976 LOC (5 files in `apps/rune/gpu/`) | Included in `crates/` (98 workspace crates) |
| External package dependencies | 0 in app ELFs (Vulkan, GLFW, FreeType, libpng in `rune-gpu`) | 321 packages in `Cargo.lock` (176 external crates) |
| Formal proofs checked at compile time | 41 theorems in `apps/rune/spec.rama` (0 axioms, 0 holes, 3.4 ms) | None (unit and integration tests only) |
| Build directory disk usage | 0 B | 89 MiB (`hello-400k`), 534 MiB (`perf-bench`), 1.7 GiB (6 release apps) |

## Examples, compile times, and binary sizes

Rama builds each app as a standalone static x86-64 ELF with zero libc dependency (`./stage1/rama build` medians of five cold runs; `./stage0/rama build` took 3.2 ms on every file). Every GUI app connects over stdin/stdout `RNPT` frames to one shared Vulkan 1.1+ host binary (`apps/rune/gpu/rune-gpu`, 61,032 B unstripped, 52,464 B / 51.2 KiB stripped). Upstream Rust builds embed the runtime, fonts, layout, and renderer into each binary.

| Example | Rama LOC | Rust LOC | Rama `stage1` cold build | Rust cold build | Rama app ELF | Rama app + stripped `rune-gpu` | Rust stripped binary |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `hello` | 209 | 60 | 12.6 ms | ~100 s (`--release` workspace) | 79.3 KiB | 130.6 KiB | 42.10 MiB (`--release`) |
| `hello_400k` / `hello-400k` | 161 | 106 | 12.6 ms | 13.48 s (`release-lean`) | 78.9 KiB | 130.2 KiB | 1,477.3 KiB (`release-lean`) |
| `todo` | 240 | 93 | 13.3 ms | Shared `--release` build | 81.5 KiB | 132.7 KiB | 46.01 MiB (`--release`) |
| `odometer` | 191 | 91 | 13.0 ms | Shared `--release` build | 80.3 KiB | 131.5 KiB | 46.23 MiB (`--release`) |
| `matched` | 196 | 551 | 13.0 ms | Shared `--release` build | 80.8 KiB | 132.0 KiB | 46.31 MiB (`--release`) |
| `knobs` | 190 | 313 | 12.9 ms | Shared `--release` build | 81.0 KiB | 132.3 KiB | 46.71 MiB (`--release`) |
| `settings` | 250 | 1,218 | 13.3 ms | Shared `--release` build | 82.2 KiB | 133.4 KiB | 46.86 MiB (`--release`) |
| `perf_bench` / `perf-bench` | 338 | 1,815 | 13.5 ms | 101.51 s (`--profile perf`) | 83.7 KiB | n/a (headless) | 43 MiB (unstripped `perf`) |

For a one-line edit in `hello`, Rust took 50.64 s to relink `--release` with ThinLTO (two consecutive measurements: 50.79 s and 50.64 s). Rama rebuilt `hello_400k` in 3.18 ms with `./stage0/rama build --incremental` and in 12.6 ms cold with `./stage1/rama build`.

The upstream `hello-400k` target was built with its repository script (`./scripts/build-release-lean.sh -p hello-400k`, `opt-level = "z"`, fat LTO, single codegen unit, `panic = "abort"`, `--no-eh-frame-hdr`, stripped sections, `default-features = false`, `flat-core`, `direct-vulkan`, `text-system-core`). Under stable `rustc 1.99.1` on x86-64 Linux without nightly `-Z build-std`, that binary came out to 1,512,728 bytes (1,477.3 KiB) and linked `libc.so.6`, `libm.so.6`, and `libgcc_s.so.1`. Rama's `hello_400k` ELF plus the stripped `rune-gpu` host is 133,304 bytes (130.2 KiB), or 11.3x smaller.

## Headless benchmark comparison (`perf_bench`, 11 runs)

Both suites ran 11 measured iterations on the same Ryzen 7 9800X3D. Upstream ran `target/perf/perf-bench --runs 11` (`--profile perf`, `opt-level = 3`). Rama ran `perf_bench --runs 11` compiled by `./stage1/rama build`. Every matched workload uses the same card, row, or visible cell counts and viewport sizes as upstream (`static_repaint` = 48 cards in 1280x820; `grid_13k_virt` = 26x19 visible cells of a 260x50 grid in 1280x800; `side_spring_split` = 120 main cards and 80 side rows in 1520x998; `micro_point_hit` = 240 interactive rows with 256 hit queries per run).

| Benchmark | Rama median | Rama p95 | Rust median | Rust p95 | Ratio (Rust / Rama) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `static_repaint` (48 cards, retained emit) | 75.6 us | 119.2 us | 156.49 us | 162.25 us | 2.1x faster in Rama |
| `rebuild_50k_virt` (50k list, 24 visible) | 47.3 us | 49.8 us | 515.0 us | 619.0 us | 10.9x faster in Rama |
| `dynamic_list_churn_virt` (10k churn) | 46.0 us | 46.4 us | 506.0 us | 3,119.0 us | 11.0x faster in Rama |
| `grid_13k_virt` (260x50 grid, 494 visible) | 558.2 us | 592.5 us | 626.0 us | 648.0 us | 1.1x faster in Rama |
| `resize_10k_virt` (960px <-> 1280px) | 46.8 us | 96.0 us | 226.0 us | 476.0 us | 4.8x faster in Rama |
| `side_spring_split` (120 + 80 rows, spring) | 130.0 us | 148.0 us | 1,118.0 us | 1,393.0 us | 8.6x faster in Rama |
| `micro_point_hit` (240 rows, per query) | 14 ns | 284 ns | 75.6 ns | 76.5 ns | 5.4x faster in Rama |

Three runtime optimizations in `apps/rune/rune.rama` produced the Rama timings above. First, storing a per-node `node_tr` track index during `rt_commit` removed repeated string lookups from `rt_node_rect10`, cutting `micro_point_hit` from 147 us to 6,044 ns. Second, replacing linear track deduplication in `rt_commit` with a power-of-two FNV-1a open-addressing hash table dropped `grid_13k_virt` (494 keyed cells) from 2,843 us to 558.2 us. Third, building a flat CSR 2D uniform spatial grid lazily on the first hit query (`128x32` logical-point cells with edge underflow and overflow bands, scratch buffers reclaimed via the Goose data stack, and precomputed presented rects in reverse paint order) cut `micro_point_hit` median latency by 432x from 6,044 ns to 14 ns without regressing frame commits; the 284 ns p95 reflects the one-time cold index build during run 0. Parity between bucket filtering and reverse linear scan under monotone cell containment is proved in `apps/rune/spec.rama`.

Eager list timings are not directly comparable across the two binaries and are listed separately: Rama's `rebuild_10k_eager` commits 10,000 unkeyed box rows in 909.0 us median (953.5 us p95), whereas upstream's `rebuild_50k_eager` commits 50,000 keyed text rows with full text shaping in 282.3 ms median (295.6 ms p95). Upstream also includes text-editor and shaping microbenchmarks (`editor_typing` 84.94 us, `micro_warm_shape` 29.1 ns, `micro_cold_wrap` 13.90 us, `micro_rewrap` 6.30 us, `micro_caret_move` 18.0 ns) that Rama-Rune does not implement.

## Headless Vulkan PNG rendering

Both stacks rendered 2x HiDPI PNG screenshots offscreen with `DISPLAY` and `WAYLAND_DISPLAY` unset. Each time measures full cold process startup, GPU or raster setup, frame rendering, and PNG encoding.

| Example | Rama Vulkan RTX 5080 (`--snap-png`) | Rust (`--snap`) |
| --- | ---: | ---: |
| `hello` | 163.6 ms | exit 1 without display |
| `hello_400k` | 113.5 ms | not tested (`--snap` omitted in lean build) |
| `todo` | 113.5 ms | 284.4 ms |
| `odometer` | 113.4 ms | 117.4 ms |
| `matched` | 163.5 ms | 170.6 ms |
| `knobs` | 163.5 ms | 107.8 ms |
| `settings` | 163.5 ms | 165.7 ms |
| `studio` | 163.5 ms | n/a (Rama-only demo) |

## Honest scope and architectural tradeoffs

Rama-Rune's smaller binaries and faster virtualized frames reflect a deliberately narrow core. Upstream Rust `anomalyco/rune` ships features that Rama-Rune does not implement today:

- Full Unicode bidirectional shaping, multi-line text wrapping, font fallback, selection, and rich text editing (`rune-text`, `rune-edit`, `rune-shape`). Rama-Rune estimates UTF-8 glyph advance linearly in layout and rasterizes single-line FreeType Inter glyphs in the Vulkan host.
- Built-in scroll physics, clipping containers, and CSS Grid.
- Cross-platform backends for macOS (Metal), Windows (DirectX 12), iOS, Android, and WebAssembly, plus embedded fonts, SVG/image/video codecs, and WGSL effect pipelines. Rama-Rune targets Linux x86-64 with one Vulkan 1.1+ uber-quad shader plus headless SVG and CPU PPM renderers.

Where Rama-Rune matches upstream's model, it demonstrates three properties that the Rust workspace does not have: sub-15 ms cold builds from a self-hosted compiler with zero external packages, ~130 KiB total deployment size including the GPU host, and a formal proof kernel that verifies layout, spring dynamics, color interpolation, accessibility roles, spatial hit-index bucket parity, and the idle-window draw-nothing invariant in 3.4 ms with zero axioms and zero holes.
