# Rama-Rune (`apps/rune/`)

Rama-Rune is a pure Rama specification and implementation of the core architecture of [Rune](https://github.com/anomalyco/rune), built with zero C dependencies and zero libc.

Rune is licensed under the MIT license; its text is in [LICENSE-rune](LICENSE-rune).

<p align="center">
  <img src="examples/studio_dark.svg" alt="Rama-Rune Control Studio (Dark Kit)" width="49%">
  <img src="examples/studio_light.svg" alt="Rama-Rune Control Studio (Light Kit)" width="49%">
</p>

## Files

| Path | Role |
| --- | --- |
| `apps/rune/spec.rama` | Formal specification proving 35 theorems with zero axioms, zero holes, and 100% of mutants killed across layout geometry, damped harmonic springs, scaled sRGB channel interpolation, WAI-ARIA role interactivity, and the idle-window draw-nothing invariant |
| `apps/rune/rune.rama` | Pure-Rama UI framework with packed RGBA colors (`rgb`, `rgba`, `col_mix`, WCAG 2.x contrast), `Kit` palette derivation (`kit_from_palette`, `kit_neutral`), `Motion` springs (`motion_snappy()`, `motion_gentle()`, `motion_bouncy()`, `motion_instant()`), `El` builders, `rune-kit` widgets, SoA flexbox layout, retained keyed runtime, RFC 8259 JSON accessibility tree dump, SVG snapshot renderer, and zero-libc CPU rounded-rectangle pixel rasterizer (`rt_render_ppm`) |
| `apps/rune/examples/hello.rama` | Port of Rune's `examples/hello` switch demo with headless spring verification (`off -> mid -> on`, 16.0pt travel, idle convergence) |
| `apps/rune/examples/hello_400k.rama` | Minimal binary-size port of `examples/hello-400k` (73.2 KiB static zero-libc ELF, 124.4 KiB with stripped `rune-gpu`) |
| `apps/rune/examples/todo.rama` | Task list port of `examples/todo` with keyed insert/remove track pruning and spring-animated progress meter |
| `apps/rune/examples/odometer.rama` | Animated numeric counter port of `examples/odometer` with cost/token telemetry and sliding usage bar |
| `apps/rune/examples/matched.rama` | Four-axis shared-element hero flight port of `examples/matched` transitioning a keyed tile between grid and detail views |
| `apps/rune/examples/knobs.rama` | Live card inspector port of `examples/knobs` tuning radius, padding, tint, shadow, and the `Round` preset |
| `apps/rune/examples/settings.rama` | Preferences window port of `examples/settings` with Appearance (Dark/Light + 5 accent swatches), General switches, and Motion & Fonts cards |
| `apps/rune/examples/perf_bench.rama` | Headless benchmark suite aligned with `examples/perf-bench` (`--runs N`, `--json`) |
| `apps/rune/examples/studio.rama` | Control Studio demo with Overview, Motion Lab (4 spring presets side by side), and Theme & WCAG (live `kit_from_palette` switcher), supporting native Vulkan GPU (`--gpu-ipc`), `--serve [--port N]`, `--snap`, `--snap-ppm`, `--tree`, `--scene`, and `--test` |
| `apps/rune/BENCHMARK.md` | Head-to-head comparison against upstream Rust `anomalyco/rune` on compile times, binary sizes, `perf-bench` timings, and Vulkan rendering |
| `apps/rune/gpu/` | Native Vulkan 1.1+ single-instanced uber-quad GPU host (`uber.vert`, `uber.frag`, `rune_vk.h`, `rune_gpu.c`) expanding 64-byte `RNPT` paint records into 128-byte device-pixel `GpuInstance`s with analytical SDF rounded rectangles, borders, soft drop shadows, `R8` FreeType shelf glyph atlas, GLFW Wayland/X11 windowing, event-blocked zero-draw idle, and offscreen `--snap-png` |

## Running natively on GPU (Vulkan 1.1+ + Wayland/X11)

Build the native Vulkan uber-quad GPU host and pure-Rama Studio brain, then launch the live desktop window:

```sh
make -C apps/rune/gpu
./stage1/rama build apps/rune/examples/studio.rama -o /tmp/rama-rune-studio
./apps/rune/gpu/rune-gpu --app /tmp/rama-rune-studio
```

Keyboard shortcuts inside the live GPU window: `T` toggles dark and light kits, `1`/`2`/`3` switches between Overview, Motion Lab, and Theme & WCAG, `Space` pulses the Motion Lab springs, and `Esc` closes the window.

Render a 2x HiDPI offscreen Vulkan GPU PNG without opening a window:

```sh
./apps/rune/gpu/rune-gpu --app /tmp/rama-rune-studio --scene dark --snap-png studio_gpu.png
```

## Running and verifying headlessly

Prove the formal specification and run the spec mutation fuzzer:

```sh
./stage1/rama prove apps/rune/spec.rama
./stage1/rama run tools/spec_fuzz.rama -- --strict-lint --rama stage1/rama apps/rune/spec.rama
```

Run the automated headless UI tests covering hit-testing, mid-flight spring physics, idle-window convergence, WCAG 4.5:1 contrast, and the WAI-ARIA JSON tree:

```sh
./stage1/rama run apps/rune/examples/hello.rama -- --test
./stage1/rama run apps/rune/examples/studio.rama -- --test
```

Run the live interactive Control Studio on loopback HTTP (`127.0.0.1:7744`):

```sh
./stage1/rama build apps/rune/examples/studio.rama -o /tmp/rama-rune-studio
/tmp/rama-rune-studio --serve --port 7744
```

Render dark, light, saturated, or mid-motion SVG screenshots, raw CPU-rasterized PPM pixel buffers, and JSON accessibility trees headlessly:

```sh
./stage1/rama run apps/rune/examples/studio.rama -- --snap studio_dark.svg --tree tree.json
./stage1/rama run apps/rune/examples/studio.rama -- --scene light --snap studio_light.svg
./stage1/rama run apps/rune/examples/studio.rama -- --scene motion-mid --snap studio_mid.svg
./stage1/rama run apps/rune/examples/studio.rama -- --scene dark --snap-ppm frame.ppm
```
