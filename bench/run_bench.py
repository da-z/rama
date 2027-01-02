#!/usr/bin/env python3
"""Reproducible compiler speed benchmarks: Rama vs Clang, GCC, Rustc (cold small, cold 100k LOC, 1-line incremental)."""
import os
import statistics
import subprocess
import sys
import tempfile
import time

RAMA_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RAMAC = sys.argv[1] if len(sys.argv) > 1 else os.path.join(RAMA_DIR, "stage0", "ramac0")

def run(cmd, timeout=120):
    t0 = time.perf_counter()
    r = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=timeout)
    dt = (time.perf_counter() - t0) * 1000.0
    if r.returncode != 0:
        raise RuntimeError(f"Command failed: {cmd}\nstdout: {r.stdout}\nstderr: {r.stderr}")
    return dt, r

def gen_rama(n_fns, tweak=0):
    lines = []
    for i in range(n_fns):
        extra = tweak if i == 0 else 0
        lines.append(f"fn f_{i}(x: i64, y: i64) -> i64 {{")
        lines.append(f"    let a = x * {(i % 7) + 2} + y + {i + extra}")
        lines.append(f"    let b = (a ^ {(i % 31) + 1}) + (x - y)")
        lines.append(f"    let c = if b > 100 {{ b - 17 }} else {{ b + 23 }}")
        lines.append(f"    mut acc = c")
        lines.append(f"    mut k = 0")
        lines.append(f"    while k < 3 {{ acc += k * 2 + 1; k += 1 }}")
        lines.append(f"    return acc + a - b")
        lines.append(f"}}")
    lines.append("fn main() -> i64 {")
    lines.append("    mut s = 0")
    for i in range(min(n_fns, 500)):
        lines.append(f"    s += f_{i}(s & 1023, {i})")
    lines.append("    print_int(s)")
    lines.append("    return 0")
    lines.append("}")
    return "\n".join(lines) + "\n"

def gen_c(n_fns):
    lines = ["#include <stdint.h>", "#include <stdio.h>"]
    for i in range(n_fns):
        lines.append(f"__attribute__((noinline)) int64_t f_{i}(int64_t x, int64_t y) {{")
        lines.append(f"    int64_t a = x * {(i % 7) + 2} + y + {i};")
        lines.append(f"    int64_t b = (a ^ {(i % 31) + 1}) + (x - y);")
        lines.append(f"    int64_t c = (b > 100) ? (b - 17) : (b + 23);")
        lines.append(f"    int64_t acc = c;")
        lines.append(f"    for (int64_t k = 0; k < 3; k++) {{ acc += k * 2 + 1; }}")
        lines.append(f"    return acc + a - b;")
        lines.append(f"}}")
    lines.append("int main(void) {")
    lines.append("    int64_t s = 0;")
    for i in range(min(n_fns, 500)):
        lines.append(f"    s += f_{i}(s & 1023, {i});")
    lines.append('    printf("%lld\\n", (long long)s);')
    lines.append("    return 0;")
    lines.append("}")
    return "\n".join(lines) + "\n"

def gen_rust(n_fns):
    lines = []
    for i in range(n_fns):
        lines.append(f"#[inline(never)] fn f_{i}(x: i64, y: i64) -> i64 {{")
        lines.append(f"    let a = x.wrapping_mul({(i % 7) + 2}).wrapping_add(y).wrapping_add({i});")
        lines.append(f"    let b = (a ^ {(i % 31) + 1}).wrapping_add(x.wrapping_sub(y));")
        lines.append(f"    let c = if b > 100 {{ b - 17 }} else {{ b + 23 }};")
        lines.append(f"    let mut acc = c;")
        lines.append(f"    for k in 0..3i64 {{ acc = acc.wrapping_add(k * 2 + 1); }}")
        lines.append(f"    acc.wrapping_add(a).wrapping_sub(b)")
        lines.append(f"}}")
    lines.append("fn main() {")
    lines.append("    let mut s: i64 = 0;")
    for i in range(min(n_fns, 500)):
        lines.append(f"    s = s.wrapping_add(f_{i}(s & 1023, {i}));")
    lines.append('    println!("{}", s);')
    lines.append("}")
    return "\n".join(lines) + "\n"

def median_ms(cmd, iters=5):
    times = []
    for _ in range(iters):
        dt, _ = run(cmd)
        times.append(dt)
    return statistics.median(times)

def main():
    print(f"=== Rama Compiler Speed Benchmark ({RAMAC}) ===")
    with tempfile.TemporaryDirectory() as td:
        # 1. Small program cold build (~100 LOC -> standalone executable)
        r_small = os.path.join(td, "small.rama")
        c_small = os.path.join(td, "small.c")
        rs_small = os.path.join(td, "small.rs")
        with open(r_small, "w") as f: f.write(gen_rama(10))
        with open(c_small, "w") as f: f.write(gen_c(10))
        with open(rs_small, "w") as f: f.write(gen_rust(10))
        sm_lines = len(open(r_small).readlines())

        out_r = os.path.join(td, "small_rama")
        out_c = os.path.join(td, "small_clang")
        out_g = os.path.join(td, "small_gcc")
        out_rs = os.path.join(td, "small_rust")

        t_rama_sm = median_ms([RAMAC, "build", r_small, "-o", out_r, "-O2"], 7)
        t_clang_sm = median_ms(["clang", "-O2", c_small, "-o", out_c], 7)
        t_gcc_sm = median_ms(["gcc", "-O2", c_small, "-o", out_g], 7)
        t_rust_sm = median_ms(["rustc", "-O", rs_small, "-o", out_rs], 5)

        # Verify all produce identical runtime checksum!
        v_r = run([out_r])[1].stdout.strip()
        v_c = run([out_c])[1].stdout.strip()
        v_rs = run([out_rs])[1].stdout.strip()
        assert v_r == v_c == v_rs, f"Mismatch: rama={v_r} clang={v_c} rust={v_rs}"

        print(f"\n[1] Small cold build ({sm_lines} LOC -> standalone binary, checksum={v_r}):")
        print(f"    Rama (-O2, static ELF64): {t_rama_sm:7.2f} ms")
        print(f"    Clang (-O2):              {t_clang_sm:7.2f} ms  ({t_clang_sm/t_rama_sm:.1f}x slower)")
        print(f"    GCC (-O2):                {t_gcc_sm:7.2f} ms  ({t_gcc_sm/t_rama_sm:.1f}x slower)")
        print(f"    Rustc (-O):               {t_rust_sm:7.2f} ms  ({t_rust_sm/t_rama_sm:.1f}x slower)")
        print(f"    (Reference: FTLC published small-file cold build: ~44 ms)")

        # 2. Large-scale 100,000+ LOC cold build (11,500 functions -> standalone binary)
        n_big = 11500
        r_big = os.path.join(td, "big.rama")
        c_big = os.path.join(td, "big.c")
        with open(r_big, "w") as f: f.write(gen_rama(n_big, tweak=0))
        with open(c_big, "w") as f: f.write(gen_c(n_big))
        big_lines = len(open(r_big).readlines())

        out_rb = os.path.join(td, "big_rama")
        out_cb = os.path.join(td, "big_clang")
        out_gb = os.path.join(td, "big_gcc")

        t_rama_big = median_ms([RAMAC, "build", r_big, "-o", out_rb, "-O2"], 3)
        t_rama_inc_cold, _ = run([RAMAC, "build", r_big, "-o", out_rb, "-O2", "--incremental"])
        t_clang_big, _ = run(["clang", "-O0", c_big, "-o", out_cb])
        t_clang_big_o2, _ = run(["clang", "-O2", c_big, "-o", out_cb])
        t_gcc_big_o0, _ = run(["gcc", "-O0", c_big, "-o", out_gb])

        vb_r = run([out_rb])[1].stdout.strip()
        vb_c = run([out_cb])[1].stdout.strip()
        assert vb_r == vb_c, f"Big checksum mismatch: rama={vb_r} clang={vb_c}"

        rama_loc_s = big_lines / (t_rama_big / 1000.0)
        clang_o2_loc_s = big_lines / (t_clang_big_o2 / 1000.0)

        print(f"\n[2] Large cold build ({big_lines:,} LOC, {n_big:,} functions, checksum={vb_r}):")
        print(f"    Rama (-O2, static ELF64): {t_rama_big:8.2f} ms  ({rama_loc_s:,.0f} LOC/s)")
        print(f"    Clang (-O0):              {t_clang_big:8.2f} ms  ({t_clang_big/t_rama_big:.1f}x slower)")
        print(f"    Clang (-O2):              {t_clang_big_o2:8.2f} ms  ({t_clang_big_o2/t_rama_big:.1f}x slower, {clang_o2_loc_s:,.0f} LOC/s)")
        print(f"    GCC (-O0):                {t_gcc_big_o0:8.2f} ms  ({t_gcc_big_o0/t_rama_big:.1f}x slower)")
        print(f"    (Reference: FTLC published 225k LOC C++ self-build ~2,000 ms ≈ ~112,500 LOC/s)")

        # 3. 1-line incremental edit on 100,000+ LOC (in-place ELF64 slot patching!)
        with open(r_big, "w") as f: f.write(gen_rama(n_big, tweak=7))
        t_inc_1line, r_inc = run([RAMAC, "build", r_big, "-o", out_rb, "-O2", "--incremental", "--stats"])
        vb_r2 = run([out_rb])[1].stdout.strip()
        assert vb_r2 != vb_r, f"Incremental patch did not take effect: {vb_r2} == {vb_r}"
        assert "patched=1" in r_inc.stderr and "recompiled=1" in r_inc.stderr, f"Did not patch in place: {r_inc.stderr}"

        print(f"\n[3] 1-line incremental rebuild on {big_lines:,} LOC (in-place ELF64 patch):")
        print(f"    Rama (--incremental):     {t_inc_1line:8.2f} ms  (recompiled=1/{n_big:,}, checksum {vb_r} -> {vb_r2})")
        print(f"    Stats: {r_inc.stderr.strip()}")

if __name__ == "__main__":
    main()
