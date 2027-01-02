#!/usr/bin/env python3
"""Goose benchmark suite adopted for Rama: head-to-head vs Goose (v2026.8), C++ (clang++ -O3), Rust (rustc -O), and Blood (0.0.25 -O3).

Reference benchmark algorithms & PRNG (xorshift64) from https://github.com/aardappel/goose/tree/main/bench
Every implementation must produce byte-identical stdout checksums.
"""
import math
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

SUITE_DIR = os.path.dirname(os.path.abspath(__file__))
RAMA_DIR = os.path.dirname(os.path.dirname(SUITE_DIR))

BENCHMARKS = [
    ("sum",      4_000_000, "sum.rs"),
    ("push",     4_000_000, "push.rs"),
    ("tree",     20,        "tree_arena.rs"),
    ("bintrees", 17,        "bintrees_arena.rs"),
    ("graph",    1_000_000, "graph_arena.rs"),
    ("interp",   20,        "interp_arena.rs"),
]

RSS_HELPER_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pid_t pid = vfork();
    if (pid == 0) { execv(argv[1], argv + 1); _exit(127); }
    int st = 0;
    struct rusage ru;
    if (wait4(pid, &st, 0, &ru) < 0) return 3;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    fprintf(stderr, "RSS_KB=%ld TIME_MS=%.3f\n", (long)ru.ru_maxrss, ms);
    return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}
"""


def compile_and_measure(build_cmd, bin_path, rss_bin, runs=3, cwd=None):
    t0 = time.perf_counter()
    r = subprocess.run(build_cmd, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=180)
    build_ms = (time.perf_counter() - t0) * 1000.0
    if r.returncode != 0:
        raise RuntimeError(f"build failed ({build_cmd}):\n{r.stdout}\n{r.stderr}")
    size_kb = os.path.getsize(bin_path) / 1024.0
    times = []
    rss_vals = []
    out_ref = None
    for _ in range(runs):
        rr = subprocess.run([rss_bin, bin_path], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=180)
        if rr.returncode != 0:
            raise RuntimeError(f"run failed ({bin_path}): {rr.stderr}")
        out = rr.stdout.strip()
        if out_ref is None:
            out_ref = out
        elif out != out_ref:
            raise RuntimeError(f"non-deterministic output for {bin_path}")
        rss_kb = 0
        t_ms = 0.0
        for tok in rr.stderr.strip().split():
            if tok.startswith("RSS_KB="):
                rss_kb = int(tok.split("=")[1])
            elif tok.startswith("TIME_MS="):
                t_ms = float(tok.split("=")[1])
        rss_vals.append(rss_kb)
        times.append(t_ms)
    return {
        "build_ms": build_ms,
        "run_ms": statistics.median(times),
        "rss_kb": int(statistics.median(rss_vals)),
        "size_kb": size_kb,
        "out": out_ref,
    }


def main():
    selected = [a for a in sys.argv[1:] if not a.startswith("-")]
    benches = [b for b in BENCHMARKS if not selected or b[0] in selected]
    runs = 3

    stage1 = os.path.join(RAMA_DIR, "stage1/rama")
    goose_bin = shutil.which("goose") or os.path.join(os.path.dirname(RAMA_DIR), "goose-antt/bin/goose")
    clangxx = shutil.which("clang++") or shutil.which("g++")
    rustc = shutil.which("rustc")
    blood_bin = shutil.which("blood")
    cc = shutil.which("clang") or shutil.which("gcc")

    with tempfile.TemporaryDirectory() as td:
        rss_c = os.path.join(td, "rss.c")
        rss_bin = os.path.join(td, "rss")
        with open(rss_c, "w") as f:
            f.write(RSS_HELPER_C)
        subprocess.run([cc, "-O2", rss_c, "-o", rss_bin], check=True, stdin=subprocess.DEVNULL)

        if rustc:
            shutil.copy(os.path.join(SUITE_DIR, "rust/bench.rs"), os.path.join(td, "bench.rs"))

        targets = [
            ("Rama", "rama1"),
        ]
        if goose_bin and os.path.isfile(goose_bin):
            targets.append(("Goose", "goose"))
        if clangxx:
            targets.append(("C++ -O3", "cpp"))
        if rustc:
            targets.append(("Rust -O", "rust"))
        if blood_bin:
            targets.append(("Blood -O3", "blood"))

        all_rows = {}
        for bname, bench_n, rust_file in benches:
            row = {}
            for label, kind in targets:
                out_bin = os.path.join(td, f"{bname}_{kind}")
                cwd = None
                if kind == "rama1":
                    src = os.path.join(SUITE_DIR, "rama", f"{bname}.rama")
                    cmd = [stage1, "build", "-O2", src, "-o", out_bin]
                elif kind == "goose":
                    src = os.path.join(SUITE_DIR, "goose", f"{bname}.goose")
                    cmd = [goose_bin, "build", src, "-o", out_bin]
                elif kind == "cpp":
                    src = os.path.join(SUITE_DIR, "cpp", f"{bname}.cpp")
                    cmd = [clangxx, "-O3", "-march=native", f"-DBENCH_N={bench_n}", "-DVARIANT=1", src, "-o", out_bin]
                elif kind == "rust":
                    raw = open(os.path.join(SUITE_DIR, "rust", rust_file)).read()
                    patched = re.sub(r"(const \w+:\s*\w+\s*=\s*)\d+(;.*//\s*BENCH_N)", rf"\g<1>{bench_n}\2", raw)
                    rsrc = os.path.join(td, f"{bname}.rs")
                    with open(rsrc, "w") as f:
                        f.write(patched)
                    cmd = [rustc, "-O", "-C", "target-cpu=native", rsrc, "-o", out_bin]
                elif kind == "blood":
                    bdir = os.path.join(td, f"blood_{bname}")
                    os.makedirs(bdir, exist_ok=True)
                    with open(os.path.join(bdir, "package.blood"), "w") as f:
                        f.write(f'Package {{\n    name: "bench_{bname}"\n    entry: "bench_{bname}.main"\n}}\n')
                    shutil.copy(os.path.join(SUITE_DIR, "blood", f"{bname}.blood"), os.path.join(bdir, "main.blood"))
                    cmd = [blood_bin, "build", "--release", "--opt", "3"]
                    out_bin = os.path.join(bdir, f"bench_{bname}")
                    cwd = bdir
                row[label] = compile_and_measure(cmd, out_bin, rss_bin, runs=runs, cwd=cwd)

            outs = {k: v["out"] for k, v in row.items()}
            if len(set(outs.values())) != 1:
                raise RuntimeError(f"Checksum mismatch in '{bname}':\n" + "\n".join(f"  {k}: {v!r}" for k, v in outs.items()))
            all_rows[bname] = row

        # Print per-benchmark runtime table (ms)
        print(f"Goose Benchmark Suite ({len(benches)} workloads, byte-identical verified checksums, median of {runs} runs):\n")
        print("Runtime (ms):")
        hdr = f"| {'Benchmark':<10} |"
        sep = f"|{'-'*12}|"
        for label, _ in targets:
            hdr += f" {label:>10} |"
            sep += f"{'-'*12}:|"
        print(hdr)
        print(sep)
        for bname, _, _ in benches:
            line = f"| {bname:<10} |"
            for label, _ in targets:
                line += f" {all_rows[bname][label]['run_ms']:>10.2f} |"
            print(line)

        print("\nPeak RSS (KiB):")
        print(hdr)
        print(sep)
        for bname, _, _ in benches:
            line = f"| {bname:<10} |"
            for label, _ in targets:
                line += f" {all_rows[bname][label]['rss_kb']:>10d} |"
            print(line)

        print("\nAcross all benchmarks (geometric mean):")
        print(f"| {'Target':<10} | {'Time (ms)':>10} | {'Peak RSS (KiB)':>14} | {'Compile (ms)':>12} | {'Binary (KiB)':>12} |")
        print(f"|{'-'*12}|{'-'*12}:|{'-'*16}:|{'-'*14}:|{'-'*14}:|")
        for label, _ in targets:
            gm_t = math.exp(sum(math.log(max(all_rows[b][label]["run_ms"], 0.01)) for b, _, _ in benches) / len(benches))
            gm_r = math.exp(sum(math.log(max(all_rows[b][label]["rss_kb"], 1)) for b, _, _ in benches) / len(benches))
            gm_c = math.exp(sum(math.log(max(all_rows[b][label]["build_ms"], 0.01)) for b, _, _ in benches) / len(benches))
            gm_s = math.exp(sum(math.log(max(all_rows[b][label]["size_kb"], 0.1)) for b, _, _ in benches) / len(benches))
            print(f"| {label:<10} | {gm_t:>10.2f} | {gm_r:>14.0f} | {gm_c:>12.1f} | {gm_s:>12.1f} |")


if __name__ == "__main__":
    main()
