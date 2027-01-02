#!/usr/bin/env python3
"""Head-to-head quicksort benchmark: Rama vs Rust (rustc -O) vs C (clang -O3) [+ Goose if installed]."""
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

RAMA_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
N = 200_000

RAMA_SRC = f"""\
fn qsort<T>(a: Vec<T>) {{
    if a.len() <= 1 {{ return }}
    let last = a.len() - 1
    let pivot = a[last]
    mut i = 0
    for j in 0..last {{
        if a[j] < pivot {{ a[i] <-> a[j]; i += 1 }}
    }}
    a[i] <-> a[last]
    region {{
        qsort(a[..i])
        qsort(a[i + 1..])
    }}
}}

fn main() -> i64 {{
    let a = Vec<i64>.with_cap({N})
    mut s = 123456789
    for _ in 0..{N} {{
        s = (s * 1103515245 + 12345) & 2147483647
        a.push(s)
    }}
    let t0 = clock_ns()
    qsort(a)
    let dt_us = (clock_ns() - t0) / 1000
    for k in 1..a.len() {{
        if a[k - 1] > a[k] {{ return 1 }}
    }}
    println(f"{{dt_us}} {{a[0]}} {{a[a.len() - 1]}}")
    return 0
}}
"""

RUST_SRC = f"""\
use std::time::Instant;

fn qsort<T: Ord + Copy>(a: &mut [T]) {{
    if a.len() <= 1 {{ return; }}
    let last = a.len() - 1;
    let pivot = a[last];
    let mut i = 0;
    for j in 0..last {{
        if a[j] < pivot {{
            a.swap(i, j);
            i += 1;
        }}
    }}
    a.swap(i, last);
    qsort(&mut a[..i]);
    qsort(&mut a[i + 1..]);
}}

fn main() {{
    let mut a: Vec<i64> = Vec::with_capacity({N});
    let mut s: i64 = 123456789;
    for _ in 0..{N} {{
        s = (s.wrapping_mul(1103515245).wrapping_add(12345)) & 2147483647;
        a.push(s);
    }}
    let t0 = Instant::now();
    qsort(&mut a);
    let dt_us = t0.elapsed().as_micros();
    for k in 1..a.len() {{
        assert!(a[k - 1] <= a[k]);
    }}
    println!("{{}} {{}} {{}}", dt_us, a[0], a[a.len() - 1]);
}}
"""

C_SRC = f"""\
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static void qsort_i64(int64_t *a, int64_t n) {{
    if (n <= 1) return;
    int64_t last = n - 1;
    int64_t pivot = a[last];
    int64_t i = 0;
    for (int64_t j = 0; j < last; j++) {{
        if (a[j] < pivot) {{
            int64_t t = a[i]; a[i] = a[j]; a[j] = t;
            i++;
        }}
    }}
    int64_t t = a[i]; a[i] = a[last]; a[last] = t;
    qsort_i64(a, i);
    qsort_i64(a + i + 1, n - i - 1);
}}

int main(void) {{
    int64_t *a = (int64_t *)malloc((size_t){N} * sizeof(int64_t));
    int64_t s = 123456789;
    for (int64_t k = 0; k < {N}; k++) {{
        s = (int64_t)(((uint64_t)s * 1103515245ULL + 12345ULL) & 2147483647ULL);
        a[k] = s;
    }}
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    qsort_i64(a, {N});
    clock_gettime(CLOCK_MONOTONIC, &t1);
    int64_t dt_us = ((int64_t)(t1.tv_sec - t0.tv_sec) * 1000000000LL + (t1.tv_nsec - t0.tv_nsec)) / 1000;
    for (int64_t k = 1; k < {N}; k++) {{
        if (a[k - 1] > a[k]) return 1;
    }}
    printf("%lld %lld %lld\\n", (long long)dt_us, (long long)a[0], (long long)a[{N} - 1]);
    free(a);
    return 0;
}}
"""

GOOSE_SRC = f"""\
import std;
import os;

recursive fn qsort(a: i64[:]) {{
    if a.len <= 1 {{ return; }}
    let last = a.len - 1;
    let pivot = a[last];
    var i: u64 = 0;
    for j in 0..last {{
        if a[j] < pivot {{
            let t = a[i];
            a[i] = a[j];
            a[j] = t;
            i += 1;
        }}
    }}
    let t = a[i];
    a[i] = a[last];
    a[last] = t;
    qsort(a[0..i]);
    qsort(a[i + 1..]);
}}

fn main() {{
    var a: i64[>..] = [];
    var s: i64 = 123456789;
    for _ in 0..{N} {{
        s = (s * 1103515245 + 12345) & 2147483647;
        a.push(s);
    }}
    let t0 = clock_ns();
    qsort(a);
    let dt_us = (clock_ns() - t0) / 1000;
    for k in 1..a.len {{
        assert(a[k - 1] <= a[k]);
    }}
    var out: u8[>..] = [];
    format(out, dt_us, " ", a[0], " ", a[a.len - 1], "\\n");
    print(out);
}}
"""

BLOOD_PKG = """\
Package {
    name: "qsort_bench"
    entry: "qsort_bench.main"
}
"""

BLOOD_SRC = f"""\
namespace qsort_bench

fn qsort_range(mut a: Vec<i64>, lo: u64, hi: u64) {{
    if lo >= hi {{ return }}
    let pivot = a[hi]
    let i: u64 = lo
    let j: u64 = lo
    while j < hi {{
        if a[j] < pivot {{
            let t = a[i]
            a[i] = a[j]
            a[j] = t
            i = i + 1
        }}
        j = j + 1
    }}
    let t = a[i]
    a[i] = a[hi]
    a[hi] = t
    if i > lo {{ qsort_range(mut a, lo, i - 1) }}
    if i + 1 < hi {{ qsort_range(mut a, i + 1, hi) }}
}}

pub fn main() -> u8 needs {{ std.sys.Clock, std.sys.Stdio }} {{
    let a = Vec<i64>.with_capacity({N})
    let s: i64 = 123456789
    let k: u64 = 0
    while k < {N} {{
        s = (s * 1103515245 + 12345) & 2147483647
        a.push(s)
        k = k + 1
    }}
    let t0 = std.sys.Clock.now()
    qsort_range(mut a, 0, a.len() - 1)
    let dt_us = (std.sys.Clock.now() - t0) / 1000
    let c: u64 = 1
    while c < a.len() {{
        if a[c - 1] > a[c] {{ return 1 }}
        c = c + 1
    }}
    let msg = "$dt_us ${{a[0]}} ${{a[a.len() - 1]}}\\n"
    try {{
        std.sys.Stdio.write_out(std.bytes.of_str(msg).view_of())?
        0
    }} catch {{
        std.sys.IoError {{ .. }} => 1,
    }}
}}
"""


RSS_HELPER_C = """\
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    pid_t p = vfork();
    if (p == 0) { execv(argv[1], argv + 1); _exit(127); }
    int st = 0; struct rusage ru;
    wait4(p, &st, 0, &ru);
    fprintf(stderr, "RSS_KB=%ld\\n", ru.ru_maxrss);
    return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}
"""


def run_bench(label, build_cmd, bin_path, loc, rss_helper, build_cwd=RAMA_DIR):
    t0 = time.perf_counter()
    r = subprocess.run(build_cmd, cwd=build_cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
    build_ms = (time.perf_counter() - t0) * 1000.0
    if r.returncode != 0:
        raise RuntimeError(f"{label} build failed: {r.stdout}\n{r.stderr}")
    size_kb = os.path.getsize(bin_path) / 1024.0
    runs_ms = []
    rss_kb = []
    check = None
    for _ in range(3):
        rr = subprocess.run([rss_helper, bin_path], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
        if rr.returncode != 0:
            raise RuntimeError(f"{label} run failed: {rr.stderr}")
        parts = rr.stdout.strip().split()
        runs_ms.append(int(parts[0]) / 1000.0)
        for line in rr.stderr.splitlines():
            if line.startswith("RSS_KB="):
                rss_kb.append(int(line.split("=", 1)[1]))
        check = (parts[1], parts[2])
    return {
        "label": label,
        "build_ms": build_ms,
        "run_ms": statistics.median(runs_ms),
        "rss_kb": int(statistics.median(rss_kb)) if rss_kb else 0,
        "size_kb": size_kb,
        "loc": loc,
        "check": check,
    }


def main():
    with tempfile.TemporaryDirectory() as td:
        rama_p = os.path.join(td, "qsort.rama")
        rust_p = os.path.join(td, "qsort.rs")
        c_p = os.path.join(td, "qsort.c")
        with open(rama_p, "w") as f:
            f.write(RAMA_SRC)
        with open(rust_p, "w") as f:
            f.write(RUST_SRC)
        with open(c_p, "w") as f:
            f.write(C_SRC)

        rss_c = os.path.join(td, "rss_run.c")
        rss_bin = os.path.join(td, "rss_run")
        with open(rss_c, "w") as f:
            f.write(RSS_HELPER_C)
        subprocess.run(["clang", "-O2", rss_c, "-o", rss_bin], check=True, stdin=subprocess.DEVNULL)

        results = []
        results.append(run_bench(
            "Rama (-O2)",
            [os.path.join(RAMA_DIR, "stage1/rama"), "build", "--allow-unformatted", "-O2", rama_p, "-o", os.path.join(td, "q_s1")],
            os.path.join(td, "q_s1"),
            len([l for l in RAMA_SRC.splitlines() if l.strip()]),
            rss_bin,
        ))
        if shutil.which("rustc"):
            results.append(run_bench(
                "Rust (rustc -O)",
                ["rustc", "-O", rust_p, "-o", os.path.join(td, "q_rs")],
                os.path.join(td, "q_rs"),
                len([l for l in RUST_SRC.splitlines() if l.strip()]),
                rss_bin,
            ))
        if shutil.which("clang"):
            results.append(run_bench(
                "C (clang -O3)",
                ["clang", "-O3", c_p, "-o", os.path.join(td, "q_c")],
                os.path.join(td, "q_c"),
                len([l for l in C_SRC.splitlines() if l.strip()]),
                rss_bin,
            ))
        goose_bin = shutil.which("goose") or os.path.join(os.path.dirname(RAMA_DIR), "goose-antt/bin/goose")
        if goose_bin and os.path.isfile(goose_bin):
            goose_p = os.path.join(td, "qsort.goose")
            with open(goose_p, "w") as f:
                f.write(GOOSE_SRC)
            results.append(run_bench(
                "Goose (v2026.8)",
                [goose_bin, "build", goose_p, "-o", os.path.join(td, "q_gs")],
                os.path.join(td, "q_gs"),
                len([l for l in GOOSE_SRC.splitlines() if l.strip()]),
                rss_bin,
            ))
        blood_bin = shutil.which("blood")
        if blood_bin:
            bdir = os.path.join(td, "blood_qsort")
            os.makedirs(bdir, exist_ok=True)
            with open(os.path.join(bdir, "package.blood"), "w") as f:
                f.write(BLOOD_PKG)
            with open(os.path.join(bdir, "main.blood"), "w") as f:
                f.write(BLOOD_SRC)
            results.append(run_bench(
                "Blood (0.0.25 -O3)",
                [blood_bin, "build", "--release", "--opt", "3"],
                os.path.join(bdir, "qsort_bench"),
                len([l for l in BLOOD_SRC.splitlines() if l.strip()]),
                rss_bin,
                build_cwd=bdir,
            ))

        checks = {r["check"] for r in results}
        assert len(checks) == 1, f"Checksum mismatch across implementations: {checks}"

        print(f"Quicksort N={N:,} i64 elements (verified min={results[0]['check'][0]}, max={results[0]['check'][1]}):\n")
        print(f"| {'Target':<20} | {'Compile (ms)':>12} | {'Sort (ms)':>10} | {'Peak RSS (KiB)':>14} | {'Binary (KiB)':>12} | {'LOC':>4} |")
        print(f"|{'-'*22}|{'-'*14}:|{'-'*12}:|{'-'*16}:|{'-'*14}:|{'-'*6}:|")
        for r in results:
            print(f"| {r['label']:<20} | {r['build_ms']:>12.1f} | {r['run_ms']:>10.2f} | {r['rss_kb']:>14d} | {r['size_kb']:>12.1f} | {r['loc']:>4} |")

        if "--check" in sys.argv:
            for r in results:
                if r["label"].startswith("Rama"):
                    assert r["build_ms"] < 30.0, f"compile regression: {r['build_ms']:.1f} ms"
                    assert r["run_ms"] < 8.0, f"sort regression: {r['run_ms']:.2f} ms"
                    assert r["rss_kb"] < 2500, f"Peak RSS regression: {r['rss_kb']} KiB"
                    assert r["size_kb"] < 48.0, f"binary growth: {r['size_kb']:.1f} KiB"
            print("\n[PASS] Rama compile-time, runtime, and binary-size budgets within threshold")


if __name__ == "__main__":
    main()
