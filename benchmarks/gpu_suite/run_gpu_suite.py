#!/usr/bin/env python3
"""Head-to-head GPU (CUDA Blackwell sm_120, Vulkan SPIR-V) vs CPU (Rama, Goose, C++, Rust) benchmark."""
import os, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SUITE = os.path.dirname(os.path.abspath(__file__))
S1 = os.path.join(ROOT, "stage1/rama")
GOOSE = shutil.which("goose") or os.path.join(os.path.dirname(ROOT), "goose-antt/bin/goose")
NVCC = shutil.which("nvcc") or "/opt/cuda/bin/nvcc"

CUDA_CPP_SRC = r'''
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline uint64_t now_ns() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

__global__ void k_affine(const uint32_t *a, const uint32_t *b, uint32_t *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) out[i] = a[i] * 3u + b[i] * 7u + 13u;
}

__global__ void k_mix16(const uint32_t *a, const uint32_t *b, uint32_t *out, uint32_t n) {
    uint32_t i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    uint32_t x = a[i], y = b[i];
    #pragma unroll
    for (int r = 0; r < 16; r++) {
        x = (x ^ (x >> 13)) * 1540483477u + y;
        y = (y ^ (y >> 15)) * 2246822519u + x;
    }
    out[i] = x ^ y;
}

int main(int argc, char **argv) {
    const uint32_t N = 16777216u;
    const size_t NB = (size_t)N * 4;
    int is_aff = (argc > 1 && strcmp(argv[1], "affine") == 0);
    uint32_t *h0 = (uint32_t *)malloc(NB), *h1 = (uint32_t *)malloc(NB), *ho = (uint32_t *)malloc(NB);
    for (uint32_t i = 0; i < N; i++) {
        h0[i] = i * 2654435761u;
        h1[i] = i * 2246822519u + 1u;
    }
    uint32_t *d0, *d1, *dout;
    cudaMalloc(&d0, NB); cudaMalloc(&d1, NB); cudaMalloc(&dout, NB);
    cudaMemcpy(d0, h0, NB, cudaMemcpyHostToDevice);
    cudaMemcpy(d1, h1, NB, cudaMemcpyHostToDevice);
    uint32_t grid = (N + 255u) / 256u;
    if (is_aff) k_affine<<<grid, 256>>>(d0, d1, dout, N);
    else k_mix16<<<grid, 256>>>(d0, d1, dout, N);
    cudaDeviceSynchronize();
    uint64_t t0 = now_ns();
    for (int it = 0; it < 10; it++) {
        if (is_aff) k_affine<<<grid, 256>>>(d0, d1, dout, N);
        else k_mix16<<<grid, 256>>>(d0, d1, dout, N);
    }
    cudaDeviceSynchronize();
    uint64_t t1 = now_ns();
    cudaMemcpy(ho, dout, NB, cudaMemcpyDeviceToHost);
    uint32_t chk = 0;
    for (uint32_t i = 0; i < N; i++) chk += ho[i];
    printf("CUDA C++ sm_120|%llu|%u\n", (unsigned long long)((t1 - t0) / 10000ULL), chk);
    return 0;
}
'''

CPP_CPU_SRC = r'''
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline uint64_t now_ns() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    const uint32_t N = 16777216u;
    int is_aff = (argc > 1 && strcmp(argv[1], "affine") == 0);
    uint32_t *a = (uint32_t *)malloc((size_t)N * 4);
    uint32_t *b = (uint32_t *)malloc((size_t)N * 4);
    uint32_t *o = (uint32_t *)malloc((size_t)N * 4);
    for (uint32_t i = 0; i < N; i++) { a[i] = i * 2654435761u; b[i] = i * 2246822519u + 1u; }
    uint64_t t0 = now_ns();
    if (is_aff) {
        for (uint32_t i = 0; i < N; i++) o[i] = a[i] * 3u + b[i] * 7u + 13u;
    } else {
        for (uint32_t i = 0; i < N; i++) {
            uint32_t x = a[i], y = b[i];
            for (int r = 0; r < 16; r++) {
                x = (x ^ (x >> 13)) * 1540483477u + y;
                y = (y ^ (y >> 15)) * 2246822519u + x;
            }
            o[i] = x ^ y;
        }
    }
    uint64_t t1 = now_ns();
    uint32_t chk = 0;
    for (uint32_t i = 0; i < N; i++) chk += o[i];
    printf("C++ -O3 CPU|%llu|%u\n", (unsigned long long)((t1 - t0) / 1000ULL), chk);
    return 0;
}
'''

RUST_CPU_SRC = r'''
use std::time::Instant;
fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let n: usize = 16777216;
    let mut a = vec![0u32; n];
    let mut b = vec![0u32; n];
    let mut o = vec![0u32; n];
    for i in 0..n {
        let iu = i as u32;
        a[i] = iu.wrapping_mul(2654435761u32);
        b[i] = iu.wrapping_mul(2246822519u32).wrapping_add(1);
    }
    let t0 = Instant::now();
    if mode == "affine" {
        for i in 0..n {
            o[i] = a[i].wrapping_mul(3).wrapping_add(b[i].wrapping_mul(7)).wrapping_add(13);
        }
    } else {
        for i in 0..n {
            let mut x = a[i];
            let mut y = b[i];
            for _ in 0..16 {
                x = (x ^ (x >> 13)).wrapping_mul(1540483477u32).wrapping_add(y);
                y = (y ^ (y >> 15)).wrapping_mul(2246822519u32).wrapping_add(x);
            }
            o[i] = x ^ y;
        }
    }
    let us = t0.elapsed().as_micros();
    let mut chk = 0u32;
    for &v in &o { chk = chk.wrapping_add(v); }
    println!("Rust -O CPU|{}|{}", us, chk);
}
'''

GOOSE_CPU_SRC = r'''
import std;
import os;

fn main() {
    let n: i64 = 16777216;
    var a: u32[>..] = [];
    var b: u32[>..] = [];
    var o: u32[>..] = [];
    for i in 0..n {
        let iu = i as! u32;
        a.push(iu * 2654435761);
        b.push(iu * 2246822519 + 1);
        o.push(0);
    }
    let t0 = clock_ns();
    if MODE_AFFINE == 1 {
        for i in 0..n {
            o[i] = a[i] * 3 + b[i] * 7 + 13;
        }
    } else {
        for i in 0..n {
            var x = a[i];
            var y = b[i];
            for _ in 0..16 {
                x = (x ^ (x >> 13)) * 1540483477 + y;
                y = (y ^ (y >> 15)) * 2246822519 + x;
            }
            o[i] = x ^ y;
        }
    }
    let dt_us = (clock_ns() - t0) / 1000;
    var chk: u32 = 0;
    for i in 0..n { chk += o[i]; }
    var out: u8[>..] = [];
    format(out, "Goose CPU|", dt_us, "|", chk, "\n");
    print(out);
}
'''

def run_cmd(cmd, cwd=ROOT):
    return subprocess.run(cmd, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)

def main():
    with tempfile.TemporaryDirectory() as td:
        # 1. Compile Rama PTX Blackwell sm_120 kernels
        ptx_aff = os.path.join(td, "affine_sm120.ptx")
        ptx_mix = os.path.join(td, "mix16_sm120.ptx")
        assert run_cmd([S1, "build", "--allow-unformatted", "--target", "ptx-sm120", os.path.join(SUITE, "kernel_affine.rama"), "-o", ptx_aff]).returncode == 0
        assert run_cmd([S1, "build", "--allow-unformatted", "--target", "ptx-sm120", os.path.join(SUITE, "kernel_mix16.rama"), "-o", ptx_mix]).returncode == 0

        # 2. Compile Rama CUDA runner + Rama CPU runner
        rama_cuda = os.path.join(td, "rama_cuda")
        rama_cpu = os.path.join(td, "rama_cpu")
        r_rc = run_cmd([S1, "build", "-O2", "--allow-unformatted", os.path.join(SUITE, "rama_cuda_bench.rama"), "-o", rama_cuda])
        assert r_rc.returncode == 0, f"rama_cuda build: {r_rc.stderr}"
        r_cp = run_cmd([S1, "build", "-O2", "--allow-unformatted", os.path.join(SUITE, "rama_cpu_bench.rama"), "-o", rama_cpu])
        assert r_cp.returncode == 0, f"rama_cpu build: {r_cp.stderr}"

        # 3. Compile CUDA C++ sm_120, C++ CPU, Rust CPU, Goose CPU
        cuda_cu = os.path.join(td, "cuda_cpp.cu")
        cuda_bin = os.path.join(td, "cuda_cpp")
        open(cuda_cu, "w").write(CUDA_CPP_SRC)
        has_nvcc = os.path.exists(NVCC)
        if has_nvcc:
            rn = run_cmd([NVCC, "-O3", "-arch=sm_120", cuda_cu, "-o", cuda_bin])
            assert rn.returncode == 0, f"nvcc: {rn.stderr}"

        cpp_src = os.path.join(td, "cpu.cpp")
        cpp_bin = os.path.join(td, "cpu_cpp")
        open(cpp_src, "w").write(CPP_CPU_SRC)
        assert run_cmd(["clang++", "-O3", "-march=native", cpp_src, "-o", cpp_bin]).returncode == 0

        rs_src = os.path.join(td, "cpu.rs")
        rs_bin = os.path.join(td, "cpu_rs")
        open(rs_src, "w").write(RUST_CPU_SRC)
        assert run_cmd(["rustc", "-O", rs_src, "-o", rs_bin]).returncode == 0

        has_goose = os.path.exists(GOOSE)
        goose_bins = {}
        if has_goose:
            for mode, flag in [("affine", "1"), ("mix16", "0")]:
                gs = os.path.join(td, f"g_{mode}.goose")
                gb = os.path.join(td, f"g_{mode}")
                open(gs, "w").write(GOOSE_CPU_SRC.replace("MODE_AFFINE", flag))
                rg = run_cmd([GOOSE, "build", gs, "-o", gb])
                if rg.returncode == 0:
                    goose_bins[mode] = gb

        print("=== Rama GPU (Blackwell sm_120) vs CUDA C++ vs CPU Benchmark (N = 16,777,216 u32, 192 MiB) ===")
        for mode, ptx in [("affine", ptx_aff), ("mix16", ptx_mix)]:
            print(f"\nWorkload: {mode} ({'192 MiB memory-bandwidth' if mode == 'affine' else '1.6B 32-bit ALU ops compute'})")
            rows = []
            want_chk = None
            targets = [
                ("Rama GPU (CUDA sm_120)", [rama_cuda, ptx]),
            ]
            if has_nvcc:
                targets.append(("CUDA C++ (nvcc sm_120)", [cuda_bin, mode]))
            targets.extend([
                ("Rama CPU (stage1 -O2)", [rama_cpu, mode]),
                ("C++ CPU (clang++ -O3)", [cpp_bin, mode]),
                ("Rust CPU (rustc -O)", [rs_bin, mode]),
            ])
            if mode in goose_bins:
                targets.append(("Goose CPU", [goose_bins[mode]]))

            for label, cmd in targets:
                res = run_cmd(cmd)
                assert res.returncode == 0, f"{label} failed: {res.stdout} {res.stderr}"
                parts = res.stdout.strip().splitlines()[-1].split("|")
                us = int(parts[1].strip())
                chk = int(parts[2].strip())
                if want_chk is None:
                    want_chk = chk
                else:
                    assert chk == want_chk, f"checksum mismatch for {label}: {chk} != {want_chk}"
                ms = us / 1000.0
                bw = (192.0 / (ms / 1000.0)) / 1024.0 if ms > 0 else 0.0
                rows.append((label, ms, bw, chk))
            cpu_base = next(r[1] for r in rows if "C++ CPU" in r[0])
            print(f"| {'Target':<24} | {'Time (ms)':>10} | {'BW (GB/s)':>10} | {'vs C++ CPU':>10} | {'Checksum':>10} |")
            print(f"|{'-'*26}|{'-'*12}|{'-'*12}|{'-'*12}|{'-'*12}|")
            for label, ms, bw, chk in rows:
                sp = cpu_base / ms if ms > 0 else 0.0
                print(f"| {label:<24} | {ms:>10.3f} | {bw:>10.1f} | {sp:>9.1f}x | {chk:>10} |")

if __name__ == "__main__":
    main()
