#!/usr/bin/env python3
"""Unified verification and benchmark runner for the Rama verified scientific suite.

Supports:
  --verify-only   Check formatting, dual-stage proofs, spec_fuzz, rama_core, and O2 smoke tests.
  --bench         Run verification (unless --skip-verify), 1T/16T CPU benchmarks vs Goose & C11,
                  and RTX 5080 Blackwell ptx-f32-sm120 GPU kernels; write results.csv & REPORT.md.
  --gpu-only      Compile, verify stage0==stage1 PTX parity + ptxas, and run all 5 GPU kernels.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import csv
import dataclasses
import datetime
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SUITE_DIR = Path(__file__).resolve().parent
RAMA_ROOT = SUITE_DIR.parent.parent
STAGE0_BIN = RAMA_ROOT / "stage0" / "rama"
STAGE1_BIN = RAMA_ROOT / "stage1" / "rama"
VERIFIED_DIR = RAMA_ROOT / "examples" / "verified"
DEFAULT_BASELINES = RAMA_ROOT.parent / "goose-antt-examples" / "bench" / "results.csv"
LIBCUDA_PATH = Path("/usr/lib/libcuda.so.1")
PTXAS_PATH = Path("/opt/cuda/bin/ptxas")
TMP_BASE = Path(tempfile.gettempdir())
DEFAULT_TIMEOUT = 60

PROVE_RE = re.compile(r"(\d+)\s+theorem\(s\)\s+proved,\s+0\s+axiom\(s\),\s+0\s+hole\(s\)")
MUTANT_RE = re.compile(r"mutants=(\d+)/(\d+)\s+\((\d+)%\s+killed\)")
PTXAS_REGS_RE = re.compile(r"Used\s+(\d+)\s+registers")
PTXAS_SPILL_RE = re.compile(r"(\d+)\s+bytes\s+spill\s+stores,\s+(\d+)\s+bytes\s+spill\s+loads")

GPU_KERNELS = [
    ("hh_f32", "kernel_hh_f32.rama", "16-step Rush-Larsen HH", 16, "G neuron-steps/s", "hodgkin_huxley", 1e-3),
    ("boys_f32", "kernel_boys_f32.rama", "Boys F_0..F_4 Pade + 8-step rec", 1, "G pts/s", "quantum_chem:boys", 1e-3),
    ("pme_f32", "kernel_pme_f32.rama", "Ewald erfc/r + LJ r^-12-r^-6", 1, "G pairs/s", "pme_electrostatics", 1.0),
    ("sinkhorn_f32", "kernel_sinkhorn_f32.rama", "8-step log-stabilized Sinkhorn", 8, "G coupling-steps/s", None, 1.0),
    ("rkl2_f32", "kernel_rkl2_f32.rama", "16-stage RKL2 diffusion", 16, "G eff-vox-steps/s", "rkl2_sts", 1.0),
]


@dataclasses.dataclass
class VerifyResult:
    pkg: str
    ok: bool
    proofs: int = 0
    mutants_killed: int = 0
    mutants_total: int = 0
    error: str = ""


@dataclasses.dataclass
class CpuBenchRow:
    name: str
    pkg: str
    unit: str
    t1_rate: float | None = None
    mt_rate: float | None = None
    mt_threads: int = 16
    t1_ms: float | None = None
    mt_ms: float | None = None
    diag: str = ""
    goose_t1: float | None = None
    goose_mt: float | None = None
    c11_t1: float | None = None
    c11_mt: float | None = None


@dataclasses.dataclass
class GpuBenchRow:
    label: str
    desc: str
    device: str
    ms: float
    gb_s: float
    g_elems_s: float
    eff_rate: float
    eff_unit: str
    checksum: str
    ptx_match: bool
    ptxas_ok: bool
    regs: int | None
    spill_bytes: int | None
    cpu_ref_bench: str | None = None
    cpu_ref_scale: float = 1.0


def run_cmd(
    cmd: list[str], cwd: Path = RAMA_ROOT, timeout: int = DEFAULT_TIMEOUT
) -> tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        return -1, "", f"timeout after {timeout}s: {' '.join(cmd)}"
    except OSError as exc:
        return -1, "", f"os error: {exc}"


def detect_cpu_model() -> str:
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return "unknown CPU"


def discover_packages() -> list[tuple[str, Path]]:
    if not VERIFIED_DIR.is_dir():
        return []
    pkgs: list[tuple[str, Path]] = []
    for entry in sorted(VERIFIED_DIR.iterdir()):
        main_file = entry / "main.rama"
        if entry.is_dir() and main_file.is_file():
            pkgs.append((entry.name, main_file))
    return pkgs


def build_audit_tools(tmp_dir: Path) -> tuple[Path, Path]:
    spec_fuzz_bin = tmp_dir / "spec_fuzz"
    rama_core_bin = tmp_dir / "rama_core"
    for src_rel, out_bin in [
        ("tools/spec_fuzz.rama", spec_fuzz_bin),
        ("tools/rama_core.rama", rama_core_bin),
    ]:
        rc, out, err = run_cmd([str(STAGE1_BIN), "build", "-O2", src_rel, "-o", str(out_bin)])
        if rc != 0:
            raise RuntimeError(f"failed to build {src_rel}: {(err or out).strip()}")
    return spec_fuzz_bin, rama_core_bin


def verify_package(
    pkg: str,
    main_path: Path,
    spec_fuzz_bin: Path,
    rama_core_bin: Path,
    tmp_dir: Path,
) -> VerifyResult:
    rel = str(main_path.relative_to(RAMA_ROOT))

    rc, out, err = run_cmd([str(STAGE0_BIN), "fmt", "--check", rel])
    if rc != 0:
        return VerifyResult(pkg, False, error=f"fmt --check failed: {(err or out).strip()}")

    counts: list[int] = []
    for tag, comp in [("stage0", STAGE0_BIN), ("stage1", STAGE1_BIN)]:
        rc, out, err = run_cmd([str(comp), "prove", rel])
        m = PROVE_RE.search(out)
        if rc != 0 or not m:
            return VerifyResult(pkg, False, error=f"{tag} prove failed: {(err or out).strip()}")
        counts.append(int(m.group(1)))
    if counts[0] != counts[1] or counts[0] == 0:
        return VerifyResult(pkg, False, error=f"proof count mismatch: s0={counts[0]} s1={counts[1]}")

    rc, out, err = run_cmd(
        [str(spec_fuzz_bin), "--strict-lint", "--rama", str(STAGE1_BIN), rel]
    )
    mm = MUTANT_RE.search(out)
    if rc != 0 or "lint_warnings=0" not in out or "100% killed" not in out or not mm:
        return VerifyResult(pkg, False, error=f"spec_fuzz failed: {(out + ' ' + err).strip()}")
    killed, total_m = int(mm.group(1)), int(mm.group(2))

    rc, out, err = run_cmd([str(rama_core_bin), rel])
    if rc != 0 or "VERIFIED" not in out or "axioms=0 holes=0" not in out:
        return VerifyResult(pkg, False, error=f"rama_core failed: {(out + ' ' + err).strip()}")

    bin_path = tmp_dir / f"smoke_{pkg}"
    try:
        rc, out, err = run_cmd([str(STAGE1_BIN), "build", "-O2", rel, "-o", str(bin_path)])
        if rc != 0:
            return VerifyResult(pkg, False, error=f"build -O2 failed: {(err or out).strip()}")
        rc, out, err = run_cmd([str(bin_path)])
        if rc != 0 or f"PASS {pkg}" not in out:
            return VerifyResult(pkg, False, error=f"smoke failed (rc={rc}): {(out + ' ' + err).strip()}")
    finally:
        if bin_path.exists():
            try:
                bin_path.unlink()
            except OSError:
                pass

    return VerifyResult(pkg, True, proofs=counts[0], mutants_killed=killed, mutants_total=total_m)


def run_verify_all(packages: list[tuple[str, Path]], workers: int = 4) -> tuple[list[VerifyResult], bool]:
    if not packages:
        print("No verified packages found under examples/verified/*/main.rama")
        return [], False

    with tempfile.TemporaryDirectory(prefix="rama_verify_", dir=str(TMP_BASE)) as td:
        tmp_dir = Path(td)
        spec_fuzz_bin, rama_core_bin = build_audit_tools(tmp_dir)
        results: list[VerifyResult] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
            futs = {
                pool.submit(verify_package, pkg, path, spec_fuzz_bin, rama_core_bin, tmp_dir): pkg
                for pkg, path in packages
            }
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                results.append(res)
                if res.ok:
                    print(
                        f"  [PASS] {res.pkg:<22s} proofs={res.proofs:<3d} "
                        f"mutants={res.mutants_killed}/{res.mutants_total} (100%)"
                    )
                else:
                    print(f"  [FAIL] {res.pkg:<22s} {res.error}")

    results.sort(key=lambda r: r.pkg)
    n_ok = sum(1 for r in results if r.ok)
    n_proofs = sum(r.proofs for r in results if r.ok)
    n_killed = sum(r.mutants_killed for r in results if r.ok)
    n_mut = sum(r.mutants_total for r in results if r.ok)
    print(
        f"Verification summary: {n_ok}/{len(results)} packages passed, "
        f"{n_proofs} zero-axiom proofs, {n_killed}/{n_mut} mutants killed."
    )
    return results, (n_ok == len(results))


def parse_bench_lines(stdout: str) -> list[dict[str, str]]:
    parsed: list[dict[str, str]] = []
    for raw in stdout.splitlines():
        line = raw.strip()
        if not line.startswith("BENCH|"):
            continue
        parts = line.split("|", 6)
        if len(parts) < 7:
            continue
        parsed.append(
            {
                "name": parts[1],
                "threads": parts[2],
                "rate": parts[3],
                "unit": parts[4],
                "ms": parts[5],
                "diag": parts[6],
            }
        )
    return parsed


def safe_float(val: str | None) -> float | None:
    if val is None or val == "":
        return None
    try:
        num = float(val)
        return num if math.isfinite(num) else None
    except ValueError:
        return None


def load_goose_c11_baselines(csv_path: Path) -> dict[str, dict[str, float | int | str | None]]:
    if not csv_path.is_file():
        return {}
    latest: dict[str, dict[str, float | int | str | None]] = {}
    try:
        with open(csv_path, encoding="utf-8", newline="") as fh:
            for row in csv.DictReader(fh):
                name = (row.get("benchmark") or "").strip()
                if not name:
                    continue
                latest[name] = {
                    "unit": (row.get("unit") or "").strip(),
                    "threads_mt": int(row["threads_mt"]) if (row.get("threads_mt") or "").isdigit() else 16,
                    "goose_t1": safe_float(row.get("t1_median")),
                    "goose_mt": safe_float(row.get("mt_median")),
                    "c11_t1": safe_float(row.get("c_t1_median")),
                    "c11_mt": safe_float(row.get("c_mt_median")),
                }
    except (OSError, csv.Error) as exc:
        print(f"Warning: could not read baselines from {csv_path}: {exc}", file=sys.stderr)
        return {}
    return latest


def bench_package(
    pkg: str,
    main_path: Path,
    tmp_dir: Path,
    baselines: dict[str, dict[str, float | int | str | None]],
) -> list[CpuBenchRow]:
    rel = str(main_path.relative_to(RAMA_ROOT))
    bin_path = tmp_dir / f"bench_{pkg}"
    rows_by_name: dict[str, CpuBenchRow] = {}
    try:
        rc, out, err = run_cmd([str(STAGE1_BIN), "build", "-O2", rel, "-o", str(bin_path)])
        if rc != 0:
            print(f"  [SKIP] {pkg}: build failed: {(err or out).strip()}")
            return []

        for req_threads in (1, 16):
            rc, out, err = run_cmd([str(bin_path), "--bench", "--threads", str(req_threads)])
            if rc != 0:
                print(f"  [WARN] {pkg} ({req_threads}T): exited {rc}: {(err or out).strip()}")
                continue
            for item in parse_bench_lines(out):
                name = item["name"]
                row = rows_by_name.get(name)
                if row is None:
                    base = baselines.get(name, {})
                    row = CpuBenchRow(
                        name=name,
                        pkg=pkg,
                        unit=item["unit"],
                        goose_t1=base.get("goose_t1") if isinstance(base.get("goose_t1"), float) else None,
                        goose_mt=base.get("goose_mt") if isinstance(base.get("goose_mt"), float) else None,
                        c11_t1=base.get("c11_t1") if isinstance(base.get("c11_t1"), float) else None,
                        c11_mt=base.get("c11_mt") if isinstance(base.get("c11_mt"), float) else None,
                    )
                    rows_by_name[name] = row
                rate = safe_float(item["rate"])
                ms = safe_float(item["ms"])
                if req_threads == 1:
                    row.t1_rate = rate
                    row.t1_ms = ms
                else:
                    row.mt_rate = rate
                    row.mt_ms = ms
                    if item["threads"].isdigit():
                        row.mt_threads = int(item["threads"])
                if item["diag"]:
                    row.diag = item["diag"]
    finally:
        if bin_path.exists():
            try:
                bin_path.unlink()
            except OSError:
                pass

    return list(rows_by_name.values())


def run_gpu_suite() -> tuple[list[GpuBenchRow], bool]:
    if not LIBCUDA_PATH.exists():
        print(f"Skipping GPU suite: {LIBCUDA_PATH} not found.")
        return [], True

    rama_files = sorted(SUITE_DIR.glob("*.rama"))
    if rama_files:
        rc, out, err = run_cmd([str(STAGE0_BIN), "fmt", "--check"] + [str(p) for p in rama_files])
        if rc != 0:
            print(f"  [FAIL] GPU suite formatting check failed: {(err or out).strip()}")
            return [], False

    driver_src = SUITE_DIR / "rama_gpu_f32_bench.rama"
    if not driver_src.is_file():
        print(f"Skipping GPU suite: missing {driver_src}")
        return [], False

    rows: list[GpuBenchRow] = []
    all_ok = True
    with tempfile.TemporaryDirectory(prefix="rama_gpu_", dir=str(TMP_BASE)) as td:
        tmp_dir = Path(td)
        driver_bin = tmp_dir / "rama_gpu_f32_bench"
        rc, out, err = run_cmd([str(STAGE1_BIN), "build", "-O2", str(driver_src), "-o", str(driver_bin)])
        if rc != 0:
            print(f"  [FAIL] GPU driver build failed: {(err or out).strip()}")
            return [], False

        compiled: list[tuple[tuple, Path, bool, bool, int | None, int | None]] = []
        for spec in GPU_KERNELS:
            label, fname = spec[0], spec[1]
            k_src = SUITE_DIR / fname
            if not k_src.is_file():
                print(f"  [SKIP] missing GPU kernel {fname}")
                all_ok = False
                continue
            p0 = tmp_dir / f"{label}_s0.ptx"
            p1 = tmp_dir / f"{label}_s1.ptx"
            rc0, _, err0 = run_cmd([str(STAGE0_BIN), "build", "--target", "ptx-f32-sm120", str(k_src), "-o", str(p0)])
            rc1, _, err1 = run_cmd([str(STAGE1_BIN), "build", "--target", "ptx-f32-sm120", str(k_src), "-o", str(p1)])
            if rc0 != 0 or rc1 != 0:
                print(f"  [FAIL] {label} PTX compile: s0={err0.strip()} s1={err1.strip()}")
                all_ok = False
                continue
            ptx_match = p0.read_bytes() == p1.read_bytes()
            if not ptx_match:
                print(f"  [FAIL] {label}: stage0 PTX != stage1 PTX")
                all_ok = False

            ptxas_ok = True
            regs: int | None = None
            spills: int | None = None
            if PTXAS_PATH.is_file():
                cubin = tmp_dir / f"{label}.cubin"
                rcp, outp, errp = run_cmd([str(PTXAS_PATH), "-arch=sm_120", "-v", str(p1), "-o", str(cubin)])
                ptxas_ok = rcp == 0
                combined = outp + "\n" + errp
                rm = PTXAS_REGS_RE.search(combined)
                sm = PTXAS_SPILL_RE.search(combined)
                if rm:
                    regs = int(rm.group(1))
                if sm:
                    spills = int(sm.group(1)) + int(sm.group(2))
                if not ptxas_ok:
                    print(f"  [FAIL] {label} ptxas: {errp.strip()}")
                    all_ok = False
            compiled.append((spec, p1, ptx_match, ptxas_ok, regs, spills))

        # Untimed wake-up launch so GPU leaves idle P8 clocks before timing the first kernel.
        if compiled:
            run_cmd([str(driver_bin), str(compiled[0][1]), "warmup"])

        for spec, ptx_path, ptx_match, ptxas_ok, regs, spills in compiled:
            label, _, desc, mult, eff_unit, cpu_ref, cpu_scale = spec
            rc, out, err = run_cmd([str(driver_bin), str(ptx_path), label])
            if rc != 0:
                print(f"  [FAIL] {label} GPU run: {(err or out).strip()}")
                all_ok = False
                continue
            matched = None
            for line in out.splitlines():
                if line.startswith("GPU_BENCH|"):
                    matched = line.strip().split("|")
                    break
            if not matched or len(matched) < 7:
                print(f"  [FAIL] {label}: missing GPU_BENCH line in {out!r}")
                all_ok = False
                continue
            ms = safe_float(matched[3]) or 0.0
            gb_s = safe_float(matched[4]) or 0.0
            ge_s = safe_float(matched[5]) or 0.0
            row = GpuBenchRow(
                label=matched[1],
                desc=desc,
                device=matched[2],
                ms=ms,
                gb_s=gb_s,
                g_elems_s=ge_s,
                eff_rate=ge_s * mult,
                eff_unit=eff_unit,
                checksum=matched[6],
                ptx_match=ptx_match,
                ptxas_ok=ptxas_ok,
                regs=regs,
                spill_bytes=spills,
                cpu_ref_bench=cpu_ref,
                cpu_ref_scale=cpu_scale,
            )
            rows.append(row)
            reg_s = f"{regs}r/{spills}B" if regs is not None and spills is not None else "n/a"
            print(
                f"  [GPU]  {row.label:<14s} {row.ms:6.3f} ms | {row.gb_s:6.1f} GB/s | "
                f"{row.eff_rate:7.2f} {row.eff_unit:<18s} | ptxas={reg_s} | chk={row.checksum}"
            )
    return rows, all_ok


def fmt_num(val: float | None, dec: int = 2) -> str:
    return f"{val:.{dec}f}" if val is not None else "—"


def fmt_ratio(num: float | None, den: float | None) -> str:
    if num is None or den is None or den <= 0.0:
        return "—"
    return f"{num / den:.2f}x"


def geo_mean(vals: list[float]) -> float | None:
    pos = [v for v in vals if v > 0.0]
    if not pos:
        return None
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def write_results_csv(path: Path, cpu_rows: list[CpuBenchRow], gpu_rows: list[GpuBenchRow]) -> None:
    fieldnames = [
        "kind",
        "name",
        "pkg",
        "unit",
        "rama_t1",
        "rama_mt",
        "rama_mt_threads",
        "scaling",
        "t1_ms",
        "mt_ms",
        "goose_t1",
        "goose_mt",
        "c11_t1",
        "c11_mt",
        "vs_goose_mt",
        "vs_c11_mt",
        "gpu_dev",
        "gpu_gb_s",
        "gpu_g_elems_s",
        "gpu_checksum",
        "diag",
    ]
    with open(path, "w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        for r in cpu_rows:
            scaling = (r.mt_rate / r.t1_rate) if (r.mt_rate and r.t1_rate and r.t1_rate > 0) else None
            vs_g = (r.mt_rate / r.goose_mt) if (r.mt_rate and r.goose_mt and r.goose_mt > 0) else None
            vs_c = (r.mt_rate / r.c11_mt) if (r.mt_rate and r.c11_mt and r.c11_mt > 0) else None
            writer.writerow(
                {
                    "kind": "cpu",
                    "name": r.name,
                    "pkg": r.pkg,
                    "unit": r.unit,
                    "rama_t1": f"{r.t1_rate:.3f}" if r.t1_rate is not None else "",
                    "rama_mt": f"{r.mt_rate:.3f}" if r.mt_rate is not None else "",
                    "rama_mt_threads": r.mt_threads,
                    "scaling": f"{scaling:.2f}" if scaling is not None else "",
                    "t1_ms": f"{r.t1_ms:.3f}" if r.t1_ms is not None else "",
                    "mt_ms": f"{r.mt_ms:.3f}" if r.mt_ms is not None else "",
                    "goose_t1": f"{r.goose_t1:.3f}" if r.goose_t1 is not None else "",
                    "goose_mt": f"{r.goose_mt:.3f}" if r.goose_mt is not None else "",
                    "c11_t1": f"{r.c11_t1:.3f}" if r.c11_t1 is not None else "",
                    "c11_mt": f"{r.c11_mt:.3f}" if r.c11_mt is not None else "",
                    "vs_goose_mt": f"{vs_g:.3f}" if vs_g is not None else "",
                    "vs_c11_mt": f"{vs_c:.3f}" if vs_c is not None else "",
                    "gpu_dev": "",
                    "gpu_gb_s": "",
                    "gpu_g_elems_s": "",
                    "gpu_checksum": "",
                    "diag": r.diag,
                }
            )
        for g in gpu_rows:
            writer.writerow(
                {
                    "kind": "gpu",
                    "name": g.label,
                    "pkg": "goose_antt_suite",
                    "unit": g.eff_unit,
                    "rama_t1": "",
                    "rama_mt": f"{g.eff_rate:.3f}",
                    "rama_mt_threads": "",
                    "scaling": "",
                    "t1_ms": "",
                    "mt_ms": f"{g.ms:.3f}",
                    "goose_t1": "",
                    "goose_mt": "",
                    "c11_t1": "",
                    "c11_mt": "",
                    "vs_goose_mt": "",
                    "vs_c11_mt": "",
                    "gpu_dev": g.device,
                    "gpu_gb_s": f"{g.gb_s:.1f}",
                    "gpu_g_elems_s": f"{g.g_elems_s:.2f}",
                    "gpu_checksum": g.checksum,
                    "diag": f"ptx_match={g.ptx_match},regs={g.regs},spills={g.spill_bytes}",
                }
            )


def write_report_md(
    path: Path,
    verify_results: list[VerifyResult],
    cpu_rows: list[CpuBenchRow],
    gpu_rows: list[GpuBenchRow],
    baselines: dict[str, dict[str, float | int | str | None]],
) -> None:
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    cpu_model = detect_cpu_model()
    gpu_model = gpu_rows[0].device if gpu_rows else "not run"

    n_verified = sum(1 for r in verify_results if r.ok)
    total_pkgs = len(verify_results)
    total_proofs = sum(r.proofs for r in verify_results if r.ok)
    total_killed = sum(r.mutants_killed for r in verify_results if r.ok)
    total_mutants = sum(r.mutants_total for r in verify_results if r.ok)

    vs_goose_mt = [
        r.mt_rate / r.goose_mt
        for r in cpu_rows
        if r.mt_rate and r.goose_mt and r.goose_mt > 0
    ]
    vs_c11_mt = [
        r.mt_rate / r.c11_mt
        for r in cpu_rows
        if r.mt_rate and r.c11_mt and r.c11_mt > 0
    ]
    scalings = [
        r.mt_rate / r.t1_rate
        for r in cpu_rows
        if r.mt_rate and r.t1_rate and r.t1_rate > 0
    ]

    lines: list[str] = [
        "# Rama verified scientific suite benchmark report",
        "",
        f"Generated {now} on {cpu_model} (GPU: {gpu_model}).",
        "",
        "## Summary",
        "",
    ]
    if verify_results:
        lines.append(
            f"- Verified packages: {n_verified} of {total_pkgs} "
            f"({total_proofs} zero-axiom proofs, 0 axioms, 0 holes, "
            f"{total_killed}/{total_mutants} mutants killed, 0 lint warnings)."
        )
    else:
        lines.append("- Verification stage was skipped (`--skip-verify`).")
    lines.append(f"- CPU workloads benchmarked: {len(cpu_rows)} (1T and 16T, `-O2`).")
    gm_scale = geo_mean(scalings)
    if gm_scale is not None:
        lines.append(f"- Geometric mean 1T-to-MT scaling across CPU workloads: {gm_scale:.2f}x.")
    gm_g = geo_mean(vs_goose_mt)
    gm_c = geo_mean(vs_c11_mt)
    if gm_g is not None or gm_c is not None:
        parts = []
        if gm_g is not None:
            parts.append(f"{gm_g:.2f}x vs Goose ({len(vs_goose_mt)} matched)")
        if gm_c is not None:
            parts.append(f"{gm_c:.2f}x vs C11 ({len(vs_c11_mt)} matched)")
        lines.append(f"- Geometric mean MT ratio: {', '.join(parts)}.")
    if gpu_rows:
        peak_bw = max(g.gb_s for g in gpu_rows)
        lines.append(
            f"- Blackwell `ptx-f32-sm120` GPU kernels: {len(gpu_rows)} run on {gpu_model}, "
            f"peak measured memory bandwidth {peak_bw:.1f} GB/s."
        )

    if cpu_rows:
        lines.extend(
            [
                "",
                "## CPU benchmark results (1T and 16T vs Goose and C11)",
                "",
                "| Benchmark | Unit | Rama 1T | Rama MT | Scale | Goose 1T | Goose MT | C11 1T | C11 MT | Rama/Goose MT | Rama/C11 MT |",
                "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for r in cpu_rows:
            lines.append(
                f"| `{r.name}` | {r.unit} | {fmt_num(r.t1_rate, 3)} | {fmt_num(r.mt_rate, 3)} | "
                f"{fmt_ratio(r.mt_rate, r.t1_rate)} | {fmt_num(r.goose_t1, 3)} | {fmt_num(r.goose_mt, 3)} | "
                f"{fmt_num(r.c11_t1, 3)} | {fmt_num(r.c11_mt, 3)} | "
                f"{fmt_ratio(r.mt_rate, r.goose_mt)} | {fmt_ratio(r.mt_rate, r.c11_mt)} |"
            )

    if gpu_rows:
        lines.extend(
            [
                "",
                f"## Blackwell `ptx-f32-sm120` GPU results ({gpu_model}, 16.78M elements)",
                "",
                "| Kernel | Workload | Latency (ms) | Bandwidth (GB/s) | Throughput | ptxas (regs/spills) | vs Goose MT | Checksum |",
                "|---|---|---:|---:|---:|---|---:|---:|",
            ]
        )
        for g in gpu_rows:
            ptx_info = (
                f"{g.regs} regs, {g.spill_bytes}B spill"
                if g.regs is not None and g.spill_bytes is not None
                else "n/a"
            )
            vs_cpu = "—"
            if g.cpu_ref_bench and g.cpu_ref_bench in baselines:
                gm = baselines[g.cpu_ref_bench].get("goose_mt")
                if isinstance(gm, float) and gm > 0:
                    vs_cpu = f"{g.eff_rate / (gm * g.cpu_ref_scale):.1f}x"
            lines.append(
                f"| `{g.label}` | {g.desc} | {g.ms:.3f} | {g.gb_s:.1f} | "
                f"{g.eff_rate:.2f} {g.eff_unit} | {ptx_info} | {vs_cpu} | `{g.checksum}` |"
            )

    if verify_results:
        lines.extend(
            [
                "",
                "## Verification details",
                "",
                "| Package | Status | Zero-axiom proofs | Spec fuzz mutants |",
                "|---|---|---:|---:|",
            ]
        )
        for v in verify_results:
            st = "PASS" if v.ok else f"FAIL ({v.error})"
            mut = f"{v.mutants_killed}/{v.mutants_total}" if v.ok else "—"
            lines.append(f"| `{v.pkg}` | {st} | {v.proofs} | {mut} |")

    lines.append("")
    path.write_text("\n".join(lines), encoding="utf-8")


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Verify and benchmark the Rama verified scientific suite and Blackwell f32 GPU kernels."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--verify-only",
        action="store_true",
        help="Verify all packages under examples/verified/*/main.rama and exit.",
    )
    mode.add_argument(
        "--bench",
        action="store_true",
        help="Run verification (unless --skip-verify), 1T/16T CPU benchmarks, and GPU benchmarks.",
    )
    mode.add_argument(
        "--gpu-only",
        action="store_true",
        help="Compile, check stage0==stage1 PTX parity + ptxas, and run all 5 Blackwell GPU kernels.",
    )
    parser.add_argument(
        "--skip-verify",
        action="store_true",
        help="Skip verification gates when running --bench.",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=4,
        help="Parallel worker threads for --verify-only (default: 4).",
    )
    parser.add_argument(
        "--baselines",
        type=Path,
        default=DEFAULT_BASELINES,
        help=f"Goose/C11 baseline CSV path (default: {DEFAULT_BASELINES}).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv if argv is not None else sys.argv[1:])

    if args.gpu_only:
        _, gpu_ok = run_gpu_suite()
        return 0 if gpu_ok else 1

    packages = discover_packages()
    run_bench = args.bench
    do_verify = args.verify_only or (not run_bench) or (run_bench and not args.skip_verify)

    verify_results: list[VerifyResult] = []
    if do_verify:
        print(f"Verifying {len(packages)} packages with {args.workers} workers...")
        verify_results, ok = run_verify_all(packages, workers=args.workers)
        if not ok and not run_bench:
            return 1
        if not ok:
            print("Verification failed; aborting benchmark run.", file=sys.stderr)
            return 1

    if not run_bench:
        return 0

    baselines = load_goose_c11_baselines(args.baselines)
    cpu_rows: list[CpuBenchRow] = []
    print(f"Benchmarking {len(packages)} packages sequentially at 1T and 16T (-O2)...")
    with tempfile.TemporaryDirectory(prefix="rama_bench_", dir=str(TMP_BASE)) as td:
        tmp_dir = Path(td)
        for pkg, main_path in packages:
            pkg_rows = bench_package(pkg, main_path, tmp_dir, baselines)
            for row in pkg_rows:
                cpu_rows.append(row)
                print(
                    f"  [CPU]  {row.name:<22s} 1T={fmt_num(row.t1_rate, 3):>9s}  "
                    f"{row.mt_threads}T={fmt_num(row.mt_rate, 3):>9s} {row.unit}"
                )

    print("Running Blackwell ptx-f32-sm120 GPU suite...")
    gpu_rows, gpu_ok = run_gpu_suite()

    csv_out = SUITE_DIR / "results.csv"
    md_out = SUITE_DIR / "REPORT.md"
    write_results_csv(csv_out, cpu_rows, gpu_rows)
    write_report_md(md_out, verify_results, cpu_rows, gpu_rows, baselines)
    print(f"Wrote {csv_out.relative_to(RAMA_ROOT)} and {md_out.relative_to(RAMA_ROOT)}.")
    return 0 if gpu_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
