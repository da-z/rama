#!/usr/bin/env python3
"""JSON in Rama, Rust (serde_json), and JavaScript (Node): python3 benchmarks/json_suite/run.py

Prints the best speed of five rounds in MB/s, and the most memory of the whole run."""
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
HOME = os.path.dirname(os.path.dirname(HERE))


def build(cmd, **more):
    r = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=600, **more)
    if r.returncode != 0: sys.exit(r.stdout + r.stderr)


def measure(name, cmd):
    with tempfile.TemporaryFile("w+") as out:
        p = subprocess.Popen(cmd, stdout=out, stdin=subprocess.DEVNULL)
        _, status, used = os.wait4(p.pid, 0)
        p.returncode = status
        out.seek(0)
        size, write, read, parse = out.read().split()
    print(f"{name:20} {write:>10} {read:>14} {parse:>14} {used.ru_maxrss // 1024:>8} MB   {int(size) // 1000000} MB of text")


with tempfile.TemporaryDirectory() as tmp:
    print(f"{'MB/s':20} {'write':>10} {'read records':>14} {'read any data':>14} {'memory':>11}")
    exe = os.path.join(tmp, "huts")
    build([os.path.join(HOME, "stage1", "rama"), "build", "-O2", os.path.join(HERE, "huts.rama"), "-o", exe], env=dict(os.environ, RAMA_HOME=HOME))
    measure("Rama", [exe])
    if shutil.which("cargo"):
        build(["cargo", "build", "--release", "--quiet", "--target-dir", tmp, "--manifest-path", os.path.join(HERE, "serde", "Cargo.toml")])
        measure("Rust, serde_json", [os.path.join(tmp, "release", "huts")])
    if shutil.which("node"): measure("JavaScript, Node", ["node", os.path.join(HERE, "huts.mjs")])
