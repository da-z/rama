"""Random programs that calculate with fractions: both levels of the optimizer must print the same.

    python3 -B -I tests/fuzz_floats.py stage1/rama [COUNT] [FIRST_SEED]

`-O2` keeps fractions in `xmm8` to `xmm15` across calls, so the programs call each other, `@simd fn`, and C in the middle of
calculations, in loops, and with more variables than registers."""

import os
import random
import subprocess
import sys
import tempfile

RAMA_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

HEAD = """extern "libm.so.6" { fn erfc(x: f64) -> f64 }
struct P { x: f64, y: f64, n: i64, next: f64 }
trusted fn of_c(x: f64) -> f64 = erfc(x)
@simd fn of_simd(v: Vec<f32>, n: i64) -> f64 {
MANY
}
fn show(x: f64) -> str = f"{f64_bits(x)}"
"""
MANY = [f"    mut w{i} = f32x16.splat({i}.5)" for i in range(28)] + ["    for i in 0..n {"] + [f"        w{i} = w{i} + w{(i + 1) % 28}" for i in range(28)] + \
    ["    }", "    return (" + " + ".join(f"w{i}" for i in range(28)) + ").sum()"]
HEAD = HEAD.replace("MANY", "\n".join(MANY)) # more vectors than `xmm0` to `xmm7` and `zmm16` to `zmm31`


class Maker:
    def __init__(self, seed, has_c):
        self.r, self.has_c, self.fns = random.Random(seed), has_c, []

    def number(self):
        return self.r.choice(["0.0", "1.0", "-0.0", "0.1", "-2.5", "1.0e300", "3.25", "1.0e-300", "7.0", "-0.3"])

    def value(self, d, names, ints):
        r = self.r
        if d <= 0 or r.random() < 0.15:
            k = r.randrange(8)
            if k < 5 and names: return r.choice(names)
            if k == 5: return f"p.{r.choice(['x', 'y', 'next'])}"
            if k == 6: return f"to_f64({r.choice(ints)})"
            return self.number()
        k = r.randrange(16)
        if k < 9: return f"({self.value(d - 1, names, ints)} {r.choice('+-*/')} {self.value(d - 1, names, ints)})"
        if k == 9: return f"(-{self.value(0, names, ints)})"
        if k == 10: return f"sqrt({self.value(d - 1, names, ints)})"
        if k == 11: return f"v[{r.choice(ints)} & 7]"
        if k == 12 and self.fns: return f"{r.choice(self.fns)}({self.value(d - 1, names, ints)}, p, v, {r.choice(ints)})"
        if k == 13: return r.choice([f"of_c({self.value(d - 1, names, ints)})" if self.has_c else "0.5", "of_simd(small, 3)"]) if self.has_c and r.random() < 0.5 else f"(if {self.test(names, ints)} {{ {self.value(d - 1, names, ints)} }} else {{ {self.value(d - 1, names, ints)} }})"
        if k == 14: return f"bits_to_f64(f64_bits({self.value(0, names, ints)}))"
        return f"abs_of({self.value(d - 1, names, ints)})"

    def test(self, names, ints):
        r = self.r
        t = f"{self.value(1, names, ints)} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {self.value(1, names, ints)}"
        return f"!({t})" if r.random() < 0.2 else f"{t} {r.choice(['&&', '||'])} {r.choice(ints)} > 1" if r.random() < 0.2 else t

    def body(self, names, ints, muts, depth, pad):
        r, out, own = self.r, [], list(names)
        for _ in range(r.randint(2, 6)):
            k = r.randrange(11)
            if k < 4:
                n = f"f{r.randrange(40)}" if r.random() < 0.9 or not own else r.choice(own)
                if n in muts: continue
                out.append(f"{pad}let {n} = {self.value(3, own, ints)}")
                own.append(n)
            elif k < 7 and muts: out.append(f"{pad}{r.choice(muts)} {r.choice(['=', '+=', '-='])} {self.value(3, own, ints)}")
            elif k == 7: out.append(f"{pad}p.{r.choice(['x', 'y', 'next'])} {r.choice(['=', '+=', '-='])} {self.value(2, own, ints)}")
            elif k == 8: out.append(f"{pad}v[{r.choice(ints)} & 7] = {self.value(2, own, ints)}")
            elif k == 9 and depth > 0: out += [f"{pad}if {self.test(own, ints)} {{", *self.body(own, ints, muts, depth - 1, pad + "    "), f"{pad}}}"]
            elif k == 10 and depth > 0:
                i = f"i{depth}{r.randrange(9)}"
                out += [f"{pad}for {i} in 0..{r.randint(1, 5)} {{", *self.body(own, ints + [i], muts, depth - 1, pad + "    "), f"{pad}}}"]
        return out or [f"{pad}let _ = 0"]

    def program(self):
        r = self.r
        parts = [HEAD if self.has_c else HEAD[HEAD.index("struct P"):HEAD.index("trusted fn")] + HEAD[HEAD.index("fn show"):], "fn abs_of(x: f64) -> f64 { if x < 0.0 { return -x }; return x }"]
        for n in range(r.randint(1, 5)):
            muts = [f"m{i}" for i in range(r.randint(1, 10))]
            lines = [f"    mut {m} = {self.value(1, ['a'], ['k'])}" for m in muts]
            lines += self.body(["a", *muts], ["k"], muts, 2, "    ")
            small = "    let small = Vec<f32>.zeros(64)\n" if self.has_c else ""
            total = " + ".join(muts)
            parts.append(f"fn g{n}(a: f64, p: P, v: Vec<f64>, k: i64) -> f64 {{\n{small}" + "\n".join(lines) + f"\n    return {total}\n}}")
            self.fns.append(f"g{n}")
        calls = "\n".join(f'    println(show({f}({self.number()}, p, v, {i})))' for i, f in enumerate(self.fns * 2))
        parts.append(f"fn main() {{\n    let p = P {{ x: 1.5, y: -0.25, n: 3, next: 100.0 }}\n    let v = [1.0, 2.0, 0.5, -3.0, 0.0, 8.0, 1.0e10, -0.125]\n{calls}\n"
                     f"    println(show(p.x) + show(p.y) + show(p.next))\n    for x in v {{ println(show(x)) }}\n}}".replace("show(p.x) + show(p.y) + show(p.next)", 'f"{show(p.x)} {show(p.y)} {show(p.next)}"'))
        return "\n".join(parts) + "\n"


def check(rama, count, first, keep=""):
    """Returns how many programs ran, and the texts that gave different results."""
    ran, bad = 0, []
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    go = lambda c, t=60: subprocess.run(c, capture_output=True, text=True, errors="replace", timeout=t, stdin=subprocess.DEVNULL, env=env)
    nan = lambda s: [l if not l.lstrip("-").isdigit() or (int(l) >> 52) & 2047 != 2047 or not int(l) & ((1 << 52) - 1) else "nan" for l in s.split()]
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "p.rama")
        for seed in range(first, first + count):
            text = Maker(seed, seed % 3 == 0).program()
            with open(path, "w") as f: f.write(text)
            got = []
            for level in ("-O0", "-O2"):
                b = go([rama, "build", level, "--allow-unformatted", path, "-o", path + ".bin"])
                if b.returncode != 0: bad.append((seed, text, [l for l in b.stderr.splitlines() if "error" in l][:3])); break
                r = go(["timeout", "10", path + ".bin"])
                got.append((r.returncode, nan(r.stdout), r.stderr))
            if len(got) < 2: continue
            ran += 1
            if got[0] != got[1]: bad.append((seed, text, [(a, b) for a, b in zip(got[0][1], got[1][1]) if a != b][:3] or (got[0][0], got[1][0], got[1][2][-200:])))
    return ran, bad


if __name__ == "__main__":
    ran, bad = check(os.path.abspath(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 200, int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    for seed, _, why in bad[:12]: print(seed, why)
    print(f"{ran} ran, {len(bad)} bad")
    sys.exit(1 if bad else 0)
