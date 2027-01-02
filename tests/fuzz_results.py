"""Random programs around results with several parts, such as `(i64, str)` and `i64 | str | Missing`.

Each program is written twice, in Rama and in Python, and both must print the same.
Usage: fuzz_results.py RAMA [N] [FIRST_SEED]"""
import os, random, subprocess, sys, tempfile

RAMA_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HEAD_RAMA = """struct Missing
struct Bad { code: i64 }

impl Error for Bad { fn message(self) -> str = f"bad {self.code}" }

// Shows how often and in which order things happen
fn say(x: i64) -> i64 { println(f"say {x}"); return x }

fn grow(mut list: Vec<i64>) -> i64 { list.push(1); return list.len() }

// The compiler forgets which type it is.
fn any(x: i64 | str | Missing) -> i64 | str | Missing = x

"""
HEAD_PY = """import sys
sys.setrecursionlimit(5000)
class Missing: pass
class Bad(Exception):
    def __init__(self, code): self.code = code
def is_a(v, t): return type(v) is t
def any(x): return x
def say(x): out.append(f"say {x}"); return x
def grow(list): list.append(1); return len(list)
out = []
"""
INT, ONE, PAIR, TRIO, TRY = "i64", "i64 | str | Missing", "(i64, str)", "(i64, i64 | str | Missing, i64)", "i64 | Bad"


def is_plain(text): return text == "Missing" or text[0] in "f(0123456789" and not text.startswith("f1")


class Maker:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.fns = []  # (name, type of the result)

    def name(self, start="v"):
        self.n += 1
        return f"{start}{self.n}"

    def int(self, scope, depth=2):
        """A whole number, in Rama and in Python"""
        r = self.r
        names = [v for v, t, _ in scope if t == INT]
        k = r.randrange(9)
        if depth == 0 or k < 2: return (str(r.randrange(9)),) * 2
        if k < 4 and names: return (r.choice(names),) * 2
        if k == 4 and self.fns:
            call = self.call(scope, PAIR, depth - 1)
            if call: v = self.name(); return f"{{ let ({v}, _b) = {call[0]}; {v} }}", f"({call[1]})[0]"
        if k == 7: a = self.int(scope, depth - 1); return f"say({a[0]})", f"say({a[1]})"
        a, b = self.int(scope, depth - 1), self.int(scope, depth - 1)
        if k == 8: op, n = r.choice(["<", "==", ">=", "!=", ">", "<="]), r.randrange(9); return f"(if {a[0]} {op} {n} {{ {b[0]} }} else {{ {n} }})", f"({b[1]} if {a[1]} {op} {n} else {n})"
        op = r.choice(["+", "-", "*", "&", "|", "^"])
        return f"({a[0]} {op} {b[0]})", f"({a[1]} {op} {b[1]})"

    def text(self, scope):
        a = self.int(scope, 0)
        return f'f"t{{{a[0]}}}"', f'f"t{{{a[1]}}}"'

    def call(self, scope, ty, depth):
        fns = [f for f, t in self.fns if t == ty]
        if not fns: return None
        f, a, b = self.r.choice(fns), self.int(scope, depth), self.int(scope, depth)
        return f"{f}({a[0]}, {b[0]})", f"{f}({a[1]}, {b[1]})"

    def value(self, scope, ty, depth=2):
        r = self.r
        if ty == INT: return self.int(scope, depth)
        names = [v for v, t, _ in scope if t == ty]
        k = r.randrange(6)
        if k == 0 and names: return (r.choice(names),) * 2
        if k in (1, 2) and depth > 0:
            call = self.call(scope, ty, depth - 1)
            if call: return call
        if k == 3 and depth > 0:
            c, v = self.cond(scope)
            inner = [x for x in scope if x[0] != v]  # `v` has fewer types in the branches
            a, b = self.value(inner, ty, depth - 1), self.value(inner, ty, depth - 1)
            return f"if {c[0]} {{ {a[0]} }} else {{ {b[0]} }}", f"({a[1]} if {c[1]} else {b[1]})"
        if ty == PAIR:
            a, b = self.int(scope, depth), self.text(scope)
            return f"({a[0]}, {b[0]})", f"({a[1]}, {b[1]})"
        if ty == TRIO:
            a, b, c = self.int(scope, depth), self.any(scope), self.int(scope, depth)
            return f"({a[0]}, {b[0]}, {c[0]})", f"({a[1]}, {b[1]}, {c[1]})"
        k = r.randrange(3)
        if k == 0: return self.int(scope, depth)
        if ty == TRY: a = self.int(scope, 0); return f"Bad {{ code: {a[0]} }}", f"Bad({a[1]})"
        return self.text(scope) if k == 1 else ("Missing", "Missing()")

    def any(self, scope):
        a = self.value(scope, ONE, 0)
        return f"any({a[0]})", f"any({a[1]})"

    def cond(self, scope):
        """A condition, and the variable whose type it asks for"""
        ones = [v for v, t, _ in scope if t == ONE]
        if ones and self.r.randrange(2):
            v, t = self.r.choice(ones), self.r.choice(["i64", "str", "Missing"])
            return (f"{v} is_a {t}", f"is_a({v}, {dict(i64='int', str='str').get(t, t)})"), v
        a, b = self.int(scope, 1), self.int(scope, 1)
        op = self.r.choice(["<", "==", ">="])
        return (f"{a[0]} {op} {b[0]}", f"{a[1]} {op} {b[1]}"), ""

    def block(self, scope, ty, depth, size):
        """Statements; each is (lines in Rama, lines in Python)"""
        scope, rama, py = list(scope), [], []
        for _ in range(size):
            k = self.r.randrange(13)
            t = self.r.choice([INT, ONE, ONE, PAIR, TRIO])
            if k < 3:
                v, m = self.name(), self.r.randrange(2)
                e = self.any(scope) if t == ONE and m and self.r.randrange(2) else self.value(scope, t)
                if t == ONE and (m or is_plain(e[0])) and not e[0].startswith("any"): e = f"any({e[0]})", f"any({e[1]})"
                rama.append(f"{'mut' if m else 'let'} {v}: {t} = {e[0]}"); py.append(f"{v} = {e[1]}")
                scope.append((v, t, m))
            elif k == 3:
                able = [x for x in scope if x[2]]
                if not able: continue
                v, t, _ = self.r.choice(able)
                e = self.any(scope) if t == ONE else self.value(scope, t)
                rama.append(f"{v} = {e[0]}"); py.append(f"{v} = {e[1]}")
            elif k == 4 and depth > 0:
                c, v = self.cond(scope)
                if v:
                    w = self.name()
                    rama.append(f"let {w} = {v}"); py.append(f"{w} = {v}")
                    c = tuple(x.replace(v, w, 1) for x in c)
                a, b = self.block(scope, ty, depth - 1, 2), self.block(scope, ty, depth - 1, 1)
                rama += [f"if {c[0]} {{"] + a[0] + ["} else {"] + b[0] + ["}"]
                py += [f"if {c[1]}:"] + ["    " + x for x in a[1] + ["pass"]] + ["else:"] + ["    " + x for x in b[1] + ["pass"]]
            elif k == 5 and depth > 0:
                i, a = self.name("i"), self.block(scope, ty, depth - 1, 3)
                rama += [f"for {i} in 0..3 {{", f'println(f"{{{i}}}")'] + a[0] + ["}"]
                py += [f"for {i} in range(3):", f"    out.append(str({i}))"] + ["    " + x for x in a[1]]
            elif k == 6:
                ones = [v for v, t, _ in scope if t == ONE]
                if not ones: continue
                v = self.r.choice(ones)
                rama.append(f'println(match {v} {{ i64 as x => f"n {{x}}", str as s => s, Missing => "-" }})')
                py.append(f"out.append(f'n {{{v}}}' if is_a({v}, int) else {v} if is_a({v}, str) else '-')")
            elif k in (7, 8):
                t = self.r.choice([PAIR, TRIO])
                e, names = self.value(scope, t), [self.name() for _ in range(2 if t == PAIR else 3)]
                rama.append(f"let ({', '.join(names)}) = {e[0]}"); py.append(f"{', '.join(names)} = {e[1]}")
                if t == PAIR: rama.append(f'println(f"{{{names[0]}}} {{{names[1]}}}")'); py.append(f"out.append(f'{{{names[0]}}} {{{names[1]}}}')")
                else: scope += [(names[0], INT, 0), (names[1], ONE, 0), (names[2], INT, 0)]
            elif k == 11:
                v, (c, _w), a = self.name("b"), self.cond(scope), self.int(scope, 0)
                rama.append(f"let {v} = {c[0]}"); py.append(f"{v} = {c[1]}")
                rama.append(f"if {v} {{ println(\"yes {a[0]}\") }}"); py.append(f"if {v}: out.append('yes {a[0]}')")
            elif k == 12:
                # A list, changed and read in a loop with an end in the middle
                w, i, a, b = self.name(), self.name("i"), self.int(scope, 1), self.int(scope, 0)
                rama += [f"mut {w} = [{b[0]}]", f"mut {i} = 0", "loop {", f"{i} += 1", f"if {i} == 4 {{ break }}", f"if {i} == 2 {{ continue }}", f"{w}.push({a[0]})", f"{w}[0] = {w}[0] + {i}", "}", f'println(f"{{{w}[0]}} {{{w}.len()}}")']
                py += [f"{w} = [{b[1]}]", f"{i} = 0", "while True:", f"    {i} += 1", f"    if {i} == 4: break", f"    if {i} == 2: continue", f"    {w}.append({a[1]})", f"    {w}[0] = {w}[0] + {i}", f"out.append(f'{{{w}[0]}} {{len({w})}}')"]
            elif k == 9 and ty == TRY:
                call = self.call(scope, TRY, 1)
                if not call: continue
                v = self.name()
                rama.append(f"let {v} = {call[0]}?"); py += [f"{v} = {call[1]}", f"if is_a({v}, Bad): return {v}"]
                scope.append((v, INT, 0))
            elif k == 10:
                # Values are found from left to right.
                x, w, a = self.name(), self.name(), self.int(scope, 0)
                rama.append(f"mut {w} = [{a[0]}]"); py.append(f"{w} = [{a[1]}]")
                parts = [("grow(mut L)", "grow(L)"), ("L.len()", "len(L)"), ("L.len() + grow(mut L)", "len(L) + grow(L)"), a]
                row = [[y.replace("L", w) for y in self.r.choice(parts)] for _ in range(3)]
                rama.append(f"let {x}: (i64, i64, i64) = ({', '.join(y[0] for y in row)})")
                py.append(f"{x} = ({', '.join(y[1] for y in row)})")
                rama.append(f"let ({x}a, {x}b, {x}c) = {x}"); py.append(f"{x}a, {x}b, {x}c = {x}")
                scope += [(x + "a", INT, 0), (x + "b", INT, 0), (x + "c", INT, 0)]
        if depth < 2 and self.r.randrange(3) == 0 and ty:
            e = self.value(scope, ty)
            rama.append(f"return {e[0]}"); py.append(f"return {e[1]}")
        return rama, py

    def program(self):
        rama, py = [HEAD_RAMA], [HEAD_PY]
        for _ in range(self.r.randrange(3, 7)):
            ty, f = self.r.choice([ONE, PAIR, TRIO, TRY]), self.name("f")
            scope = [("a", INT, 0), ("b", INT, 0)]
            r, p = self.block(scope, ty, 2, 5)
            e = self.value(scope, ty)
            rama += [f"fn {f}(a: i64, b: i64) -> {ty} {{"] + r + [f"return {e[0]}", "}", ""]
            py += [f"def {f}(a, b):"] + ["    " + x for x in p + [f"return {e[1]}"]]
            self.fns.append((f, ty))
        rama.append("fn main() {"); py.append("def main():")
        for f, ty in self.fns:
            for a in range(3):
                v = self.name()
                rama.append(f"let {v} = {f}({a}, {3 - a})"); py.append(f"    {v} = {f}({a}, {3 - a})")
                if ty == PAIR: shown = v
                if ty in (PAIR, TRIO):
                    rama.append(f"let ({v}a, {v}b{', ' + v + 'c' if ty == TRIO else ''}) = {v}")
                    py.append(f"    {v}a, {v}b{', ' + v + 'c' if ty == TRIO else ''} = {v}")
                    if ty == PAIR: rama.append(f'println(f"{{{v}a}} {{{v}b}}")'); py.append(f"    out.append(f'{{{v}a}} {{{v}b}}')"); continue
                    rama.append(f'println(f"{{{v}a}} {{{v}c}}")'); py.append(f"    out.append(f'{{{v}a}} {{{v}c}}')")
                    v += "b"
                if ty == TRY:
                    rama.append(f'println(match {v} {{ i64 as x => f"n {{x}}", Bad as e => e.message() }})')
                    py.append(f"    out.append(f'bad {{{v}.code}}' if is_a({v}, Bad) else f'n {{{v}}}')")
                else:
                    rama.append(f'println(match {v} {{ i64 as x => f"n {{x}}", str as s => s, Missing => "-" }})')
                    py.append(f"    out.append(f'n {{{v}}}' if is_a({v}, int) else {v} if is_a({v}, str) else '-')")
        rama.append("}"); py.append("main()\n")
        return "\n".join(rama) + "\n", "\n".join(py)


def check(rama, count, first):
    """Runs `count` programs; returns how many compared, and the failures as (seed, program, problem)."""
    ran, bad, env = 0, [], dict(os.environ, RAMA_HOME=RAMA_DIR)
    with tempfile.TemporaryDirectory() as folder:
        path, exe = os.path.join(folder, "case.rama"), os.path.join(folder, "case")
        for seed in range(first, first + count):
            text, model = Maker(seed).program()
            scope = {}
            exec(compile(model, f"model{seed}", "exec"), scope)
            want = "\n".join(scope["out"]) + "\n"
            with open(path, "w") as f: f.write(text)
            for opt in ("-O0", "-O2"):
                r = subprocess.run([rama, "build", opt, "--allow-unformatted", path, "-o", exe], capture_output=True, text=True, timeout=60, env=env, stdin=subprocess.DEVNULL)
                if r.returncode != 0: bad.append((seed, text, f"{opt} does not compile: " + "\n".join(x for x in r.stderr.splitlines() if "warning" not in x)[:600])); break
                try: r = subprocess.run([exe], capture_output=True, text=True, timeout=20, stdin=subprocess.DEVNULL)
                except subprocess.TimeoutExpired: bad.append((seed, text, f"{opt} does not end")); break
                if r.returncode != 0 or r.stdout != want: bad.append((seed, text, f"{opt} ended with {r.returncode}: {r.stdout[:300]!r} instead of {want[:300]!r}")); break
            else: ran += 1
    return ran, bad


if __name__ == "__main__":
    ran, bad = check(os.path.abspath(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 100, int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    for seed, text, problem in bad[:3]: print(f"seed {seed}: {problem}")
    print(f"{ran} programs agree, {len(bad)} do not: {[b[0] for b in bad][:20]}")
    sys.exit(1 if bad else 0)
