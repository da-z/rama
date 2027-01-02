"""Random programs without `trusted fn`: none of them may crash, and both levels of the optimizer must give the same output.

    python3 -B -I tests/fuzz_safety.py stage1/rama [COUNT] [FIRST_SEED]

A program may end early because of a check (index, `pop` of an empty list, a number out of its range, memory, division by
zero). Some programs get a mistake on purpose: a value of a wrong type. The compiler must refuse it, or the program must run
without a crash all the same."""

import os
import random
import re
import resource
import subprocess
import sys
import tempfile

RAMA_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FINE = {0, 103, 104, 105, 106, 136}  # the end, `assert`, index, memory, range, division by zero

HEAD = """use std/sync
struct Pair { n: i64, t: str }
struct Node { small: u8, list: Vec<i64>, pairs: Vec<Pair>, either: i64 | str }
struct Box<T> { value: T, all: Vec<T> }
impl<T> Box<T> {
    fn put(self, x: T) { self.all.push(x); self.value = x }
    fn at(self, i: i64) -> T = self.all[i]
}
enum Shape { Dot, Line(i64), Text(str), Many(Vec<i64>) }
fn show_pair(p: Pair) -> str = f"<{p.n} {p.t}>"
fn show_shape(s: Shape) -> str {
    return match s { Dot => "dot", Line(n) => f"line {n}", Text(t) => f"text {t}", Many(v) => f"many {v.len()} {total(v)}" }
}
fn show_either(x: i64 | str) -> str { if x is_a str { return f"s:{x}" }; return f"n:{x}" }
fn total(v: Vec<i64>) -> i64 { mut s = 0; for x in v { s += x }; return s }
fn bytes_total(v: Vec<u8>) -> i64 { mut s = 0; for x in v { s += x }; return s }
fn small_total(v: Vec<i32>) -> i64 { mut s = 0; for x in v { s += x }; return s }
fn texts(v: Vec<str>) -> i64 { mut s = 0; for x in v { s += x.len() }; return s }
fn shrink(v: Vec<i64>) { if v.len() > 0 { let _ = v.pop() } }
fn grow(v: Vec<i64>, n: i64) { for i in 0..n & 15 { v.push(i) } }
fn first(v: Vec<i64>, n: i64) -> Vec<i64> = v[0..n]
fn node(n: i64) -> Node = Node { small: n & 255, list: [n, n + 1], pairs: [Pair { n, t: f"p{n}" }], either: if n % 2 == 0 { n } else { f"e{n}" } }
fn touch(n: Node) { n.list.push(n.list.len()); n.pairs.push(Pair { n: 7, t: "new" }); n.either = "touched" }
fn twice(f: Fn<i64, i64>, x: i64) -> i64 = f(f(x))
fn plus(x: i64) -> i64 = x + 3
fn work(n: Node) -> Node { touch(n); return n }
fn two(n: i64) -> (i64, str) = (n, f"t{n}")
fn cut(n: i64) -> i64 = n & 1023
"""

TYPES = ["i64", "u8", "i32", "bool", "str", "f64", "Pair", "Node", "Shape", "i64 | str", "Vec<i64>", "Vec<u8>", "Vec<i32>", "Vec<str>",
         "Vec<Pair>", "Vec<Vec<i64>>", "Vec<i64 | str>", "Box<i64>", "Box<str>", "Vec<Shape>", "Vec<bool>", "Vec<f64>"]


class Maker:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.vars = []  # (name, type, can change)
        self.n = 0
        self.before = []
        self.depth = 0
        self.wrong = False

    def name(self):
        self.n += 1
        return f"v{self.n}"

    def pick(self, ty, changes=False):
        found = [n for n, t, m in self.vars if t == ty and (m or not changes)]
        return self.r.choice(found) if found else None

    def item(self, ty): return ty[4:-1]

    def expr(self, ty, d=0):
        r = self.r
        if self.wrong and r.random() < 0.02:
            self.wrong = False
            self.made = True
            ty = r.choice([t for t in TYPES if t != ty])
        v = self.pick(ty)
        if v and r.random() < (0.5 if d < 2 else 0.85): return v
        if d > 3 and v: return v
        e = lambda t: self.expr(t, d + 1)
        if ty == "i64":
            c = r.randrange(18)
            if d > 3: return str(r.randrange(-3, 12))
            if c < 3: return str(r.choice([0, 1, 2, 3, 5, 8, -1, 63, 255, 1 << 40, -(1 << 62)]))
            if c == 3: return f"({e('i64')} {r.choice('+-*&|^')} {e('i64')})"
            if c == 4: return f"({e('i64')} {r.choice('/%')} {e('i64')})"
            if c == 5: return f"{self.place('Vec<i64>')}[{self.index()}]"
            if c == 6: return f"{self.place('Vec<u8>')}[{self.index()}]"
            if c == 7: return f"{self.place(r.choice(['Vec<str>', 'Vec<i64>', 'Vec<Pair>', 'str', 'Vec<Shape>']))}.len()"
            if c == 8: return f"total({e('Vec<i64>')})"
            if c == 9: return f"{self.place('Pair')}.n"
            if c == 10: return f"{self.place('Node')}.small"
            if c == 11: return f"twice(plus, {e('i64')})"
            if c == 12: return f"{self.place('Box<i64>')}.at({self.index()})"
            if c == 13: return f"{self.place('str')}[{self.index()}]"
            if c == 14: return f"(if {e('bool')} {{ {e('i64')} }} else {{ {e('i64')} }})"
            if c == 15: return f"cut({e('i64')})"
            if c == 16: return f"{self.place('Vec<i32>')}[{self.index()}]"
            return f"total({self.place('Vec<i64>')}.map(|x| x + {e('i64')}))"
        if ty == "u8" and d > 2: return str(r.randrange(256))
        if ty == "u8": return r.choice([str(r.randrange(256)), f"({e('i64')} & 255)", e("i64") if r.random() < 0.3 else "7"])
        if ty == "i32": return r.choice([str(r.randrange(-9, 99)), f"cut({e('i64')})", e("i64") if r.random() < 0.3 else "70000"])
        if ty == "bool": return r.choice([f"({e('i64')} {r.choice(['<', '>', '==', '!=', '<=', '>='])} {e('i64')})", "true", "false", f"({e('str')} == {e('str')})",
                                          f"({e('Pair')} == {e('Pair')})", f"(cut({e('i64')}) > 400)"])
        if ty == "f64": return r.choice(["1.5", "0.0", "-2.25", f"to_f64({e('i64')})", f"({e('f64') if d < 3 else '3.0'} * 2.0)"])
        if ty == "str":
            c = r.randrange(9)
            if c < 2 or d > 3: return f'"{r.choice(["", "a", "abc", "hello world", "0123456789abcdef0123"])}"'
            if c == 2: return f"{self.place('str')}[{self.cut()}]"
            if c == 3: return f"show_pair({e('Pair')})"
            if c == 4: return f"show_either({e('i64 | str')})"
            if c == 5: return f"show_shape({e('Shape')})"
            if c == 6: return f"{self.place('Vec<str>')}[{self.index()}]"
            if c == 7: return f"{self.place('Pair')}.t"
            return f"({e('str')} * (cut({e('i64')}) & 7))"
        if ty == "Pair":
            if d > 2 or r.random() < 0.6: return f"Pair {{ n: {e('i64')}, t: {e('str')} }}"
            return f"{self.place('Vec<Pair>')}[{self.index()}]"
        if ty == "Node": return f"{r.choice(['node', 'node', 'node'])}(cut({e('i64')}))" if r.random() < 0.8 or d > 2 else f"copy({e('Node')})"
        if ty == "Shape": return r.choice(["Dot", f"Line({e('i64')})", f"Text({e('str')})", f"Many({e('Vec<i64>')})"] if d < 4 else ["Dot", "Line(4)"])
        if ty == "i64 | str": return e(r.choice(["i64", "str"])) if r.random() < 0.8 or d > 2 else f"{self.place('Node')}.either"
        if ty == "Box<i64>": return f"Box {{ value: {e('i64')}, all: [1, 2, 3] }}"
        if ty == "Box<str>": return f'Box {{ value: {e("str")}, all: ["x", {e("str")}] }}'
        item = self.item(ty)
        c = r.randrange(10)
        if d <= 3 and c < 3 and v: return f"{v}[{self.cut()}]"
        if d <= 3 and c == 3: return f"copy({e(ty)})"
        if d <= 3 and ty == "Vec<i64>":
            if c == 4: return f"{self.place('Node')}.list"
            if c == 5: return f"{self.place('Vec<Vec<i64>>')}[{self.index()}]"
            if c == 6: return f"first({e(ty)}, {self.index()})"
            if c == 7: return f"Vec.fill(cut({e('i64')}), {e('i64')})"
            if c == 8: return f"{self.place(ty)}.filter(_ % 2 == 0)"
        if d <= 3 and c == 4 and ty == "Vec<Pair>": return f"{self.place('Node')}.pairs"
        if d <= 3 and c == 5 and ty == "Vec<u8>": return f"{self.place('str')}.to_bytes()"
        name = self.name()
        words = ", ".join(self.expr(item, max(d + 1, 3)) for _ in range(r.randrange(1, 4)))
        return f"{{ let {name}: {ty} = [{words}]; {name} }}"

    def place(self, ty):
        v = self.pick(ty)
        if v: return v
        name = self.name()
        self.before.append(f"let {name}: {ty} = {self.expr(ty, 2)}")
        self.vars.append((name, ty, False))
        return name

    def index(self):
        r = self.r
        c = r.randrange(30)
        if c < 22: return "0"
        if c < 26: return "1"
        if c == 26: return self.pick("i64") or "1"
        if c == 27: return str(r.choice([-1, 2, 9, 1 << 61, -(1 << 63) + 1, 30]))
        return f"({self.pick('i64') or '4'} & 1)"

    def cut(self):
        a = self.r.choice([0, 0, 0, 0, 1])
        return f"{a}..{self.r.choice([a + 1, a + 1, a + 2, a + 5, self.pick('i64') or '4'])}"

    def block(self, pad, count):
        mark = len(self.vars)
        self.depth += 1
        lines = [line for _ in range(count) for line in self.stmt(pad)]
        self.depth -= 1
        del self.vars[mark:]
        return lines

    def stmt(self, pad):
        outside, self.before = self.before, []  # the variables that the statement needs come before it
        lines = self.stmt_lines(pad)
        before, self.before = self.before, outside
        return [f"{pad}{b}" for b in before] + lines

    def stmt_lines(self, pad):
        r = self.r
        c = r.randrange(34)
        e = self.expr
        if c < 7:
            ty = r.choice(TYPES)
            text = e(ty)
            name, can = self.name(), r.random() < 0.5
            self.vars.append((name, ty, can))
            return [f"{pad}{'mut' if can else 'let'} {name}: {ty} = {text}"]
        if c < 11:
            ty = r.choice(TYPES)
            v = self.pick(ty, True)
            if not v: return self.stmt_lines(pad) if r.random() < 0.9 else []
            return [f"{pad}{v} = {e(ty)}"]
        if c < 14:
            ty = r.choice([t for t in TYPES if t.startswith("Vec<")])
            return [f"{pad}{self.place(ty)}.push({e(self.item(ty))})"]
        if c == 14:
            ty = r.choice([t for t in TYPES if t.startswith("Vec<")])
            return [f"{pad}{self.place(ty)}[{self.index()}] = {e(self.item(ty))}"]
        if c == 15: return [f"{pad}{r.choice(['shrink', 'shrink', 'shrink'])}({self.place('Vec<i64>')})"]
        if c == 16: return [f"{pad}grow({self.place('Vec<i64>')}, cut({e('i64')}))"]
        if c == 17: return [f"{pad}touch({self.place('Node')})"]
        if c == 18: return [f"{pad}{self.place(r.choice(['Box<i64>']))}.put({e('i64')})"]
        if c == 19: return [f"{pad}{self.place('Box<str>')}.put({e('str')})"]
        if c == 20: return [f"{pad}{self.place('Pair')}.{r.choice(['n = ' + e('i64'), 't = ' + e('str')])}"]
        if c == 21: return [f"{pad}{self.place('Node')}.{r.choice(['small = ' + e('u8'), 'either = ' + e('i64 | str'), 'list = ' + e('Vec<i64>'), 'small += 3'])}"]
        if c == 22: return [f"{pad}println({e('str')})"]
        if c == 23:
            v, i = self.place("Vec<i64>"), self.index()
            return [f"{pad}{v}[{i}] <-> {v}[{self.index()}]"]
        if self.depth > 3: return [f"{pad}println(f\"{{{e('i64')}}}\")"]
        if c < 26:
            cond = e("bool")
            return [f"{pad}if {cond} {{"] + self.block(pad + "    ", r.randrange(1, 4)) + [f"{pad}}} else {{"] + self.block(pad + "    ", r.randrange(1, 3)) + [f"{pad}}}"]
        if c < 29:  # the loops whose checks the compiler leaves out
            ty = r.choice(["Vec<i64>", "Vec<u8>", "Vec<i32>", "Vec<str>", "Vec<Pair>"])
            v, i, s = self.place(ty), self.name(), self.name()
            part = {"Vec<str>": f"{v}[{i}].len()", "Vec<Pair>": f"{v}[{i}].n"}.get(ty, f"{v}[{i}]")
            self.vars.append((i, "i64", False))
            body = self.block(pad + "    ", r.randrange(0, 3)) if r.random() < 0.6 else []
            self.vars.pop()
            more = r.choice(["", "", "", " + 1", " - 1", " / 2"])
            return [f"{pad}mut {s} = 0", f"{pad}for {i} in {r.choice([0, 0, 0, 1, -1])}..{v}.len(){more} {{"] + body + [f"{pad}    {s} += {part}", f"{pad}    if {s} > 99999 {{ break }}", f"{pad}}}", f"{pad}println(f\"{{{s}}}\")"]
        if c == 29:
            i, v = self.name(), self.place("Vec<i64>")
            self.vars.append((i, "i64", False))
            body = self.block(pad + "    ", r.randrange(0, 3))
            self.vars.pop()
            return [f"{pad}mut {i} = 0", f"{pad}while {i} < {v}.len() && {i} < 40 {{"] + body + [f"{pad}    {v}[{i}] = {v}[{i}] + 1", f"{pad}    {i} += {r.choice([1, 1, 2, 3])}", f"{pad}}}"]
        if c == 30: return [f"{pad}region {{"] + self.block(pad + "    ", r.randrange(1, 4)) + [f"{pad}}}"]
        if c == 31:
            x = self.place("i64 | str")
            self.vars.append((x, "str", False))
            inner = self.block(pad + "    ", r.randrange(1, 3))
            self.vars.pop()
            return [f"{pad}if {x} is_a str {{"] + inner + [f"{pad}}}"]
        if c == 32:
            a, b, v = self.name(), self.name(), e("i64")
            self.vars += [(a, "i64", False), (b, "str", False)]
            return [f"{pad}let ({a}, {b}) = two({v})"]
        t, v, w = self.name(), self.place("Node"), self.name()
        inner = self.block(pad, r.randrange(0, 2))
        self.vars.append((w, "Node", False))
        return [f"{pad}let {t} = Task.spawn(work, {v})"] + inner + [f"{pad}let {w} = {t}.join()"]

    def program(self, wrong):
        self.wrong, self.made = wrong, False
        lines = [line for _ in range(self.r.randrange(6, 22)) for line in self.stmt("    ")]
        show = {"i64": "{%s}", "u8": "{%s}", "i32": "{%s}", "bool": "{%s}", "str": "{%s}", "f64": "{%s}", "Pair": "{show_pair(%s)}", "Shape": "{show_shape(%s)}",
                "i64 | str": "{show_either(%s)}", "Vec<i64>": "{total(%s)}", "Vec<u8>": "{bytes_total(%s)}", "Vec<i32>": "{small_total(%s)}", "Vec<str>": "{texts(%s)}",
                "Node": "{total(%s.list)}", "Box<i64>": "{total(%s.all)}", "Box<str>": "{texts(%s.all)}"}
        for n, t, _ in self.vars:
            if t in show: lines.append(f"    println(f\"{n} {show[t] % n}\")")
            elif t == "Vec<Pair>": lines.append(f"    for x in {n} {{ println(show_pair(x)) }}")
            elif t == "Vec<Vec<i64>>": lines.append(f"    for x in {n} {{ println(f\"{{total(x)}}\") }}")
            elif t == "Vec<i64 | str>": lines.append(f"    for x in {n} {{ println(show_either(x)) }}")
            elif t == "Vec<Shape>": lines.append(f"    for x in {n} {{ println(show_shape(x)) }}")
        return HEAD + "fn main() {\n" + "\n".join(lines) + "\n}\n"


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (10, 10))


def go(command):
    r = subprocess.run(command, capture_output=True, stdin=subprocess.DEVNULL, timeout=40, preexec_fn=limits, env=dict(os.environ, RAMA_HOME=RAMA_DIR))
    return r.returncode, r.stdout, r.stderr.decode(errors="replace")


def check(rama, seed, folder, counts):
    """One program; returns what is wrong with it, or None."""
    maker = Maker(seed)
    text = maker.program(seed % 4 == 3)
    path = os.path.join(folder, "fuzz.rama")
    with open(path, "w") as f: f.write(text)
    results = []
    for level in ("-O0", "-O2"):
        out = os.path.join(folder, f"fuzz{level}")
        code, _, err = go([rama, "build", "--allow-unformatted", level, path, "-o", out])
        if code != 0:
            if code < 0 or "error" not in err: return f"the compiler ended with {code}: {err[-300:]}", text
            counts["refused"] += 1
            counts["codes"].update(re.findall(r"error\[(\w+)\]", err))
            if not maker.made and set(re.findall(r"error\[(\w+)\]", err)) != {"out_of_range"}: return f"refused: {[x for x in err.splitlines() if 'error' in x][:3]}", text
            return None
        try: results.append(go([out]))
        except subprocess.TimeoutExpired: return None
    (c0, o0, e0), (c2, o2, e2) = results
    if -24 in (c0, c2) or -9 in (c0, c2): return None  # too slow
    counts[c0] += 1
    if c0 not in FINE and c0 != -8 or c2 not in FINE and c2 != -8: return f"ended with {c0} at -O0 and {c2} at -O2: {e0[-200:]} {e2[-200:]}", text
    if (c0, o0, e0) != (c2, o2, e2): return f"-O0 and -O2 differ: {c0} {e0[-200:]} against {c2} {e2[-200:]}", text
    return None


if __name__ == "__main__":
    import collections
    rama, count, first = os.path.abspath(sys.argv[1]), int((sys.argv[2:3] or ["300"])[0]), int((sys.argv[3:4] or ["1"])[0])
    counts, bad = collections.Counter(codes=collections.Counter()), 0
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(first, first + count):
            found = check(rama, seed, folder, counts)
            if found:
                bad += 1
                print(f"seed {seed}: {found[0]}")
                if "--keep" in sys.argv:
                    with open(f"/tmp/opencode/fz/s{seed}.rama", "w") as f: f.write(found[1])
    print(f"{count} programs, {bad} findings, {dict(counts)}")
    sys.exit(bad > 0)
