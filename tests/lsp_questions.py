"""Asks the language server every kind of question, and applies the edits that it returns.

    python3 -B -I tests/lsp_questions.py [COMPILER]
"""
import json, os, queue, random, select, signal, subprocess, sys, tempfile, threading, time, urllib.parse

IN_WINE = "RAMA_TEST_WINE" in os.environ # COMPILER starts the one for Windows
ON_WINDOWS = sys.platform == "win32"
HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def address(path): return "file://" + ("/" if ON_WINDOWS else "") + path.replace(os.sep, "/")


class Server:
    def __init__(self, compiler, folder, wide=False):
        env = {**os.environ, "RAMA_HOME": HOME}
        self.p = subprocess.Popen([compiler, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, cwd=folder, env=env)
        self.folder, self.wide, self.n, self.texts, self.marks, self.slowest = folder, wide, 0, {}, {}, {}
        caps = {} if wide else {"general": {"positionEncodings": ["utf-16", "utf-8"]}}
        got = self.ask("initialize", {"capabilities": caps})["capabilities"]["positionEncoding"]
        assert got == ("utf-16" if wide else "utf-8"), got
        self.note("initialized", {})

    def close(self):
        self.ask("shutdown", None)
        self.note("exit", None)
        assert self.p.wait(5) == 0

    def send(self, message):
        body = json.dumps(message).encode()
        self.p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.p.stdin.flush()

    def some(self, most, seconds):
        """Up to `most` bytes of the server, b"" at its end, or None when there are none in time."""
        if not ON_WINDOWS: return os.read(self.p.stdout.fileno(), most) if select.select([self.p.stdout], [], [], seconds)[0] else None
        if not hasattr(self, "parts"): # only files of the network can be waited for there
            self.parts, self.left = queue.Queue(), b""
            def listen():
                while self.parts.put(part := os.read(self.p.stdout.fileno(), 1 << 20)) or part: pass
            threading.Thread(target=listen, daemon=True).start()
        try: self.left = self.left or self.parts.get(timeout=seconds)
        except queue.Empty: return None
        part, self.left = self.left[:most], self.left[most:]
        return part

    def read(self, n):
        out = b""
        while len(out) < n:
            part = self.some(n - len(out), 20)
            assert part is not None, "the language server does not answer"
            assert part, "the language server ended"
            out += part
        return out

    def receive(self):
        head = b""
        while not head.endswith(b"\r\n\r\n"): head += self.read(1)
        message = json.loads(self.read(int(head.split(b":")[1])))
        if message.get("method") == "textDocument/publishDiagnostics":
            self.marks[message["params"]["uri"]] = message["params"]["diagnostics"]
        return message

    def note(self, method, params): self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def ask(self, method, params, error=False):
        """The answer to a question, or the message of the mistake when one is expected."""
        self.n += 1
        start = time.monotonic()
        self.send({"jsonrpc": "2.0", "id": self.n, "method": method, "params": params})
        m = self.receive()
        while m.get("id") != self.n: m = self.receive()
        self.slowest[method] = max(self.slowest.get(method, 0), time.monotonic() - start)
        assert ("error" in m) == error, (params, m)
        return m["error"]["message"] if error else m["result"]

    def uri(self, name): return address(os.path.join(self.folder, name))

    def units(self, text): return len(text.encode("utf-16-le")) // 2 if self.wide else len(text.encode())

    def pos(self, text, at):
        line = text.rfind("\n", 0, at) + 1
        return {"line": text.count("\n", 0, at), "character": self.units(text[line:at])}

    def index(self, text, pos):
        at = 0
        for _ in range(pos["line"]): at = text.index("\n", at) + 1
        end = at
        while self.units(text[at:end]) < pos["character"]: end += 1
        return end

    def show(self, name, text):
        """Opens a file or replaces its text, and returns what the server finds wrong with it."""
        u = self.uri(name)
        if u not in self.texts: self.note("textDocument/didOpen", {"textDocument": {"uri": u, "languageId": "rama", "version": 1, "text": text}})
        else: self.note("textDocument/didChange", {"textDocument": {"uri": u, "version": 2}, "contentChanges": [{"text": text}]})
        self.texts[u] = text
        self.marks.pop(u, None)
        while u not in self.marks: self.receive()
        return self.marks[u]

    def at(self, name, text, what, error=False, **more):
        """Asks about the place marked with | in the text."""
        place = text.index("|")
        text = text[:place] + text[place + 1:]
        if self.texts.get(self.uri(name)) != text: self.show(name, text)
        return self.ask("textDocument/" + what, {"textDocument": {"uri": self.uri(name)}, "position": self.pos(text, place), **more}, error)

    def part(self, name, r):
        text = self.texts[self.uri(name)]
        return text[self.index(text, r["start"]):self.index(text, r["end"])]

    def apply(self, edits, text):
        for e in sorted(edits, key=lambda e: (e["range"]["start"]["line"], e["range"]["start"]["character"]), reverse=True):
            text = text[:self.index(text, e["range"]["start"])] + e["newText"] + text[self.index(text, e["range"]["end"]):]
        return text


SHOP = """/// A hut in the mountains
pub struct Hut { name: str, price: i64 }

pub enum Weather { Sunny, Snowy }

impl Hut {
    /// What some nights cost
    pub fn cost(self, nights: i64) -> i64 {
        return self.price * nights
    }

    pub fn free(name: str) -> Hut {
        return Hut { name, price: 0 }
    }
}

/// The cheaper one of two huts
pub fn cheaper(a: Hut, b: Hut) -> Hut {
    return if a.price < b.price { a } else { b }
}
"""

MAIN = """use shop

struct Boat { name: str, price: i64 }

fn main() {
    let alm = Hut { name: "Alm", price: 30 }
    let see = Hut { name: "See", price: 20 }
    let boat = Boat { name: "Grüße 🚣", price: 7 }
    let best = cheaper(alm, see)
    let huts = [alm, see]
    for hut in huts { println(f"{hut.name}: {hut.cost(2)}") }
    println(f"{boat.name} {boat.price} {best.name} {Hut.free("x").price}")
}
"""


# Names that look like something else. Each new name has to keep the program the same.
HARD = """const LIMIT = 3
const SAME = 3

struct Row { limit: i64, line: i64 }

struct Col { line: i64 }

fn add(
    first: i64,
    second: i64,
    third: i64
) -> i64 {
    return first + second + third
}

fn pick(k: i64, x: i64) -> i64 {
    return match k { 1 => add(x, 1, 2), 2 => add(1, x, 2), _ => x }
}

fn show(row: Row, col: Col) -> str {
    for i in 0..2 { if i == row.line { println(f"{i}") } }
    println("QQQ {")
    return f"{row.line} {col.line} {row.line - col.line}"
}

fn main() {
    let (row, col) = (Row { limit: LIMIT, line: 1 }, Col { line: 5 })
    let x = 4
    let y = if row.limit == LIMIT { x } else { add(x, x, x) }
    println(show(row, col))
    println(f"{pick(1, x)} {pick(2, y)} {[1, 2].map(|x| x + y).len()}")
}
""".replace("QQQ", '\\"' * 3)

# Rama code in the blocks of extensions
BLOCKS = """use ext/html@0.1.0
use ext/json@0.1.0 as json

struct Hut { name: str, price: i64 }

enum Size { Small(i64), Large(i64) }

fn beds(size: Size) -> i64 = match size { Small(n) => n, Large(n) => n * 2 }

fn page(title: str, huts: Vec<Hut>) -> str {
    return html! {
        <main class="title-{title}">
            <h1>title {title}</h1>
            {let most = huts.len()}
            {for hut in huts { <li id={hut.name}>name {hut.name} {if hut.price > 5 { <b>{f"{hut.price} of {most}"}</b> } else { <i>price</i> }}</li> }}
            <style>title { color: red }</style>
        </main>
    }
}

fn data(title: str, hut: Hut) -> json.Value {
    let size = Large(3)
    return json! {
        "title": title, "name": hut.name,
        "more": { "price": hut.price, "beds": beds(size) }
    }
}

fn main() {
    let huts = [Hut { name: "Alm", price: 30 }, Hut { name: "See", price: 2 }]
    println(page("Huts", huts))
    println(json.write(data("One", huts[0])))
}
"""

SAY = "\nfn say(w: i64) { println(f\"{w}\") }\n"

TREE = """enum Tree { Leaf(i64), Node(i64, i64), None }

fn sum(t: Tree, n: i64) -> i64 {
    return match t {
        Leaf(n) if n > 3 => n
        Leaf(k) => k + n
        Node(k, n) => n * k +
            n
        None => n
    }
}

fn is_word(k: i64) -> bool = k == 1 || k == 2 ||
k == 3

struct Box { n: i64 }

fn upto(b: Box) -> Vec<i64> = [b.n, b.n + 1]

fn fill(mut out: Vec<i64>, n: i64) { out.push(n) }

fn main() {
    say(sum(Leaf(5), 1) + sum(Leaf(2), 9) * 100 + sum(Node(2, 3), 9) * 10000 + sum(None, 7) * 1000000)
    let n = 50
    for n in upto(Box { n: 3 }) { say(n) }
    let n = n +
        n
    mut list: Vec<i64> = []
    fill(mut list, n)
    say(list[0])
    let path = "x"
    println(rf"C:\\{path} {is_word(3)}")
}
""" + SAY

MIX = """struct Hut { beds: i64 }

const most = 7

impl Hut {
    pub const most = 12

    fn free(self) -> i64 = Hut.most - self.beds + most
}

impl prices {
    fn tax(n: i64) -> i64 = n * 2

    fn all(n: i64) -> i64 = prices.tax(n) + tax(n)
}

fn tax(n: i64) -> i64 = n * 3

fn double(h: Hut) -> i64 = h.beds * 2

proto Cost { fn cost(self) -> i64 }

impl Cost for Hut { fn cost(self) -> i64 = self.beds }

fn main() {
    let h = Hut { beds: 2 }
    let high = 1
    say(h.free() + prices.all(5) * 100 + tax(high))
    say(h.double() + h.cost())
    let most = 3
    fn inner(x: i64) -> i64 { return x * most }
    say(inner(most))
}
""" + SAY

INN = {"shop.rama": SHOP, "inn.rama": "pub use shop\n\npub fn thrice(h: Hut) -> i64 = h.cost(3)\n", "main.rama": """use inn as m

fn main() {
    let h = m.Hut { name: "x", price: 4 }
    let _w = m.Sunny
    say(m.thrice(h) + m.cheaper(h, h).price)
}
""" + SAY}

QUERY = """use ext/sqlite@0.1.0

struct Hut { price: i64 }

@sql.Table struct T { a: i64 }

fn main() {
    let hut = Hut { price: 3 }
    let count = 5
    let q = sql! { SELECT a FROM t WHERE a = $(count - 1) AND a < $hut.price AND a > $count; }
    println(f"{q.to_str()} {count}")
}
"""

OUTLINE = """use ext/haml@0.1.0

fn page(title: str) -> str {
    return haml! {
        %h1= title
    }
}

fn main() { println(page("x")) }
"""

DATA = """use ext/json@0.1.0 as json

struct Hut { name: str }

impl json.Data for Hut

fn main() { println(json.write(Hut { name: "a" })) }
"""

LIBRARY = """extern "libm.so.6" {
    fn hypot(x: f64, y: f64) -> f64
}

trusted fn main() { println(f"{hypot(3.0, 4.0)}") }
"""

# A program, the place of a name, its new name, and a part of the reason when the name has to stay. Otherwise, the program
# has to say the same as before.
NOTED = """use ext/json@0.1.0 as json

fn to_text(n: i64) -> str = f"{n} EUR"

fn from_text(text: str) -> i64 = text.replace(" EUR", "").to_int()

struct Hut { @data.Name("title") name: str, @data.Convert(to_text, from_text) price: i64 }

impl json.Data for Hut

fn main() {
    println(json.write(Hut { name: "a", price: 3 }))
    let h = json.read<Hut>("{\\"title\\": \\"b\\", \\"price\\": \\"4 EUR\\"}")
    if h is_a Hut { println(f"{h.name} {h.price}") }
}
"""

RENAMES = [(TREE, mark, "fresh", "") for mark in ["Leaf(n|) if", "t: Tree, n|", "Leaf(k|)", "Node(k, n|)", "is_word(k|", "n| in upto", "let n| = 50", "let n| = n", "mut out|: Vec", "Vec<i64>, n|", "mut list|: Vec", "let path|"]] + [
    (MIX, "const mo|st = 7", "fresh", "line 31 of main.rama"), (MIX, "pub const mo|st", "fresh", ""), (MIX, "fn ta|x(n: i64) -> i64 = n * 2", "fresh", ""), (MIX, "fn ta|x(n: i64) -> i64 = n * 3", "fresh", ""),
    (MIX, "fn dou|ble", "fresh", "line 29 of main.rama"), (MIX, "impl Cost for Hut { fn co|st", "fresh", "line 23 of main.rama"), (MIX, "let mo|st", "fresh", "line 31 of main.rama"),
    (MIX, "fn ta|x(n: i64) -> i64 = n * 3", "high", "`high` in line 27 of main.rama would mix up"), (MIX, "let h| =", "high", "`high` in line 27"), (MIX, "let hi|gh", "double", "already a `double` in line 19"),
    (TREE, "let pa|th", "n", "`n` in line 26 of main.rama"), (TREE, "let n| = n", "list", "`list` in line 28"), (TREE, "b: Box) -> Vec<i64> = [b|.n", "say", "already a `say`"),
    (QUERY, "let cou|nt", "fresh", ""), (QUERY, "struct Hut { pri|ce", "fresh", ""), (OUTLINE, "ti|tle: str", "fresh", "line 4 of main.rama"),
    (DATA, "struct Hut { na|me", "fresh", "line 5 of main.rama"), (NOTED, "title\") na|me", "fresh", ""), (NOTED, "fn to_te|xt", "fresh", ""), (NOTED, "to_text, from_te|xt)", "fresh", ""), (NOTED, "struct Hu|t", "Fresh", ""), (NOTED, "from_text) pr|ice", "fresh", "line 9 of main.rama"), (LIBRARY, "fn hy|pot", "fresh", "a library (line 2 of main.rama)")
] + [(INN, mark, new, "") for mark, new in [("m.Hu|t", "Fresh"), ("na|me: \"x\"", "fresh"), ("m.Sun|ny", "Fresh"), ("m.cheap|er", "fresh"), ("h).pri|ce", "fresh"), ("m.thri|ce", "fresh")]]


def rename(s, files, mark, new, reason, folder):
    """Renames the name marked with | in main.rama, and compares what the program says before and after."""
    compiler = s.p.args[0]
    for name, text in files.items():
        with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(text)
        if s.texts.get(s.uri(name)) != text: s.show(name, text)
    said = run(compiler, "main.rama", files["main.rama"], folder)
    text = files["main.rama"]
    place = text.index(mark.replace("|", "")) + mark.index("|")
    got = s.ask("textDocument/rename", {"textDocument": {"uri": s.uri("main.rama")}, "position": s.pos(text, place), "newName": new}, error=reason != "")
    if reason != "": assert reason in got, (mark, got); return
    after = {name: s.apply(got["changes"].get(s.uri(name), []), text) for name, text in files.items()}
    assert after != files, mark
    for name, text in after.items():
        with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(text)
    assert run(compiler, "main.rama", after["main.rama"], folder) == said, mark


def unsaved(s, folder):
    """The files on the disk are older than those in the editor."""
    files = {"shop.rama": SHOP, "main.rama": MAIN}
    for name, text in files.items():
        with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(text)
    now = {"shop.rama": "// one\n// two\n\n" + SHOP.replace("price", "fee"), "main.rama": MAIN.replace("30 }\n", "30 }\n\n").replace("price", "fee")}
    for name, text in now.items(): s.show(name, text)
    edits = s.at("main.rama", now["main.rama"].replace("best.name", "best.na|me"), "rename", newName="fresh")["changes"]
    assert [len(edits[s.uri(name)]) for name in now] == [2, 4], edits
    edits = s.at("main.rama", now["main.rama"].replace('"Alm", fee', '"Alm", fe|e'), "rename", newName="fresh")["changes"]
    assert [len(edits[s.uri(name)]) for name in now] == [5, 3], edits
    for name in now: s.note("textDocument/didClose", {"textDocument": {"uri": s.uri(name)}}); del s.texts[s.uri(name)]


def names(items): return [i["label"] for i in sorted(items, key=lambda i: i["sortText"])]


def with_line(line): return MAIN.replace("    println(f\"{boat", "    " + line + "\n    println(f\"{boat")


def run(compiler, name, text, folder):
    with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(text)
    r = subprocess.run([compiler, "run", "--allow-unformatted", "main.rama"], cwd=folder, env={**os.environ, "RAMA_HOME": HOME}, capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
    assert r.returncode == 0, f"{r.stderr}\n{text}"
    return r.stdout


def ask_all(compiler, folder, wide):
    for name, text in [("project.rama", 'use std/project\n\npub const PROJECT = Project { name: "huts" }\n'), ("shop.rama", SHOP), ("main.rama", MAIN)]:
        if name != "project.rama":
            with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(text)
    s = Server(compiler, folder, wide)
    assert s.show("main.rama", MAIN) == []

    # completion
    def offers(line): return s.at("main.rama", with_line(line), "completion")
    assert names(offers("best.|"))[:2] == ["name", "price"] and "cost" in names(offers("best.|")) and "free" not in names(offers("best.|"))
    assert "cost" in names(offers("best.co|")) and "cost" in names(offers("huts[0].|")) and "cost" in names(offers("cheaper(alm, see).|"))
    assert {"push", "map", "filter"} <= set(names(offers("huts.|"))) and "starts_with" in names(offers("best.name.|"))
    assert names(offers("Hut.|")) == ["free"] and names(offers("let w = Weather.|")) == ["Snowy", "Sunny"]
    assert names(offers("let h = Hut { |"))[:2] == ["name", "price"]
    assert names(offers("let h = Hut { name: \"x\", |"))[:2] == ["name", "price"]
    plain = offers("let h = be|")
    assert next(i for i in plain if i["label"] == "best")["detail"] == "best: Hut", plain
    assert {"cheaper", "Hut", "Weather", "while", "println", "huts"} <= set(names(plain)) and "hut" not in names(plain)
    assert "cheaper one" in next(i for i in plain if i["label"] == "cheaper")["documentation"]["value"]
    assert offers("let h = \"be|\"") == [] and offers("// be|") == []
    for broken in ["if best.| {", "for h in huts.|", "let x = (1 + best.|", "match best.|", "best.|name", "let f = f\"{best.price}\" best.|"]: assert "name" in names(offers(broken)) or "push" in names(offers(broken)), broken
    kernel = "use std/gpu\n\n@gpu fn clear(gpu: GpuThread, out: mut Vec<f32>) {\n    out[gpu.QQ] = 0.0\n}\n".replace("gpu: GpuThread, ", "").replace("out: mut Vec", "mut out: Vec")
    assert {"lane", "barrier", "sum"} <= set(names(s.at("main.rama", kernel.replace("QQ", "|"), "completion")))
    assert "from 0 to 31" in s.at("main.rama", kernel.replace("QQ", "la|ne"), "hover")["contents"]["value"]
    top = s.at("main.rama", "use s|\n" + MAIN[9:], "completion")
    assert {"shop", "std"} <= set(names(top)), top
    assert "math" in names(s.at("main.rama", "use std/|\n" + MAIN, "completion"))
    found = next(i for i in offers("let y = ldexp_p|") if i["label"] == "ldexp_pow2")
    assert found["labelDetails"]["description"] == "std/math", found
    assert s.apply(found["additionalTextEdits"], MAIN).startswith("use shop\nuse std/math\n\nstruct")

    # hover and definition
    def hover(text): return s.at("main.rama", text, "hover")["contents"]["value"]
    assert "best: Hut" in hover(MAIN.replace("best.name", "be|st.name")) and "hut: Hut" in hover(MAIN.replace("{hut.name", "{h|ut.name"))
    assert "fn cost(self, nights: i64) -> i64" in hover(MAIN.replace("cost(2)", "co|st(2)")) and "What some nights cost" in hover(MAIN.replace("cost(2)", "co|st(2)"))
    assert "price: i64" in hover(MAIN.replace("boat.price", "boat.pr|ice")) and "A hut in the mountains" in hover(MAIN.replace("= Hut { name: \"Alm\"", "= H|ut { name: \"Alm\""))
    assert s.at("main.rama", MAIN.replace("fn main", "f|n main"), "hover") is None

    def target(text):
        d = s.at("main.rama", text, "definition")
        name = os.path.basename(d["uri"])
        if d["uri"] not in s.texts: s.show(name, SHOP)
        return name, d["range"]["start"]["line"], s.part(name, d["range"])
    assert target(MAIN.replace("cost(2)", "co|st(2)")) == ("shop.rama", 7, "cost")
    assert target(MAIN.replace("best.name", "best.na|me")) == ("shop.rama", 1, "name")
    assert target(MAIN.replace("boat.name", "boat.na|me")) == ("main.rama", 2, "name")
    assert target(MAIN.replace("cheaper(", "chea|per(")) == ("shop.rama", 17, "cheaper")
    assert target(MAIN.replace("boat.price", "bo|at.price")) == ("main.rama", 7, "boat")

    # parameters
    sig = s.at("main.rama", with_line("cheaper(alm, |"), "signatureHelp")
    assert sig["activeParameter"] == 1 and [p["label"] for p in sig["signatures"][0]["parameters"]] == ["a: Hut", "b: Hut"]
    sig = s.at("main.rama", with_line("best.cost(|)"), "signatureHelp")
    assert sig["activeParameter"] == 0 and [p["label"] for p in sig["signatures"][0]["parameters"]] == ["nights: i64"]

    # every use, and new names: the program must say the same as before
    unsaved(s, folder)
    for files, mark, new, reason in RENAMES: rename(s, files if isinstance(files, dict) else {"main.rama": files}, mark, new, reason, folder)
    with open(os.path.join(folder, "shop.rama"), "w") as f: f.write(SHOP)
    os.remove(os.path.join(folder, "inn.rama"))
    s.note("textDocument/didClose", {"textDocument": {"uri": s.uri("inn.rama")}})
    s.show("main.rama", MAIN)
    s.show("shop.rama", SHOP)
    said = run(compiler, "main.rama", MAIN, folder)
    for file, mark, count in [("main.rama", ("cost(2)", "co|st(2)"), 2), ("shop.rama", ("price: i64", "pr|ice: i64"), 8), ("shop.rama", ("name: str, price", "na|me: str, price"), 6),
                              ("main.rama", ("cheaper(", "chea|per("), 2), ("main.rama", ("let boat", "let bo|at"), 3), ("shop.rama", ("free(name", "free(na|me"), 2),
                              ("main.rama", ("use shop\n\nstruct Boat { name", "use shop\n\nstruct Boat { na|me"), 3), ("shop.rama", ("struct Hut", "struct H|ut"), 10)]:
        text = {"main.rama": MAIN, "shop.rama": SHOP}[file].replace(*mark, 1)
        uses = s.at(file, text, "references", context={"includeDeclaration": True})
        assert len(uses) == count, (mark, len(uses), uses)
        prepared = s.at(file, text, "prepareRename")
        old = s.part(file, prepared)
        edits = s.at(file, text, "rename", newName="Fresh" if old[0].isupper() else "fresh")["changes"]
        for name, before in [("main.rama", MAIN), ("shop.rama", SHOP)]:
            after = s.apply(edits.get(s.uri(name), []), before)
            with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(after)
        with open(os.path.join(folder, "main.rama")) as f: assert run(compiler, "main.rama", f.read(), folder) == said, (mark, old)
        for name, before in [("main.rama", MAIN), ("shop.rama", SHOP)]:
            with open(os.path.join(folder, name), "w", encoding="utf-8", newline="\n") as f: f.write(before)
    assert len(s.at("main.rama", MAIN.replace("let boat", "let bo|at"), "documentHighlight")) == 3
    assert "cannot be a name" in s.at("main.rama", MAIN.replace("let boat", "let bo|at"), "rename", error=True, newName="2x")
    assert "capital letter" in s.at("shop.rama", SHOP.replace("struct Hut", "struct H|ut"), "rename", error=True, newName="hut")
    assert "not declared in this project" in s.at("main.rama", MAIN.replace("println(", "print|ln(", 1), "rename", error=True, newName="say")
    assert s.at("main.rama", MAIN.replace("println(", "print|ln(", 1), "prepareRename") is None

    said = run(compiler, "main.rama", HARD, folder)
    for mark in ["const LI|MIT", "Row { li|mit: i64", "i64, li|ne: i64 }", "Col { li|ne", "fi|rst: i64", "sec|ond: i64", "th|ird: i64", "fn a|dd", "k: i64, x|: i64", "let (row, c|ol)", "let x| =", "|x|| x + y", "fn sh|ow", "let y| =", "for i| in", "struct R|ow"]:
        before = mark.replace("|", "", 1) if mark.startswith("|x") else mark.replace("|", "")
        if mark.startswith("|x"): mark, before = "|x|| x + y", "|x| x + y"
        place = HARD.index(before) + (1 if mark.startswith("|x") else mark.index("|"))
        s.show("main.rama", HARD)
        u = s.uri("main.rama")
        edits = s.ask("textDocument/rename", {"textDocument": {"uri": u}, "position": s.pos(HARD, place), "newName": "Fresh"})["changes"][u]
        assert run(compiler, "main.rama", s.apply(edits, HARD), folder) == said, mark

    said = run(compiler, "main.rama", BLOCKS, folder)
    for mark in ["page(ti|tle", "data(ti|tle", "{let mo|st", "for hu|t in", "hu|t: Hut) -> json", "Hut { na|me: str", "str, pri|ce: i64", "let si|ze", "{ Sm|all(i64)", "=> n, La|rge(n)", "Large(n|) =>"]:
        place = BLOCKS.index(mark.replace("|", "")) + mark.index("|")
        s.show("main.rama", BLOCKS)
        u = s.uri("main.rama")
        edits = s.ask("textDocument/rename", {"textDocument": {"uri": u}, "position": s.pos(BLOCKS, place), "newName": "Fresh" if mark in ["{ Sm|all(i64)", "=> n, La|rge(n)"] else "fresh"})["changes"][u]
        assert run(compiler, "main.rama", s.apply(edits, BLOCKS), folder) == said, mark
    for before, after, want in [("<i>price</i>", "<i>{hut.|}</i>", "price"), ("<i>price</i>", "<i>{hut.|", "price"), ("<i>price</i>", "<i>{mo|}</i>", "most"), ("id={hut.name}", "id={hu|", "hut"), ("hut.price, ", "hut.|, ", "price"),
                                ("beds(size)", "beds(si|)", "size"), ("{hut.name} {if", "{f\"{hut.|}\"} {if", "price"), ("title-{title}", "title-{ti|}", "title"), ("title-{title}", "title-{title.|}", "starts_with")]:
        text = BLOCKS.replace(before, after, 1)
        assert want in names(s.at("main.rama", text, "completion")), (after, names(s.at("main.rama", text, "completion"))[:20])
    for before, after in [("<i>price</i>", "<i>pri|ce</i>"), ("<h1>title", "<h1>ti|tle"), ("title-{title}", "ti|tle-{title}")]: assert s.at("main.rama", BLOCKS.replace(before, after, 1), "completion") == [], after
    assert "hut: Hut" in s.at("main.rama", BLOCKS.replace("{hut.price} of", "{hu|t.price} of"), "hover")["contents"]["value"]

    sql = 'use ext/sqlite@0.1.0\n\n@sql.Table struct T { name: str }\n\nfn find(db: SqliteDb, na|me: str) -> Vec<SqlRow> {\n    return sql!(db) { SELECT name FROM t WHERE name = $name:TEXT; }\n}\n'
    assert len(s.at("main.rama", sql, "references", context={})) == 2 and s.marks[s.uri("main.rama")] == []
    assert "name" in names(s.at("main.rama", sql.replace("|", "").replace("$name", "$na|"), "completion"))

    # mistakes are marked where they are, and repaired
    def repair(text):
        marks = s.show("main.rama", text)
        u = s.uri("main.rama")
        found = s.ask("textDocument/codeAction", {"textDocument": {"uri": u}, "range": marks[0]["range"], "context": {"diagnostics": marks}})
        fixed = s.apply(found[0]["edit"]["changes"][u], text)
        return marks, s.show("main.rama", fixed)
    marks, left = repair(with_line("let spare = \"ü🚣\" let unused = 1").replace("let spare = \"ü🚣\" ", ""))
    assert s.marks and marks[0]["code"] == "unused_variable" and left == [], (marks, left)
    marks, left = repair(with_line('println(f"ü🚣{ldexp_pow2(3)}")'))
    assert marks[0]["code"] == "undefined_fn" and left == [], (marks, left)
    s.show("main.rama", with_line('let _u = f"ü🚣" + nothing_here(3)').replace('f"ü🚣" + ', ""))
    assert s.part("main.rama", s.marks[s.uri("main.rama")][0]["range"]) == "nothing_here"

    # types
    hints = s.at("main.rama", "|" + MAIN, "inlayHint", range={"start": {"line": 0, "character": 0}, "end": {"line": 99, "character": 0}})
    assert [(h["position"]["line"], h["label"]) for h in hints] == [(8, ": Hut"), (9, ": Vec<Hut>")], hints

    # small changes give the same text as the whole one
    rng, text = random.Random(1), MAIN * 4
    s.show("main.rama", text)
    u = s.uri("main.rama")
    for _ in range(300):
        a = rng.randrange(len(text) + 1)
        b = min(len(text), a + rng.choice([0, 0, 0, 1, 2, 5]))
        new = rng.choice(["", "x", "\n", "ü", "🚣", '"', "\\", "\t", "{", "}"])
        s.note("textDocument/didChange", {"textDocument": {"uri": u, "version": 2}, "contentChanges": [{"range": {"start": s.pos(text, a), "end": s.pos(text, b)}, "text": new}]})
        text = text[:a] + new + text[b:]
    a = s.ask("textDocument/semanticTokens/full", {"textDocument": {"uri": u}})
    b = s.at("other.rama", "|" + text, "semanticTokens/full")
    assert a == b, (len(a["data"]), len(b["data"]), text)
    assert len(a["data"]) > 100, text

    # colors and hints of an old text are dropped, and no question stays without an answer
    asked = []
    for i in range(40):
        for what in ["semanticTokens/full", "inlayHint"]:
            s.n += 1
            asked.append(s.n)
            s.send({"jsonrpc": "2.0", "id": s.n, "method": "textDocument/" + what, "params": {"textDocument": {"uri": u}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 99, "character": 0}}}})
        if i % 3 == 0: s.note("$/cancelRequest", {"id": s.n})
        if i % 3 == 1: s.note("textDocument/didChange", {"textDocument": {"uri": u, "version": 2}, "contentChanges": [{"text": text + "\n" * i}]})
    answers = []
    while len(answers) < len(asked):
        m = s.receive()
        if "id" in m: answers.append(m["id"]); assert "result" in m or m["error"]["code"] in (-32800, -32801), m
    assert sorted(answers) == asked
    s.ask("textDocument/hover", {"textDocument": {"uri": u}, "position": {"line": 1, "character": 8}})

    # code that stops the compiler does not stop the server, and nothing stays behind

    s.note("textDocument/didChange", {"textDocument": {"uri": u, "version": 2}, "contentChanges": [{"text": "fn main() {\n    let x = " + "(" * 200000 + "1" + ")" * 200000 + "\n}\n"}]})
    s.ask("textDocument/hover", {"textDocument": {"uri": u}, "position": {"line": 1, "character": 8}})
    assert s.ask("textDocument/hover", {"textDocument": {"uri": "file:///nowhere.rama"}, "position": {"line": 1, "character": 8}}) is None
    assert s.ask("textDocument/never_heard_of", {"textDocument": {"uri": u}}) is None
    assert s.show("main.rama", MAIN) == []
    s.ask("textDocument/hover", {"textDocument": {"uri": u}, "position": {"line": 1, "character": 8}})
    for _ in range(100): # a busy computer needs longer until the last process has ended
        time.sleep(0.05)
        s.ask("textDocument/hover", {"textDocument": {"uri": u}, "position": {"line": 1, "character": 8}})
        left = processes(s)
        if not left: break
    assert not left, "a process stays behind"
    memory = size(s)
    assert memory < 20000, f"the language server keeps {memory} KB"
    s.close()
    return memory, s.slowest


def processes(s):
    if ON_WINDOWS:
        r = subprocess.run(["wmic", "process", "where", f"ParentProcessId={s.p.pid}", "get", "ProcessId"], capture_output=True, text=True)
        return [int(x) for x in r.stdout.split() if x.isdigit()]
    return [int(x) for x in subprocess.run(["pgrep", "-P", str(s.p.pid)], capture_output=True, text=True).stdout.split()]


def size(s):
    if ON_WINDOWS:
        r = subprocess.run(["wmic", "process", "where", f"ProcessId={s.p.pid}", "get", "PrivatePageCount"], capture_output=True, text=True)
        return int(r.stdout.split()[-1]) // 1024
    return int(subprocess.run(["ps", "-o", "rss=", "-p", str(s.p.pid)], capture_output=True, text=True).stdout)


def change(s, name, start, end, text):
    s.note("textDocument/didChange", {"textDocument": {"uri": s.uri(name), "version": 2}, "contentChanges": [{"range": {"start": dict(zip(["line", "character"], start)), "end": dict(zip(["line", "character"], end))}, "text": text}]})


def unusual(compiler, folder):
    """Messages that editors seldom send, and processes that end early."""
    s = Server(compiler, folder)
    small = "fn main() {\n    let x = 1\n    println(f\"{x}\")\n}\n"
    u = s.uri("main.rama")
    lines = {"start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 0}}
    def ping(): s.ask("textDocument/never_heard_of", {})
    def text(): return s.ask("textDocument/documentSymbol", {"textDocument": {"uri": u}})[0]["selectionRange"]["start"]

    # places before the start and after the end
    s.show("main.rama", small)
    change(s, "main.rama", (0, -500000), (0, -500000), "// x\n")
    assert text() == {"line": 1, "character": 3}
    start = time.monotonic()
    change(s, "main.rama", (0, 0), (2 ** 31 - 1, 2 ** 31 - 1), small)
    assert text() == {"line": 0, "character": 3} and time.monotonic() - start < 1
    body = ('{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"%s"},"contentChanges":[}}' % u).encode()
    s.p.stdin.write(b"content-length:%d\r\n\r\n" % len(body) + body)
    assert text() == {"line": 0, "character": 3}

    # memory
    ping()
    before = size(s)
    for i in range(3000):
        change(s, "main.rama", (1, 12), (1, 13), str(i % 10))
        if i % 50 == 0: ping()
    ping()
    grown = size(s) - before
    assert grown < (400 if IN_WINE or ON_WINDOWS else 150), f"{grown} KB stay behind after 3000 changes"
    s.show("main.rama", "// " + "\u00fc" * 200000 + "\n")
    s.show("main.rama", small)
    assert size(s) - before < 2500, size(s)

    # a question whose process ends without an answer, while no other message comes; Wine cannot look into a pipe of Linux
    if not IN_WINE:
        s.note("textDocument/didChange", {"textDocument": {"uri": u, "version": 2}, "contentChanges": [{"text": "fn main() {\n    let x = " + "(" * 200000 + "1" + ")" * 200000 + "\n}\n"}]})
        answer = s.ask("textDocument/inlayHint", {"textDocument": {"uri": u}, "range": lines})
        assert answer is None or sys.platform != "linux" # FreeBSD gives programs a stack that is large enough
        time.sleep(0.3)
        assert processes(s) == []

    # saving changes no text, so hints stay
    s.show("main.rama", small)
    s.n += 1
    s.send({"jsonrpc": "2.0", "id": s.n, "method": "textDocument/inlayHint", "params": {"textDocument": {"uri": u}, "range": lines}})
    s.note("textDocument/didSave", {"textDocument": {"uri": u}})
    m = s.receive()
    while m.get("id") != s.n: m = s.receive()
    assert m["result"] == [], m

    # editors write addresses in several ways
    inner = os.path.join(folder, "a+b \u00fc[1]")
    os.mkdir(inner)
    with open(os.path.join(inner, "shop.rama"), "w") as f: f.write(SHOP)
    quoted = lambda name, safe: address(urllib.parse.quote(os.path.join(inner, name).replace(os.sep, "/"), safe=safe))
    own = quoted("main.rama", "/")
    s.note("textDocument/didOpen", {"textDocument": {"uri": own, "text": MAIN}})
    plain = address(os.path.join(inner, "main.rama"))
    edits = s.ask("textDocument/rename", {"textDocument": {"uri": plain}, "position": s.pos(MAIN, MAIN.index("cheaper")), "newName": "fresh"})["changes"]
    assert set(edits) == {own, quoted("shop.rama", "/+:")}, edits

    # a process that dies while it writes
    big = "".join(f"fn f{i}(x: i64) -> i64 {{ return x + {i} }}\n" for i in range(20000))
    s.note("textDocument/didOpen", {"textDocument": {"uri": s.uri("big.rama"), "text": big}})
    s.send({"jsonrpc": "2.0", "id": "colors", "method": "textDocument/semanticTokens/full", "params": {"textDocument": {"uri": s.uri("big.rama")}}})
    time.sleep(1)
    for pid in processes(s): os.kill(pid, signal.SIGTERM if ON_WINDOWS else signal.SIGKILL)
    s.send({"jsonrpc": "2.0", "id": "after", "method": "textDocument/hover", "params": {"textDocument": {"uri": u}, "position": {"line": 1, "character": 8}}})
    out, end = b"", time.monotonic() + 10
    while b'"id":"after"' not in out:
        assert time.monotonic() < end, "the server waits for a process that is gone"
        out += s.some(1 << 20, 0.5) or b""

    # nothing goes on after the end
    s.note("textDocument/didChange", {"textDocument": {"uri": s.uri("big.rama"), "version": 2}, "contentChanges": [{"text": big * 3}]})
    s.ask("shutdown", None)
    left = processes(s)
    s.note("exit", None)
    assert s.p.wait(5) == 0
    if IN_WINE: return grown # its processes have other parents
    assert left != []
    time.sleep(0.1)
    assert (processes(s) if ON_WINDOWS else subprocess.run(["ps", "-o", "pid=", "-p", ",".join(map(str, left))], capture_output=True, text=True).stdout.split()) == [], "a process goes on after the end"
    return grown


def main(compiler):
    for wide in [False, True]:
        with tempfile.TemporaryDirectory() as folder: memory, slowest = ask_all(compiler, folder, wide)
    with tempfile.TemporaryDirectory() as folder: unusual(compiler, folder)
    return memory, slowest


if __name__ == "__main__":
    memory, slowest = main(os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HOME, "stage1", "rama"))
    print(f"ok: the language server keeps {memory} KB; slowest answers:", ", ".join(f"{k.split('/')[-1]} {v * 1000:.1f} ms" for k, v in slowest.items()))
