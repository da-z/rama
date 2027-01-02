"""Programs without `trusted fn` that try to reach memory that is not theirs, and what must happen with each.

`CASES`: a name, the program, and either the code of the error or the exit code and the output.
`LOCKS`: what stands in a block of the program `LOCK_HEAD`, and whether the compiler accepts it."""

CASES = [
    ('ptr-index', r"""fn f(p: ptr) -> i64 = p[3]
fn main() { println(f"{f("abc")}") }
""", 'type_mismatch', ''),
    ('ptr-push', r"""fn f(p: ptr) { Vec.push(p, 3) }
fn main() { let v: Vec<i64> = [1]; f(v); println(f"{v.len()}") }
""", 'type_mismatch', ''),
    ('ptr-to-vec', r"""fn f(p: ptr) -> i64 { let v: Vec<i64> = p; return v[0] }
fn main() { println(f"{f("abcdefghijkl")}") }
""", 'type_mismatch', ''),
    ('int-to-ptr', r"""fn f(p: ptr) -> i64 { let v: Vec<i64> = p; return v.len() }
fn main() { println(f"{f(12345)}") }
""", 'type_mismatch', ''),
    ('int-as-struct', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn f(s: S) -> i64 = s.a
fn main() { println(f"{f(0)}") }
""", 'type_mismatch', ''),
    ('int-as-vec', r"""fn f(v: Vec<i64>) -> i64 = v.len()
fn main() { println(f"{f(0)}") }
""", 'type_mismatch', ''),
    ('int-as-str', r"""fn f(v: str) -> i64 = v.len()
fn main() { println(f"{f(7)}") }
""", 'type_mismatch', ''),
    ('return-0-struct', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn f() -> S { return 0 }
fn main() { println(f"{f().a}") }
""", 'type_mismatch', ''),
    ('let-0-vec', r"""fn main() { let v: Vec<i64> = 0; println(f"{v.len()}") }
""", 'type_mismatch', ''),
    ('field-0', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn main() { let s = S { a: 1, t: 0 }; println(s.t) }
""", 'type_mismatch', ''),
    ('bare-vec', r"""fn f(v: Vec) -> str = v[0]
fn main() { let v: Vec<i64> = [77]; println(f(v)) }
""", 'type_mismatch', ''),
    ('bare-vec2', r"""fn f(v: Vec) { let w: Vec<str> = v; println(w[0]) }
fn main() { f([77]) }
""", 'type_mismatch', ''),
    ('vec-elem-type', r"""fn f(v: Vec<i64>) -> Vec<str> = v
fn main() { println(f([1])[0]) }
""", 'type_mismatch', ''),
    ('struct-cast', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
struct T { t: str }
fn f(s: S) -> T = s
fn main() { println(f(S { a: 7, t: "" }).t) }
""", 'type_mismatch', ''),
    ('ptr-to-struct', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn f(s: ptr) -> S = s
fn main() { println(f(5).t) }
""", 'type_mismatch', ''),
    ('vec-of-structs-0', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn main() { let v: Vec<S> = [0]; println(v[0].t) }
""", 'type_mismatch', ''),
    ('zeros-struct', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn main() { let v: Vec<S> = Vec.zeros(3); println(v[0].t) }
""", 'type_mismatch', ''),
    ('zeros-typed', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn main() { let v = Vec<S>.zeros(3); println(v[0].t) }
""", 'type_mismatch', ''),
    ('zeros-str', r"""fn main() { let v = Vec<str>.zeros(3); println(v[0]) }
""", 'type_mismatch', ''),
    ('with-cap-read', r"""fn main() { let v = Vec<str>.with_cap(3); println(v[0]) }
""", 104, ''),
    ('pop-empty', r"""fn main() { let v: Vec<str> = []; println(v.pop()) }
""", 104, ''),
    ('unknown-field', r"""fn f(x: ptr) -> i64 = x.a
fn main() { println(f"{f(3)}") }
""", 'no_field', ''),
    ('missing-field', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn main() { let s = S { a: 1 }; println(s.t) }
""", 'missing_field', ''),
    ('uninit-return', r"""fn f(x: i64) -> str { if x > 1 { return "a" } }
fn main() { println(f(0)) }
""", 'missing_return', ''),
    ('u8-300', r"""fn main() { let n: u8 = 300; println(f"{n}") }
""", 'out_of_range', ''),
    ('u8-add', r"""fn main() { let n: u8 = 250; let m: u8 = n + 10; println(f"{m}") }
""", 106, ''),
    ('i32-big', r"""fn main() { let n: i32 = 5000000000; println(f"{n}") }
""", 'out_of_range', ''),
    ('map-get-type', r"""fn main() { let m = Map.new(); m.set("a", "x"); let n: i64 = m.get("a"); println(f"{n > 100}") }
""", 'type_mismatch', ''),
    ('map-missing', r"""fn main() { let m = Map.new(); m.set("a", "x"); let n: str = m.get("b"); println(n) }
""", 0, '\n'),
    ('lambda-type', r"""fn main() { let v = [1, 2].map(|x| x); let w: Vec<str> = v; println(w[0]) }
""", 'type_mismatch', ''),
    ('generic-unknown', r"""fn id<T>(x: T) -> T = x
fn main() { let s: str = id(5); println(s) }
""", 'type_mismatch', ''),
    ('generic-cast', r"""fn cast<A, B>(x: A) -> B = x
fn main() { let s: str = cast<i64, str>(5); println(s) }
""", 'type_mismatch', ''),
    ('enum-variant', r"""enum E { Blue(i64), Red }
fn main() { let b = Blue; println(match b { Blue(n) => f"{n}", Red => "r" }) }
""", 'call_arity', ''),
    ('enum-wrong-payload', r"""enum E { A(str), B(i64) }
fn main() { let e = A(5); println(match e { A(t) => t, B(_n) => "b" }) }
""", 'type_mismatch', ''),
    ('same-field', r"""struct A { x: str }
struct B { x: i64 }
fn f(a) -> i64 = a.x
fn main() { println(f"{f(A { x: "abc" }) > 1000}") }
""", 'no_field', ''),
    ('fn-value', r"""fn g(x: i64) -> i64 = x
fn f(h: ptr) -> i64 = fn_call1(h, 3)
fn main() { println(f"{f(5)}") }
""", 'unsafe_op', ''),
    ('call-raw-std', r"""fn main() { let p = vec_new(); store64(p, 8, 100); println("x") }
""", 'unsafe_op', ''),
    ('prelude-load', r"""fn main() { println(f"{load64(64, 0)}") }
""", 'unsafe_op', ''),
    ('prelude-alloc', r"""fn main() { let p = alloc(8); store64(p, 1000000, 1); println(f"{load64(p, 1000000)}") }
""", 'unsafe_op', ''),
    ('bytes-ptr', r"""fn main() { let v: Vec<u8> = [1]; store8(bytes_ptr(v), 99999999, 1) }
""", 'unsafe_op', ''),
    ('os-raw', r"""use std/os/system
fn main() { println(f"{os_read(0, 5, 10)}") }
""", 'unsafe_op', ''),
    ('os-giveback', r"""use std/os/system
fn main() { let v: Vec<i64> = [1, 2]; os_give_back(v, 4096); println("x") }
""", 'unsafe_op', ''),
    ('atomic-raw', r"""fn main() { atomic_store(9, 0, 1) }
""", 'unsafe_op', ''),
    ('neg-index', r"""fn main() { let v = [1, 2]; let i = -1; println(f"{v[i]}") }
""", 104, ''),
    ('slice-oob', r"""fn main() { let v = [1, 2]; println(f"{v[1..9].len()}") }
""", 0, '1\n'),
    ('slice-rev', r"""fn main() { let v = [1, 2, 3]; println(f"{v[2..1].len()}") }
""", 0, '0\n'),
    ('str-index', r"""fn main() { let s = "ab"; println(f"{s[9]}") }
""", 104, ''),
    ('str-slice', r"""fn main() { let s = "ab"; println(s[1..99]) }
""", 0, 'b\n'),
    ('loop-shrink', r"""fn main() { let v = [1, 2, 3, 4]; for i in 0..v.len() { v.pop(); println(f"{v[i]}") } }
""", 104, '1\n2\n'),
    ('checkfree-param', r"""checkfree fn f(v: Vec<i64>, i: i64) -> i64 = v[i]
fn main() { println(f"{f([1], 50)}") }
""", 'checkfree_violation', ''),
    ('zeros-neg', r"""fn main() { let v = Vec<i64>.zeros(-5); println(f"{v.len()} {v[0]}") }
""", 104, ''),
    ('zeros-huge', r"""fn main() { let n = 1 << 61; let v = Vec<i64>.zeros(n); println(f"{v[100000]}") }
""", 105, ''),
    ('cap-overflow', r"""fn main() { let n = (1 << 61) + 1; let v = Vec<i64>.with_cap(n); for i in 0..1000 { v.push(i) }; println("ok") }
""", 105, ''),
    ('div-zero', r"""fn f(a: i64, b: i64) -> i64 = a / b
fn main() { println(f"{f(1, 0)}") }
""", 136, ''),
    ('recursion', r"""fn f(n: i64) -> i64 = if n == 0 { 0 } else { 1 + f(n + 1) }
fn main() { println(f"{f(1)}") }
""", 139, ''),
    ('slice-push', r"""fn main() { let v = [1, 2]; let s = v[0..2]; for i in 0..100 { v.push(i) }; println(f"{s[0]}") }
""", 0, '1\n'),
    ('slice-escape', r"""fn f() -> Vec<i64> { let v = [1, 2]; return v[0..1] }
fn main() { println(f"{f()[0]}") }
""", 0, '1\n'),
    ('slice-pop', r"""fn main() { let v = [1, 2]; let s = v[1..2]; v.pop(); v.push(9); println(f"{s[0]}") }
""", 0, '9\n'),
    ('slice-growing', r"""fn main() { let v = [1, 2]; let s = v[0..1]; s.push(77); println(f"{v[1]}") }
""", 0, '2\n'),
    ('second-name', r"""fn eat(own v: Vec<i64>) { v.push(1) }
fn main() { let b = [1]; let c = b; eat(move b); println(f"{c.len()}") }
""", 0, '2\n'),
    ('second-field', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn eat(own v: Vec<i64>) { v.push(1) }
fn main() { let b = [1]; let n = N { v: b }; eat(move b); println(f"{n.v.len()}") }
""", 0, '2\n'),
    ('move-loop', r"""fn eat(own v: Vec<i64>) { v.push(1) }
fn main() { let b = [1]; for _ in 0..2 { eat(move b) } }
""", 0, ''),
    ('plain-param-changes', r"""fn f(v: Vec<i64>) { v.push(1) }
fn main() { let b = [1]; f(b); println(f"{b.len()}") }
""", 0, '2\n'),
    ('plain-param-field', r"""struct S { a: i64, t: str }
struct N { v: Vec<i64> }
fn f(s: S) { s.a = 9 }
fn main() { let b = S { a: 1, t: "" }; f(b); println(f"{b.a}") }
""", 0, '9\n'),
    ('let-changes', r"""fn main() { let b = [1]; b.push(2); println(f"{b.len()}") }
""", 0, '2\n'),
    ('mut-alias', r"""fn both(mut a: Vec<i64>, mut b: Vec<i64>) { a.push(1); b.push(2) }
fn main() { mut b = [1]; mut c = b; both(mut b, mut c); println(f"{b.len()}") }
""", 0, '3\n'),
    ('store-borrow', r"""struct K { v: Vec<i64> }
fn keep(k: K, v: Vec<i64>) { k.v = v }
fn main() { let k = K { v: [] }; let b = [1]; keep(k, b); b.push(2); println(f"{k.v.len()}") }
""", 0, '2\n'),
    ('iter-push', r"""fn main() { let v = [1]; for x in v { if v.len() < 5 { v.push(x) } }; println(f"{v.len()}") }
""", 0, '5\n'),
    ('race-struct', r"""use std/sync
struct C { n: i64 }
fn add(c: C) { for _ in 0..1000000 { c.n += 1 } }
fn main() { let c = C { n: 0 }; let a = Task.spawn(add, c); let b = Task.spawn(add, c); a.join(); b.join(); println(f"{c.n}") }
""", 0, None),
    ('race-vec', r"""use std/sync
fn add(v: Vec<i64>) { for i in 0..100000 { v.push(i) } }
fn main() { let v: Vec<i64> = []; let a = Task.spawn(add, v); let b = Task.spawn(add, v); a.join(); b.join(); println(f"{v.len()}") }
""", 0, None),
    ('race-main', r"""use std/sync
struct C { n: i64 }
fn add(c: C) { for _ in 0..1000000 { c.n += 1 } }
fn main() { let c = C { n: 0 }; let a = Task.spawn(add, c); add(c); a.join(); println(f"{c.n}") }
""", 0, '1000000\n'),
    ('race-mut', r"""use std/sync
struct C { n: i64 }
fn add(mut c: C) { for _ in 0..1000000 { c.n += 1 } }
fn main() { mut c = C { n: 0 }; let a = Task.spawn(add, c); let b = Task.spawn(add, c); a.join(); b.join(); println(f"{c.n}") }
""", 0, None),
    ('task-argtype', r"""use std/sync
struct C { n: i64 }
fn add(c: C) { println(f"{c.n}") }
fn main() { let a = Task.spawn(add, 5); a.join() }
""", 'type_mismatch', ''),
    ('parfor-race', r"""use std/sync
struct C { n: i64 }
fn work(lo: i64, hi: i64, c: C) { for _ in lo..hi { c.n += 1 } }
fn main() { let c = C { n: 0 }; par_for(0, 3000000, work, c); println(f"{c.n}") }
""", 'unsafe_op', ''),
    ('scope-race', r"""use std/sync
struct C { n: i64 }
fn add(c: C) { for _ in 0..1000000 { c.n += 1 } }
fn main() { let c = C { n: 0 }; with Scope.new() as s { s.spawn(add, c); s.spawn(add, c) }; println(f"{c.n}") }
""", 0, '0\n'),
    ('unlock-wrong', r"""use std/sync
fn main() { let m = Mutex.new(); m.unlock(); m.unlock(); println("x") }
""", 'unknown_type', ''),
    ('extern', r"""extern "libc.so.6" { fn strlen(p: i64) -> i64 }
fn main() { println(f"{strlen(5)}") }
""", 'unsafe_op', ''),
    ('simd-oob', r"""@simd fn f(v: Vec<f32>) -> f32 { return v[0..16].sum() }
fn main() { println("x") }
""", 0, 'x\n'),
    ('vec-get', r"""fn main() { let v = [1, 2]; println(f"{vec_get(v, 100000000)}") }
""", 'unsafe_op', ''),
    ('vec-set', r"""fn main() { let v = [1, 2]; vec_set(v, 100000000, 1); println("x") }
""", 'unsafe_op', ''),
    ('bytes-get', r"""fn main() { let v: Vec<u8> = [1]; println(f"{bytes_get(v, 100000000)}") }
""", 'unsafe_op', ''),
    ('join-twice', r"""use std/sync
struct C { n: i64 }
fn one(n: i64) -> i64 = n
fn main() { let a = Task.spawn(one, 5); println(f"{a.join()}"); println(f"{a.join()}") }
""", 0, '5\n5\n'),
    ('join-alias', r"""use std/sync
struct C { n: i64 }
fn one(n: i64) -> i64 = n
fn main() { let a = Task.spawn(one, 5); let b = a; println(f"{a.join()}"); println(f"{b.join()}") }
""", 0, '5\n5\n'),
    ('task-recursion', r"""use std/sync
struct C { n: i64 }
fn deep(n: i64) -> i64 = if n == 0 { 0 } else { 1 + deep(n - 1) }
fn main() { let a = Task.spawn(deep, 20000); println(f"{a.join()}") }
""", 0, '20000\n'),
    ('task-endless', r"""use std/sync
struct C { n: i64 }
fn deep(n: i64) -> i64 = if n == 0 { 0 } else { 1 + deep(n + 1) }
fn main() { let b = Task.spawn(deep, 0); b.join(); let a = Task.spawn(deep, 2); println(f"{a.join()}") }
""", 139, ''),
    ('region-slice', r"""fn main() { let v = [1, 2, 3]; mut s = v[0..1]; region { s = v[0..2] }; region { let t = v[2..3]; println(f"{s.len()} {t.len()}") }; println(f"{s.len()} {s[0]}") }
""", 0, '2 1\n2 1\n'),
    ('region-slice-push', r"""fn main() { let v = [1, 2, 3]; let all: Vec<Vec<i64>> = []; region { all.push(v[0..2]) }; region { let t = [v[1..2], v[2..3]]; println(f"{t.len()}") }; println(f"{all[0].len()} {all[0][0]}") }
""", 0, '2\n2 1\n'),
    ('slice-many', r"""fn part(v: Vec<i64>, i: i64) -> Vec<i64> = v[i..i + 1]
fn main() { let v = [1, 2, 3]; let a = part(v, 0); let b = part(v, 1); println(f"{a[0]} {b[0]}") }
""", 0, '1 2\n'),
    ('index-unknown', r"""fn f(x) -> i64 = x[2]
fn main() { println(f"{f(3)}") }
""", 'type_mismatch', ''),
    ('spawn-wrong-fn', r"""use std/sync
struct C { n: i64 }
fn two(a: i64, b: str) { println(b) }
fn main() { Task.spawn(two, 5).join() }
""", 'unknown_type', ''),
    ('channel-type', r"""use std/sync
struct C { n: i64 }
fn main() { let c = Channel.new(4); c.send("x"); let n: str = c.recv(); println(n) }
""", 'unknown_type', ''),
    ('str-from-bytes-alias', r"""fn main() { let b: Vec<u8> = [65, 66]; let s = b.to_str(); b.clear(); b.push(90); println(s) }
""", 0, 'AB\n'),
    ('fn-in-vec', r"""fn g(x: i64) -> i64 = x
fn main() { let fs = [g]; println(f"{fs[0](3)}") }
""", 0, '3\n'),
    ('map-type-mix', r"""struct S { a: i64, t: str }
fn main() { let m: Map<str, S> = {}; m["a"] = S { a: 1, t: "x" }; println(m["b"].t) }
""", 'type_mismatch', ''),
    ('big-frame', r"""use std/sync
struct C { n: i64 }
fn big(n: i64) -> i64 { let (a,b,c,d,e,f,g,h)=(n,n+1,n+2,n+3,n+4,n+5,n+6,n+7); return if n == 0 { 0 } else { big(n - 1) + a+b+c+d+e+f+g+h } }
fn main() { println(f"{Task.spawn(big, 100000).join()}") }
""", 0, '40003200000\n'),
    ('small-numbers', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { let ok: u8 = same(300) & 255; mut low: i8 = -128; low += 5; let p = P { a: ok, b: -7 }; p.b += 9; let v: Vec<u8> = [1]; v.push(same(300)); println(f"{ok} {low} {p.b} {v[1]} {take(9)}") }
""", 0, '44 -123 2 44 10\n'),
    ('small-add', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { mut a: u8 = 250; a += 10; println(f"{a}") }
""", 106, ''),
    ('small-result', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { println(f"{take(255)}") }
""", 106, ''),
    ('small-parameter', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { println(f"{take(same(300))}") }
""", 106, ''),
    ('small-field', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { let p = P { a: 1, b: 1 }; p.a = same(300); println(f"{p.a}") }
""", 106, ''),
    ('small-field-add', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { let p = P { a: 1, b: 1 }; p.b += 5000000000; println(f"{p.b}") }
""", 106, ''),
    ('small-literal', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { let p = P { a: same(300), b: 1 }; println(f"{p.a}") }
""", 106, ''),
    ('small-variant', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { let e = One(same(300)); println(match e { One(x) => f"{x}", Two => "" }) }
""", 106, ''),
    ('small-branch', r"""fn same(n: i64) -> i64 = n
struct P { a: u8, b: i32 }
enum E { One(u8), Two }
fn take(x: u8) -> u8 { return x + 1 }
fn main() { let a: u8 = if same(3) > 2 { same(300) } else { 3 }; println(f"{a}") }
""", 106, ''),
    ('small-item', r"""fn main() { let v: Vec<u8> = [300]; println(f"{v[0]}") }
""", 'out_of_range', ''),
    ('small-sum', r"""fn f(a: u8) -> i8 = a + 300
fn main() { println(f"{f(1)}") }
""", 'out_of_range', ''),
    ('fn-in-field', r"""fn g(x: i64) -> i64 = x
struct H { f: Fn<i64, i64> }
fn pick(_k: i64) -> Fn<i64, i64> = g
fn main() { let h = H { f: g }; println(f"{(h.f)(3)} {pick(1)(9)}") }
""", 0, '3 9\n'),
    ('fn-wrong-value', r"""fn g(x: i64) -> i64 = x
struct H { f: Fn<i64, i64> }
fn pick(_k: i64) -> Fn<i64, i64> = g
fn main() { let h = H { f: g }; println(f"{(h.f)("x")}") }
""", 'type_mismatch', ''),
    ('fn-wrong-type', r"""fn t(s: str) -> i64 = s.len()
fn g(x: i64) -> i64 = x
struct H { f: Fn<i64, i64> }
fn pick(_k: i64) -> Fn<i64, i64> = g
fn main() { let h = H { f: t }; println(f"{(h.f)(3)}") }
""", 'type_mismatch', ''),
    ('call-number', r"""fn main() { let v = [5]; println(f"{v[0](3)}") }
""", 'undefined_fn', ''),
    ('code-from-number', r"""fn main() { let c: Code = 5; println(f"{c}") }
""", 'type_mismatch', ''),
    ('code-to-str', r"""fn main() { let c = '(1 + 2); let s: str = c; println(s) }
""", 'type_mismatch', ''),
    ('code-to-list', r"""fn main() { let c = '(1 + 2); let s: Vec<str> = c; println(s[0]) }
""", 'type_mismatch', ''),
    ('fn-to-number', r"""fn g(x: i64) -> i64 = x
struct H { f: Fn<i64, i64> }
fn pick(_k: i64) -> Fn<i64, i64> = g
fn main() { let n: i64 = g; let h = H { f: n }; println(f"{(h.f)(3)}") }
""", 'type_mismatch', ''),
    ('unit-to-str', r"""fn n() { }
fn main() { let s: str = n(); println(s) }
""", 'type_mismatch', ''),
    ('unit-list', r"""fn n() { }
fn main() { let s = [n()]; let t: Vec<str> = s; println(t[0]) }
""", 'type_mismatch', ''),
    ('proto-as-type', r"""proto Show { fn show(self) -> str }
fn f(x: Show) -> str = x.show()
fn main() { println(f(5)) }
""", 'undefined_fn', ''),
    ('type-param', r"""fn f<T>(x: T) -> str { let s: str = x; return s }
fn main() { println(f(5)) }
""", 'type_mismatch', ''),
    ('type-param-field', r"""struct A { t: str }
fn f<T>(x: T) -> str { return x.t }
fn main() { println(f(5)) }
""", 'no_field', ''),
    ('type-param-list', r"""fn f<T>(x: T) -> T { let v: Vec<T> = [x]; return v[0] }
fn main() { let s: str = f(5); println(s) }
""", 'type_mismatch', ''),
    ('alts-wrong', r"""fn f(x: i64 | str) -> str { if x is_a str { return x }; return "n" }
fn g(x: str | i64) -> i64 | str = x
fn main() { println(f(g(5))) }
""", 0, 'n\n'),
    ('alts-narrow-changed', r"""fn main() { mut x: i64 | str = "a"; if x is_a str { x = 5; println(x) } }
""", 'type_mismatch', ''),
    ('alts-narrow-loop', r"""fn main() { mut x: i64 | str = "a"; for i in 0..3 { if x is_a str { println(x); x = i } } }
""", 0, 'a\n'),
    ('field-narrow', r"""struct A { v: i64 | str }
fn swap(a: A) { a.v = 5 }
fn main() { let a = A { v: "x" }; if a.v is_a str { swap(a); println(a.v) } }
""", 'type_mismatch', ''),
    ('map-of-alts', r"""fn main() { let v: Vec<i64 | str> = [1, "a"]; let w: Vec<str> = v; println(w[0]) }
""", 'type_mismatch', ''),
    ('list-of-more', r"""fn add(v: Vec<i64 | str>) { v.push(5) }
fn main() { let w: Vec<str> = ["a"]; add(w); println(w[1]) }
""", 'type_mismatch', ''),
    ('tuple-wrong', r"""fn f() -> (str, i64) = ("a", 1)
fn main() { let (a, b) = f(); let c: str = b; println(f"{a}{c}") }
""", 'type_mismatch', ''),
    ('tuple-size', r"""fn f() -> (str, i64) = ("a", 1)
fn main() { let (a, b, c) = f(); println(f"{a}{b}{c}") }
""", 'type_mismatch', ''),
    ('lambda-escape', r"""fn main() { let v = ["a"]; let w = v.map(|x| x.len()); let u: Vec<str> = w; println(u[0]) }
""", 'type_mismatch', ''),
    ('compare-types', r"""struct A { t: str }
struct B { n: i64 }
fn main() { println(f"{A { t: "a" } == B { n: 5 }}") }
""", 'type_mismatch', ''),
    ('embedded-zero', r"""fn main() { let b: Vec<u8> = [65, 0, 66]; let s = b.to_str(); println(f"{s.len()} {s[2]}") }
""", 104, ''),
    ('str-long-index', r"""fn main() { let s = "abc"; println(f"{s[1 << 40]}") }
""", 104, ''),
    ('list-index-big', r"""fn main() { let v = [1]; println(f"{v[1 << 61]}") }
""", 104, ''),
    ('list-set-big', r"""fn main() { let v = [1]; v[(1 << 61)] = 5; println(f"{v[0]}") }
""", 104, ''),
    ('list-set-neg', r"""fn main() { let v: Vec<u8> = [1]; v[-1] = 5; println(f"{v[0]}") }
""", 104, ''),
    ('swap-out', r"""fn main() { let v = [1, 2]; v[0] <-> v[5]; println(f"{v[0]}") }
""", 104, ''),
    ('split-at-out', r"""fn main() { let v = [1, 2]; let (a, b) = v.split_at(9); println(f"{a.len()} {b.len()} {b[0]}") }
""", 104, ''),
    ('slice-neg', r"""fn main() { let v = [1, 2]; let s = v[-3..1]; println(f"{s.len()} {s[0]}") }
""", 0, '1 1\n'),
    ('slice-far', r"""fn main() { let v = [1, 2]; let s = v[1..1 << 62]; println(f"{s.len()} {s[s.len() - 1]}") }
""", 0, '1 2\n'),
    ('text-slice-far', r"""fn main() { let s = "ab"[1..1 << 62]; println(f"{s.len()}{s}") }
""", 0, '1b\n'),
    ('text-slice-neg', r"""fn main() { let s = "ab"[-5..1]; println(f"{s.len()}{s}") }
""", 0, '1a\n'),
    ('repeat-huge', r"""fn main() { let s = "ab" * (1 << 62); println(f"{s.len()}") }
""", 105, ''),
    ('repeat-neg', r"""fn main() { let s = "ab" * -3; println(f"{s.len()}") }
""", 0, '0\n'),
    ('fill-neg', r"""fn main() { let v = Vec.fill(-5, 1); v.push(3); println(f"{v.len()}") }
""", 0, '1\n'),
    ('resize-neg', r"""fn main() { let v = [1]; v.resize(-4); v.push(2); println(f"{v.len()} {v[0]}") }
""", 'undefined_fn', ''),
    ('resize-huge', r"""fn main() { let v = [1]; v.resize(1 << 62); println(f"{v.len()}") }
""", 'undefined_fn', ''),
    ('broadcast-sizes', r"""fn main() { let a = [1, 2, 3]; let b = [1]; let c = a .+ b; println(f"{c.len()} {c[2]}") }
""", 104, ''),
    ('to-str-free', r"""fn main() { mut all: Vec<str> = []; for i in 0..3 { region { all.push(f"n{i}") } }; for x in all { println(x) } }
""", 0, 'n0\nn1\nn2\n'),
    ('region-struct', r"""struct A { t: str, v: Vec<i64> }
fn mk(i: i64) -> A = A { t: f"n{i}", v: [i, i] }
fn main() { let all: Vec<A> = []; for i in 0..3 { region { all.push(mk(i)) } }; for x in all { println(f"{x.t} {x.v[1]}") } }
""", 0, 'n0 0\nn1 1\nn2 2\n'),
    ('region-return', r"""fn f(i: i64) -> str { region { let s = f"n{i}"; return s } }
fn main() { let a = f(1); let b = f(2); println(f"{a}{b}") }
""", 0, 'n1n2\n'),
    ('region-map', r"""fn main() { let m: Map<str, str> = {}; for i in 0..50 { region { m[f"k{i}"] = f"v{i}" } }; println(f"{m["k7"]} {m["k49"]}") }
""", 'type_mismatch', ''),
    ('region-field', r"""struct A { mut t: str }
fn main() { let a = A { t: "" }; region { a.t = f"x{1 + 1}" }; region { let z = f"yyyyyy{3}"; println(z) }; println(a.t) }
""", 'parse_ident', ''),
    ('tuple-of-number', r"""fn main() { let (a, b) = 5; println(f"{a}{b}") }
""", 'type_mismatch', ''),
    ('tuple-of-list', r"""fn main() { let (a, b) = [1]; println(f"{a}{b}") }
""", 'type_mismatch', ''),
    ('tuple-of-str', r"""fn main() { let (a, b) = "x"; println(f"{a}{b}") }
""", 'type_mismatch', ''),
    ('tuple-in-loop', r"""fn main() { let v = [("a", 1)]; for p in v { let (s, n) = p; println(f"{s}{n}"); let (_x, _y, z) = p; println(f"{z}") } }
""", 'type_mismatch', ''),
    ('struct-two-files', r"""struct A { t: str }
fn main() { struct A { n: i64 }; println("x") }
""", 'parse_expr', ''),
    ('fn-shadow', r"""fn g(s: str) -> str = s
fn main() { let g = 5; println(f"{g(3)}") }
""", 'type_mismatch', ''),
    ('fn-two-args', r"""fn g(a: str, b: str) -> str = b
fn f(h: Fn<str, str>) -> str = h("x")
fn main() { println(f(g)) }
""", 'type_mismatch', ''),
    ('fn-no-args', r"""fn g() -> str = "a"
fn f(h: Fn<str, str>) -> str = h("x")
fn main() { println(f(g)) }
""", 'type_mismatch', ''),
    ('fn-result', r"""fn g(a: str) -> i64 = a.len()
fn f(h: Fn<str, str>) -> str = h("x")
fn main() { println(f(g)) }
""", 'type_mismatch', ''),
    ('fn-void-result', r"""fn g(a: str) { println(a) }
fn f(h: Fn<str, str>) -> str = h("x")
fn main() { println(f(g)) }
""", 'type_mismatch', ''),
    ('fn-untyped', r"""fn g(a) -> str = a
fn f(h: Fn<i64, str>) -> str = h(5)
fn main() { println(f(g)) }
""", 'type_mismatch', ''),
    ('fn-generic', r"""fn g<T>(a: T) -> T = a
fn f(h: Fn<i64, str>) -> str = h(5)
fn main() { println(f(g)) }
""", 'type_mismatch', ''),
    ('fn-trusted-value', r"""trusted fn g(a: ptr) -> i64 = #load64(a, 0)
fn f(h: Fn<ptr, i64>) -> i64 = h(5)
fn main() { println(f"{f(g)}") }
""", 'type_mismatch', ''),
    ('fn-trusted-raw', r"""trusted fn g(a: ptr) -> i64 = #load64(a, 0)
fn main() { let h = g; println(f"{h(5)}") }
""", 'type_mismatch', ''),
    ('fn-map-wrong', r"""fn g(a: str) -> i64 = a.len()
fn main() { println(f"{[1, 2].map(g)[0]}") }
""", 'type_mismatch', ''),
    ('fn-compare-wrong', r"""fn main() { let v = [3, 1]; println(f"{v.fold("", |a, b| b)}") }
""", 'type_mismatch', ''),
    ('unit-of-task', r"""use std/sync
struct C { n: i64 }
fn g(n: i64) { println(f"{n}") }
fn main() { let t = Task.spawn(g, 5); let s: str = t.join(); println(s) }
""", 'type_mismatch', ''),
    ('unit-in-list', r"""fn g(a: str) { println(a) }
fn main() { let t: Vec<str> = [g("z")]; println(t[0]) }
""", 'type_mismatch', ''),
    ('unit-in-tuple', r"""fn g(a: str) { println(a) }
fn f() -> (str, str) = ("a", g("b"))
fn main() { let (a, b) = f(); println(f"{a}{b}") }
""", 'type_mismatch', ''),
    ('unit-shown', r"""fn g(a: str) { println(a) }
fn main() { println(f"{g("b")}") }
""", 'no_value', ''),
    ('unit-map', r"""fn g(a: str) { println(a) }
fn main() { let v = ["a"].map(g); println(v[0]) }
""", 'type_mismatch', ''),
    ('unit-wanted', r"""fn g(a: str) -> i64 = a.len()
fn f(h: Fn<str, unit>) { h("x") }
fn main() { f(g); println("ok") }
""", 0, 'ok\n'),
    ('box-small', r"""struct Box<T> { value: T, all: Vec<T> }
impl<T> Box<T> { fn at(self, i: i64) -> T = self.all[i] }
struct N { small: u8 }
fn main() { let n = N { small: 7 }; let b: Box<i64> = Box { value: n.small, all: [1, 2, 3] }; println(f"{b.at(0)}") }
""", 0, '1\n'),
    ('box-small-other', r"""struct Box<T> { value: T, all: Vec<T> }
impl<T> Box<T> { fn at(self, i: i64) -> T = self.all[i] }
struct N { small: u8 }
fn f(b: Box<i64>) -> i64 = b.at(0)
fn main() { let n = N { small: 7 }; let b = Box { value: n.small, all: [1, 2, 3] }; println(f"{f(b)}") }
""", 'type_mismatch', ''),
    ('tuple-small', r"""struct N { small: u8 }
fn f(t: (Vec<i64>, i64)) -> i64 { let (v, _n) = t; return v[0] }
fn main() { let v: Vec<u8> = [1, 2, 3]; let t = (v, 1); println(f"{f(t)}") }
""", 'type_mismatch', ''),
    ('fn-small', r"""fn g(v: Vec<u8>) -> i64 = v.len()
fn f(h: Fn<Vec<i64>, i64>) -> i64 = h([1, 2])
fn main() { println(f"{f(g)}") }
""", 'type_mismatch', ''),
    ('copy-several', r"""struct N { either: i64 | str, v: Vec<i64 | str> }
fn main() { let n = N { either: 5, v: [1, "a"] }; let m = copy(n); n.either = "x"; n.v[0] = "y"; let first = m.v[0]; if m.either is_a str || first is_a str { println("bad") } else { println("ok") } }
""", 0, 'ok\n'),
    ('arith-0', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let m = -v; println(f"{m.len()}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-1', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let m = -s; println(m); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-2', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; v += 1; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-3', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; s += 1; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-4', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; s -= 3; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-5', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; p += 8; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-6', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; b += 1; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-7', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; p.v += 1; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-8', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; p.a += v; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-9', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; v = v * 1; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-10', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = p * 1; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-11', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = -b; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-12', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = v << 2; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-13', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = 1 << s; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-14', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = b + b; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-15', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = f % 2.0; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-16', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = f ^ f; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-17', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = v & v; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-18', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = main + 1; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-19', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = { let w = [1]; w } * 3; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-20', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = (1, 2) + 1; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'type_mismatch', ''),
    ('arith-21', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = b & (v.len() > 1); println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 0, 'true\n2 abc 1 true 1.5\n'),
    ('arith-22', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; let q = s * 2; println(f"{q}"); println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 0, 'abcabc\n2 abc 1 true 1.5\n'),
    ('arith-23', r"""struct P { a: i64, v: Vec<i64> }
fn main() { mut v = [1, 2]; mut s = "abc"; mut p = P { a: 1, v: [4] }; mut b = true; mut f = 1.5; v.len() += 1; println(f"{v.len()} {s} {p.a} {b} {f}") }
""", 'invalid_assign', ''),
    ('bare-push', r"""fn main() { let v = Vec.with_cap(2); v.push("x"); println(f"{v[0]}") }
""", 'type_mismatch', ''),
    ('bare-fill-push', r"""fn main() { let v = vec_fill(2, 0); v.push("x"); println(f"{v[2]}") }
""", 'type_mismatch', ''),
    ('bare-set', r"""fn main() { let (v, _w) = (Vec.zeros(2), 1); v[0] = "x"; println(f"{v[0]}") }
""", 'type_mismatch', ''),
]

LOCK_HEAD = r"""use std/sync
struct S { v: Vec<i64>, n: i64 }
fn same(v: Vec<i64>) -> Vec<i64> = v
fn put(a: Vec<Vec<i64>>, b: Vec<i64>) { a.push(b) }
struct Own { m: Mutex<Vec<i64>> }
impl Own { fn add(self) { with self.m.lock() as h { h.value.push(1) } } }
fn take(v: Vec<i64>) -> Vec<i64> { return v }
fn leak(m: Mutex<Vec<i64>>) -> i64 { with m.lock() as h { return h.value.len() } }
fn main() {
    let m: Mutex<Vec<i64>> = Mutex.new([1])
    let g: Mutex<Vec<Vec<i64>>> = Mutex.new([[1]])
    let k: Mutex<S> = Mutex.new(S { v: [], n: 0 })
    mut out: Vec<i64> = [5]
    let all: Vec<Vec<i64>> = []
"""

LOCKS = [
    (True, 'with m.lock() as h { h.value.push(3); println(f"{h.value.len()}") }'),
    (True, 'with m.lock() as h { let v = h.value; v.push(4); h.value = copy(v) }'),
    (True, 'with m.lock() as h { out = copy(h.value) }; println(f"{out.len()}")'),
    (True, 'with g.lock() as h { let l = [1]; l.push(2); h.value.push(l); l.push(3) }'),
    (True, 'with g.lock() as h { h.value.push([7]); h.value.push(copy(out)) }'),
    (True, 'with g.lock() as h { for x in h.value { x.push(1) } }; println(f"{g.get()[0].len()}")'),
    (True, 'with k.lock() as h { h.value.n += 1; h.value.v.push(2); h.value = S { v: h.value.v, n: 2 } }; println(f"{k.get().n}")'),
    (True, 'with k.lock() as h { let s = h.value; s.n = 4 }'),
    (True, 'with m.lock() as h { let n = h.value.len() + same(h.value).len(); println(f"{n}") }'),
    (True, 'with m.lock() as h { let t = (h.value, 1); let (a, _b) = t; a.push(1) }'),
    (True, 'let n = Mutex.new(1); with n.lock() as h { h.value += 1 }; println(f"{n.get()}")'),
    (True, 'with g.lock() as h { h.value[0] = [3, 4] }'),
    (True, 'with m.lock() as h { if h.value.len() > 0 { h.value.push(1) } else { out.push(2) } }'),
    (True, 'with m.lock() as h { all.push(copy(h.value)) }; println(f"{all.len()}")'),
    (False, 'with m.lock() as h { out = h.value }; println(f"{out.len()}")'),
    (False, 'with m.lock() as h { all.push(h.value) }; println(f"{all.len()}")'),
    (False, 'with m.lock() as h { h.value = out }'),
    (False, 'with g.lock() as h { h.value.push(out) }'),
    (False, 'with g.lock() as h { h.value[0] = out }'),
    (False, 'with g.lock() as h { put(h.value, out) }'),
    (False, 'with m.lock() as h { put(all, h.value) }; println(f"{all.len()}")'),
    (False, 'with m.lock() as h { out = same(h.value) }; println(f"{out.len()}")'),
    (False, 'with m.lock() as h { let x = h.value; out = x }; println(f"{out.len()}")'),
    (False, 'with g.lock() as h { for x in h.value { out = x } }; println(f"{out.len()}")'),
    (False, 'with g.lock() as h { let l = [1]; all.push(l); h.value.push(l) }; println(f"{all.len()}")'),
    (False, 'with g.lock() as h { let l = [1]; let j = l; h.value.push(l); all.push(j) }; println(f"{all.len()}")'),
    (False, 'with g.lock() as h { let l = [1]; h.value.push(l); all.push(l) }; println(f"{all.len()}")'),
    (False, 'with k.lock() as h { h.value = S { v: out, n: 2 } }'),
    (False, 'with k.lock() as h { h.value.v = out }'),
    (False, 'with k.lock() as h { all.push(h.value.v) }; println(f"{all.len()}")'),
    (False, 'with m.lock() as h { let t = (h.value, out); let (a, b) = t; println(f"{a.len()} {b.len()}") }'),
    (False, 'let h = m.lock(); h.value.push(1)'),
    (False, 'let h = m.lock(); h.close(); h.value.push(1)'),
    (False, 'with m.lock() as h { h.close(); h.value.push(1) }'),
    (False, 'with m.lock() as h { let j = h; j.value.push(1) }'),
    (False, 'm.lock().value.push(4)'),
    (False, 'println(f"{m.cell}")'),
    (False, 'with g.lock() as h { with m.lock() as j { h.value.push(j.value) } }'),
    (False, 'with g.lock() as h { let x = if all.len() > 0 { h.value[0] } else { out }; x.push(1); h.value[0] = x }'),
    (False, 'with g.lock() as h { h.value.push(if all.len() > 0 { [1] } else { out }) }'),
    (False, 'let __with_9 = m.lock(); let j = __with_9; j.value.push(1)'),
    (False, 'with m.lock() as h { let l = [S { v: h.value, n: 1 }]; out = l[0].v }; println(f"{out.len()}")'),
    (False, 'let (a, b) = { with m.lock() as h { (h.value, 1) } }; println(f"{a.len()} {b}")'),
    (False, 'let a = if out.len() > 0 { with m.lock() as h { h.value } } else { out }; println(f"{a.len()}")'),
    (False, 'with m.lock() as h { out, all = h.value, all }; println(f"{out.len()}")'),
    (False, 'with m.lock() as h { out <-> h.value }; println(f"{out.len()}")'),
    (False, 'let a = { with g.lock() as h { let x = h.value[0]; x } }; a.push(1)'),
    (False, 'with g.lock() as h { let x = { let y = h.value[0]; y }; out = x }; println(f"{out.len()}")'),
    (False, 'with g.lock() as h { let x = { with m.lock() as j { j.value } }; h.value.push(x) }'),
    (True, 'with g.lock() as h { let x = { let y = h.value[0]; y }; x.push(1) }'),
    (True, 'let n = { with m.lock() as h { h.value.len() } }; println(f"{n}")'),
    (True, 'let n = { with m.lock() as h { copy(h.value) } }; println(f"{n.len()}")'),
    (False, 'let f = { with m.lock() as h { take(h.value) } }; println(f"{f.len()}")'),
    (False, '}\nfn leak2(m: Mutex<Vec<i64>>) -> Vec<i64> { with m.lock() as h { return h.value }'),
    (False, '}\nfn leak3(m: Mutex<Vec<i64>>) -> Vec<i64> { with m.lock() as h { return same(h.value) }'),
    (True, 'let o = Own { m }; o.add(); o.add(); println(f"{m.get().len()}")'),
    (False, 'let o = Own { m }; with o.m.lock() as h { out = h.value }'),
]
