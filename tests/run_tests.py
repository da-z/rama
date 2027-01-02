#!/usr/bin/env python3
"""End-to-end test suite for Rama, run with stage1/rama. stage0/rama only builds it: bit-identical bootstrap, 6 string forms, versioned file-scoped extensions, ring/Lean/Rocq/Pythagoras proofs, ext/prover@0.1.0, literate doc server, spec fuzzer, syntax generator, GPU parity, incremental ELF, and pure-Rama Git."""
import glob
import hashlib
import hmac
import json
import os
import plistlib
import random
import re
import resource
import select
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

RAMA_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.environ["RAMA_HOME"] = RAMA_DIR # compilers built into a temporary folder find `std` and `ext` here
s1_bin = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(RAMA_DIR, "stage1", "rama")
ON_FREEBSD = sys.platform.startswith("freebsd")
SEED = os.path.join(RAMA_DIR, "stage0", "rama") # the small C compiler, which only has to build `stage1/`

passed = 0

def ok(msg):
    global passed
    passed += 1
    print(f"  [PASS] {msg}")

def run(cmd, cwd=None, timeout=45, env=None, input_text=None):
    return subprocess.run(
        cmd, cwd=cwd, env=env,
        input=input_text,
        stdin=subprocess.DEVNULL if input_text is None else None,
        capture_output=True, text=True, timeout=timeout,
    )

def link_apps(td):
    """Makes `td` the root of a project that can `use apps/..`."""
    open(os.path.join(td, "project.rama"), "w").close()
    if not os.path.lexists(os.path.join(td, "apps")): os.symlink(os.path.join(RAMA_DIR, "apps"), os.path.join(td, "apps"))


def check_negative(name, src, expect_err, mode="check", compiler=None, allow_unformatted=True, files={}):
    comp = compiler or s1_bin
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, "neg.rama")
        for file, text in {"neg.rama": src, **files}.items():
            with open(os.path.join(td, file), "w") as f: f.write(text)
        cmd = [comp, mode]
        if allow_unformatted and mode in ("check", "verify", "build"):
            cmd.append("--allow-unformatted")
        cmd.append(p)
        r = run(cmd, cwd=RAMA_DIR)
        assert r.returncode != 0, f"NEGATIVE TEST FAILED (unexpectedly accepted by {comp}): {name}\nstdout={r.stdout}\nstderr={r.stderr}"
        assert expect_err in r.stderr, f"NEGATIVE TEST WRONG ERROR ({name}, {comp}): expected '{expect_err}' in:\n{r.stderr}"
        ok(f"break-gate [{os.path.basename(comp)}] {name} -> [{expect_err}]")

def build_and_run(name, src, expect_out=None, expect_rc=0, compiler=None):
    comp = compiler or s1_bin
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, "prog.rama")
        out = os.path.join(td, "prog")
        with open(p, "w") as f:
            f.write(src)
        r = run([comp, "build", "--allow-unformatted", p, "-o", out], cwd=RAMA_DIR)
        assert r.returncode == 0, f"build failed ({name}, {comp}): {r.stderr}"
        rr = run([out], cwd=td)
        assert rr.returncode == expect_rc, f"rc mismatch ({name}, {comp}): got {rr.returncode}, expected {expect_rc}\nstdout={rr.stdout}\nstderr={rr.stderr}"
        if expect_out is not None:
            assert rr.stdout.strip() == expect_out, f"stdout mismatch ({name}, {comp}): got {rr.stdout!r}, expected {expect_out!r}"
        ok(f"[{os.path.basename(comp)}] {name}")

def run_proof_break_gates(comp):
    check_negative("bogus_refl",
        "proof bad() : Eq(1, 2) { refl }\nfn main() -> i64 { return 0 }",
        "proof_refl", mode="prove", compiler=comp)
    check_negative("sorry_hole_rejected",
        "proof bad() : Eq(1, 2) { sorry }\nfn main() -> i64 { return 0 }",
        "proof_hole", mode="prove", compiler=comp)
    check_negative("axiom_rejected",
        "axiom magic() : Eq(1, 2)\nfn main() -> i64 { return 0 }",
        "axiom_forbidden", mode="prove", compiler=comp)
    check_negative("non_terminating_total_fn",
        "inductive N { Z, S(k: N) }\ntotal fn loop_f(n: N) -> N { return loop_f(n) }\nfn main() -> i64 { return 0 }",
        "not_structural", mode="prove", compiler=comp)
    check_negative("total_fn_zero_param_rec",
        "total fn inf() -> i64 { return inf() }\nfn main() -> i64 { return 0 }",
        "not_structural", mode="prove", compiler=comp)
    check_negative("total_fn_while_loop",
        "total fn spin(x: i64) -> i64 { while true { } return x }\nfn main() -> i64 { return 0 }",
        "not_structural", mode="prove", compiler=comp)
    check_negative("total_fn_mutual_rec",
        "inductive N { Z, S(k: N) }\ntotal fn a(n: N) -> N { return b(n) }\ntotal fn b(n: N) -> N { return a(n) }\nfn main() -> i64 { return 0 }",
        "not_structural", mode="prove", compiler=comp)
    check_negative("circular_proof_rejected",
        "inductive N { Z, S(k: N) }\nproof bad(n: N) : Eq(0, 1) { bad(n) }\nfn main() -> i64 { return 0 }",
        "non_structural_induction", mode="prove", compiler=comp)
    check_negative("proof_non_exhaustive",
        "inductive N { Z, S(k: N) }\nproof bad(n: N) : Eq(n, Z) { match n { Z => refl } }\nfn main() -> i64 { return 0 }",
        "proof_non_exhaustive", mode="prove", compiler=comp)
    check_negative("invalid_omega",
        "proof bad(x: Int, y: Int, h: x <= y) : x + 2 <= y { omega }\nfn main() -> i64 { return 0 }",
        "proof_omega", mode="prove", compiler=comp)
    check_negative("untyped_empty_elim",
        "inductive Empty {}\nproof elim(e: Empty) : False { match e {} }\nproof boom() : False { elim(0) }\nfn main() -> i64 { return 0 }",
        "proof_type_mismatch", mode="prove", compiler=comp)
    check_negative("out_of_order_hyp_subst",
        "proof f(a: i64, h: Eq(b, 0), b: i64) : Eq(b, 0) { h }\nproof bad(b: i64, h0: Eq(b, 0)) : Eq(1, 0) { f(0, h0, 1) }\nfn main() -> i64 { return 0 }",
        "proof_mismatch", mode="prove", compiler=comp)
    check_negative("match_var_capture_shadow",
        "inductive N { Z, S(k: N) }\ntotal fn pred(x: N) -> N { match x { Z => Z, S(k) => k } }\nproof bad(x: N, y: N, h: Eq(y, Z)) : Eq(pred(x), Z) { match x { Z => refl, S(y) => h } }\nfn main() -> i64 { return 0 }",
        "proof_shadow_capture", mode="prove", compiler=comp)
    check_negative("alternating_recursion_proof",
        "inductive N { Z, S(k: N) }\ntotal fn add(a: N, b: N) -> N { match a { Z => b, S(k) => S(add(k, b)) } }\nproof bad(a: N, b: N, h: Eq(add(a, b), S(Z))) : False { match a { Z => match b { Z => absurd(h), S(b1) => bad(S(Z), b1, h) }, S(a1) => bad(a1, S(b), h) } }\nfn main() -> i64 { return 0 }",
        "non_structural_induction", mode="prove", compiler=comp)
    check_negative("unary_bang_not_stripped",
        "proof bad() : Eq(!true, true) { refl }\nfn main() -> i64 { return 0 }",
        "proof_refl", mode="prove", compiler=comp)
    check_negative("unsupported_str_in_proof",
        'proof bad() : Eq("a", "b") { refl }\nfn main() -> i64 { return 0 }',
        "proof_unsupported_term", mode="prove", compiler=comp)
    check_negative("pattern_arity_mismatch_in_proof",
        "inductive N { Z, S(k: N) }\nproof bad(n: N) : Eq(n, n) { match n { Z => refl, S(a, b) => refl } }\nfn main() -> i64 { return 0 }",
        "proof_pattern_arity", mode="prove", compiler=comp)
    check_negative("false_ring_identity",
        "proof bad(a: i64, b: i64) : Eq(a * a + b * b, (a + b) * (a + b)) { ring }\nfn main() -> i64 { return 0 }",
        "proof_ring", mode="prove", compiler=comp)
    check_negative("false_pythagoras_hyp",
        "proof bad(a: i64, b: i64, c: i64, h: Eq((a + b) * (a + b), c * c + a * b)) : Eq(a * a + b * b, c * c) { ring }\nfn main() -> i64 { return 0 }",
        "proof_ring", mode="prove", compiler=comp)
    # Critical #1 regression: ring partial-mutation rollback on overflow must reject `evil`!
    check_negative("ring_partial_mutation_overflow_exploit",
        "proof evil(u: i64, v: i64, y: i64, h1: Eq(2 + (200000000 * y + 200000000 * y) + 2 * u, 0), h2: Eq(2 * u, 2 * v)) : Eq(2 * u + 2, 2 * v) { ring }\nfn main() -> i64 { return 0 }",
        "proof_ring", mode="prove", compiler=comp)
    # Critical #4 regression: path traversal & empty version in `use` rejected fail-closed!
    check_negative("use_version_path_traversal",
        "use ext/json@../../../tmp/evil\nfn main() -> i64 { return 0 }",
        "invalid_use_spec", compiler=comp)
    check_negative("use_empty_version_suffix",
        "use ext/json@\nfn main() -> i64 { return 0 }",
        "invalid_use_spec", compiler=comp)
    # Critical #7 regression: malformed runtime JSON must terminate without infinite loop!
    build_and_run("json_malformed_terminates", """
use ext/json@0.1.0 as json
fn main() -> i64 {
    let bad = json.parse("[abc]")
    println(if bad is_a json.DataError { bad.message() } else { "no error" })
    return 0
}
""", expect_out="line 1, column 2: this is not a JSON value", compiler=comp)
    # The time grows with the length of the text, not with its square: 700 KB took minutes.
    build_and_run("json_long_text", """
use ext/json@0.1.0 as json
fn main() {
    let text = Vec<u8>.with_cap(800000)
    text.append("[0")
    for _ in 0..100000 { text.append(", 12345") }
    text.append(r#", "a", {"n": [1]}]"#)
    let start = clock_ns()
    let v = json.parse(text.to_str())
    let took = (clock_ns() - start) / 1000000
    if v is_a json.DataError { println(v.message()) }
    else { println(f"{v.len()} {v.items()[2].int_or(0)} {v.at(100001).text_or("")} {v.at(100002).get("n").at(0).int_or(7)} {v.get("x").int_or(7)} {took < 2000}") }
}
""", expect_out="100003 12345 a 1 7 true", compiler=comp)
    # Canonical Lean 4 / Rocq / Pythagoras benchmark suite (34 theorems, 0 axioms, 0 holes)
    rcan = run([comp, "prove", f"{RAMA_DIR}/spec/canonical_proofs.rama"], cwd=RAMA_DIR)
    assert rcan.returncode == 0 and "40 theorem(s) proved, 0 axiom(s), 0 hole(s)" in rcan.stdout, f"canonical_proofs failed ({comp}): {rcan.stdout} {rcan.stderr}"
    ok(f"[{os.path.basename(comp)}] spec/canonical_proofs.rama (40 theorems: Pythagoras + Euclid + Lean 4 NNG + Rocq Lists + -O2 soundness)")
    rspec = run([comp, "prove", f"{RAMA_DIR}/spec/rama_spec.rama"], cwd=RAMA_DIR)
    assert rspec.returncode == 0 and "9 theorem(s) proved, 0 axiom(s), 0 hole(s)" in rspec.stdout, f"rama_spec failed ({comp}): {rspec.stdout} {rspec.stderr}"
    ok(f"[{os.path.basename(comp)}] spec/rama_spec.rama (literate Language Specification proved)")
    check_negative("ring_rejects_false",
        "proof bogus(a: i64, b: i64) : Eq((a + b) * (a + b), a * a + b * b) { ring }\nfn main() -> i64 { return 0 }",
        "error[", compiler=comp)
    check_negative("lexer_rejects_i64_wraparound_in_proof",
        "proof bogus_wrap() : Eq(18446744073709551616, 0) { refl }\nfn main() -> i64 { return 0 }",
        "int_overflow", compiler=comp)
    rrune = run([comp, "prove", f"{RAMA_DIR}/apps/rune/spec.rama"], cwd=RAMA_DIR)
    assert rrune.returncode == 0 and "50 theorem(s) proved, 0 axiom(s), 0 hole(s)" in rrune.stdout, f"rune spec failed ({comp}): {rrune.stdout} {rrune.stderr}"
    ok(f"[{os.path.basename(comp)}] apps/rune/spec.rama (50 Rune UI proofs: layout, springs, color, ARIA, idle, hit-index, clip, scroll, caret)")
    check_negative("goose_checkfree_rejects_fstr",
        '@noheap\nfn bad(x: i64) -> str { return f"v={x}" }\nfn main() -> i64 { return 0 }',
        "takes_memory", compiler=comp)
    build_and_run("impl_may_need_less", """
proto A { fn fa() -> i64 }
proto B { fn fb() -> i64 }
proto T { fn m(x: i64) -> i64 needs { A, B } }
struct S { v: i64 }
impl T for S { fn m(x: i64) -> i64 needs { A } { return x + 1 } }
fn main() -> i64 { print_int(42); return 0 }
""", expect_out="42", compiler=comp)
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, "pos_proof.rama")
        with open(p, "w") as f:
            f.write(
                "proof swap_lemma(a: i64, b: i64) : Eq(a + b, a + b) { refl }\n"
                "proof use_swap(a: i64, b: i64) : Eq(b + a, b + a) { swap_lemma(b, a) }\n"
                "proof bang_true() : Eq(!true, false) { refl }\n"
                "proof bang_false() : Eq(!false, true) { refl }\n"
                "fn main() -> i64 { return 0 }\n"
            )
        r = run([comp, "prove", p], cwd=RAMA_DIR)
        assert r.returncode == 0 and "4 theorem(s) proved" in r.stdout, f"pos proof failed ({comp}): {r.stdout} {r.stderr}"
        ok(f"[{os.path.basename(comp)}] simultaneous swap + unary `!` proofs")

def run_codegen_and_string_regressions(comp):
    # All 6 string literal forms: standard, multiline, f-string, multiline f-string, raw, raw multiline
    build_and_run("six_string_forms", '''
fn main() -> i64 {
    let s1 = "a\\nb"
    let s2 = r"a\\nb"
    let s3 = r#"quote "ok" \\raw\\"#
    let s4 = """
l1
l2"""
    let x = 9
    let s5 = f"""
x={x}
y={x + 1}"""
    let s6 = r"""
raw\\nline"""
    println(f"{str_len(s1)}|{s2}|{s3}|{str_len(s4)}|{s5}|{s6}")
    return 0
}
''', expect_out='3|a\\nb|quote "ok" \\raw\\|5|x=9\ny=10|raw\\nline', compiler=comp)

    # 12-field struct literal (offset 80 = 0x50)
    build_and_run("struct_12_fields_0x50", """
struct Big12 {
    f0: i64, f1: i64, f2: i64, f3: i64, f4: i64, f5: i64,
    f6: i64, f7: i64, f8: i64, f9: i64, f10: i64, f11: i64
}
fn main() -> i64 {
    let b = Big12 {
        f0: 1, f1: 2, f2: 3, f3: 4, f4: 5, f5: 6,
        f6: 7, f7: 8, f8: 9, f9: 10, f10: 110, f11: 120
    }
    print_int(b.f0 + b.f10 + b.f11)
    return 0
}
""", expect_out="231", compiler=comp)

    # Region chunk growth (>16 MiB) + early return restoring region & provide
    build_and_run("region_growth_and_early_return", """
proto S { fn val() -> i64 }
struct S1 { x: i64 }
struct S2 { x: i64 }
impl S for S1 { fn val() -> i64 { return 11 } }
impl S for S2 { fn val() -> i64 { return 22 } }
fn read_s() -> i64 needs { S } { return S.val() }
fn early_prov() -> i64 needs { S } {
    provide { S = S2 } { return read_s() }
}
trusted fn early_reg() -> i64 {
    region r {
        let big = ds_alloc(18000000)
        store64(big, 0, 77)
        return load64(big, 0)
    }
}
trusted fn main() -> i64 {
    let m0 = ds_mark()
    let v1 = early_reg()
    let m1 = ds_mark()
    let p = ds_alloc(64)
    store64(p, 0, 5)
    mut r_out = 0
    provide { S = S1 } {
        let inner = early_prov()
        let outer = read_s()
        r_out = inner * 100 + outer
    }
    if m0 != m1 { return 9 }
    print_int(v1 + load64(p, 0) + r_out)
    return 0
}
""", expect_out="2293", compiler=comp)

    # 7-argument direct call & 7-argument service call
    build_and_run("seven_arg_and_service_call", """
proto Calc { fn sum7(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) -> i64 }
struct ImplCalc { z: i64 }
impl Calc for ImplCalc {
    fn sum7(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) -> i64 {
        return a + b + c + d + e + f + g
    }
}
fn add7(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) -> i64 {
    return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7
}
fn call_calc() -> i64 needs { Calc } { return Calc.sum7(1, 2, 3, 4, 5, 6, 7) }
fn main() -> i64 {
    let d1 = add7(1, 2, 3, 4, 5, 6, 7)
    mut d2 = 0
    provide { Calc = ImplCalc } { d2 = call_calc() }
    print_int(d1 * 100 + d2)
    return 0
}
""", expect_out="14028", compiler=comp)

    # Chained struct field access + multi-needs + runtime requires/ensures + Datalog join
    build_and_run("chained_field_type_resolution", """
struct Decoy { x: i64, y: i64 }
struct Inner { pad0: i64, pad1: i64, x: i64 }
struct Outer { pad: i64, inner: Inner }
fn make_inner(v: i64) -> Inner { return Inner { pad0: 1, pad1: 2, x: v } }
fn main() -> i64 {
    let o = Outer { pad: 9, inner: make_inner(42) }
    print_int(o.inner.x + make_inner(58).x)
    return 0
}
""", expect_out="100", compiler=comp)

    build_and_run("multi_needs_both_provided", """
proto A { fn fa() -> i64 }
proto B { fn fb() -> i64 }
struct IA { x: i64 }
struct IB { x: i64 }
impl A for IA { fn fa() -> i64 { return 30 } }
impl B for IB { fn fb() -> i64 { return 12 } }
fn both() -> i64 needs { A, B } { return A.fa() + B.fb() }
fn main() -> i64 {
    mut r = 0
    provide { A = IA, B = IB } { r = both() }
    print_int(r)
    return 0
}
""", expect_out="42", compiler=comp)

    build_and_run("requires_pass_and_ensures_pass", """
fn safe_inc(x: i64) -> i64 requires x >= 0 ensures result > x { return x + 1 }
fn main() -> i64 { print_int(safe_inc(41)); return 0 }
""", expect_out="42", compiler=comp)
    build_and_run("requires_violation_exits_101", """
fn pos_only(x: i64) -> i64 requires x > 0 { return x }
fn main() -> i64 { return pos_only(0) }
""", expect_rc=101, compiler=comp)
    build_and_run("ensures_violation_exits_102", """
fn bad_post(x: i64) -> i64 ensures result > 100 { return x }
fn main() -> i64 { return bad_post(5) }
""", expect_rc=102, compiler=comp)

    build_and_run("datalog_variable_binding_join", """
fact p(20, 10)
fact q(30, 20)
rule rev(z, x) :- p(y, x), q(z, y)
fn main() -> i64 {
    let a = query rev(30, 10)
    let b = query rev(10, 30)
    println(f"{a} {b}")
    return 0
}
""", expect_out="true false", compiler=comp)

    # Negative sema/lex/extension break-gates
    check_negative("checkfree_requires_true_no_bypass",
        "checkfree fn bad(xs: ptr) -> i64 requires true { mut s = 0; for i in 0..10 { s += xs[i] } return s }\nfn main() -> i64 { return 0 }",
        "checkfree_violation", compiler=comp)
    check_negative("assign_undeclared_var",
        "fn main() -> i64 { ghost_x = 5; return 0 }",
        "undefined_var", compiler=comp)
    check_negative("multi_needs_missing_second",
        "proto A { fn fa() -> i64 }\nproto B { fn fb() -> i64 }\nstruct IA { x: i64 }\nimpl A for IA { fn fa() -> i64 { return 1 } }\nfn both() -> i64 needs { A, B } { return A.fa() + B.fb() }\nfn main() -> i64 { provide { A = IA } { return both() } }",
        "missing_provider", compiler=comp)
    check_negative("unterminated_block_comment",
        "fn main() -> i64 { /* unterminated\n",
        "unterminated_comment", compiler=comp)
    check_negative("immutable_borrow_rejected",
        "fn inc(mut x: i64) -> i64 { return x }\nfn main() -> i64 { let a = 1; return inc(a) }",
        "immutable_borrow", compiler=comp)
    check_negative("json_ext_bad_key_rejected",
        "use ext/json@0.1.0 as json\nfn main() -> i64 { let v = json! { { unquoted: 1 } }; return 0 }",
        "dsl_error", compiler=comp)
    check_negative("xml_ext_mismatched_tag_rejected",
        "use ext/xml@0.1.0\nfn main() -> i64 { let x = xml! { <a><b>hi</a></b> }; return 0 }",
        "dsl_error", compiler=comp)
    check_negative("sql_ext_type_error_rejected",
        "use ext/sql@0.1.0\nfn main() -> i64 { let _ = sql! { CREATE TABLE u (id INT, name TEXT); INSERT INTO u VALUES ('bad', 'Ada'); }; return 0 }",
        "dsl_error", compiler=comp)

def run_versioned_ext_coexistence(comp):
    """Verify two files in one binary pin incompatible major versions (@1.0.0 vs @2.0.0) of the same extension, and mismatch fails closed."""
    with tempfile.TemporaryDirectory() as td:
        for ver in ("1.0.0", "2.0.0", "3.0.0"):
            os.makedirs(os.path.join(td, "ext", "calc", ver))
        with open(os.path.join(td, "ext", "calc", "1.0.0", "ext.rama"), "w") as f:
            f.write(
                'pub comptime fn ext_version() -> str { return "1.0.0" }\n'
                'pub comptime fn ext_dsl_name() -> str { return "calc" }\n'
                'pub comptime fn ext_dsl(name: str, body: str) -> str {\n'
                '    let t = str_trim(body)\n'
                '    let sp = str_find_byte(t, 0, \'+\')\n'
                '    let a = str_trim(str_slice(t, 0, sp))\n'
                '    let b = str_trim(str_slice(t, sp + 1, str_len(t) - sp - 1))\n'
                '    return f"(({a}) + ({b}))"\n'
                '}\n'
            )
        with open(os.path.join(td, "ext", "calc", "2.0.0", "ext.rama"), "w") as f:
            f.write(
                'pub comptime fn ext_version() -> str { return "2.0.0" }\n'
                'pub comptime fn ext_dsl_name() -> str { return "calc" }\n'
                'pub comptime fn ext_dsl(name: str, body: str) -> str {\n'
                '    let t = str_trim(body)\n'
                '    let sp = str_find_byte(t, 0, \'*\')\n'
                '    let a = str_trim(str_slice(t, 0, sp))\n'
                '    let b = str_trim(str_slice(t, sp + 1, str_len(t) - sp - 1))\n'
                '    return f"(({a}) * ({b}) + 100)"\n'
                '}\n'
            )
        with open(os.path.join(td, "ext", "calc", "3.0.0", "ext.rama"), "w") as f:
            f.write(
                'pub comptime fn ext_version() -> str { return "1.0.0" }\n'
                'pub comptime fn ext_dsl_name() -> str { return "calc" }\n'
                'pub comptime fn ext_dsl(name: str, body: str) -> str { return body }\n'
            )
        os.makedirs(os.path.join(td, "ext", "calc", "4.0.0"))
        with open(os.path.join(td, "ext", "calc", "4.0.0", "ext.rama"), "w") as f:
            f.write(
                'pub comptime fn ext_dsl_name() -> str { return "calc" }\n'
                'pub comptime fn ext_dsl(name: str, body: str) -> str { return body }\n'
            )
        with open(os.path.join(td, "mod_v1.rama"), "w") as f:
            f.write("use ext/calc@1.0.0\npub fn compute_v1(x: i64) -> i64 { return calc! { x + 7 } }\n")
        with open(os.path.join(td, "mod_v2.rama"), "w") as f:
            f.write("use ext/calc@2.0.0\npub fn compute_v2(x: i64) -> i64 { return calc! { x * 7 } }\n")
        with open(os.path.join(td, "main.rama"), "w") as f:
            f.write('use mod_v1\nuse mod_v2\nfn main() -> i64 {\n    println(f"{compute_v1(5)}|{compute_v2(5)}")\n    return 0\n}\n')
        with open(os.path.join(td, "bad_ver.rama"), "w") as f:
            f.write("use ext/calc@3.0.0\nfn main() -> i64 { return calc! { 1 } }\n")
        with open(os.path.join(td, "missing_ver.rama"), "w") as f:
            f.write("use ext/calc@4.0.0\nfn main() -> i64 { return calc! { 1 } }\n")

        out = os.path.join(td, "mv_bin")
        env = os.environ.copy()
        env["RAMA_HOME"] = RAMA_DIR
        r = run([comp, "build", "--allow-unformatted", "main.rama", "-o", out], cwd=td, env=env)
        assert r.returncode == 0, f"multi-version build failed ({comp}): {r.stderr}"
        rr = run([out], cwd=td)
        assert rr.returncode == 0 and rr.stdout.strip() == "12|135", f"multi-version output mismatch ({comp}): {rr.stdout!r}"

        rb = run([comp, "check", "--allow-unformatted", "bad_ver.rama"], cwd=td, env=env)
        assert rb.returncode != 0 and "ext_version_mismatch" in rb.stderr, f"version mismatch not rejected ({comp}): {rb.stderr}"
        rm = run([comp, "check", "--allow-unformatted", "missing_ver.rama"], cwd=td, env=env)
        assert rm.returncode != 0 and "ext_version_mismatch" in rm.stderr, f"missing ext_version() not rejected ({comp}): {rm.stderr}"
        ok(f"[{os.path.basename(comp)}] file-scoped multi-version coexistence (@1.0.0 + @2.0.0 -> 12|135) + ext_version_mismatch (wrong & missing)")

def run_lsp_tests(b2, td):
    """Test self-hosted pure-Rama `rama lsp` over JSON-RPC stdio."""
    lsp_proc = subprocess.Popen(
        [b2, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=RAMA_DIR
    )
    try:
        def lsp_send(obj):
            body = json.dumps(obj).encode("utf-8")
            lsp_proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
            lsp_proc.stdin.flush()

        def read_exact_to(n, timeout=10.0):
            buf = bytearray()
            deadline = time.monotonic() + timeout
            fd = lsp_proc.stdout.fileno()
            while len(buf) < n:
                rem = max(0.05, deadline - time.monotonic())
                ready, _, _ = select.select([fd], [], [], rem)
                assert ready, "LSP read timed out"
                chunk = os.read(fd, n - len(buf))
                assert chunk, f"LSP EOF: {lsp_proc.stderr.read().decode()}"
                buf.extend(chunk)
            return bytes(buf)

        def lsp_recv():
            hdr = bytearray()
            while not hdr.endswith(b"\r\n\r\n"):
                hdr.extend(read_exact_to(1))
            cl = next(int(l.split(":", 1)[1].strip()) for l in hdr.decode().splitlines() if l.lower().startswith("content-length:"))
            return json.loads(read_exact_to(cl).decode("utf-8"))

        def decode_sem(src, data, legend):
            lines = src.splitlines()
            out = {}
            ln_i = col_i = 0
            for k in range(0, len(data), 5):
                dl, dc, ll, tt, _ = data[k:k+5]
                ln_i += dl
                col_i = col_i + dc if dl == 0 else dc
                out.setdefault(lines[ln_i][col_i:col_i+ll], set()).add(legend[tt])
            return out

        lsp_send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {"general": {"positionEncodings": ["utf-8"]}}}})
        caps = lsp_recv()["result"]["capabilities"]
        assert caps["positionEncoding"] == "utf-8"
        legend = caps["semanticTokensProvider"]["legend"]["tokenTypes"]
        lsp_send({"jsonrpc": "2.0", "method": "initialized", "params": {}})

        # 1. atelier! + proofs: 0 diags, ext_highlight, symbols, hover, definition
        art_p = os.path.join(td, "lsp_art.rama")
        art_s = (
            'use ext/atelier@0.1.0\n\n'
            'inductive FibNat { FZ, FS(FibNat) }\n\n'
            'total fn nat_six() -> FibNat { return FS(FS(FS(FS(FS(FS(FZ)))))) }\n\n'
            '/// The 6th Fibonacci index is its own normal form.\n'
            'proof fib_six_is_six() : Eq(nat_six(), FS(FS(FS(FS(FS(FS(FZ))))))) { refl }\n\n'
            'fn main() {\n'
            '    let svg = atelier! {\n'
            '        canvas 100 x 100\n'
            '        paper #F5EFE4 -> #E7DCCA\n'
            '        layer at (50, 50) {\n'
            '            arc (0, 0) r 20 from -32deg to 148deg fill #141417\n'
            '            path stroke #141417 1 { M (0, 0) -- (10, 10) }\n'
            '        }\n'
            '    }\n'
            '    println(svg)\n'
            '}\n'
        )
        art_u = "file://" + art_p
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": art_u, "languageId": "rama", "version": 1, "text": art_s}
        }})
        assert lsp_recv()["params"]["diagnostics"] == []
        lsp_send({"jsonrpc": "2.0", "id": 2, "method": "textDocument/semanticTokens/full", "params": {"textDocument": {"uri": art_u}}})
        by_tok = decode_sem(art_s, lsp_recv()["result"]["data"], legend)
        assert "macro" in by_tok.get("atelier!", set()) and "function" in by_tok.get("paper", set()) and "function" in by_tok.get("layer", set()) and "function" in by_tok.get("path", set()) and "keyword" in by_tok.get("deg", set()) and "operator" in by_tok.get("--", set()) and "string" in by_tok.get("#141417", set())
        lsp_send({"jsonrpc": "2.0", "id": 3, "method": "textDocument/documentSymbol", "params": {"textDocument": {"uri": art_u}}})
        syms = lsp_recv()["result"]
        assert any(s["name"] == "fib_six_is_six" for s in syms)
        for s in syms:
            assert s["selectionRange"]["start"]["character"] >= s["range"]["start"]["character"]
            assert s["selectionRange"]["end"]["character"] <= s["range"]["end"]["character"]
        art_lines = art_s.splitlines()
        fib_ln = next(i for i, l in enumerate(art_lines) if "proof fib_six_is_six" in l)
        lsp_send({"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition", "params": {
            "textDocument": {"uri": art_u}, "position": {"line": fib_ln, "character": art_lines[fib_ln].index("nat_six") + 1}
        }})
        assert "total fn nat_six" in art_lines[lsp_recv()["result"]["range"]["start"]["line"]]
        lsp_send({"jsonrpc": "2.0", "id": 5, "method": "textDocument/hover", "params": {
            "textDocument": {"uri": art_u}, "position": {"line": fib_ln, "character": art_lines[fib_ln].index("fib_six_is_six") + 1}
        }})
        assert "6th Fibonacci" in lsp_recv()["result"]["contents"]["value"]

        # 2. sql! + clj! dynamic semantic tokens + canonical formatting + didChange broken proof + didClose
        poly_u = "file://" + os.path.join(td, "lsp_poly.rama")
        poly_s = (
            "use ext/sql@0.1.0\nuse ext/clj@0.1.0\n"
            "clj! { (defn twice ^i64 [x] (* 2 x)) }\n"
            "fn main() -> i64 {\nlet _r = sql! { CREATE TABLE t (id INT); SELECT id FROM t; }\nreturn 0\n}\n"
        )
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": poly_u, "languageId": "rama", "version": 1, "text": poly_s}
        }})
        assert lsp_recv()["params"]["diagnostics"] == []
        lsp_send({"jsonrpc": "2.0", "id": 6, "method": "textDocument/semanticTokens/full", "params": {"textDocument": {"uri": poly_u}}})
        ptok = decode_sem(poly_s, lsp_recv()["result"]["data"], legend)
        assert "keyword" in ptok.get("SELECT", set()) and "type" in ptok.get("INT", set())
        assert "keyword" in ptok.get("defn", set()) and "function" in ptok.get("twice", set()) and "type" in ptok.get("^i64", set()), ptok
        lsp_send({"jsonrpc": "2.0", "id": 7, "method": "textDocument/formatting", "params": {
            "textDocument": {"uri": poly_u}, "options": {"tabSize": 4, "insertSpaces": True}
        }})
        edits = lsp_recv()["result"]
        assert len(edits) == 1 and "    let _r = sql!" in edits[0]["newText"]
        # `sql!(db) { ... }`: arguments stay Rama code, the body uses the extension's SQL definition
        sql_u = poly_u + ".sql3.rama"
        sql_s = 'use ext/sqlite@0.1.0\n\nfn f(db: SqliteDb, nm: str) -> Vec<SqlRow> {\n    return sql!(db) { SELECT n FROM t WHERE n = $nm:TEXT; }\n}\n\n@sql.Table struct T { n: str }\n\nfn main() {}\n'
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": sql_u, "languageId": "rama", "version": 1, "text": sql_s}
        }})
        d_sql = lsp_recv()["params"]["diagnostics"]; assert d_sql == [], d_sql
        lsp_send({"jsonrpc": "2.0", "id": 8, "method": "textDocument/semanticTokens/full", "params": {"textDocument": {"uri": sql_u}}})
        stok = decode_sem(sql_s, lsp_recv()["result"]["data"], legend)
        assert "keyword" in stok.get("SELECT", set()), stok
        assert "sql!" in stok and "db" in stok and "$nm:TEXT" in stok, stok
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": {"uri": poly_u, "version": 2},
            "contentChanges": [{"text": "proof bad() : Eq(1, 2) { refl }\nfn main() -> i64 { return 0 }\n"}]
        }})
        d_bad = lsp_recv()["params"]["diagnostics"]
        assert len(d_bad) >= 1 and d_bad[0]["code"] == "proof_refl"
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {"textDocument": {"uri": poly_u}}})
        assert lsp_recv()["params"]["diagnostics"] == []

        # 3. File-scoped extension isolation: `clj!` in file A must not leak into file B
        ga_u = "file://" + os.path.join(td, "iso_a.rama")
        gb_u = "file://" + os.path.join(td, "iso_b.rama")
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": ga_u, "languageId": "rama", "version": 1, "text": "use ext/clj@0.1.0\n\nclj! { (defn f [n] n) }\n\nfn main() -> i64 {\n    return f(0)\n}\n"}
        }})
        assert lsp_recv()["params"]["diagnostics"] == []
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": gb_u, "languageId": "rama", "version": 1, "text": "clj! { (defn g [n] n) }\n\nfn main() -> i64 {\n    return g(0)\n}\n"}
        }})
        assert lsp_recv()["params"]["diagnostics"] != [], "`clj!` leaked across LSP buffers!"

        # 4. Module prefixes: names after `json.` come from that module
        for name, text in MODULE_FILES.items():
            with open(os.path.join(td, name), "w") as f: f.write(text)
        mod_u = "file://" + os.path.join(td, "lsp_modules.rama")
        mod_s = ('use json as json\nuse html as html\n\nfn escape(s: str) -> str = s\n\n'
                 'fn main() {\n    println(escape(html.escape(json.escape("x"))))\n}\n')
        mod_lines = mod_s.splitlines()
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": mod_u, "languageId": "rama", "version": 1, "text": mod_s}
        }})
        d_mod = lsp_recv()["params"]["diagnostics"]; assert d_mod == [], d_mod
        def at(method, needle, offset):
            lsp_send({"jsonrpc": "2.0", "id": 9, "method": "textDocument/" + method, "params": {
                "textDocument": {"uri": mod_u}, "position": {"line": 6, "character": mod_lines[6].index(needle) + offset}}})
            return lsp_recv()["result"]
        for needle, offset, file, line in [("json.escape", 7, "json.rama", "pub fn escape"), ("html.escape", 7, "html.rama", "pub fn escape"),
                                           ("escape(html", 2, "lsp_modules.rama", "fn escape"), ("json.escape", 1, "json.rama", "")]:
            loc = at("definition", needle, offset)
            assert loc and loc["uri"].endswith("/" + file), (needle, loc)
            text = MODULE_FILES.get(file, mod_s).splitlines()[loc["range"]["start"]["line"]]
            assert text.startswith(line), (needle, text)
        assert "fn escape(s: str) -> str" in at("hover", "html.escape", 6)["contents"]["value"]
        labels = [c["label"] for c in at("completion", "json.escape", 5)]
        assert labels == ["LIMIT", "Page", "Color", "escape", "twice", "pick"], labels # not the private `helper`
        assert [c["label"] for c in at("completion", "json.escape", 7)] == labels
        assert "println" in [c["label"] for c in at("completion", "println", 3)]
        lsp_send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": {"uri": mod_u, "version": 2}, "contentChanges": [{"text": mod_s.replace("json.escape", "json.foo")}]}})
        d_mod = lsp_recv()["params"]["diagnostics"]
        assert [(d["code"], d["range"]["start"]["line"]) for d in d_mod] == [("unknown_name", 6)], d_mod

        lsp_send({"jsonrpc": "2.0", "id": 8, "method": "shutdown"})
        assert lsp_recv()["id"] == 8
        lsp_send({"jsonrpc": "2.0", "method": "exit"})
        lsp_proc.wait(timeout=5)
        assert lsp_proc.returncode == 0
        ok("self-hosted pure-Rama `rama lsp` (diagnostics, hover, definition, symbols, formatting, file-scoped ext isolation, atelier!/sql!/prover! semantic tokens)")
    finally:
        if lsp_proc.poll() is None:
            lsp_proc.kill()

def run_lsp_question_tests(comp):
    r = run([sys.executable, "-B", "-I", os.path.join(RAMA_DIR, "tests", "lsp_questions.py"), comp], timeout=120)
    assert r.returncode == 0, r.stdout + r.stderr
    ok("`rama lsp`: completion, hover, references, renaming that keeps the program the same, repairs, hints, and code in `html!` and `json!`")

def run_str_ops_and_match_tests(s1_bin, td):
    """Test str comparison operators (==, !=, <, <=, >, >=, #same, null) and match upgrades (str, or, guard)."""
    src = os.path.join(td, "str_match_ops.rama")
    with open(src, "w") as f:
        f.write(
            "struct Box { label: str }\n"
            "enum Mode { Fast, Safe, Debug }\n"
            "fn mk_label() -> str { return \"hi\" }\n"
            "trusted fn nothing() -> ptr = 0\n"
            "fn mode_code(m: Mode) -> i64 {\n"
            "    return match m {\n"
            "        Fast | Safe => 1\n"
            "        Debug => 2\n"
            "    }\n"
            "}\n"
            "fn pick_str(k: i64) -> str {\n"
            "    return match k {\n"
            "        1 => \"alpha\"\n"
            "        _ => \"beta\"\n"
            "    }\n"
            "}\n"
            "fn classify(a: str, n: i64) -> i64 {\n"
            "    return match a {\n"
            '        "--help" | "-h" => 10\n'
            '        "--gpu-ipc" => 20\n'
            '        "--snap" | "-s" if n > 5 => 31\n'
            '        "--snap" | "-s" => 30\n'
            '        "a\\nb" => 40\n'
            '        "q\\"x" => 41\n'
            "        _ => 99\n"
            "    }\n"
            "}\n"
            "fn bump_ret(cnt: Vec<i64>, s: str) -> str {\n"
            "    cnt[0] += 1\n"
            "    return s\n"
            "}\n"
            "trusted fn main(args: Vec<str>) -> i64 {\n"
            "    let a = args[0]\n"
            '    if !(a == "--gpu-ipc") { return 1 }\n'
            '    if a != "--gpu-ipc" { return 2 }\n'
            '    if !(a != "--test") { return 3 }\n'
            '    if !("" == "") { return 4 }\n'
            '    if "foo" == "foobar" { return 5 }\n'
            '    if !("foo" < "foobar") { return 6 }\n'
            '    if !("apple" < "banana") { return 7 }\n'
            '    if "apple" < "apple" { return 8 }\n'
            '    if !("banana" > "apple") { return 9 }\n'
            '    if !("apple" <= "apple") { return 10 }\n'
            '    if !("banana" >= "apple") { return 11 }\n'
            '    if !((a == "--gpu-ipc") == true) { return 12 }\n'
            '    let same = "--gpu-ipc"\n'
            "    if !#same(same, same) { return 13 }\n"
            "    if #same(a, same) { return 14 }\n"
            "    let nul: str = nothing()\n"
            "    if !(nul == 0) { return 15 }\n"
            "    if nul != 0 { return 16 }\n"
            '    if nul == "a" { return 17 }\n'
            '    if 0 != nul { return 18 }\n'
            '    if !(nul < "a") { return 19 }\n'
            '    if !("a" > nul) { return 20 }\n'
            "    if !(nul <= nul) { return 21 }\n"
            "    if str_cmp(nul, nul) != 0 { return 22 }\n"
            '    let bx = Box { label: a }\n'
            '    if !(bx.label == "--gpu-ipc") { return 23 }\n'
            '    if !(mk_label() == "hi") { return 24 }\n'
            '    if !((match 1 { 1 => "a", _ => "b" }) == "a") { return 25 }\n'
            '    if !(pick_str(2) == "beta") { return 26 }\n'
            '    if classify("-h", 0) != 10 { return 27 }\n'
            '    if classify("--help", 0) != 10 { return 28 }\n'
            "    if classify(a, 0) != 20 { return 29 }\n"
            '    if classify("-s", 10) != 31 { return 30 }\n'
            '    if classify("--snap", 2) != 30 { return 31 }\n'
            '    if classify("a\\nb", 0) != 40 { return 32 }\n'
            '    if classify("q\\"x", 0) != 41 { return 33 }\n'
            '    if classify("--other", 0) != 99 { return 34 }\n'
            "    if mode_code(Fast) != 1 { return 35 }\n"
            "    if mode_code(Safe) != 1 { return 36 }\n"
            "    if mode_code(Debug) != 2 { return 37 }\n"
            "    let cnt = [0]\n"
            '    let mv = match bump_ret(cnt, "hit") {\n'
            '        "miss" | "nope" => 0\n'
            '        "hit" => 7\n'
            "        _ => 1\n"
            "    }\n"
            "    if mv != 7 || cnt[0] != 1 { return 38 }\n"
            "    let w1 = match 9 {\n"
            "        _ | 1 => 5\n"
            "        _ => 0\n"
            "    }\n"
            "    let w2 = match 9 {\n"
            "        1 | _ | 2 => 6\n"
            "        _ => 0\n"
            "    }\n"
            "    if w1 != 5 || w2 != 6 { return 39 }\n"
            "    let g = match 7 {\n"
            "        1 | 2 | 3 => 10\n"
            "        _ if 7 > 5 => 42\n"
            "        _ => 0\n"
            "    }\n"
            "    if g != 42 { return 41 }\n"
            '    println("STR_MATCH_OK")\n'
            "    return 0\n"
            "}\n"
        )
    # Negative tests:
    # 1. or-pattern with binding in first or non-first alternative
    bad_or = os.path.join(td, "bad_or_bind.rama")
    with open(bad_or, "w") as f:
        f.write(
            "enum Opt { Some(i64), None }\n"
            "fn f(o: Opt) -> i64 { return match o { Some(x) | None => x, _ => 0 } }\n"
            "fn main() -> i64 { return f(None) }\n"
        )
    bad_or2 = os.path.join(td, "bad_or_bind2.rama")
    with open(bad_or2, "w") as f:
        f.write(
            "enum Opt { Some(i64), None }\n"
            "fn f(o: Opt) -> i64 { return match o { None | Some(x) => x, _ => 0 } }\n"
            "fn main() -> i64 { return f(None) }\n"
        )
    # 2. guarded wildcard & all-guarded enum match failing exhaustiveness
    bad_guard_ex = os.path.join(td, "bad_guard_ex.rama")
    with open(bad_guard_ex, "w") as f:
        f.write(
            "enum Bit { Z, O }\n"
            "fn f(b: Bit) -> i64 { return match b { Z => 0, _ if false => 1 } }\n"
            "fn main() -> i64 { return f(Z) }\n"
        )
    bad_all_guard = os.path.join(td, "bad_all_guard.rama")
    with open(bad_all_guard, "w") as f:
        f.write(
            "enum Bit { Z, O }\n"
            "fn f(b: Bit) -> i64 { return match b { Z if true => 0, O if true => 1 } }\n"
            "fn main() -> i64 { return f(Z) }\n"
        )
    # 3. >64 alternatives in or-pattern rejected
    bad_many_or = os.path.join(td, "bad_many_or.rama")
    with open(bad_many_or, "w") as f:
        alts = " | ".join(str(i) for i in range(66))
        f.write(f"fn main() -> i64 {{ return match 0 {{ {alts} => 1, _ => 0 }} }}\n")
    # 4. --no-prelude str equality & str match report error at expression line
    bad_np_eq = os.path.join(td, "bad_np_eq.rama")
    with open(bad_np_eq, "w") as f:
        f.write('fn main() -> i64 {\n    let a = "x"\n    let b = "y"\n    if a == b { return 1 }\n    return 0\n}\n')
    bad_np_match = os.path.join(td, "bad_np_match.rama")
    with open(bad_np_match, "w") as f:
        f.write('fn main() -> i64 {\n    let a = "x"\n    return match a {\n        "x" => 1\n        _ => 0\n    }\n}\n')
    # 5. DSL invocation inside a match guard
    guard_dsl = os.path.join(td, "guard_dsl.rama")
    with open(guard_dsl, "w") as f:
        f.write(
            'use ext/json@0.1.0 as json\n'
            'fn main() -> i64 {\n'
            '    let d = json! { "ok": true }\n'
            '    let r = match 1 {\n'
            '        1 if jq!(d) { .ok } == json! { true } => 42\n'
            '        _ => 0\n'
            '    }\n'
            '    return if r == 42 { 0 } else { 1 }\n'
            '}\n'
        )
    label, compiler = "stage1", s1_bin
    out = os.path.join(td, f"str_match_{label}")
    assert run([compiler, "build", "--allow-unformatted", src, "-o", out], cwd=RAMA_DIR).returncode == 0, f"{label} failed to build str_match_ops"
    r = run([out, "--gpu-ipc"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "STR_MATCH_OK" in r.stdout, f"{label} str_match_ops failed rc={r.returncode}: {r.stdout} {r.stderr}"
    for bpath, code in [
        (bad_or, "invalid_pattern"),
        (bad_or2, "invalid_pattern"),
        (bad_guard_ex, "non_exhaustive_match"),
        (bad_all_guard, "non_exhaustive_match"),
        (bad_many_or, "invalid_pattern"),
    ]:
        rb = run([compiler, "check", "--allow-unformatted", bpath], cwd=RAMA_DIR)
        assert rb.returncode != 0 and code in (rb.stdout + rb.stderr), f"{label} {os.path.basename(bpath)} missing {code}: {rb.stdout} {rb.stderr}"
    r_np1 = run([compiler, "check", "--allow-unformatted", "--no-prelude", bad_np_eq], cwd=RAMA_DIR)
    assert r_np1.returncode != 0 and "undefined_fn" in (r_np1.stdout + r_np1.stderr) and ":4" in (r_np1.stdout + r_np1.stderr), f"--no-prelude eq bad diag: {r_np1.stdout} {r_np1.stderr}"
    r_np2 = run([compiler, "check", "--allow-unformatted", "--no-prelude", bad_np_match], cwd=RAMA_DIR)
    assert r_np2.returncode != 0 and "undefined_fn" in (r_np2.stdout + r_np2.stderr) and ":4" in (r_np2.stdout + r_np2.stderr), f"--no-prelude match bad diag: {r_np2.stdout} {r_np2.stderr}"
    gd_out = os.path.join(td, f"guard_dsl_{label}")
    assert run([compiler, "build", "--allow-unformatted", guard_dsl, "-o", gd_out], cwd=RAMA_DIR).returncode == 0, f"{label} guard_dsl build failed"
    assert run([gd_out], cwd=RAMA_DIR).returncode == 0, f"{label} guard_dsl run failed"
    # Unbraced statement arms in match: =, +=, -=, field assign, return, bare return, break, continue + sema checks
    stmt_arm_ok = os.path.join(td, f"match_stmt_arms_{label}.rama")
    with open(stmt_arm_ok, "w") as f:
        f.write(
            "struct Counter { v: i64 }\n"
            "fn run_early(s: str) -> i64 {\n"
            "    match s {\n"
            '        "one" => return 11\n'
            '        "two" => return 22\n'
            "        _ => return 0\n"
            "    }\n"
            "}\n"
            "fn maybe_bail(c: Counter, flag: i64) {\n"
            "    match flag {\n"
            "        0 => return\n"
            "        1 => c.v += 10\n"
            "        _ => c.v += 1\n"
            "    }\n"
            "}\n"
            "fn main() -> i64 {\n"
            "    mut x = 10\n"
            "    let c = Counter { v: 3 }\n"
            "    mut i = 0\n"
            "    while i < 5 {\n"
            "        i += 1\n"
            "        match i {\n"
            "            1 => x = 20\n"
            "            2 => x += 5\n"
            "            3 => continue\n"
            "            4 => c.v -= 1\n"
            "            _ => break\n"
            "        }\n"
            "        x += 1\n"
            "    }\n"
            "    maybe_bail(c, 0)\n"
            "    maybe_bail(c, 1)\n"
            '    if x != 28 || c.v != 12 || run_early("two") != 22 { return 1 }\n'
            "    return 0\n"
            "}\n"
        )
    sa_out = os.path.join(td, f"match_stmt_arms_{label}")
    assert run([compiler, "build", "--allow-unformatted", stmt_arm_ok, "-o", sa_out], cwd=RAMA_DIR).returncode == 0, f"{label} stmt_arm_ok build failed"
    assert run([sa_out], cwd=RAMA_DIR).returncode == 0, f"{label} stmt_arm_ok run failed"
    for bname, bcode, berr in [
        ("imm", "fn main() -> i64 {\n    let x = 1\n    match x {\n        1 => x = 2\n        _ => 0\n    }\n    return 0\n}\n", "immutable_assign"),
        ("non_lval", "fn main() -> i64 {\n    match 1 {\n        1 => 1 = 2\n        _ => 0\n    }\n    return 0\n}\n", "invalid_assign"),
        ("bad_fld", "struct S { a: i64 }\nfn main() -> i64 {\n    let s = S { a: 1 }\n    match 1 {\n        1 => s.nope = 2\n        _ => 0\n    }\n    return 0\n}\n", "unknown_field"),
    ]:
        sp = os.path.join(td, f"match_stmt_{bname}_{label}.rama")
        with open(sp, "w") as f:
            f.write(bcode)
        r_bad = run([compiler, "check", "--allow-unformatted", sp], cwd=RAMA_DIR)
        assert r_bad.returncode != 0 and berr in (r_bad.stdout + r_bad.stderr), f"{label} unbraced match {bname} missing {berr}"
    ok("str operators (==, !=, <, <=, >, >=, #same, null, match-expr) + match (str, escapes, or-pattern, guard, stmt-arms, exhaustiveness, DSL-in-guard)")

MEM_GROW = """fn main() {
    let a: Vec<i64> = []
    let b: Vec<u8> = []
    for i in 0..300000 { a.push(i); b.push(i) }
    mut bad = 0
    for i in 0..300000 { if a[i] != i || b[i] != (i & 255) { bad += 1 } }
    let tail = a[299990..300000]
    a.push(7)
    tail.push(9)
    a.push(8)
    println(f"{bad} {a[300000]} {a[300001]} {tail[10]} {tail.len()}")
    let big: Vec<i64> = []
    for i in 0..10000000 { big.push(i) }
    println(f"{big.len()} {big[9999999]}")
}
"""

MEM_REGION = """trusted fn use_stack(n: i64) -> i64 {
    mut r = 0
    region {
        let p = #ds_alloc(n)
        #store8(p, n - 1, 7)
        r = #load8(p, n - 1)
    }
    return r
}

trusted fn main() {
    let a = #ds_alloc(1000)
    #store64(a, 0, 42)
    mut s = 0
    for i in 0..2000 { s += use_stack(50000000) + use_stack(16) }
    let m = #ds_mark()
    for i in 0..50 { #ds_alloc(3000000); #ds_reset(m) }
    println(f"{s} {#load64(a, 0)}")
}
"""

MEM_THREADS = """use std/sync

trusted fn work(n: i64) -> Vec<i64> {
    let v: Vec<i64> = []
    for i in 0..n { v.push(i) }
    region {
        let p = #ds_alloc(64)
        #store64(p, 0, n)
        if #load64(p, 0) != n { return [] }
    }
    return v
}

fn main() {
    // One thread after another: each reuses the memory of the one before
    mut s = 0
    for _ in 0..80000 {
        let r = Task.spawn(work, 10).join()
        s += r.len()
    }
    // Results stay valid while later threads run
    let kept: Vec<Vec<i64>> = []
    for _ in 0..50 {
        let t: Vec<Task<Vec<i64>>> = []
        for k in 0..20 { t.push(Task.spawn(work, 100 + k)) }
        for k in 0..20 { kept.push(t[k].join()) }
    }
    for v in kept {
        for i in 0..v.len() { if v[i] != i { s = -1000000000 } }
        s += v.len()
    }
    println(f"{s}")
}
"""


def run_memory_tests(s1_bin, td):
    """Growth in place, data stack resets across address ranges, and thread stacks freed after exit."""
    def measure(cmd, limit=None):
        import resource
        def pre():
            if limit: resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, preexec_fn=pre)
        out = p.stdout.read().decode()
        _, st, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(st)
        return p.returncode, out, ru.ru_maxrss // 1024

    label, comp = "s1", s1_bin
    bins = {}
    for name, src in (("grow", MEM_GROW), ("region", MEM_REGION), ("threads", MEM_THREADS)):
        path = os.path.join(td, f"mem_{name}.rama")
        with open(path, "w") as f:
            f.write(src)
        bins[name] = os.path.join(td, f"mem_{name}_{label}")
        r = run([comp, "build", "-O2", "--allow-unformatted", path, "-o", bins[name]], cwd=RAMA_DIR)
        assert r.returncode == 0, f"memory {name} {label}: {r.stdout} {r.stderr}"
    rc, out, mib = measure([bins["grow"]])
    assert rc == 0 and out == "0 7 8 9 11\n10000000 9999999\n", f"grow {label}: {rc} {out}"
    assert mib < 110, f"grow {label}: peak {mib} MiB, so buffers are copied instead of extended"
    for limit in (None, 120 << 20):  # the limit makes the large reservation fail
        rc, out, _ = measure([bins["region"]], limit)
        assert rc == 0 and out == "28000 42\n", f"region {label} limit={limit}: {rc} {out}"
    for _ in range(4):
        rc, out, _ = measure([bins["threads"]])
        assert rc == 0 and out == "909500\n", f"threads {label}: {rc} {out}"
    ok("Memory: the newest buffer grows in place, data stack resets survive a move, and thread stacks are freed only after exit")


SIMD_PROGRAM = """struct Job { a: ptr, n: i64, out: ptr }

@simd trusted fn dot(a: ptr, b: ptr, n: i64) -> f64 {
    mut acc = f32x16.zero()
    for i in 0..n / 16 { acc = acc.add_mul(f32x16.load(a, i * 64), f32x16.load(b, i * 64)) }
    return acc.sum()
}

@simd trusted fn scale(j: Job, k: f64) {
    let s = f32x16.splat(k)
    let end = j.n * 4
    mut i = 0
    while i < end {
        let x = f32x16.load(j.a, i)
        ((x * s + 1.0).max(f32x16.splat(0.0)) + -0.5).store(j.out, i)
        i += 64
    }
}

@simd trusted fn nibbles(w: ptr, x: ptr, n: i64) -> i64 {
    let mask = u8x64.splat(15)
    mut acc = i32x16.zero()
    for g in 0..n {
        let b = u8x64.load(w, g * 64)
        let q = i32x16.splat_at(x, g * 4).as_i8x64()
        acc = acc.add_dot(b & mask, q)
        acc = acc.add_dot(b >> 4, q)
    }
    return acc.sum()
}

@simd fn mix(a: i64, b: i64, c: i64) -> i64 {
    mut s = 0
    for i in 0..a {
        if i == 3 { continue }
        if i > 8 && b > 0 { break }
        s += i * b - c
        if s > 1000 || i == 7 { s -= 5 } else { s += 2 }
    }
    return (s << 2) / 8 + (-9 / 4) + a & 1023
}

fn mix0(a: i64, b: i64, c: i64) -> i64 {
    mut s = 0
    for i in 0..a {
        if i == 3 { continue }
        if i > 8 && b > 0 { break }
        s += i * b - c
        if s > 1000 || i == 7 { s -= 5 } else { s += 2 }
    }
    return (s << 2) / 8 + (-9 / 4) + a & 1023
}

@simd fn square(x: f32x16) -> f32x16 {
    let i = x * x
    return i
}

@simd trusted fn conv(src: ptr, dst: ptr) {
    let x = f32x16.load(src, 0)
    square(x.max_all()).store_one(dst, 384)
    x.sum_all().store_one(dst, 388)
    (x * 10.0).to_i32().store_i8(dst, 0)
    x.store_f16(dst, 64)
    f32x16.load_f16(dst, 64).store(dst, 128)
    i32x16.load_i8(dst, 0).to_f32().store(dst, 192)
    f32x16.splat(1.0).scale2(x).store(dst, 256)
    (x * 1.3).round().store(dst, 320)
}

@simd trusted fn lanes(p: ptr, out: ptr) {
    let i = i32x16.load_u8(p, 0)
    i.store(out, 0)
    f32x16.load(p, 64).pick(i).store(out, 64)
    i32x16.load(p, 128).pick(i >> 4).store(out, 128)
    let by = i32x16.load(p, 192)
    (i32x16.load(p, 128) >> by).store(out, 192)
    (i32x16.load(p, 128) << by).store(out, 256)
    (f32x16.load(p, 64).as_i32x16() + (1 << 23)).as_f32x16().store(out, 320)
    i8x64.load(p, 256).pick(u8x64.load(p, 320) & 15).store(out, 384)
}

trusted fn check_lanes() -> i64 {
    let (p, out) = (#alloc(1024), #alloc(1024))
    for i in 0..16 {
        #store8(p, i, i * 17 + 3 & 255); store_f32(p, 64 + i * 4, to_f64(i + 1) * 1.5); #store32(p, 128 + i * 4, (i - 8) * 1000003); #store32(p, 192 + i * 4, i)
    }
    for i in 0..64 { #store8(p, 256 + i, i % 16 * 9 - 60 & 255); #store8(p, 320 + i, i * 29 + 7 & 255) }
    lanes(p, out)
    mut wrong = 0
    for i in 0..64 { if #load8(out, 384 + i) != ((i * 29 + 7 & 15) * 9 - 60 & 255) { wrong += 1 } }
    for i in 0..16 {
        let b = i * 17 + 3 & 255
        let v = (i - 8) * 1000003
        let want = [b, (b / 16 - 8) * 1000003, v >> i, v << i]
        let got = [#load32(out, i * 4), #load32(out, 128 + i * 4), #load32(out, 192 + i * 4), #load32(out, 256 + i * 4)]
        for k in 0..4 { if ((got[k] ^ want[k]) & 4294967295) != 0 { wrong += 1 } }
        if load_f32(out, 64 + i * 4) != to_f64(b % 16 + 1) * 1.5 { wrong += 1 }
        if load_f32(out, 320 + i * 4) != to_f64(i + 1) * 3.0 { wrong += 1 }
    }
    return wrong
}

trusted fn main() {
    let a = #alloc(1024)
    let b = #alloc(1024)
    for i in 0..64 { store_f32(a, i * 4, to_f64(i) * 0.25); store_f32(b, i * 4, to_f64(i % 7)) }
    mut want = 0.0
    for i in 0..64 { want = want + load_f32(a, i * 4) * load_f32(b, i * 4) }
    println(f"{dot(a, b, 64)} {want}")
    scale(Job { a: a, n: 64, out: b }, -0.25)
    println(f"{load_f32(b, 0)} {load_f32(b, 20)} {load_f32(b, 16 * 4)} {load_f32(b, 252)}")
    let w = #alloc(128)
    mut nw = 0
    for i in 0..128 { #store8(w, i, i * 37 % 256) }
    let q = #alloc(8)
    for i in 0..8 { #store8(q, i, i * 31 % 256) }
    for i in 0..128 {
        let qb = #load8(q, i / 64 * 4 + i % 4)
        let sq = if qb > 127 { qb - 256 } else { qb }
        let v = #load8(w, i)
        nw += (v & 15) * sq + (v >> 4) * sq
    }
    println(f"{nibbles(w, q, 2)} {nw}")
    println(f"{mix(5, 7, 1)} {mix(20, 90, 3)} {mix(20, -2, 3)}")
    println(f"{mix0(5, 7, 1)} {mix0(20, 90, 3)} {mix0(20, -2, 3)}")
    let d = #alloc(1024)
    conv(a, d)
    println(f"{#load8(d, 5)} {load_f32(d, 128 + 20)} {load_f32(d, 192 + 20)} {load_f32(d, 256 + 16)} {load_f32(d, 320 + 20)} {load_f32(d, 384)} {load_f32(d, 388)}")
    println(f"lanes {check_lanes()}")
}
"""


SIMD_REVIEW_PROGRAM = """
@simd trusted fn row(p: ptr, i: i64) -> i32x16 { return i32x16.load(p, i * 64) }

@simd trusted fn inner_name(p: ptr) -> i64 {
    mut s = i32x16.zero()
    for i in 0..4 { s = s + row(p, 3) }
    return s.sum()
}

@simd fn outer_name(a: i64) -> i64 {
    let i = a
    mut s = 0
    for i in 0..4 {
        let j = i
        s += j
    }
    return s + i - a
}

@simd fn shadow(a: i64) -> i64 {
    mut s = 0
    for i in 0..4 {
        let j = i * 1
        let i = a + j
        s += i * 2
    }
    return s
}

@simd trusted fn word(p: ptr) -> i64 { return #load32(p, 0) }

@simd trusted fn constants(p: ptr) -> i64 {
    f32x16.load(p, 0).max(1.0).store(p, 1024)
    return i32x16.splat(1065353216).sum()
}

@simd fn big_range(n: i64) -> i64 {
    mut s = 0
    for i in 4294967286..4294967306 { s += n }
    return s
}

const SEVEN = 7
@simd fn named() -> i64 { return SEVEN }

trusted fn main() {
    let p = #alloc(4096)
    for i in 0..1024 { #store32(p, i * 4, 0) }
    for i in 0..16 { #store32(p, 192 + i * 4, 1) }
    println(f"{inner_name(p)}")
    println(f"{outer_name(100)}")
    println(f"{shadow(100)}")
    #store32(p, 0, -5)
    println(f"{word(p)}")
    println(f"{constants(p)}")
    println(f"{big_range(1)}")
    println(f"{named()}")
}
"""


def run_simd_tests(s1_bin, td):
    """`@simd fn`: results match the scalar code, and mistakes are errors."""
    if os.path.exists("/proc/cpuinfo") and "avx512_vnni" not in open("/proc/cpuinfo").read():
        ok("@simd fn: skipped, this processor has no AVX-512 VNNI")
        return
    path = os.path.join(td, "simd.rama")
    with open(path, "w") as f: f.write(SIMD_PROGRAM)
    for opt in ("-O0", "-O2"):
        r = run([s1_bin, "run", opt, "--allow-unformatted", path], cwd=RAMA_DIR)
        got = [line.split() for line in r.stdout.splitlines()]
        assert r.returncode == 0 and len(got) == 7, f"simd {opt}: {r.stdout} {r.stderr}"
        assert got[0][0] == got[0][1] and got[2][0] == got[2][1] and got[3] == got[4], f"simd {opt}: {r.stdout}"
        assert got[1] == ["0.5", "0.1875", "-0.5", "-0.5"], got[1]
        assert got[5] == ["12", "1.25", "12.0", "2.0", "2.0", "14.0625", "30.0"], got[5]
        assert got[6] == ["lanes", "0"], got[6]
    many = "".join(f"    let v{i} = f32x16.load(p, {i * 64})\\n" for i in range(33)) + "    (" + " + ".join(f"v{i}" for i in range(33)) + ").store(p, 0)\\n"
    bad = {
        "expected f32x16, found i32x16": "    (f32x16.load(p, 0) + i32x16.load(p, 0)).store(p, 0)\n",
        "has no method push": "    f32x16.load(p, 0).push(1)\n",
        "cannot call helper": "    helper(p)\n",
        "x is not mut": "    let x = f32x16.zero()\n    x = x + 1.0\n",
        "more than 32 vectors": many.replace("\\n", "\n"),
    }
    for want, body in bad.items():
        with open(path, "w") as f: f.write("fn helper(p: ptr) {}\n\n@simd trusted fn f(p: ptr) {\n" + body + "}\n\ntrusted fn main() { f(#alloc(4096)) }\n")
        r = run([s1_bin, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"simd {want}: {r.stdout} {r.stderr}"
    # Found by review: results that were silently wrong
    bad = {
        "no arithmetic on f64": "-> f64 {\n    return f32x16.load(p, 0).sum() + 1.0",
        "must return a value on every path": "-> i64 {\n    if n > 5 { return 1 }",
        "expected to return f64, found i64": "-> f64 {\n    return n",
        "stores an integer": "{\n    #store64(p, 0, f32x16.load(p, 0))",
        "wider than a lane": "{\n    (i32x16.load(p, 0) << 256).store(p, 0)",
        "does not fit in a lane": "{\n    (i32x16.load(p, 0) + 4294967297).store(p, 0)",
    }
    for want, body in bad.items():
        with open(path, "w") as f: f.write("@simd trusted fn f(p: ptr, n: i64) " + body + "\n}\n\ntrusted fn main() { f(#alloc(4096), 2) }\n")
        r = run([s1_bin, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"simd {want}: {r.stdout} {r.stderr}"
    for body in ("f32x16.load(p, 0).sum()", "half(p)"):
        with open(path, "w") as f: f.write(f"@simd fn f(p: ptr) -> f64 {{ return {body} }}\n\n@simd fn half(p: ptr) -> f64 {{ return 0.5 }}\n\ntrusted fn main() {{ f(#alloc(4096)) }}\n")
        r = run([s1_bin, "build", "--allow-unformatted", path, "-o", path + ".bin"], cwd=RAMA_DIR)
        assert ("error[unsafe_op]" in r.stderr) == (body != "half(p)"), f"simd {body}: {r.stdout} {r.stderr}"
    with open(path, "w") as f: f.write(SIMD_REVIEW_PROGRAM)
    for opt in ("-O0", "-O2"):
        r = run([s1_bin, "run", opt, "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.stdout.split() == ["64", "6", "812", "4294967291", "-134217728", "20", "7"], f"simd review {opt}: {r.stdout} {r.stderr}"
    ok("@simd fn: AVX-512 vector values match scalar results, and type, call, and register errors are reported")


def run_gpu_kernel_tests(s1_bin, td):
    """Kernels written in Rama give the same results on the GPU as the same calculations in Python."""
    path = os.path.join(td, "k.rama")
    bad = {
        "unknown name y": "x[0] = y",
        "expected f32, found i32": "x[0] = gpu.lane",
        "v is not mut": "let v = 1\n    v = 2",
        "a kernel cannot call helper": "helper()",
        "must be known at compile time": "let q = [1, 2]\n    x[q[gpu.lane]] = 1.0",
        "index 2 is outside a group of 2 values": "let q = [1, 2]\n    x[q[2]] = 1.0",
        "gpu has no value line": "x[gpu.line] = 1.0",
        "a flag is an i32 or an i64, not f32": "x.atomic_store(0, 1.0)",
    }
    for want, body in bad.items():
        with open(path, "w") as f: f.write(f"use std/deflate\n\nfn helper() {{}}\n\n@gpu fn k(x: Vec<f32>) {{\n    {body}\n}}\n\nfn main() {{ println(#gpu_code().text()) }}\n")
        r = run([s1_bin, "build", "--allow-unformatted", path, "-o", os.path.join(td, "k")], cwd=RAMA_DIR)
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"gpu {want}: {r.stdout} {r.stderr}"
    try: import numpy as np
    except ImportError: np = None
    if np is None or not os.path.exists("/usr/lib/libcuda.so.1"):
        ok("@gpu fn: errors are reported; results not checked, this needs an NVIDIA GPU and numpy")
        return
    r = run([s1_bin, "run", "tests/gpu_multiply.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "products agree" in r.stdout, r.stdout + r.stderr
    r = run([s1_bin, "run", "tests/gpu_range.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "kept its content" in r.stdout, r.stdout + r.stderr
    r = run([s1_bin, "run", "--allow-unformatted", "tests/gpu_details.rama"], cwd=RAMA_DIR, timeout=30)
    assert r.returncode == 0 and r.stdout == "done\n", r.stdout + r.stderr
    r = run([s1_bin, "run", "--allow-unformatted", "tests/gpu_details.rama"], cwd=RAMA_DIR, env={**os.environ, "RAMA_GPU_GENERATION": "86x"}, timeout=30)
    assert r.returncode != 0 and "a number from 70 on" in r.stderr, r.stdout + r.stderr
    N=4096; rng=np.random.default_rng(1)
    a=rng.integers(-2000,2000,N,dtype=np.int32); b=rng.integers(-2000,2000,N,dtype=np.int32)
    a[:N//4]=rng.integers(-2**31,2**31,N//4); b[:N//8]=rng.integers(-2**31,2**31,N//8); a[5]=12; b[7]=0
    x=rng.normal(0,3,N).astype(np.float32); y=rng.normal(0,3,N).astype(np.float32)
    w=rng.integers(0,2**32,(256,64,4),dtype=np.uint32); s=rng.normal(0,.01,(256,64)).astype(np.float16); v=rng.integers(-127,128,(64,2,4,4)).astype(np.int8)
    for n,d in dict(a=a,b=b,x=x,y=y,w=w,s=s,v=v).items(): d.tofile(f"{td}/{n}")
    r=run([s1_bin,"run","-O2","--allow-unformatted","tests/gpu_kernels.rama",td],cwd=RAMA_DIR)
    assert r.returncode==0,(r.stdout+r.stderr)[-1500:]
    out=np.fromfile(f"{td}/out",np.uint8)
    # The same results with the instructions of an A100, which has no early start
    older={**os.environ,"RAMA_GPU_GENERATION":"80"}
    r=run([s1_bin,"run","-O2","--allow-unformatted","tests/gpu_kernels.rama",td],cwd=RAMA_DIR,env=older)
    assert r.returncode==0 and (np.fromfile(f"{td}/out",np.uint8)==out).all(),"as an A100: "+(r.stdout+r.stderr)[-1500:]
    r=run([s1_bin,"run","tests/gpu_multiply.rama"],cwd=RAMA_DIR,env={**older,"RAMA_GPU_GENERATION":"75"})
    assert r.returncode!=0 and "need an A100" in r.stdout+r.stderr,"as an RTX 20: "+(r.stdout+r.stderr)[-1500:]
    at=0
    def take(n,t):
        nonlocal at
        r=out[at:at+n*np.dtype(t).itemsize].view(t); at+=n*np.dtype(t).itemsize; return r
    wrap=lambda z: np.array([((int(k)+2**31)%2**32)-2**31 for k in z],np.int64)
    A=[int(k) for k in a]; B=[int(k) for k in b]; u=lambda z:z&0xFFFFFFFF
    def quot(p,q): return abs(p)//abs(q)*(1 if (p<0)==(q<0) else -1)
    def b4(z): return [(u(z)>>(8*k))&255 for k in range(4)]
    sb=lambda z:z-256 if z>127 else z
    want=[[p+q*3-7 for p,q in zip(A,B)],[(quot(p,q)+p-quot(p,q)*q) if q else -1 for p,q in zip(A,B)],[(p&q)^(p|255) for p,q in zip(A,B)],
      [u(p<<3)^(u(p)>>5) for p in A],[abs(min(max(p,q),1000)) for p,q in zip(A,B)],[p+sum(c*sb(d) for c,d in zip(b4(q),b4(p))) for p,q in zip(A,B)],
      [1 if (p<q and q>0) or p==12 else 2 for p,q in zip(A,B)],[((p*q)&(2**64-1))>>16 for p,q in zip(A,B)]]
    for k,z in enumerate(want):
        got=take(N,np.int32).astype(np.int64); bad=np.nonzero(got!=wrap(z))[0]
        assert len(bad)==0,f"integer {k}: {len(bad)} wrong, a={a[bad[0]]} b={b[bad[0]]} got {got[bad[0]]} want {wrap(z)[bad[0]]}"
    f=np.float32; xd,yd=x.astype(np.float64),y.astype(np.float64)
    want=[x+y*f(.5),x/(np.abs(y)+f(1)),(xd+xd*yd).astype(f),(xd-xd*yd).astype(f),np.sqrt(np.abs(x)),np.floor(x)-np.rint(y),np.maximum(x,y)-np.minimum(x,f(2)),np.rint(x*f(100))]
    for k,z in enumerate(want):
        got=take(N,f); assert (got==z).all(),f"float {k}: {(got!=z).sum()} wrong"
    L=take(N,np.int32); by=take(N,np.int8); ha=take(N,np.float16)
    assert (by==a.astype(np.int8)).all() and (ha==(a&31)*0.25).all()
    for i in range(N):
        n=st=int(a[i])&31; s0=s1=0
        while n>0:
            n-=1
            if n%3==0: continue
            if n==20: break
            s0+=n; s1+=sum(range(st-2,st))
        m=1
        while m*m<=st: m+=1
        assert L[i]==s0*1000+s1+m,(i,st,L[i],s0*1000+s1+m)
    nib=np.stack([(w>>(8*k))&15 for k in range(4)]+[(w>>(8*k+4))&15 for k in range(4)],-1).astype(np.int64) # 256,64,4 words,8
    lo=(nib[...,:4]*v[None,:,0]).sum((2,3)); hi=(nib[...,4:]*v[None,:,1]).sum((2,3))
    ref=((lo+hi)*s.astype(np.float64)).sum(1); got=take(256,f)
    assert np.abs(got-ref).max()<1e-3*np.abs(ref).max(),(got[:4],ref[:4])
    G=N//128-1; z=a[64:64+G*128].reshape(G,128); top=z.max(1,keepdims=True); other=z.reshape(G,4,32)[:,:,::-1].reshape(G,128)
    assert (take(G*128,np.int32)==(z[:,::-1]^top^other^G).reshape(-1)).all()
    got=take(N,np.int32)
    div=lambda p,q: int(p/q) # towards zero, as all divisions
    for i in range(N):
        m=int(np.fmod(a[i],100)); p=m+3; twice=(p-5)*2+7; left,right=m+11,m-1; m=m*-3+1; th,lane=i%256,i%32
        near=int(a[i//256*256+th//8*8+3])+int(a[th*2]); signed=div(p-60,8)*10+int(np.fmod(p-60,8))+(u(m)>>28)+div(lane-16,4)
        whole=th//3+th%7+lane+(th&12)//4
        z=(p+twice*5+left*7+right*11+m*13+(m+2)*17+((p+4)*3-1)*19)^near^(signed*1001)^(whole<<20)
        assert got[i]==wrap([z])[0],f"sums {i}: {got[i]} instead of {wrap([z])[0]}"
    got=take(N,np.int32); z=a.astype(np.int64); i=np.arange(N)
    v=a.astype(np.int64)
    for _ in range(3000): v=(v*5+1+2**31)%2**32-2**31
    for step in range(40): z=(z[(i*5+1)%N]*3+(v^step)+2**31)%2**32-2**31
    assert (got==z).all(),f"kernels that start early: {(got!=z).sum()} wrong"
    assert (take(N,np.int32).astype(np.int64)==wrap([(int(k)^77)*3-5 for k in a])).all(),"a kernel and the processor at the same time"
    ok("@gpu fn: kernels match the same calculations in Python, and mistakes are errors")


STALE = [
    (r"needs \{ ?Ffi", "`Ffi` is inferred"),
    (r"\blet _ = ", "a call can stand alone"),
    (r"\w+! \{\s*(sqlite )?\w+ \|(?!\|)", "values go in parentheses: `name!(value) { .. }`"),
    (r"\b(str_len|str_eq|vec_len|vec_get|vec_push|bytes_new|bytes_push|bytes_push_str|bytes_to_str|str_concat|str_slice|int_to_str)\(", "use the methods of `str` and `Vec`"),
    (r"\b0 - 1\b", "write -1"),
    (r"(?m)^(service|trait) [A-Z]", "`proto` declares an interface"),
    (r"[{,]\s*(\w+): \1\s*[,}]", "`x` is enough for `x: x`"),
    (r"(?s)fn main\(\) -> i64 \{((?!\n\}|return [^0]).)*\n    return 0\n\}", "`fn main()` needs no result"),
]


def run_doc_example_tests(s1_bin, td):
    """Every Rama example in the extensions and on the website is current, and the complete ones compile.

    An example that says `Rejected` or `fails` must not compile. Parts of a program, without `use` or `fn main`, are only
    searched for old style.
    """
    files = [os.path.join("apps/site", f) for f in ("book_data.rama", "tutorials_data.rama")]
    for d, _, names in os.walk(os.path.join(RAMA_DIR, "ext")):
        files += [os.path.relpath(os.path.join(d, n), RAMA_DIR) for n in names if n == "ext.rama"]
    checked = questions = 0
    for f in sorted(files):
        text = open(os.path.join(RAMA_DIR, f)).read()
        if f.startswith("ext"): text = "\n".join(re.sub(r"^//! ?", "", l) for l in text.split("\n") if l.startswith("//!"))
        for code in re.findall(r"^```rama\n(.*?)^```", text, re.S | re.M):
            name = f"{f}: {code.strip().splitlines()[0]} .."
            for pattern, why in STALE: assert not re.search(pattern, code), f"old style in {name}\n{why}\n{code}"
            if not code.startswith("use ") or all(l.startswith("use ") for l in code.split("\n") if l): continue
            link_apps(td)
            path = os.path.join(td, "doc_example.rama")
            with open(path, "w") as out: out.write(code if re.search(r"\bfn main\(", code) else code + "\nfn main() {}\n")
            r = run([s1_bin, "build", "--allow-unformatted", path, "-o", os.path.join(td, "doc_example")], cwd=RAMA_DIR)
            if re.search(r"Rejected|rejected|[Ff]ails", code): assert r.returncode != 0, f"{name} should not compile\n{code}"
            else: assert r.returncode == 0 and "warning" not in r.stderr, f"{name}\n{r.stderr}\n{code}"
            checked += 1
        for want, program, rest in re.findall(r"^```predict (\w+)\n.*?\n\n(.*?\n)---\n(.*?)^```", text, re.S | re.M):
            with open(os.path.join(td, "trip.rama"), "w") as out: out.write(program)
            r = run([s1_bin, "test", "trip.rama"], cwd=td)
            said = (r.stdout + r.stderr).strip()
            assert (r.returncode == 0) == (want == "ok") and (want == "ok" or f"[{want}]" in said), f"{f}: not {want}\n{program}\n{said}"
            answers, _, report = rest.partition("---\n")
            assert report.strip() in said and (report or want == "ok"), f"{f}: the compiler says\n{said}\nnot\n{report}"
            lines = answers.splitlines()
            assert len(lines) % 2 == 0 and all(l[:2] in ("- ", "+ ") for l in lines[::2]) and sum(l[0] == "+" for l in lines[::2]) == 1, answers
            questions += 1
    assert checked > 45 and questions >= 5, (checked, questions)
    ok(f"{questions} questions of the book have the answer that the compiler gives")
    ok(f"examples of all extensions and of the website: {checked} compile or are rejected as described, none in old style")


def run_template_tests(s1_bin, td):
    """`haml!` and `pug!` against `outline_cases.json`, and code inside of `html!`.

    The expected HTML was compared with Haml 7.6.0 and with Pug on 2027-01-01. It differs from them only in the order of
    classes, in the spelling of the doctype, in `&lt;` for a lone `<`, and in the indentation inside of `:javascript`.
    """
    cases = json.load(open(os.path.join(RAMA_DIR, "tests", "outline_cases.json")))
    for lang in ("haml", "pug"):
        mine = [c for c in cases if c[0] == lang]
        src = f"use ext/{lang}@0.1.0\n"
        for i, (_, text, _) in enumerate(mine):
            src += f"fn t{i}(name: str, url: str, xs: Vec<str>, yes: bool, no: bool) -> str {{ return {lang}! {{\n{text}\n}} }}\n"
        calls = "".join(f'println(t{i}("A<b&\\"", "/x?a=1&b=2", ["a", "b<"], true, false)); println("@@@")\n' for i in range(len(mine)))
        path = os.path.join(td, f"cases_{lang}.rama")
        with open(path, "w") as f: f.write(src + "fn main() {\n" + calls + "}\n")
        b = s1_bin
        r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        got = [x.rstrip("\n") for x in r.stdout.split("\n@@@\n")]
        for (_, text, want), g in zip(mine, got): assert g == want, f"{lang}:\n{text}\nwant {want!r}\ngot  {g!r}\n{r.stderr}"
        assert len(got) == len(mine) + 1, r.stderr

    path = os.path.join(td, "templates.rama")
    with open(path, "w") as f: f.write("""use ext/html@0.1.0
use ext/haml@0.1.0
use ext/pug@0.1.0

enum Shape { Dot, Box(i64) }

fn list(items: Vec<str>, admin: bool, s: Shape) -> str {
    return html! {
        <ul>
            {let n = items.len()}
            {for it in items {
                <li>{it} of {f"{n}"}</li>
            }}
            {if admin { <b>admin</b> } else if n > 5 { <i>many</i> } else { <>plain <br> text</> }}
            {match s {
                Dot => { <p>dot</p> }
                Box(w) => { <p title={f"{w}"}>box</p> }
            }}
            {if admin { "yes" } else { "no" }}
        </ul>
    }
}

fn link(u: str) -> str {
    return haml! {
        %a(href=u)
        %a(href="#{u}")
        %a{href: "#{u}/x"}
        %a(href={?true => u} title=u)
    }
}

fn card(title: str, content: str) -> str {
    return pug! {
        section(title=title)!= content
    }
}

fn urls(u: str) -> str {
    return html! {
        <p><a href="{u}"></a><a href="{u}/x"></a><a href="/{u}"></a><a href="/x?a={u}&amp;b=1"></a><svg><a xlink:href={u}></a><style>.a { top: 0 }</style></svg></p>
    }
}

fn page(u: str) -> str {
    return pug! {
        +card("t")
          +card(u)
            p deep
        script.
          var d = "!{u}";
    }
}

fn main() {
    println(list(["x<", "y"], false, Box(3)))
    println(list([], true, Dot))
    println(link("javascript:alert(1)"))
    println(urls("javascript:f"))
    println(urls("/b.com"))
    println(page("</script>"))
    let out = "> ".to_bytes()
    html_into!(out) { <i>{"a"}</i> }
    haml_into!(out) { %b b }
    pug_into!(out) { b c }
    println(out.to_str())
}
""")
    want = """<ul><li>x&lt; of 2</li><li>y of 2</li>plain <br> text<p title="3">box</p>no</ul>
<ul><b>admin</b><p>dot</p>yes</ul>
<a href="#"></a>
<a href="#"></a>
<a href="#"></a>
<a href="#" title="javascript:alert(1)"></a>
<p><a href="#"></a><a href="#"></a><a href="/javascript:f"></a><a href="/x?a=javascript:f&amp;b=1"></a><svg><a xlink:href="#"></a><style>.a { top: 0 }</style></svg></p>
<p><a href="/b.com"></a><a href="/b.com/x"></a><a href="#"></a><a href="/x?a=/b.com&amp;b=1"></a><svg><a xlink:href="/b.com"></a><style>.a { top: 0 }</style></svg></p>
<section title="t"><section title="&lt;/script&gt;"><p>deep</p></section></section><script>var d = "<\\/script>";</script>
> <i>a</i><b>b</b><b>c</b>
"""
    b = s1_bin
    r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    assert r.stdout == want, f"templates: {r.stdout}\n{r.stderr}"

    for lang, text, line, message in [
        ("html", '<li class="a>\n<a title="b">x</a></li>', 4, "a closing '\"' is missing on this line"),
        ("html", '<li class="a>\n<a title=">x</a></li>', 3, "a closing '\"' is missing"),
        ("html", "<p>{for x in xs { <b> }}</p>", 3, "for '<b>'"),
        ("html", "<p>{if yes { </b> }}</p>", 3, "has no opening tag there"),
        ("html", "<p>\n\n{nope(1)}</p>", 3, "nope"),
        ("html", "<p>{if yes { <b>x</b> } else { name }}</p>", 3, "must hold markup too"),
        ("html", '<p>{match name { "q" => { <b>q</b> }, _ => name }}</p>', 3, "must hold markup too"),
        ("html", "<p>{let s = if yes { <b>x</b> } else { <i>y</i> }}{s}</p>", 3, "markup is not a value of 'let'"),
        ("html", "<a onclick={name}>x</a>", 3, "values do not work in 'onclick'"),
        ("html", "<a onclick=\"f('{name}')\">x</a>", 3, "values do not work in 'onclick'"),
        ("pug", "script: = name", 3, "escaped values do not work inside 'script'"),
        ("pug", "script: | #{name}", 3, "escaped values do not work inside 'script'"),
        ("pug", "script\n  p x", 3, "line 3: tags do not work inside 'script'"),
        ("pug", "a(srcdoc=name) x", 3, "values do not work in 'srcdoc'"),
        ("pug", "p #[li: ]", 3, "something must follow ':'"),
        ("pug", "p x\n\np= name +", 3, "expected expression"),
        ("pug", "- if yes\n\n\np y", 3, "line 2: 'if yes' needs indented lines"),
        ("pug", "case name\n  when \"q\"\n    p\n  p", 3, "line 5: the lines below"),
        ("haml", "%a(href=name\n%p x\n%p y", 3, "line 2: the attributes of 'a' are not closed"),
        ("haml", "%div\n  %ul\n\t\t%li x", 3, "line 4: the indentation mixes tabs and spaces"),
        ("haml", "/\n  a --> b", 3, "line 3: the text closes the comment"),
        ("haml", "%br\n  x", 3, "line 2: 'br' cannot have content"),
        ("haml", "%p\n    a\n  b", 3, "line 4: the indentation matches no line above"),
        ("haml", "%p\n  <b>x</b>", 3, "HTML tags do not work in text"),
        ("haml", "%p(a=1 A=2)", 3, "the attribute 'A' is given twice"),
        ("haml", "- else\n  %p", 3, "'else' must follow the lines of an 'if'"),
        ("haml", "- match name\n  %p", 3, "must start with '- pattern =>'"),
        ("haml", "%script\n  var a = '#{name}';", 3, "escaped values do not work inside 'script'"),
        ("haml", "%a(href=name", 3, "are not closed"),
        ("haml", "= name\n  %p", 3, "only a call of a function that returns HTML"),
        ("pug", "p <img src=#{name}>", 3, "HTML tags do not work in text"),
        ("pug", "+card", 3, "is not a call"),
        ("pug", "mixin a", 3, "'mixin' does not exist here"),
        ("pug", "case name\n  p", 3, "must start with 'when' or 'default'"),
    ]:
        path = os.path.join(td, "bad_template.rama")
        with open(path, "w") as f: f.write(f"use ext/{lang}@0.1.0\nfn f(name: str, xs: Vec<str>, yes: bool) -> str {{\nreturn {lang}! {{\n{text}\n}}\n}}\nfn main() {{ println(f(\"a\", [\"b\"], true)) }}\n")
        r = run([s1_bin, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and message in r.stderr and f"bad_template.rama:{line}:" in r.stderr, f"{lang} {text!r}: {r.stderr}"
    ok(f"html!, haml!, and pug! templates: code in markup, {len(cases)} cases equal to Haml and Pug, URL checks, and mistakes with their line")


def run_proto_tests(s1_bin, td):
    """`proto` and `impl`, on own, imported, and built-in types, and raw primitives with `#`."""
    with open(os.path.join(td, "square.rama"), "w") as f:
        f.write("pub struct Square { side: i64 }\n\nimpl Square {\n    pub fn area(self) -> i64 = self.side * self.side\n}\n")
    show = "proto Show { fn show(self) -> str }\nstruct S { v: i64 }\n"
    good = """use square
proto Show { fn show(self) -> str }
impl Show for Square { fn show(self) -> str = f"square {self.side}" }
impl Show for i64 { fn show(self) -> str = f"number {self}" }
impl Show for bool { fn show(self) -> str = if self { "yes" } else { "no" } }
impl Show for Vec<i64> { fn show(self) -> str = f"{self.len()} numbers" }
impl Show for Vec<str> { fn show(self) -> str = f"{self.len()} texts" }
impl str { fn shout(self) -> str = f"{self}!" }
fn twice<T>(x: T) -> str = f"{x.show()} {x.show()}"
fn main() {
    let (s, n, xs, ws) = (Square { side: 3 }, 5, [1, 2], ["a"])
    println(f"{s.show()}, {s.area().show()}, {n.show()}, {5.show()}, {(n + 1).show()}, {(-n).show()}, {true.show()}")
    println(f"{xs.show()}, {ws.show()}, {twice(s)}, {twice(7)}")
    println("hey".shout())
}
"""
    want = "square 3, number 9, number 5, number 5, number 6, number -5, yes\n2 numbers, 1 texts, square 3 square 3, number 7 number 7\nhey!\n"
    bad = [
        ("impl Show for S { }", 3, "missing_method", "`S` lacks `fn show(self) -> str`, which `Show` asks for"),
        ("impl Show for S {\n fn show(self) -> str = \"\"\n fn hide(self) -> str = \"\"\n}", 5, "extra_method", "`hide` is not part of `Show`: move it to `impl S { .. }`"),
        ("impl Show for S { fn show(self, x: i64) -> str = f\"{x}\" }", 3, "method_mismatch", "`Show` asks for `fn show(self) -> str`, not `fn show(self, x: i64) -> str`"),
        ("impl Show for S { fn show() -> str = \"\" }", 3, "method_mismatch", "not `fn show() -> str`"),
        ("impl Show for S { fn show(self) -> i64 = 1 }", 3, "method_mismatch", "not `fn show(self) -> i64`"),
        ("impl Shaw for S { fn show(self) -> str = \"\" }", 3, "unknown_proto", "`Shaw` is not a `proto`"),
        ("impl S for S { fn show(self) -> str = \"\" }", 3, "unknown_proto", "`S` is not a `proto`"),
        ("proto B { fn show(self) -> str }\nimpl Show for S { fn show(self) -> str = \"\" }\nimpl B for S { fn show(self) -> str = \"\" }", 5, "duplicate_method", "`S` already has a function `show`"),
        ("impl str { fn len(self) -> i64 = 2 }", 3, "duplicate_method", "`str` already has a function `len`"),
        ("const A = 1 # one", 3, "lex_char", "unexpected character"),
        ("trusted fn f(p: ptr) -> i64 = @load64(p, 0)", 3, "at_primitive", "raw primitives are written '#load64(..)'; '@' only labels declarations"),
    ]
    path = os.path.join(td, "proto.rama")
    b = s1_bin
    with open(path, "w") as f: f.write(good)
    for o in ("-O0", "-O2"):
        r = run([b, "run", o, "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.stdout == want, f"{b} {o}: {r.stdout}{r.stderr}"
    for code, line, err, msg in bad:
        with open(path, "w") as f: f.write(f"{show}{code}\nfn main() {{ println(\"x\") }}\n")
        r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        out = r.stdout + r.stderr
        assert r.returncode != 0 and re.search(rf"(:|line ){line}: error\[{err}\]: ", out) and msg in out, f"{b}: {code}\n{out}"
    ok(f"proto and impl on own, imported, and built-in types, and {len(bad)} mistakes with their line")


def run_cleanup_and_try_tests(s1_bin, td):
    """`close()` and `region` on every way out of a block, and the types of `value?`."""
    leave = """struct File { name: str }
impl File { fn close(self) { println(f"close {self.name}") } }
fn open(name: str) -> File = File { name }
enum Result { Ok(i64), Err(str) }
fn parse(s: str) -> Result { if s.len() == 0 { return Err("empty") }
    return Ok(1) }
fn normal() { with open("a") as f { println(f"use {f.name}") } }
fn early() -> i64 {
    with open("b") as f { if f.name == "b" { return 7 } }
    return 0
}
fn fails() -> Result {
    with open("c") as f { let n = parse("")?
        println(f"{n} {f.name}") }
    return Ok(0)
}
fn nested() { with open("d") as x { with open("e") as y { println(f"use {x.name} {y.name}") } } }
fn in_loop() { for i in 0..3 { with open(f"l{i}") as f { if i == 1 { break }
    println(f.name) } } }
fn main() {
    normal()
    println(f"{early()}")
    match fails() { Ok(_) => println("ok"), Err(e) => println(e) }
    nested()
    in_loop()
}
"""
    loops = """struct File { name: str }
impl File { fn close(self) { println(f"close {self.name}") } }
fn open(name: str) -> File = File { name }
fn same_name() -> i64 { with open("out") as _f { with open("in") as f { println(f.name); return 5 } } }
trusted fn main() {
    for i in 0..2 { with open(f"c{i}") as f { if i == 0 { continue }
        println(f.name) } }
    for i in 0..2 { with open(f"n{i}") {
        if i == 0 { continue }
        println("body") } }
    for i in 0..2 { with open(f"b{i}"), open("last") { if i == 0 { break } } }
    println(f"{same_name()}")
    mut k = 0
    while k < 2 { k += 1
        region { let p = #ds_alloc(8)
            #store64(p, 0, k)
            if k == 1 { continue }
            println(f"region {#load64(p, 0)}") } }
}
"""
    many = "fn main() {\n    mut n = 0\n    while true {\n        n += 1\n" + "".join(f"        if n == {100 - i} {{ break }}\n" for i in range(50)) + "    }\n    println(f\"{n}\")\n}\n"
    head = """enum A { Fine(str), Broken(str) }
enum C { Yes, No }
fn a(x: i64) -> A { return if x == 0 { Broken("disk") } else { Fine("good") } }
fn c() -> C = Yes
struct S { v: i64 }
impl S { fn get(self) -> A = a(self.v) }
"""
    tries = head + """@safe fn b(x: i64) -> A {
    let v = a(x)?
    return Fine(f"{v} {v.len()} {S { v: x }.get()?.len()}")
}
fn main() { for i in 0..2 { match b(i) { Fine(s) => println(s), Broken(s) => println(f"bad {s}") } } }
"""
    good = [
        (leave, "use a\nclose a\nclose b\n7\nclose c\nempty\nuse d e\nclose e\nclose d\nl0\nclose l0\nclose l1\n"),
        (loops, "close c0\nc1\nclose c1\nclose n0\nbody\nclose n1\nclose last\nclose b0\nin\nclose in\nclose out\n5\nregion 2\n"),
        (many, "51\n"),
        (tries, "bad disk\ngood 4 4\n"),
    ]
    bad = [
        ("enum Result { Ok(i64), Err(str) } fn b() -> Result { return Ok(a(1)?.len()) }", "try_mismatch", "`?` would return `A`, but this function returns `Result`"),
        ("fn b() { println(a(1)?) }", "try_mismatch", "`?` would return `A`, but this function has no result"),
        ("fn b() -> C { c()?; return No }", "try_type", "needs one value in the first variant of `C`, and `Yes` has 0"),
        ("fn b(s: S) -> A { s?; return Fine(\"x\") }", "try_type", "needs an enum such as `Result`, not `S`"),
        ("fn b(x: i64) -> A { (x + 1)?; return Fine(\"x\") }", "try_type", "not a value of unknown type"),
    ]
    path = os.path.join(td, "cleanup.rama")
    b = s1_bin
    for code, want in good:
        with open(path, "w") as f: f.write(code)
        for o in ("-O0", "-O2"):
            r = run([b, "run", o, "--allow-unformatted", path], cwd=RAMA_DIR)
            assert r.stdout == want, f"{b} {o}: {code}\n{r.stdout}{r.stderr}"
    for code, err, msg in bad:
        with open(path, "w") as f: f.write(f"{head}{code}\nfn main() {{}}\n")
        r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        out = r.stdout + r.stderr
        assert r.returncode != 0 and f":7: error[{err}]: " in out and msg in out, f"{b}: {code}\n{out}"
    ok(f"cleanup on return, ?, break, and continue, and the types of ? with {len(bad)} mistakes")


def run_arg_count_tests(s1_bin, td):
    """A call with too many or too few values is an error."""
    code = """proto Log { fn put(s: str) -> i64 }
struct Con { _x: i64 }
impl Log for Con { fn put(s: str) -> i64 { println(s); return 0 } }
struct Box { v: i64 }
enum E { Two(i64, i64), None0 }
impl Box {
    fn add(self, n: i64) -> i64 = self.v + n
    fn make() -> Box = Box { v: 1 }
    fn pick<T>(self, x: T) -> T = x
}
fn f(a: i64, b: i64) -> i64 = a + b
fn id<T>(x: T) -> T = x
fn log() -> i64 = Log.put()
fn main() {
    f(1)
    f(1, 2, 3)
    let b = Box.make(4)
    b.add()
    b.add(1, 2)
    b.pick()
    id(1, 2)
    let e = Two(1)
    "abc".len(1)
    with Log = Con { Log.put("a", "b"); log() }
    println(f"{match e { Two(a, c) => a + c, None0 => 0 }}", 3)
}
"""
    want = [
        '13: error[arg_count]: `put` takes 1 value, not 0',
        '15: error[arg_count]: `f` takes 2 values, not 1',
        '16: error[arg_count]: `f` takes 2 values, not 3',
        '17: error[arg_count]: `Box.make` takes 0 values, not 1',
        '18: error[arg_count]: `Box.add` takes 1 value, not 0',
        '19: error[arg_count]: `Box.add` takes 1 value, not 2',
        '20: error[arg_count]: `Box.pick` takes 1 value, not 0',
        '21: error[arg_count]: `id` takes 1 value, not 2',
        '22: error[arg_count]: `Two` takes 2 values, not 1',
        '23: error[arg_count]: `str.len` takes 0 values, not 1',
        '24: error[arg_count]: `Con.put` takes 1 value, not 2',
        '25: error[arg_count]: `println` takes 1 value, not 2',
    ]
    path = os.path.join(td, "arg_count.rama")
    with open(path, "w") as f: f.write(code)
    b = s1_bin
    r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    got = [l.split("arg_count.rama:", 1)[-1] for l in (r.stdout + r.stderr).strip().split("\n")]
    assert r.returncode != 0 and got == want, f"{b}: {got}"
    ok(f"{len(want)} calls with the wrong number of values are errors")


def run_wrong_type_tests(s1_bin, td):
    """A value of the wrong type is an error when it is passed, returned, stored, or put into a `Vec`."""
    code = """proto Log { fn put(s: str) -> i64 }
struct Con { _x: i64 }
impl Log for Con { fn put(s: str) -> i64 { println(s); return 0 } }
struct Box { v: i64, name: str, on: bool }
enum Shape { Named(str), Dot }
impl Box { fn add(self, n: i64) -> i64 = self.v + n }
fn twice(x: f64) -> f64 = x * 2.0
fn greet(name: str) -> str = f"hi {name}"
fn count(xs: Vec<i64>) -> i64 = xs.len()
fn name_of(s: Shape) -> str = match s { Named(t) => t, Dot => "" }
fn wrong() -> str { return 5 }
fn short() -> i64 = "x"
fn log() -> i64 = Log.put(7)
fn same<T>(a: T, b: T) -> T { println(f"{b}"); return a }
fn main() {
    greet(5)
    greet(1 + 2)
    twice(3)
    count(["a"])
    count([1, 2])
    let b = Box { v: "one", name: 2, on: true }
    b.add("x")
    b.add(b.name)
    b.on = "yes"
    mut n = "a"
    n = 7
    let m: str = 5 + 1
    let v: Vec<i64> = [1, 2]
    v.push("abc")
    v[0] = true
    let s = Named(3)
    let w = ["a", "b"]
    println(f"{w.pop()} {m} {name_of(s)}")
    with Log = Con { log() }
    same(1, "x")
    wrong(); short(); area(b)
}
fn area(s: Shape) -> i64 = match s { _ => 1 }
"""
    want = [
        '11: error[type_mismatch]: the result is `str`, not `i64`',
        '12: error[type_mismatch]: the result is `i64`, not `str`',
        '13: error[type_mismatch]: `s` of `put` is `str`, not `i64`',
        '16: error[type_mismatch]: `name` of `greet` is `str`, not `i64`',
        '17: error[type_mismatch]: `name` of `greet` is `str`, not `i64`',
        '18: error[type_mismatch]: `x` of `twice` is `f64`, not `i64`',
        '19: error[type_mismatch]: each item of the list is `i64`, not `str`',
        '21: error[type_mismatch]: `Box.v` is `i64`, not `str`',
        '21: error[type_mismatch]: `Box.name` is `str`, not `i64`',
        '22: error[type_mismatch]: `n` of `Box.add` is `i64`, not `str`',
        '23: error[type_mismatch]: `n` of `Box.add` is `i64`, not `str`',
        '24: error[type_mismatch]: `on` is `bool`, not `str`',
        '26: error[type_mismatch]: `n` is `str`, not `i64`',
        '27: error[type_mismatch]: `m` is `str`, not `i64`',
        '29: error[type_mismatch]: `x` of `Vec.push` is `i64`, not `str`',
        '30: error[type_mismatch]: an element is `i64`, not `bool`',
        '31: error[type_mismatch]: value 1 of `Named` is `str`, not `i64`',
        '35: error[type_mismatch]: `b` of `same` is `i64`, not `str`',
        '36: error[type_mismatch]: `s` of `area` is `Shape`, not `Box`',
    ]
    path = os.path.join(td, "wrong_type.rama")
    with open(path, "w") as f: f.write(code)
    b = s1_bin
    r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    got = [l.split("wrong_type.rama:", 1)[-1] for l in (r.stdout + r.stderr).strip().split("\n") if "warning[" not in l]
    assert r.returncode != 0 and got == want, f"{b}: {got}"
    good = """fn first(xs: Vec<str>) -> str = xs[0]
trusted fn main() {
    let xs = ["a", "b"]
    let bare: Vec = []
    bare.push("c")
    bare.push(1)
    println(f"{first(xs)} {vec_get(xs, 1)} {xs.pop()} {bare.len()}")
}
"""
    with open(path, "w") as f: f.write(good)
    b = s1_bin
    r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    assert r.returncode == 0 and r.stdout == "a b b 2\n", f"{b}: {r.stdout}{r.stderr}"
    ok(f"{len(want)} values of the wrong type are errors")


def run_equality_tests(s1_bin, td):
    """`==` compares enums, structs, and `Vec`s by what they hold, and operators reject values they cannot work on."""
    good = """enum C { Red, Green }
enum S { Named(str), Num(i64), Dot }
struct P { x: i64, c: C }
fn pick(i: i64) -> C = if i == 0 { Red } else { Green }
fn main() {
    println(f"{pick(0) == Red} {pick(0) != Red} {pick(1) == Red}")
    println(f"{Num(1) == Num(1)} {Num(1) == Num(2)} {Dot == Dot}")
    let p = P { x: 1, c: Red }
    let q = P { x: 1, c: Red }
    println(f"{p == q} {p.c == q.c} {[1, 2] == [1, 2]} {[1.5] == [1.5]}")
    let (ab, ac) = (["a", "b"], ["a", "c"])
    println(f"{ab == ac} {ab == ab} {ac != ab}")
    let l = Node { v: 1, next: Node { v: 2, next: End } }
    let m = Node { v: 1, next: Node { v: 2, next: End } }
    println(f"{l == m} {l.next == l} {l.next is_a End} {l != m}")
    println(f"{Fork(Leaf, 1.5, Leaf) == Fork(Leaf, 1.5, Leaf)} {Fork(Leaf, 1.5, Leaf) == Fork(Leaf, 2.5, Leaf)}")
    let n1 = Named("a")
    let n2 = Named(f"a")
    println(f"{n1 == n2} {[n1, Dot] == [n2, Dot]} {n1 == Dot}")
    assert_eq(pick(1), Green)
    assert(p == q)
    assert(p.c != Green, "colors")
}

struct End
struct Node { v: i64, next: Node | End }
enum Tree { Leaf, Fork(Tree, f64, Tree) }
"""
    bad = """enum C { Red, Green }
enum S { Named(str), Dot }
struct P { x: i64 }
fn main() {
    let (a, p, t) = (Red, P { x: 1 }, true)
    println(f"{a == Dot} {p == a} {p < p} {t == 1} {t == 0}")
    let s = "a"
    println(f"{s == 5} {5 != s} {s < 5}")
    println("hi " + s)
    let n = s + 1
    assert_eq(s, 5)
    assert_eq(a, Dot)
    assert(s > 5)
    assert([1] == ["a"])
    println(f"{n}")
    let (ma, mb) = ({"a": "b"}, {"a": "b"})
    println(f"{ma == mb}")
}
"""
    want = [
        '6: error[type_mismatch]: cannot compare `C` with `S`',
        '6: error[type_mismatch]: cannot compare `P` with `C`',
        '6: error[type_mismatch]: `P` has no order: `<`, `<=`, `>`, and `>=` compare numbers and text',
        '6: error[type_mismatch]: cannot compare `bool` with `i64`',
        '6: error[type_mismatch]: cannot compare `bool` with `i64`',
        '8: error[type_mismatch]: cannot compare `str` with `i64`',
        '8: error[type_mismatch]: cannot compare `i64` with `str`',
        '8: error[type_mismatch]: cannot compare `str` with `i64`',
        '9: error[type_mismatch]: `+` adds numbers; to join text, write f"{a}{b}"',
        '10: error[type_mismatch]: `+` adds numbers; to join text, write f"{a}{b}"',
        '11: error[type_mismatch]: cannot compare `str` with `i64`',
        '12: error[type_mismatch]: cannot compare `C` with `S`',
        '13: error[type_mismatch]: cannot compare `str` with `i64`',
        '14: error[type_mismatch]: each item of the list is `i64`, not `str`',
        '17: error[type_mismatch]: this `Map` cannot be compared as a whole: compare its keys and values',
    ]
    path = os.path.join(td, "equality.rama")
    b = s1_bin
    with open(path, "w") as f: f.write(good)
    for opt in ("-O0", "-O2"):
        r = run([b, "run", opt, "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == 'true false false\ntrue false true\ntrue true true true\nfalse true true\ntrue false false false\ntrue false\ntrue true false\n', f"{b} {opt}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(bad)
    r = run([b, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
    got = [l.split("equality.rama:", 1)[-1] for l in (r.stdout + r.stderr).strip().split("\n") if "warning[" not in l]
    assert r.returncode != 0 and got == want, f"{b}: {got}"
    with open(path, "w") as f: f.write("enum C { Red, Green }\nfn main() { assert_eq(Red, Green) }\n")
    assert run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR).returncode == 103, f"{b}: assert_eq on enums"
    ok(f"== on enums, structs, and Vecs, and {len(want)} operators on the wrong types")


def run_several_types_tests(s1_bin, td):
    """`str | IoError`: results, `match` by type, `?`, `else`, `is_a`, and the mistakes around them."""
    good = [
        ("""struct IoError { path: str }
struct BadText { line: i64 }
struct NotFound
impl Error for IoError { fn message(self) -> str = f"cannot read {self.path}" }
impl Error for BadText { fn message(self) -> str = f"line {self.line} is not text" }
enum Color { Red, Green }

fn read(path: str) -> str | IoError {
    if path == "" { return IoError { path: "<none>" } }
    return f"text of {path}"
}
fn first(path: str) -> i64 | str | BadText | IoError {
    let text = read(path)?
    if text.len() > 12 { return BadText { line: 3 } }
    return if text.len() == 9 { text.len() } else { text }
}
fn find(id: i64) -> Color | NotFound = if id == 1 { Green } else { NotFound }
fn save(n: i64) -> () | IoError {
    if n < 0 { return IoError { path: "db" } }
    if n == 0 { return }
    println(f"saved {n}")
}
fn both(n: i64) -> f64 | Vec<u8> | bool | BadText | IoError {
    save(n)?
    return match n { 1 => 1.5, 2 => "ab".to_bytes(), 3 => true, _ => { return BadText { line: n } } }
}
fn save_all() -> () | IoError { save(1)?; save(-1)?; save(2)? }
fn show(v: i64 | str | BadText | IoError) -> str {
    return match v {
        i64 as n if n > 100 => "big",
        i64 as n => f"number {n + 1}",
        str as s => f"text {s.len()}",
        Error as e => "error"
    }
}
fn main() {
    for p in ["", "a", "abcd", "abc"] {
        match first(p) {
            str as s => println(s),
            i64 as n => println(f"{n}"),
            IoError as e => println(e.message()),
            BadText as b => { println(b.message()) }
        }
    }
    let (abc, none) = ("abc", "")
    println(f"{show(7)} {show(700)} {show(abc)} {show(first(none))}")
    for i in 1..3 {
        let c = find(i)
        if c is_a NotFound { println("none") } else { println(f"found {c == Green}") }
    }
    for n in [0, 1, 2, 3, 4, -1] {
        match both(n) { f64 as x => println(f"{x * 2.0}"), Vec<u8> as b => println(f"{b.len()} bytes"), bool as b => println(f"{b}"), BadText => println("bad"), IoError => println("io") }
    }
    match save_all() { () => println("fine"), IoError as e => println(e.message()) }
    mut last: str | i64 = "x"
    last = 5
    println(f"{match last { str => 0, i64 as n => n }} {find(1) == find(1)} {find(1) == find(2)} {read(abc) == read(abc)}")
}
""", 'cannot read <none>\n9\ntext of abcd\ntext of abc\nnumber 8 big text 3 error\nfound true\nnone\nbad\nsaved 1\n3.0\nsaved 2\n2 bytes\nsaved 3\ntrue\nsaved 4\nbad\nio\nsaved 1\ncannot read db\n5 true false true\n'),
        ("""struct IoError { path: str }
struct BadText { line: i64 }
impl Error for IoError { fn message(self) -> str = f"cannot read {self.path}" }
impl Error for BadText { fn message(self) -> str = f"line {self.line} is not text" }
proto Fix { fn fix(self, n: i64) -> i64 }
impl Fix for IoError { fn fix(self, n: i64) -> i64 = self.path.len() + n }
impl Fix for BadText { fn fix(self, n: i64) -> i64 = self.line * n }
fn read(n: i64) -> str | IoError | BadText {
    return if n == 0 { IoError { path: "a.txt" } } else if n == 1 { BadText { line: 7 } } else { f"text {n}" }
}
fn write(n: i64) -> () | IoError { if n == 0 { return IoError { path: "out" } } }
fn len_or(n: i64) -> i64 {
    let text = read(n) else { return -1 }
    return text.len()
}
fn main() {
    for n in 0..3 {
        match read(n) {
            str as s => println(s),
            Error as e => println(f"{e.message()} {e.fix(2)}")
        }
        let t = read(n) else { "nothing" }
        println(f"{len_or(n)} {t} {(read(n) else { t }).len()}")
    }
    write(0) else { println("ignored") }
    write(1) else { println("not reached") }
    write(0) else { }
    mut tries = 0
    loop {
        tries += 1
        let s = read(tries) else { continue }
        println(f"{s} after {tries}")
        break
    }
    let r = read(1)
    if r is_not_a str { println(r.message()) }
    if r is_a BadText { println(f"{r.line}") }
}
""", 'cannot read a.txt 7\n-1 nothing 7\nline 7 is not text 14\n-1 nothing 7\ntext 2\n6 text 2 6\nignored\ntext 2 after 2\nline 7 is not text\n7\n'),
        ("""use shop as shop

struct File { name: str }
impl File { fn close(self) { println(f"close {self.name}") } }
fn open(name: str) -> File = File { name }

struct Entry { key: str, value: str | i64 | Vec<i64> }

fn title(id: i64) -> str | shop.NotFound | shop.Closed {
    with open(f"f{id}") as f {
        let a = shop.find(id)?
        return f"{a.title} in {f.name}"
    }
}

@safe
fn safe_title(id: i64) -> str {
    return match shop.find(id) { shop.Album as a => a.title, shop.NotFound => "none", Error as e => e.message() }
}

fn text(v: str | i64 | Vec<i64>) -> str = match v { str as s => s, i64 as n => f"{n}", Vec<i64> as xs => f"{xs.len()} items" }

fn pick<T>(a: T, b: T, first: bool) -> T = if first { a } else { b }

fn count(n: i64) -> i64 | shop.Closed { return if n == 0 { 0 } else { count(n - 1)? + 1 } }

fn main() {
    for id in [1, 9, 0] {
        match title(id) { str as t => println(t), Error as e => println(e.message()) }
        println(safe_title(id))
    }
    let entries: Vec<Entry> = []
    entries.push(Entry { key: "a", value: "x" })
    entries.push(Entry { key: "b", value: 7 })
    entries.push(Entry { key: "c", value: [1, 2, 3] })
    for e in entries { println(f"{e.key} {text(e.value)}") }
    let mixed: Vec<str | i64> = []
    mixed.push("one")
    mixed.push(2)
    for v in mixed { match v { str as s => println(s), i64 as n => println(f"{n + 1}") } }
    let p = pick(shop.find(1), shop.find(9), false)
    println(f"{match p { shop.Album => 1, shop.NotFound as n => n.id, _ => 3 }}")
    println(f"{count(3) else { -1 }}")
    let names = [1, 2].map(|i: i64| i * 2)
    println(f"{names.len()}")
    for id in 0..7 {
        let a = shop.find(id) else { continue }
        if a.id == 3 { break }
        println(a.title)
    }
    let r = shop.find(2)
    if r is_a shop.Album && true { println("album") }
    println(f"{1 | 2} {5 & 4}")
}
""", 'close f1\nAlbum 1 in f1\nAlbum 1\nclose f9\nno album 9\nnone\nclose f0\nthe shop is closed\nthe shop is closed\na x\nb 7\nc 3 items\none\n3\n9\n3\n2\nAlbum 1\nAlbum 2\nalbum\n3 4\n'),
    ]
    shop = """pub struct NotFound { id: i64 }
pub struct Closed
impl Error for NotFound { fn message(self) -> str = f"no album {self.id}" }
impl Error for Closed { fn message(self) -> str = "the shop is closed" }
pub struct Album { id: i64, title: str }
pub fn find(id: i64) -> Album | NotFound | Closed {
    return if id == 0 { Closed } else if id > 5 { NotFound { id } } else { Album { id, title: f"Album {id}" } }
}
"""
    bad = """struct IoError { path: str }
struct BadText { line: i64 }
struct Gone
impl Error for IoError { fn message(self) -> str = self.path }
impl Error for BadText { fn message(self) -> str = "bad" }
fn read(n: i64) -> str | IoError | BadText = if n > 0 { "a" } else { IoError { path: "x" } }
fn find(n: i64) -> str | Gone = if n > 0 { "a" } else { Gone }
fn wrong_type() -> str | IoError = 1.5
fn no_list() -> str { return read(1)? }
fn short_list() -> i64 | IoError { return read(1)?.len() }
fn no_error() -> str | Gone = find(1)?
fn falls(n: i64) -> str | IoError { if n > 1 { return "a" } }
fn twice() -> str | str = "a"
fn typo() -> str | IoEror = "a"
fn narrower() -> str | IoError = read(1)
fn want_str(s: str) { println(s) }
fn bare_return() -> str | IoError { return }
fn main() {
    match read(1) { str as s => println(s), IoError as e => println(e.path) }
    match read(1) { str as s => println(s), Foo => println("x"), _ => println("y") }
    match read(1) { 5 => println("x"), _ => println("y") }
    match 5 { str as s => println(s), _ => println("y") }
    read(1)
    for i in 0..2 { read(i) }
    want_str(read(1))
    println(f"{read(1)}")
    let r = read(1)
    println(r.path)
    println(f"{r.len()}")
    println(f"{r == 5}")
    let n = 5 else { 6 }
    let g = find(1) else { "x" }
    let t = read(1) else { 7 }
    println(f"{n} {g} {t}")
    find(2)
    read(3)
}
"""
    want = [
        '8: error[type_mismatch]: the result is `str | IoError`, not `f64`',
        '9: error[try_mismatch]: `?` can return `IoError | BadText`, and this function gives `str`: add it there, or use `match`',
        '10: error[try_mismatch]: `?` can return `BadText`, and this function gives `i64 | IoError`: add it there, or use `match`',
        '11: error[try_type]: `?` returns errors, and no type in `str | Gone` has `impl Error`',
        '12: error[missing_return]: this function can end without a `return` of `str | IoError`',
        '13: error[duplicate_type]: `str` is in `str | str` twice',
        '14: error[unknown_type]: there is no type `IoEror` here',
        '15: error[type_mismatch]: the result is `str | IoError`, not `str | IoError | BadText`',
        '17: error[type_mismatch]: the result is `str | IoError`, and this `return` has no value',
        '19: error[non_exhaustive_match]: this `match` has no arm for `BadText`',
        '20: error[unknown_type]: `Foo` is not one of the types in `str | IoError | BadText`',
        '21: error[invalid_pattern]: this value is `str | IoError | BadText`: match its type first, as in `str as s => ..`',
        '22: error[invalid_pattern]: `str` is a type: it needs a value of several types, such as `str | IoError`, but the type of this one is not known here',
        '23: error[unhandled_error]: this can be `IoError | BadText`: handle it with `match`, pass it on with `?`, or write `else { }` to ignore it',
        '24: error[unhandled_error]: this can be `IoError | BadText`: handle it with `match`, pass it on with `?`, or write `else { }` to ignore it',
        '25: error[type_mismatch]: `s` of `want_str` is `str`, not `str | IoError | BadText`: find out which one it is with `is_a` or `match`',
        '26: error[type_mismatch]: this value is `str | IoError | BadText`: find out which one with `match`, or pass errors on with `?`',
        '28: error[type_mismatch]: this value is `str | IoError | BadText`: find out which one with `match`, or pass errors on with `?`',
        '29: error[type_mismatch]: this value is `str | IoError | BadText`, and `IoError` has no `len`: find out which one it is with `match`',
        '30: error[type_mismatch]: cannot compare `str | IoError | BadText` with `i64`',
        '31: error[try_type]: `else` needs a value that can be an error, such as `str | IoError`, not a value of unknown type',
        '32: error[try_type]: `else` handles errors, and no type in `str | Gone` has `impl Error`',
        '33: error[type_mismatch]: the value of this `else` is `str`, not `i64`',
        '34: error[type_mismatch]: this value is `str | Gone`: find out which one with `match`, or pass errors on with `?`',
        '36: error[unhandled_error]: this can be `IoError | BadText`: handle it with `match`, pass it on with `?`, or write `else { }` to ignore it',
    ]
    path = os.path.join(td, "several.rama")
    with open(os.path.join(td, "shop.rama"), "w") as f: f.write(shop)
    b = s1_bin
    for code, output in good:
        with open(path, "w") as f: f.write(code)
        for opt in ("-O0", "-O2"):
            r = run([b, "run", opt, "--allow-unformatted", path], cwd=RAMA_DIR)
            assert r.returncode == 0 and r.stdout == output, f"{b} {opt}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(bad)
    r = run([b, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
    got = [l.split("several.rama:", 1)[-1] for l in (r.stdout + r.stderr).strip().split("\n") if "warning[" not in l]
    assert r.returncode != 0 and got == want, f"{b}: {got}"
    ok(f"str | IoError: match, ?, else, is_a, and {len(want)} mistakes")


def run_field_default_tests(s1_bin, td):
    """Default values of fields, struct literals that leave a field out, and edits an incremental build must notice."""
    good = """const LIMIT = 30
const NAME = "main"
enum Mode { Fast, Slow, Level(i64) }
struct Point { x: i64 = 0, y: i64 = 0 }
struct Gone
struct Retry {
    times: i64
    wait_ms: i64 = 100 * 2
    limit: i64 = LIMIT + 1
    rate: f64 = 1.5
    name: str = NAME
    on: bool = true
    mode: Mode = Slow
    level: Mode = Level(3)
    at: Point = Point { y: 7 }
    tags: Vec<str> = []
    nums: Vec<i64> = [1, LIMIT]
    low: i64 = -1
    next: str | i64 = 5
}
fn show(r: Retry) -> str {
    let next = match r.next { str as s => s, i64 as n => f"{n}" }
    return f"{r.times} {r.wait_ms} {r.limit} {r.rate} {r.name} {r.on} {r.mode == Slow} {r.level == Level(3)} {r.at.x},{r.at.y} {r.tags.len()} {r.nums.len()} {r.nums[1]} {r.low} {next}"
}
fn main() {
    let LIMIT = 99
    let r = Retry { times: 3 }
    println(show(r))
    r.tags.push("a")
    let times = 4
    let q = Retry { times, wait_ms: 1, next: "x", name: "q" }
    println(f"{show(q)} {LIMIT}")
    println(f"{Point { } == Point { x: 0 }}")
}
"""
    bad = """struct Table { name: str, rows: i64 }
fn now() -> i64 = 5
struct A { at: i64 = now() }
struct B { n: i64 = "x", m: str | bool = 1.5 }
struct C { n: i64 = missing }
struct D { t: Table = Table { rows: 1 } }
fn main() {
    let t = Table { }
    let u = Table { rows: 1 }
    let a = A { }
    let b = B { }
    let c = C { n: 1 }
    let d = D { }
    println(f"{t.rows} {u.rows} {a.at} {b.n} {c.n} {d.t.rows}")
}
struct Loop { a: Loop = Loop { } }
struct Ping { pong: Pong = Pong { } }
struct Pong { ping: Ping = Ping { } }
"""
    want = [
        '3: error[default_value]: the default value of `A.at` must be known while compiling: a number, text, constant, enum value, list, or struct',
        '4: error[type_mismatch]: `B.n` is `i64`, not `str`',
        '4: error[type_mismatch]: `B.m` is `str | bool`, not `f64`',
        '5: error[default_value]: the default value of `C.n` must be known while compiling: a number, text, constant, enum value, list, or struct',
        '6: error[missing_field]: this `Table` has no value for `name`: a field without a default value must be given',
        '16: error[default_value]: the default value of `Loop.a` contains itself',
        '17: error[default_value]: the default value of `Ping.pong` contains itself',
        '8: error[missing_field]: this `Table` has no value for `name`, `rows`: a field without a default value must be given',
        '9: error[missing_field]: this `Table` has no value for `name`: a field without a default value must be given',
    ]
    edits = [
        ('const W = 7\nfn main() { println(f"{W}") }\n', 'W = 7', 'W = 8', '8\n'),
        ('fn main() { println(f"{1.5}") }\n', '1.5', '2.5', '2.5\n'),
        ('fn main() { let x = 5\n println(f"a {x}") }\n', 'a {', 'b {', 'b 5\n'),
        ('fn main() { println(f"{\'a\'}") }\n', "'a'", "'b'", '98\n'),
        ('struct O { n: i64, w: i64 = 7 }\nfn main() { println(f"{(O { n: 1 }).w}") }\n', '= 7', '= 8', '8\n'),
        ('enum M { A, B }\nstruct O { n: i64, w: M = A }\nfn main() { println(f"{(O { n: 1 }).w == B}") }\n', '= A', '= B', 'true\n'),
    ]
    path, out_bin = os.path.join(td, "defaults.rama"), os.path.join(td, "defaults_bin")
    b = s1_bin
    with open(path, "w") as f: f.write(good)
    for opt in ("-O0", "-O2"):
        r = run([b, "run", opt, "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == '3 200 31 1.5 main true true true 0,7 0 2 30 -1 5\n4 1 31 1.5 q true true true 0,7 0 2 30 -1 x 99\ntrue\n', f"{b} {opt}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(bad)
    r = run([b, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
    got = [l.split("defaults.rama:", 1)[-1] for l in (r.stdout + r.stderr).strip().split("\n")]
    assert r.returncode != 0 and got == want, f"{b}: {got}"
    for code, old, new, output in edits:
        for f in glob.glob(out_bin + "*"): os.remove(f)
        for text in (code, code.replace(old, new)):
            with open(path, "w") as f: f.write(text)
            r = run([b, "build", "--allow-unformatted", "--incremental", path, "-o", out_bin], cwd=RAMA_DIR)
            assert r.returncode == 0, r.stderr
        assert run([out_bin]).stdout == output, f"{b}: incremental build missed {old} -> {new}"
    ok(f"default values of fields, {len(want)} mistakes, and {len(edits)} edits in incremental builds")


def run_list_literal_tests(s1_bin, td):
    """`[]` gets its type from its place, `[0]` from its items, and every item has the same type."""
    code = """struct Retry {
    tags: Vec<str> = []
    codes: Vec<u8>
}

struct Full { size: i64 }

impl Error for Full { fn message(self) -> str = "full" }

fn count(v: Vec<u8>) -> i64 {
    v.push(7)
    return v.len() * 10 + v[0]
}
fn names() -> Vec<str> = []
fn small(n: i64) -> Vec<i32> {
    return if n > 0 { [n, -5] } else { [] }
}
fn read(n: i64) -> Vec<u8> | Full {
    if n == 0 { return Full { size: 1 } }
    if n == 1 { return [] }
    return [65, 66]
}
fn sum_of(v: Vec<f64>) -> f64 {
    mut t = 0.0
    for x in v { t += x }
    return t
}
fn same<T>(v: Vec<T>) -> Vec<T> {
    let out: Vec<T> = []
    for x in v { out.push(x) }
    return out
}

fn main() {
    let out: Vec<u8> = []
    out.push(200)
    println(f"{out[0]} {out.len()} {count([1])} {count([])}")
    let a = [0]
    a.push(300)
    let b = [""]
    b.push("Ada")
    println(f"{a[1]} {b[1]} {names().len()} {small(3)[1]} {small(0).len()}")
    let r = Retry { codes: [9, 8] }
    r.tags.push("x")
    r.codes.push(7)
    println(f"{r.tags[0]} {r.codes[2]} {r.codes.len()}")
    let rows: Vec<Vec<u8>> = [[1, 2], [], [3]]
    rows.push([4])
    rows[1].push(6)
    println(f"{rows.len()} {rows[0].len()} {rows[1][0]} {rows[3][0]}")
    let words = [[], ["deep"]]
    words[0].push("first")
    for w in words { println(w[0]) }
    let mixed: Vec<str | i64> = ["a", 1]
    for m in mixed { if m is_a str { println(m) } else { println("number") } }
    let r1 = read(1) else { [0] }
    let r2 = read(0) else { [7, 8, 9] }
    println(f"{r1.len()} {r2.len()} {r2[1]}")
    println(f"{sum_of([1.5, 2.0])}")
    println(same(["q"])[0])
    mut v: Vec<u8> = [1]
    v = []
    v.push(5)
    println(f"{v.len()} {v[0]} {v == [5]} {names() == []}")
    let t: Vec<u8> = if a.len() > 1 { [1, 2, 3] } else { [] }
    println(f"{t.len()} {count(t)}")
    for x in [3, 4] { print(f"{x} ") }
    println("")
}
"""
    want = """200 1 21 17
300 Ada 0 -5 0
x 7 3
4 2 6 4
first
deep
a
number
0 3 8
3.5
q
1 5 true true
3 41
3 4 
"""
    path = os.path.join(td, "lists.rama")
    each = "each item of the list is "
    unknown = "error[unknown_type]: the type of `[]` is not known here"
    no_new = "error[undefined_fn]: `Vec` has no `new`"
    mistakes = [("let m = [1, \"x\"]", each + "`i64`, not `str`"), ("let m = [\"x\", 1]", each + "`str`, not `i64`"),
        ("let m = [1, 2.5]", each + "`i64`, not `f64`"), ("let m = [P { x: 1 }, \"y\"]", each + "`P`, not `str`"),
        ("f([\"a\"])", each + "`u8`, not `str`"), ("let m: Vec<str> = [\"a\", 2]", each + "`str`, not `i64`"),
        ("let m: Vec<str> = [[\"a\"]]", each + "`str`, not `Vec<str>`"), ("let m = [[\"a\"], [1]]", each + "`str`, not `i64`"),
        ("let m: Vec<u8 | str> = [1.5]", each + "`u8 | str`, not `f64`"), ("let m: str = []", "`m` is `str`, not `Vec`"),
        ("let m = []", unknown), ("for x in [] { println(f\"{x}\") }", unknown), ("let m = if 1 > 0 { [] } else { [] }", unknown),
        ("let m = Vec<u8>.new()", no_new), ("let m: Vec = Vec.new(5)", no_new)]
    b = s1_bin
    for opt in ("-O0", "-O2"):
        with open(path, "w") as f: f.write(code)
        r = run([b, "run", "--allow-unformatted", opt, path])
        assert r.returncode == 0 and r.stdout == want, f"{b} {opt}: {r.stdout}{r.stderr}"
    for line, message in mistakes:
        with open(path, "w") as f: f.write(f"struct P {{ x: i64 }}\nfn f(v: Vec<u8>) {{ }}\nfn main() {{\n    {line}\n}}\n")
        r = run([b, "check", "--allow-unformatted", path])
        assert r.returncode != 0 and f"lists.rama:4: error[" in r.stderr and message in r.stderr, f"{b} {line}: exit {r.returncode} {r.stdout}{r.stderr}"
    ok(f"list literals get their type from their place or their items, and {len(mistakes)} mistakes")


def run_word_as_name_tests(s1_bin, td):
    """Words such as `total` are keywords only where they mean something, and names of any kind everywhere else."""
    words = "total comptime checkfree own ghost move region query fact rule mod proof axiom inductive proto provide refl sym trans cong rw rw_rev omega decide absurd sorry defer".split()
    code = "fn id(x: i64) -> i64 = x\n"
    for w in words:
        code += f"""struct S_{w} {{ {w}: i64 }}
fn f_{w}({w}: i64, b: i64) -> i64 {{
    let s = S_{w} {{ {w}: {w} }}
    mut n = {w}
    n += s.{w} * {w}
    if {w} > 0 && n > {w} {{ n += 1 }}
    for {w} in 0..2 {{ n += {w} }}
    let v = [{w}, b]
    return n + v[0] + {w}
}}
"""
    uses = "".join(f"    sum += f_{w}(2, 1)\n    let {w} = 3\n    sum += id({w}) + {w}\n" for w in words)
    code += f"""proto Show {{ fn show(self) -> str }}
impl Show for i64 {{ fn show(self) -> str = f"n{{self}}" }}
total fn twice(n: i64) -> i64 = n * 2
proof add(a: Int, b: Int) : Eq(a + b, b + a) {{ ring }}
fn take(own v: Vec<i64>) -> i64 = v.len()
struct P {{ x: i64 }}
fn same(a: P, b: P) -> i64 = a.x + b.x
fn main() {{
    mut sum = 0
{uses}    let v = [1, 2]
    println(f"{{sum}} {{take(move v)}} {{twice(4)}} {{total.show()}}")
    region {{ println("in") }}
    let (a, b) = (P {{ x: 1 }}, P {{ x: 1 }})
    println(f"{{a == b}} {{#same(a, b)}} {{#same(a, a)}} {{same(a, b)}}")
}}
"""
    names = "".join(f"fn {w}(x: i64) -> i64 = x + 1\n" for w in words) + "fn main() {\n    mut n = 0\n"
    names += "".join(f"    n += {w}(4)\n" for w in words) + '    println(f"{n}")\n}\n'
    path = os.path.join(td, "words.rama")
    b = s1_bin
    for text, want in ((code, "486 2 8 n3\nin\ntrue false true 2\n"), (names, "135\n")):
        for opt in ("-O0", "-O2"):
            with open(path, "w") as f: f.write(text)
            r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
            assert r.returncode == 0 and r.stdout == want, f"{b} {opt}: {r.returncode} {r.stdout}{r.stderr}"
    r = run([s1_bin, "fmt", path])
    r = run([s1_bin, "run", path], timeout=20)
    assert r.returncode == 0 and r.stdout == "135\n", f"after fmt: {r.stdout}{r.stderr}"
    ok(f"{len(words)} words such as `total` are names of variables, fields, parameters, and functions, and #same")


def run_narrowing_tests(s1_bin, td):
    """After an early exit, and in an arm of `match x`, `x` has only the types that are left."""
    code = """struct Gone { name: str }
impl Error for Gone { fn message(self) -> str = f"no {self.name}" }
fn shout(s: str) -> str = f"{s}!"
fn early(x: str | i64) -> str {
    if x is_not_a str { return "number" }
    return shout(x)
}
fn steps(x: str | i64 | Gone) -> i64 {
    if x is_a Gone { return -1 }
    if x is_a str { return x.len() }
    return x + 1
}
fn other(x: str | i64) -> str {
    if x is_a str { println("text") } else { return "left" }
    return shout(x)
}
fn count(v: Vec<str | i64>) -> i64 {
    mut n = 0
    for item in v {
        if item is_a str { continue }
        n += item
    }
    return n
}
fn kind(x: str | i64 | Gone) -> str = match x { str => shout(x), i64 if x > 5 => "big", i64 => f"{x * 2}", _ => x.message() }
fn main() {
    let (a, b, g) = ("a", "abc", Gone { name: "q" })
    let v: Vec<str | i64> = [1, "x", 5]
    println(f"{early(a)} {early(3)} {steps(g)} {steps(b)} {steps(6)}")
    println(f"{other(a)} {other(1)} {count(v)}")
    println(f"{kind(a)} {kind(9)} {kind(4)} {kind(g)}")
    let y: str | i64 = 4
    if y is_a i64 { loop { break } }
    println(match y { str => y, i64 => "still both" })
}
"""
    want = "a! number -1 3 7\ntext\na! left 6\na! big 8 no q\nstill both\n"
    start = "fn shout(s: str) -> str = s\nfn main() {\n    let c = true\n    "
    path = os.path.join(td, "narrow.rama")
    b = s1_bin
    for opt in ("-O0", "-O2"):
        with open(path, "w") as f: f.write(code)
        r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
        assert r.returncode == 0 and r.stdout == want, f"{b} {opt}: {r.returncode} {r.stdout}{r.stderr}"
    for body in ("let x: str | i64 = if c { \"a\" } else { 1 }\n", "mut x: str | i64 = if c { \"a\" } else { 1 }\n    if x is_not_a str { return }\n    x = 4\n",
            "let x: str | i64 = if c { \"a\" } else { 1 }\n    if x is_a i64 { loop { break } }\n", "let x: str | i64 = if c { \"a\" } else { 1 }\n    if x is_a i64 { println(\"n\") }\n"):
        with open(path, "w") as f: f.write(start + body + "    println(shout(x))\n}\n")
        r = run([b, "check", "--allow-unformatted", path])
        assert r.returncode != 0 and "is `str`, not `str | i64`: find out which one it is with `is_a` or `match`" in r.stderr, f"{b} {body}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(start + "mut x: str | i64 = if c { \"a\" } else { 1 }\n    if x is_not_a str { return }\n    println(shout(x))\n    x = 4\n}\n")
    r = run([b, "run", "--allow-unformatted", path])
    assert r.returncode == 0 and r.stdout == "a\n", f"{r.stdout}{r.stderr}"
    ok("the type of a variable after an early exit and in the arms of match")


def run_plain_struct_tests(s1_bin, td):
    """A struct without fields is written without braces, and a name that means nothing is an error."""
    code = """struct Closed
struct Conf { size: i64 = 3 }
impl Error for Closed { fn message(self) -> str = "closed" }
fn send(n: i64) -> str | Closed {
    if n < 3 { return Closed }
    return f"got {n}"
}
fn pick(n: i64) -> str | Closed = if n < 3 { Closed } else { "some" }
fn show(c: Closed) -> str = c.message()
fn main() {
    println(send(1) else { "err" })
    println(send(4) else { "err" })
    match pick(1) { str as s => println(s), Closed => println("was closed") }
    let c = Closed
    println(f"{show(c)} {show(Closed)} {c.message()} {Conf { }.size}")
    let v = [Closed, Closed]
    println(f"{v.len()} {v[0].message()} {Closed == c}")
    let defer = 4
    println(f"{defer}")
}
"""
    path = os.path.join(td, "plain.rama")
    bad = [
        ("struct Gone { }\nfn main() { }", "1: error[empty_braces]: a struct without fields has no braces: write `struct Gone`"),
        ("struct Gone\nfn f() -> Gone = Gone { }\nfn main() { f() }", "2: error[empty_braces]: a struct without fields has no braces: write `Gone`"),
        ("struct P { x: i64 }\nfn f() -> P = P\nfn main() { f() }", "2: error[undefined_var]: `P` is a struct with fields: write `P { .. }`"),
        ("fn main() { let y = foo + 1\n    println(f\"{y}\") }", "1: error[undefined_var]: there is no variable, constant, or function `foo` here"),
        ("fn main() { println(f\"{foo}\") }", "1: error[undefined_var]: there is no variable, constant, or function `foo` here"),
        ("fn main() { { let a = 1\n    println(f\"{a}\") }\n    println(f\"{a}\") }", "3: error[undefined_var]: there is no variable, constant, or function `a` here"),
        ("fn main() {\n    defer println(\"x\")\n}", "2: error[no_defer]: `defer` does not exist: a type with `fn close(self)` closes itself in `with open(path) as f { .. }`"),
        ("fn main() {\n    defer { println(\"x\") }\n}", "2: error[no_defer]: `defer` does not exist: a type with `fn close(self)` closes itself in `with open(path) as f { .. }`"),
    ]
    lock = """use std/sync
fn add(count: Mutex<i64>) {
    for i in 0..200000 { with count.lock() as held { if i % 2 == 0 { continue }
        held.value += 1 } }
}
fn main() {
    let count = Mutex.new(0)
    let a = Task.spawn(add, count)
    let b = Task.spawn(add, count)
    a.join()
    b.join()
    println(f"{count.get()}")
}
"""
    b = s1_bin
    for text, want in ((code, "err\ngot 4\nwas closed\nclosed closed closed 3\n2 closed true\n4\n"), (lock, "200000\n")):
        for opt in ("-O0", "-O2"):
            with open(path, "w") as f: f.write(text)
            r = run([b, "run", "--allow-unformatted", opt, path], cwd=RAMA_DIR, timeout=30)
            assert r.returncode == 0 and r.stdout == want, f"{b} {opt}: {r.returncode} {r.stdout}{r.stderr}"
    for text, want in bad:
        with open(path, "w") as f: f.write(text + "\n")
        r = run([b, "check", "--allow-unformatted", path])
        got = [l.replace(path + ":", "") for l in r.stderr.splitlines() if "error[" in l]
        assert r.returncode != 0 and got == [want], f"{b} {text}: {r.returncode} {r.stdout}{r.stderr}"
    ok(f"structs without fields, `with mutex.lock()`, and {len(bad)} mistakes with names")


def run_name_and_type_review_tests(s1_bin, td):
    """Mistakes that a review of narrowing, soft keywords, and structs without fields found."""
    narrow = "fn f(x: str | i64, n: i64) -> i64 { if x is_not_a str { BODY }\n    return x.len() }\nfn main() { let t = \"ab\"\n    println(f\"{f(t, 3)}\") }\n"
    bad = [ # code, part of the error
        (narrow.replace("BODY", "match n { 1 => { return 0 } }"), "str | i64"),
        (narrow.replace("BODY", "match n > 2 { true => { return 0 }, false => { println(\"x\") } }"), "str | i64"),
        (narrow.replace("BODY", "exit(1)") + "fn exit(n: i64) { println(f\"{n}\") }\n", "str | i64"),
        (narrow.replace("BODY", "loop { for _ in 0..(if true { break } else { 3 }) { } }"), "str | i64"),
        ("fn eat(own s: str) -> i64 = s.len()\nfn f(own x: str | i64) -> i64 {\n    let a = match x { str => eat(move x), i64 => 1 }\n    return a + match x { str => eat(move x), i64 => 1 }\n}\nfn main() { let t = \"ab\"\n    println(f\"{f(t)}\") }\n", "use_after_move"),
        ("fn eat(own s: str) -> i64 = s.len()\nfn f(own x: str | i64) -> i64 {\n    if x is_a str { println(f\"{eat(x)}\") }\n    return if x is_a str { 1 } else { 2 }\n}\nfn main() { let t = \"ab\"\n    println(f\"{f(t)}\") }\n", "use_after_move"),
        ("struct Gone\nenum E { Here, Gone }\nfn f() -> E { return Gone }\nfn main() { f() }\n", "`Gone` is a struct and a variant of `E`: rename one of them"),
        ("fn main() { println(f\"{alloc + 1}\") }\n", "there is no variable, constant, or function `alloc` here"),
        ("fn main() { println(f\"{@same(1, 1)}\") }\n", "raw primitives are written '#same(..)'"),
    ]
    closing = """struct O { n: i64 }
struct H { n: i64 }
impl H { fn close(self) { println(f"close {self.n}") } }
fn mk(o: O) -> H = H { n: o.n }
"""
    good = [
        (narrow.replace("BODY", "match n { 1 => { return 0 }, _ => { return 5 } }"), "2\n"),
        (narrow.replace("BODY", "match n > 2 { true => { return 0 }, false => { return 1 } }"), "2\n"),
        (narrow.replace("BODY", "exit_proc(1)"), "2\n"),
        ("fn f(total: i64) -> i64 = total\nfn main() {\n    let comptime = 4\n    let y = comptime\n    fn inner() -> i64 = 2\n    println(f\"{f(3)} {y} {inner()}\")\n}\n", "3 4 2\n"),
        ("fn main() {\n    let region = 5\n    if 1 <\n    region { println(\"less\") }\n}\n", "less\n"),
        ("fn a() -> i64 { with mk(O { n: 1 }) as x { println(f\"{if x.n == 1 { with mk(O { n: 2 }) { return 7 } } else { 3 }}\") }\n    return 0 }\n" + closing
            + "fn main() {\n    println(f\"{a()}\")\n    with (H { n: 5 }) as f { println(f\"{f.n}\") }\n    if mk(O { n: 6 }).n == 6 { println(\"six\") }\n}\n", "close 2\nclose 1\n7\n5\nclose 5\nsix\n"),
        ("struct Gone\nimpl Gone { fn name(self) -> str = \"gone\" }\nstruct B { g: Gone = Gone, n: i64 = 1 }\nfn main() { println(f\"{B { }.g.name()} {B { }.n}\") }\n", "gone 1\n"),
        (closing + "fn main() {\n    with " + ", ".join(f"mk(O {{ n: {i} }}) as a{i}" for i in range(60)) + " { println(f\"{a59.n}\") }\n}\n", "59\n" + "".join(f"close {i}\n" for i in range(59, -1, -1))),
        ("use names_shop\nenum E { Here, Gone }\nfn f(n: i64) -> E = if n == 1 { Here } else { Gone }\nfn main() { println(match f(2) { Here => \"here\", Gone => \"mine\" })\n    println(shop_text()) }\n", "mine\nshop gone\n"),
    ]
    with open(os.path.join(td, "names_shop.rama"), "w") as f:
        f.write("struct Gone\nimpl Gone { fn name(self) -> str = \"shop gone\" }\nfn lost() -> Gone { return Gone }\npub fn shop_text() -> str = lost().name()\n")
    path = os.path.join(td, "review.rama")
    b = s1_bin
    for text, want in bad:
        with open(path, "w") as f: f.write(text)
        r = run([b, "check", "--allow-unformatted", path], timeout=20)
        assert r.returncode != 0 and want in r.stderr, f"{b} should reject\n{text}{r.returncode} {r.stdout}{r.stderr}"
    for text, want in good:
        with open(path, "w") as f: f.write(text)
        for opt in ("-O0", "-O2"):
            r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
            assert r.returncode == 0 and r.stdout == want, f"{b} {opt}\n{text}{r.returncode} {r.stdout}{r.stderr}"
    r = run([b, "check", os.path.join(RAMA_DIR, "tests", "gpu_kernels.rama")], cwd=RAMA_DIR)
    assert "undefined_var" not in r.stderr, f"{b}: {r.stderr}"
    ok(f"{len(bad)} programs that narrowed or named things wrongly, and {len(good)} that are right")


DATA_AND_JSON = r"""use ext/json@0.1.0 as json
use std/clock
use std/float

@json.Data
enum Heating { Cold, Stove(i64), Gas(str, f64) }

@json.Data
struct Owner { name: str, phone: str = "" }

@json.Data
struct Hut {
    id: i64
    name: str
    price: f64 = 20.0
    tags: Vec<str> = []
    owner: Owner = Owner { name: "nobody" }
    heating: Heating = Cold
}


proto Show {
    fn show(self) -> str
    fn make(n: i64) -> Self
}

impl Show for i64 {
    fn show(self) -> str = f"{self}"
    fn make(n: i64) -> i64 = n
}

impl<T: Show> Show for Vec<T> {
    fn show(self) -> str {
        let out: Vec<u8> = []
        for x in self { out.append(x.show()).append(";") }
        return f"[{out.to_str()}]"
    }
    fn make(n: i64) -> Vec<T> = [T.make(n), T.make(n + 1)]
}

struct Box { n: i64 }

const MAX = 3

impl Box {
    fn put<T: json.Data>(self, x: T) -> Box { self.n += json.write(x).len(); return self }
    fn read<T: json.Data>(self, text: str) -> T | json.DataError = json.read<T>(text)
}

fn build<T: Show>(n: i64) -> T = T.make(n)

fn both(a: bool, b: bool) -> bool = a && b

fn fail(text: str) -> str {
    return match json.read<Hut>(text) { Hut as h => json.write(h), json.DataError as e => e.message() }
}

fn parsed(text: str) -> str {
    return match json.parse(text) { json.Value as v => json.write(v), json.DataError as e => e.message() }
}

test "types as data" {
    let huts = [Hut { id: 1, name: "Falcon" }, Hut { id: 2, name: "Reed", tags: ["wet"], heating: Gas("LPG", 2.5) }]
    let text = json.write(huts)
    assert_eq(text, r#"[{"id":1,"name":"Falcon","price":20.0,"tags":[],"owner":{"name":"nobody","phone":""},"heating":"Cold"},{"id":2,"name":"Reed","price":20.0,"tags":["wet"],"owner":{"name":"nobody","phone":""},"heating":{"Gas":["LPG",2.5]}}]"#)
    let back = json.read<Vec<Hut>>(text) else { assert(false); return }
    assert(back == huts)
    assert_eq(fail(r#"{"id": 3, "name": "Oak", "heating": {"Stove": 2}, "extra": [1], "price": null}"#), r#"{"id":3,"name":"Oak","price":20.0,"tags":[],"owner":{"name":"nobody","phone":""},"heating":{"Stove":2}}"#)
    assert_eq(fail(r#"{"id": 3}"#), "name: expected text, found nothing")
    assert_eq(fail(r#"{"id": 2.5, "name": "x"}"#), "id: expected a whole number, found 2.5")
    assert_eq(fail(r#"{"id": 3, "name": "Oak", "owner": {"name": 4}}"#), "owner.name: expected text, found 4")
    assert_eq(fail(r#"{"id": 3, "name": "Oak", "tags": ["a", 4]}"#), "tags[1]: expected text, found 4")
    assert_eq(fail(r#"{"id": 3, "name": "Oak", "heating": "Coal"}"#), r#"heating: expected `Cold`, `Stove` or `Gas`, found "Coal""#)
    assert_eq(fail("[1]"), "expected a record, found a list")
}

test "blocks inside of blocks" {
    let huts = [Hut { id: 1, name: "Falcon", price: 34.5 }, Hut { id: 2, name: "Reed", price: 28.0 }]
    let limit = 30.0
    let doc = json! {
        "cheap": jq!(huts) { .[] | select(.price < limit) | .name },
        "first": jq!(json! { "a": [huts[0]] }) { .a[0].name },
        "inner": json! { "x": [jq!(huts) { length }, json! { [1, 2] }] },
        "names": huts.map(|h| h.name),
        "text": f"{huts.len()} huts",
        "pick": match huts.len() { 0 => "none", _ => "some" },
        "if": if limit > 1.0 { "y" } else { "z" },
        "rest": [{}, [], null, true, -2.50, "a\"<b>"]
    }
    assert_eq(json.write(doc), r#"{"cheap":["Reed"],"first":"Falcon","inner":{"x":[2,[1,2]]},"names":["Falcon","Reed"],"text":"2 huts","pick":"some","if":"y","rest":[{},[],null,true,-2.50,"a\"\u003cb\u003e"]}"#)
    assert_eq(json.write(jq!(doc) { .nope.x }), "null")
    assert_eq(json.write(json! { }), "{}")
}

fn half_time() -> json.Value {
    let t = Clock.now_ns() / 2
    return json! { "t": t, "late": Clock.now_ns() > 10 }
}

test "the result of a function of a proto" {
    MockClock.set(8)
    with Clock = MockClock { assert_eq(json.write(half_time()), r#"{"t":4,"late":false}"#) }
}

@json.Data
struct Nothing


test "names that are values" {
    assert_eq(json.write(json! { "a": Cold, "b": [Cold, Stove(2)], "c": Nothing }), r#"{"a":"Cold","b":["Cold",{"Stove":2}],"c":{}}"#)
    assert_eq(Cold.to_data().len(), 4)
}

test "raw texts" {
    let n = 1
    assert_eq(json.write(json! { "a": r#"x", "b": "y"#, "c": r"\", "d": [r#"}]"#, n], "e": r#"say "a, b""#.len(), "f": f"{n}, {n}" }), r#"{"a":"x\", \"b\": \"y","c":"\\","d":["}]",1],"e":10,"f":"1, 1"}"#)
}

test "one by one after .[]" {
    let doc = json! { "l": [{ "q": "x", "p": [1, 2] }, { "p": [3], "q": "yé" }], "m": { "b": 1, "a": 2 } }
    assert_eq(json.write(jq!(doc) { .l[] | .p[0] }), "[1,3]")
    assert_eq(json.write(jq!(doc) { .l[] | .p | length }), "[2,1]")
    assert_eq(json.write(jq!(doc) { .l[] | keys }), r#"[["p","q"],["p","q"]]"#)
    assert_eq(json.write(jq!(doc) { .l[].p[] }), "[1,2,3]")
    assert_eq(json.write(jq!(doc) { .l[] | .q | length }), "[1,2]")
    assert_eq(json.write(jq!(doc) { .l | length }), "2")
    assert_eq(json.write(jq!(doc) { .l[1].q }), "\"yé\"")
    assert_eq(json.write(jq!(doc) { .m[] }), "[1,2]")
    assert_eq(json.write(jq!(doc) { .m | keys }), r#"["a","b"]"#)
    assert_eq(json.write(jq!(doc) { .l[1] | select(.q == "x") }), "null")
    assert_eq(json.write(jq!(doc) { .l.q }), "null")
}

fn heating(text: str) -> str = fail(rf#"{{"id": 3, "name": "Oak", "heating": {text}}}"#)

test "only what fits" {
    assert_eq(heating(r#"{"Cold": 5}"#), "heating.Cold: this takes no value")
    assert_eq(heating(r#""Stove""#), "heating.Stove: this needs a value")
    assert_eq(heating(r#"{"Gas": ["a", 1, 2]}"#), "heating.Gas: expected 2 values, found 3")
    assert_eq(heating(r#"{"Gas": "a"}"#), "heating.Gas: this needs a list of 2 values")
    assert_eq(parsed(r#"{"name": "admin\u0000-not"}"#), r"line 1, column 22: a text cannot contain `\u0000`")
}

test "JSON text" {
    for t in ["[]", "{}", "[1,-0.5e+3,true,null]", r#"{"a":{"b":[[]]}}"#] { assert_eq(parsed(t), t) }
    assert_eq(parsed(r#""\ud83d\ude00 \u00e9\/""#), "\"😀 é/\"")
    for t in ["[1,2", "{\"a\" 1}", "[01]", "[1.]", "nul", "[1] 2", "", "[1,]", "[+1]", "\"\\x\"", "\"a"] { assert(parsed(t).starts_with("line 1, column ")) }
    mut deep = "1"
    for _ in 0..300 { deep = f"[{deep}]" }
    assert(parsed(deep).contains("inside of each other"))
}

test "generic methods and lists" {
    assert_eq([[1], [2, 3]].show(), "[[1;];[2;3;];]")
    assert_eq(build<Vec<Vec<i64>>>(5).show(), "[[5;6;];[6;7;];]")
    assert_eq(Vec<i64>.make(4).show(), "[4;5;]")
    assert_eq(Box { n: 0 }.put([1, 2]).put("abc").n, 10)
    let v = Box { n: 0 }.read<Vec<i64>>("[4]") else { assert(false); return }
    assert_eq(v[0], 4)
    let (b, c) = (Box { n: 1 }, 4)
    assert(both(b.n < MAX, c > (2)))
}

fn main(args: Vec<str>) {
    let text = read_file(args[0]) else { return }
    let out = Vec<u8>.with_cap(1000000)
    for line in text.to_str().split('\n') {
        if line.len() == 0 { continue }
        let x = f64_read(line) else { out.append("bad\n"); continue }
        out.append(f"{f64_bits(x)} {f64_to_str(x)}\n")
    }
    print(out.to_str())
}
"""

DATA_MISTAKES = [
    ("struct Hut { a: i64 }\nfn main() { let h = Hut { a: 1 }; println(json.write(h)) }", "missing_impl", "`Hut` has none"),
    ("struct Hut { a: i64 }\nfn main() { let h = Hut { a: 1 }; println(json.write(json! { \"h\": h })) }", "missing_impl", "`Hut` has no `impl Data`"),
    ("struct Owner { a: i64 }\n@json.Data\nstruct Hut { o: Owner }\nfn main() { }", "missing_impl", "`Owner` has none"),
    ("proto Q { fn q(self) -> i64 }\nstruct Hut { a: i64 }\nimpl Q for Hut\nfn main() { }", "missing_body", "only those of `Data`"),
    ("struct Hut { a: i64 }\nimpl json.Data for Hut\nfn main() { }", "missing_body", "write `@json.Data` before the declaration of `Hut`"),
    ("impl json.Data for Hot\nfn main() { }", "missing_body", "neither a struct nor an enum"),
    ("struct S { a: i64 }\nimpl<T> S { fn f(self) { } }\nfn main() { }", "generic_impl", "is for a type with `<T>`, such as `Vec<T>`"),
    ("fn main() { println(json.write(json! { a: 1 })) }", "", ""),
    ("fn main() { println(json.write(json! { \"a\": \"b\"# })) }", "", ""),
    ("fn main() { let d = json! { \"a\": 1 }; println(json.write(jq!(d) { .a[ })) }", "dsl", "jq!"),
]


# A type of another file: its variants, field types, and default values mean what they mean there.
DATA_HOME = """use ext/json@0.1.0 as json

const LIMIT = 7
@json.Data
pub enum Color { Red, Green(i64) }
@json.Data
struct Inner { n: i64 = LIMIT }
pub enum Shade { Dark, Of(Vec<Color>) }
pub struct Paint { limit: i64 = LIMIT, color: Color = Red, shades: Vec<Shade> = [], inner: Inner = Inner { } }
"""
DATA_USER = """use ext/json@0.1.0 as json
use home as m

struct Color { other: str }
struct Inner { x: f64 }
const LIMIT = 99

impl json.Data for m.Shade
impl json.Data for m.Paint

fn main() {
    let p = json.read<m.Paint>(r#"{"shades": ["Dark", {"Of": [{"Green": 4}, "Red"]}]}"#) else { println("bad"); return }
    println(json.write(p))
    let (color, inner) = (Color { other: "a" }, Inner { x: 1.0 })
    println(f"{color.other} {inner.x > 0.5} {LIMIT}")
}
"""
DATA_WANT = """{"limit":7,"color":"Red","shades":["Dark",{"Of":[{"Green":4},"Red"]}],"inner":{"n":7}}
a true 99
"""


def float_cases(n):
    """Numbers that are hard to write and read: random bits, powers of two and ten, tiny ones, and exact middles."""
    import decimal, random, struct
    rng = random.Random(7)
    of_bits = lambda b: struct.unpack("<d", struct.pack("<Q", b))[0]
    out = ["0", "-0", "1e309", "-1e400", "abc", "", ".", "1e", "5e-324", "2e-324", "1.7976931348623157e308", "9007199254740993", "1e23", "0.001", "1e15", "1e16", "1e17"]
    for _ in range(n):
        x = rng.choice([of_bits(rng.getrandbits(63)), round(rng.uniform(-1000, 1000), rng.randint(0, 6)), of_bits(rng.randint(0, 2046) << 52 | rng.choice([0, 1, 2**52 - 1])), rng.getrandbits(40) * 5e-324, 10.0 ** rng.randint(-320, 308) * rng.randint(1, 99)])
        if x == x and abs(x) != float("inf"): out.append(repr(x))
    with decimal.localcontext() as ctx:
        ctx.prec = 1200
        for _ in range(n // 8):
            b = rng.randint(1, (2046 << 52) - 2)
            out.append(str((decimal.Decimal(of_bits(b)) + decimal.Decimal(of_bits(b + 1))) / 2))
    return [s for s in out if s]


def run_project_tests(s1_bin, td):
    """`rama new`, `rama init`, the commands without a file name, and `rama -e`."""
    top = os.path.join(td, "projects"); os.makedirs(top)
    env = {k: v for k, v in os.environ.items() if k != "RAMA_HOME"}
    rama = os.path.join(td, "rama"); os.symlink(s1_bin, rama) # as on the PATH of a user
    def go(cwd, *args, code=0):
        r = run([rama, *args], cwd=os.path.join(top, cwd), env=env)
        assert r.returncode == code, f"rama {args} in {cwd}: {r.returncode} {r.stdout}{r.stderr}"
        return r.stdout + r.stderr
    def put(path, text):
        os.makedirs(os.path.dirname(os.path.join(top, path)), exist_ok=True)
        with open(os.path.join(top, path), "w") as f: f.write(text)

    assert "cd huts && rama run" in go(".", "new", "huts")
    assert sorted(os.listdir(os.path.join(top, "huts"))) == [".gitignore", "main.rama", "project.rama"]
    assert go("huts", "run") == "Hello, world!\n"
    go("huts", "fmt", "--check")
    put("huts/lib/two.rama", 'pub fn two() -> i64 = 2\n\ntest "two" {\n    assert_eq(two(), 2)\n}\n')
    put("huts/build/old.rama", 'test "not part of the project" {\n    assert(false)\n}\n')
    put("huts/other/project.rama", "")
    put("huts/other/x.rama", 'test "another project" {\n    assert(false)\n}\n')
    put("huts/project.rama", 'const NAME = "huts"\nconst VERSION = "0.1.0"\n'.replace("const", "pub const"))
    put("huts/main.rama", 'use lib/two\nuse project as project\n\nfn main(args: Vec<str>) {\n    println(f"{project.NAME} {project.VERSION} {two()} {args.len()}")\n}\n\ntest "main" {\n    assert_eq(two(), 2)\n}\n')
    for cwd in ("huts", "huts/lib"):
        assert go(cwd, "run", "--", "a", "-b") == "huts 0.1.0 2 2\n"
        go(cwd, "check")
        out = go(cwd, "test") # `main.rama` imports `two.rama`, and each runs its own test only
        assert out.count("1 passed, 0 failed") == 2 and "another" not in out and "not part" not in out, out
        go(cwd, "build")
        assert run([os.path.join(top, "huts/build/huts")]).stdout == "huts 0.1.0 2 0\n"
        os.remove(os.path.join(top, "huts/build/huts"))
    go("huts/lib", "build", "-o", "here"); assert os.path.exists(os.path.join(top, "huts/lib/here"))
    put("huts/lib/two.rama", 'pub fn two() -> i64 = 2\n\ntest "two" {\n    assert_eq(two(), 3)\n}\n')
    assert "1 failed" in go("huts", "test", code=1)

    ugly = "fn  f( ) { }\n"
    for f in ("huts/build/ugly.rama", "huts/other/ugly.rama", "huts/.git/ugly.rama", "huts/lib/ugly.rama"): put(f, ugly)
    go("huts", "fmt")
    for f in ("huts/build/ugly.rama", "huts/other/ugly.rama", "huts/.git/ugly.rama", "huts/lib/ugly.rama"):
        with open(os.path.join(top, f)) as h: assert (h.read() == ugly) == ("/lib/" not in f), f"rama fmt and {f}"

    put("old/main.rama", 'fn main() {\n    println("kept")\n}\n')
    go("old", "init"); assert go("old", "run") == "kept\n"
    assert "already" in go("old", "init", code=1) and "exists already" in go(".", "new", "old", code=1)
    for name in ("a b", "-x", "", "x/", "é"): assert "error" in go(".", "new", name, code=2), name
    assert "--port" in go("huts", "run", "--port", code=2)
    assert "`foo` is not a command" in go(".", "foo", code=2) and "  new NAME " in go(".", "help")
    assert "no `project.rama`" in go(".", "run", code=2)
    for line, text in (('const NAMME = "x"', "project.rama:1: `NAMME` is unknown"), ("const NAME = 5", "must be a text"), ('const NAME = "a/b"', "a name has only"),
                       ('const RAMA = "99.0.0"', "needs Rama 99.0.0"), ('const MAIN = "app.rama"', "has no file app.rama"), ("const NAME = ", "has mistakes")):
        put("old/project.rama", line + "\n")
        assert text in go("old", "build", code=2), line
    put("old/src/app.rama", 'fn main() {\n    println("app")\n}\n'); put("old/project.rama", 'const MAIN = "src/app.rama"\n')
    assert go("old", "run") == "app\n"
    for code, want in (('"a;b".len()', "3\n"), ('"x = y"', "x = y\n"), ("if 1 > 0 { 2 } else { 3 }", "2\n"), ("[1, 2]", "[1,2]\n"), ("34.5", "34.5\n"), ("1 < 2", "true\n"), ("6 * 7", "42\n"), ('println("a b")', "a b\n"), ("let x = 2; println(f\"{x + args.len()}\")", "3\n"), ("[1, 2].len()", "2\n")):
        assert go(".", "-e", code, "--", "arg") == want, code
    ok("projects: new, init, run, build, check, test, and fmt without a file name, 12 mistakes, and `rama -e`")


def run_private_path_tests():
    """No published file names the home folder of the person who wrote it, not even a compiled one."""
    listed = run(["git", "ls-files", "-z", "-co", "--exclude-standard"], cwd=RAMA_DIR)
    for name in listed.stdout.split("\0"):
        path = os.path.join(RAMA_DIR, name)
        if os.path.islink(path) or not os.path.isfile(path): continue
        with open(path, "rb") as f: found = re.search(rb"/(home|Users)/[a-z][\w.-]*/", f.read())
        assert not found, f"{path} contains {found[0]}"
    ok("no published file contains the path of a home folder")


def run_annotation_tests(s1_bin, td):
    """`@sql.Table` and `@sql.Column`: what an extension gets to know about structs, also from other files, and mistakes."""
    folder = os.path.join(td, "annotations")
    os.makedirs(folder)
    def program(name, text):
        path = os.path.join(folder, name)
        with open(path, "w") as f: f.write(text)
        return path
    program("huts.rama", """use ext/sqlite@0.1.0

pub struct Missing

/// A hut
@sql.Table
pub struct MountainHut { pub id: i64, pub name: str, pub order: i64, @sql.Column("PRICE_EUR") pub price: Missing | f64, pub open: bool }

pub fn open_huts() -> SqliteDb {
    let db = sqlite_open(":memory:")
    sql!(db) { -- other columns and another order than in the struct
        CREATE TABLE mountain_hut (note TEXT, open BOOL NOT NULL, PRICE_EUR REAL, name TEXT NOT NULL, id INTEGER NOT NULL, "order" INT NOT NULL DEFAULT 0, PRIMARY KEY (id));
        INSERT INTO mountain_hut VALUES (1, 'Falcon', 7, 34.5, TRUE), (2, 'Reed', 8, NULL, FALSE);
    }
    assert_eq(db.error(), "")
    return db
}
""")
    main = """use ext/sqlite@0.1.0
use huts%s

@sql.Table("TBL_STAY") struct Stay { hut_id: i64, guest: str }

fn show(huts: Vec<%sMountainHut>) {
    for h in huts {
        let price = h.price
        println(f"{h.id} {h.name} {h.order} {h.open} {if price is_a f64 { f"{price}" } else { "no price" }}")
    }
}

fn main() {
    with %sopen_huts() as db {
        show(sql!(db) { SELECT * FROM mountain_hut ORDER BY id DESC; })
        show(sql!(db) { SELECT h.* FROM mountain_hut h WHERE PRICE_EUR IS NOT NULL; })
        let name = "Larch"
        show(sql!(db) { INSERT INTO mountain_hut (name, open) VALUES ($name, TRUE) RETURNING *; })
        sql!(db) { CREATE TABLE TBL_STAY (hut_id INT NOT NULL, guest TEXT NOT NULL); INSERT INTO TBL_STAY VALUES (1, 'Ann'); }
        let rows = sql!(db) { SELECT *, 1 FROM mountain_hut JOIN TBL_STAY ON hut_id = id; }
        println(f"{rows.len()} {rows[0].len()} {rows[0].col(6)} {db.error()}")
    }
    println(sql! { SELECT hut_id FROM TBL_STAY UNION SELECT h."order" FROM mountain_hut h; }.to_str())
}
"""
    want = "2 Reed 8 false no price\n1 Falcon 7 true 34.5\n1 Falcon 7 true 34.5\n3 Larch 0 true no price\n1 8 Ann \nSELECT hut_id FROM TBL_STAY UNION SELECT h.[order] FROM mountain_hut h\n"
    for alias, prefix in (("", ""), (" as h", "h.")):
        r = run([s1_bin, "run", "--allow-unformatted", program("main.rama", main % (alias, prefix, prefix))], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == want, r.stdout + r.stderr
    # `*` with joins: a shared column stands there once, and no value moves to another column
    r = run([s1_bin, "run", "--allow-unformatted", program("stars.rama", """use ext/sqlite@0.1.0

struct Missing
@sql.Table struct Hut { id: i64, name: str, area: str }
@sql.Table struct Stay { id: i64, guest: str | Missing }
@sql.Table struct Both { id: i64, name: str, area: str, guest: str }

fn show(rows: Vec<SqlRow>) {
    for row in rows { println(row.cells.map(|c| f"{c}|").fold("", |a, b| f"{a}{b}")) }
}

fn main() {
    with sqlite_open(":memory:") as db {
        sql!(db) {
            CREATE TABLE hut (area TEXT NOT NULL, name TEXT NOT NULL); ALTER TABLE hut ADD COLUMN id INT NOT NULL DEFAULT 0;
            CREATE TABLE stay (guest TEXT, id INT NOT NULL DEFAULT 5);
            CREATE TABLE both (guest TEXT NOT NULL, id INT NOT NULL, name TEXT NOT NULL, area TEXT NOT NULL);
            INSERT INTO hut VALUES (1, 'Falcon', 'North'); INSERT INTO stay VALUES (1, 'Ann');
            INSERT INTO both SELECT * FROM hut JOIN stay USING (id);
        }
        for b in sql!(db) { SELECT * FROM both; } { println(f"{b.id} {b.name} {b.area} {b.guest}") }
        show(sql!(db) { SELECT * FROM hut NATURAL JOIN stay; })
        show(sql!(db) { SELECT * FROM stay RIGHT JOIN hut USING (id) WHERE 1 = 1; })
        show(sql!(db) { SELECT * FROM hut h JOIN (SELECT 7 AS n) q ON 1 = 1; })
        show(sql!(db) { SELECT s.* FROM hut h LEFT JOIN stay s ON s.id = 99; })
        show(sql!(db) { WITH q (id, name, area, guest) AS (SELECT * FROM hut JOIN stay USING (id)) SELECT guest, id FROM q; })
        for h in sql!(db) { UPDATE hut AS h SET name = 'Reed' FROM stay WHERE stay.id = h.id RETURNING *; } { println(f"{h.id} {h.name} {h.area}") }
        println(f"{sql!(db) { INSERT INTO stay DEFAULT VALUES; }} {sql!(db) { SELECT * FROM stay; }.len()} {db.error()}")
        sql!(db) { ALTER TABLE stay DROP COLUMN guest; }
        println(f"{sql!(db) { SELECT * FROM stay; }.len()} {db.error()}")
    }
}
""")], cwd=RAMA_DIR)
    want = "1 Falcon North Ann\n1|Falcon|North|Ann|\n1|Ann|Falcon|North|\n1|Falcon|North|7|\n||\nAnn|1|\n1 Reed North\n1 2 \n0 no such column: guest\n"
    assert r.returncode == 0 and r.stdout == want, r.stdout + r.stderr
    # Names that a database could read as something else
    r = run([s1_bin, "run", "--allow-unformatted", program("names.rama", """use ext/postgres@0.1.0

@sql.Table("TBL_HUT") struct Hut { id: i64, @sql.Column("PRICE_EUR") price: f64, user: str, rowNumber: i64 }

fn main() {
    for q in [sql! { SELECT * FROM "TBL_HUT"; }, sql! { INSERT INTO "TBL_HUT" VALUES (1, 2.0, 'a', 3); }, sql! { SELECT "H".*, user FROM TBL_HUT AS "H"; }] { println(q.to_str()) }
}
""")], cwd=RAMA_DIR)
    want = """SELECT id, "PRICE_EUR", "user", rowNumber FROM "TBL_HUT"
INSERT INTO "TBL_HUT" (id, "PRICE_EUR", "user", rowNumber) VALUES (1, 2.0, 'a', 3)
SELECT "H".id, "H"."PRICE_EUR", "H"."user", "H".rowNumber, "user" FROM TBL_HUT AS "H"
"""
    assert r.returncode == 0 and r.stdout == want, r.stdout + r.stderr
    # Two files that use each other, and a struct of the file itself before one with the same name from another
    program("lodges.rama", "use ext/sqlite@0.1.0\nuse names_main\n@sql.Table struct Hut { name: str, id: str }\npub fn lodge() -> str = sql! { SELECT * FROM lodge; }.to_str()\n")
    r = run([s1_bin, "run", "--allow-unformatted", program("names_main.rama", "use ext/sqlite@0.1.0\nuse lodges\n@sql.Table struct Hut { id: str, name: str }\n@sql.Table struct Lodge { id: i64 }\nfn main() { println(lodge()); println(sql! { SELECT * FROM hut; }.to_str()) }\n")], cwd=RAMA_DIR)
    assert r.returncode == 0 and r.stdout == "SELECT id FROM lodge\nSELECT id, name FROM hut\n", r.stdout + r.stderr

    hut = "@sql.Table struct Hut { id: i64, name: str }\n"
    def query(sql): return f"fn q() -> SqlQuery = sql! {{ {sql} }}\n"
    rejected = [
        ("@sql.Tabel struct Hut { id: i64 }", "there is no annotation `@sql.Tabel`; the extensions of this file have `@sql.Table`, `@sql.Column`"),
        ("@Table struct Hut { id: i64 }", "there is no annotation `@Table`"),
        ("@web.Page struct Hut { id: i64 }", "there is no annotation `@web.Page`"),
        ("@sql.Table(1) struct Hut { id: i64 }", "`name` of `@sql.Table` is `str`, not `i64`"),
        ('@sql.Table("a", "b") struct Hut { id: i64 }', "`@sql.Table` takes one value"),
        ("@sql.Table(name) struct Hut { id: i64 }", "must be written out"),
        ("@sql.Table struct Hut { @sql.Column id: i64 }", "`@sql.Column` needs a value for `name: str`"),
        ('@sql.Table @sql.Table("x") struct Hut { id: i64 }', "`@sql.Table` stands here twice"),
        ("struct X\nimpl X { @sql.Table fn f() { } }\nstruct Y { id: i64 }", "stands before a struct, an enum, or one of"),
        ("@sql.Tabel struct Hut { id: i64 }\n" + query("SELECT id FROM hut;"), "there is no annotation `@sql.Tabel`"),
        ('@sql.Table("") struct Hut { id: i64 }', "cannot be the name of a table"),
        ('@sql.Table struct Hut {\n    id: i64,\n    @sql.Column("a;b") no: i64\n}', "mistake.rama:4: error[annotation]: `no` has the column name `a;b`"),
        ("@sql.Table struct Hut { @sql.Table id: i64 }", "which stands before a struct"),
        ('@sql.Column("x") struct Hut { id: i64 }', "stands before a field"),
        (hut + query("SELECT * FROM hut JOIN (SELECT 1 AS id, 2) AS q USING (id);"), "has no name: give it one with `AS`"),
        ("@sql.Table fn f() { }", "stands before a struct, an enum, or one of"),
        ("@sql.Table enum E { A, B }", "stands before a struct or one of its fields"),
        ('struct Hut { @sql.Column("X") id: i64 }', "`Hut` has `@sql.Column` and needs `@sql.Table` too"),
        ("@sql.Table struct Hut { id: i64, list: Vec<i64> }", "`list` of `Hut` is `Vec<i64>`"),
        ("@sql.Table struct Hut", "`Hut` has no fields"),
        ('@sql.Table struct Hut { @sql.Column("ID") no: i64, id: i64 }', "two fields for the column `id`"),
        (hut + query("SELECT nope FROM hut;"), "there is no column `nope` here; there are id, name"),
        (hut + query("SELECT id FROM lodge;"), "the structs here have `hut`, as in `@sql.Table struct Lodge"),
        (query("SELECT id FROM mountain_hut;"), "a table needs a struct, as in `@sql.Table struct MountainHut"),
        (hut + '@sql.Table("HUT") struct Name { name: str }\n' + query("SELECT id FROM hut;"), "are both the table `hut`"),
        (hut + query("CREATE TABLE hut (id INT NOT NULL);"), "`Hut` has `name`, and the new table `hut` has no such column"),
        (hut + query("CREATE TABLE hut (id INTEGER PRIMARY KEY, name TEXT);"), "`name` can be NULL in the new table `hut`, and `Hut` always has a value"),
        (hut + query("CREATE TABLE hut (id INT PRIMARY KEY, name TEXT NOT NULL);"), "`id` can be NULL in the new table `hut`"), # only in SQLite
        (hut + query("CREATE TABLE hut (id INT NOT NULL, name REAL);"), "`name` is TEXT in `Hut`, and REAL in the new table"),
        (hut + query("schema hut (id INT);"), "`schema` is no longer needed"),
    ]
    for text, want in [(hut + query("SELECT id FROM hut;"), None)] + rejected:
        r = run([s1_bin, "check", "--allow-unformatted", program("mistake.rama", f"use ext/sqlite@0.1.0\n{text}\nfn main() {{ }}\n")], cwd=RAMA_DIR)
        if want is None: assert r.returncode == 0, r.stdout + r.stderr
        else: assert r.returncode != 0 and want in r.stdout + r.stderr, f"{text}: {r.stdout}{r.stderr}"
    ok(f"annotations: structs as tables of sql!, also from other files, and {len(rejected)} mistakes")


def run_sql_tests(s1_bin, td):
    """The SQL that `ext/sqlite` and `ext/sql` accept, what they write for a database, and their errors."""
    tables = "@sql.Table struct Hut { id: i64, name: str, price: f64 }\n@sql.Table struct Stay { hut_id: i64, guest: str, since: str }\n\n"
    path = os.path.join(td, "sql_block.rama")
    def program(ext, queries):
        fns = "".join(f"fn q{i}(id: i64, who: str, p: f64, ok: bool) -> SqlQuery {{\n    return sql! {{ {q} }}\n}}\n\n" for i, q in enumerate(queries))
        calls = "".join(f"    println(q{i}(1, \"a\", 1.5, true).to_str())\n" for i in range(len(queries)))
        with open(path, "w") as f: f.write(f"use ext/{ext}@0.1.0\n\n{tables}{fns}fn main() {{\n{calls}}}\n")
        return path
    accepted = [
        'SELECT * FROM hut',
        "SELECT h.*, s.guest FROM hut h JOIN stay AS s ON s.hut_id = h.id WHERE s.since > '2027-01-01'",
        'SELECT COUNT(*), AVG(price), MAX(name) FROM hut GROUP BY id HAVING COUNT(*) > 1',
        'SELECT name FROM hut WHERE id IN (SELECT hut_id FROM stay WHERE guest = $who) AND NOT price IS NULL',
        'SELECT name FROM hut h WHERE EXISTS (SELECT 1 FROM stay WHERE hut_id = h.id)',
        "SELECT CASE WHEN price > 10 THEN 'dear' ELSE 'cheap' END AS kind FROM hut ORDER BY kind",
        'WITH dear AS (SELECT id, name FROM hut WHERE price > $p) SELECT name FROM dear WHERE id = $id',
        'WITH RECURSIVE n (x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM n WHERE x < 9) SELECT x FROM n',
        'SELECT id FROM hut UNION SELECT hut_id FROM stay ORDER BY id LIMIT 3',
        "INSERT INTO hut (id, name, price) VALUES ($id, $who, $p), (2, 'x', NULL)",
        'INSERT INTO hut SELECT id + 1, name, price FROM hut',
        'INSERT INTO hut (id, name) VALUES ($id, $who) ON CONFLICT (id) DO UPDATE SET name = excluded.name WHERE price > 1 RETURNING id, name',
        'UPDATE hut SET price = price * 1.5, name = UPPER(name) WHERE id = $id',
        'DELETE FROM stay WHERE guest LIKE $who',
        'SELECT "name" FROM hut -- a comment\n LIMIT 1',
        'SELECT ROW_NUMBER() OVER (PARTITION BY name ORDER BY price DESC) AS n FROM hut',
        'CREATE UNIQUE INDEX i ON hut (name, price DESC)',
        'PRAGMA foreign_keys = ON',
        'SELECT price BETWEEN 1 AND $p FROM hut',
        "SELECT name || '!' FROM hut",
        'ALTER TABLE hut ADD COLUMN area TEXT; SELECT area FROM hut',
        "CREATE TABLE z (a INT, b VARCHAR(20) DEFAULT 'x', PRIMARY KEY (a), CHECK (a > 0)); INSERT INTO z (a) VALUES ($id)",
        'SELECT CAST(price AS INT) FROM hut',
        "SELECT COALESCE(name, 'none') FROM hut WHERE $ok",
        'SELECT SUM(price) OVER w FROM hut',
        'UPDATE hut SET price = s.hut_id FROM stay s WHERE s.hut_id = hut.id',
        'SELECT a.name FROM hut a, hut b WHERE a.id = b.id',
        'SELECT name FROM (SELECT name, id FROM hut) AS t WHERE id = 1',
        'SELECT name FROM hut LEFT JOIN stay ON hut_id = id',
        "REPLACE INTO hut (id, name) VALUES (1, 'a')",
        "INSERT OR IGNORE INTO hut (id, name) VALUES (1, 'a')",
        'SELECT COUNT(DISTINCT name) FROM hut',
        'SELECT -price, +1, 2e3 FROM hut',
    ]
    r = run([s1_bin, "run", "--allow-unformatted", program("sqlite", accepted)], cwd=RAMA_DIR)
    want = []
    for q in accepted: # only the values, comments, and line ends change
        n = iter(range(1, 9))
        want.append(re.sub(r"\$\w+", lambda _: f"?{next(n)}", q.replace("-- a comment\n ", "")).replace("; ", ";\n")
                    .replace("SELECT * FROM hut", "SELECT id, name, price FROM hut").replace("h.*", "h.id, h.name, h.price").replace('"name"', "[name]").replace("INTO hut SELECT", "INTO hut (id, name, price) SELECT"))
    assert r.returncode == 0 and r.stdout == "\n".join(want) + "\n", r.stdout + r.stderr
    rejected = [
        ('SELECT nope FROM hut', 'there is no column `nope` here; there are id, name, price'),
        ('SELECT name FROM huts', 'there is no table `huts`; the structs here have `hut`, `stay`'),
        ('SELECT name FROM hut WHERE id = $who:TEXT', '`id` is INT, and `$who:TEXT` is TEXT'),
        ("SELECT name FROM hut WHERE price = 'x'", "`price` is REAL, and `'x'` is TEXT"),
        ('SELECT id FROM hut JOIN stay ON hut_id = guest', '`hut_id` is INT, and `guest` is TEXT'),
        ('SELECT name FROM hut a JOIN hut b ON a.id = b.id', '`a` and `b` both have a column `name`'),
        ('CREATE TABLE z (a INT, b TEXT NOT NULL); INSERT INTO z (a) VALUES (1)', '`b` of `z` is `NOT NULL`'),
        ('INSERT INTO hut (id, name) VALUES (1)', 'gets 2 values here (id, name), and this row has 1'),
        ("INSERT INTO hut (id, name) VALUES ('a', 'b')", "`id` is INT, and `'a'` is TEXT"),
        ('UPDATE hut SET nope = 1', '`hut` has no column `nope`; it has id, name, price'),
        ('UPDATE hut SET id = 1.5', '`id` is INT, and `1.5` is REAL'),
        ('UPDATE hut SET name = name + 1', '`+` needs numbers, and `name` is TEXT'),
        ('SELECT name hut', 'there is no column `name` here'),
        ('SELECT FROM hut', 'a value is missing at `FROM`'),
        ('SELECT name FROM hut WHERE', 'a value is missing at the end'),
        ('SELECT name FROM hut WHERE name', '`WHERE` needs a condition'),
        ('SELECT SOUNDEXX(name) FROM hut', 'SQLite has no function `SOUNDEXX`'),
        ('SELECT name FROM hut ORDER price', '`BY` is missing at `price`'),
        ("SELECT name FROM hut LIMIT 'a'", 'a whole number or a parameter is missing'),
        ('SELECT name FROM hut WHERE id == 1', 'SQL compares with one `=`'),
        ('SELECT id FROM hut UNION SELECT hut_id, guest FROM stay', 'have 1 and 2 columns'),
        ('SELECT $id', 'the type of `$id` is not clear'),
        ('SELECT name FROM hut; DELETE FROM hut', 'must be the last one of its block'),
        ('BEGIN', 'with db.begin() as tx'),
        ('SELEC name FROM hut', '`SELEC` does not start a statement'),
        ('SELECT order FROM hut', 'a value is missing at `order`'),
        ("SELECT name FROM hut WHERE id IN (1, 'a')", 'they cannot be compared'),
        ("INSERT INTO hut (id, name) VALUES (1, 'a) ", 'a text has no closing'),
        ('SELECT name FROM hut WHERE (id = 1', '`)` is missing at the end'),
        ('SELECT h.nope FROM hut h', '`h` has no column `nope`'),
        ('SELECT x.id FROM hut h', '`x` is not in `FROM`'),
        ('SELECT name FROM hut WHERE id = $who', 'is `i64`, not `str`'),
        ('CREATE TABLE t (a INT, a INT)', 'has two columns `a`'),
        ('SELECT name::TEXT FROM hut', 'SQLite has no `::`'),
        ('SELECT SUM(name) FROM hut', '`SUM` needs numbers'),
        ('SELECT name FROM hut extra words', 'this is not expected here: `words`'),
    ]
    for q, want in rejected:
        r = run([s1_bin, "check", "--allow-unformatted", program("sqlite", [q])], cwd=RAMA_DIR)
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"{q}: {r.stdout}{r.stderr}"
    for q, want in (("SELECT name || 'x' FROM hut", "not every database has `||`"), ("DELETE FROM hut RETURNING id", "not every database has `RETURNING`"),
                    ("SELECT GROUP_CONCAT(name) FROM hut", "is not a function that every database has")):
        r = run([s1_bin, "check", "--allow-unformatted", program("sql", [q])], cwd=RAMA_DIR)
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"{q}: {r.stdout}{r.stderr}"
    # One query, written for databases with other parameters, quotes, and limits
    with open(path, "w") as f: f.write("""use ext/sql@0.1.0

@sql.Table
struct Hut { name: str, order: i64, area: str }

fn page(area: str, count: i64, skip: i64) -> SqlQuery = sql! {
    SELECT name FROM hut WHERE area = $area ORDER BY "order" LIMIT $count OFFSET $skip;
}

fn main() {
    let q = page("x", 5, 20)
    for d in [SqlDialect { }, SqlDialect { param: "$1", quotes: "``" }, SqlDialect { param: "?", limit: "FETCH", quotes: "[]" }] {
        let (text, params) = q.statement(0, d)
        println(f"{text} / {params.ints[1]} {params.ints[2]}")
    }
}
""")
    r = run([s1_bin, "run", path], cwd=RAMA_DIR)
    assert r.returncode == 0 and r.stdout == """SELECT name FROM hut WHERE area = ?1 ORDER BY "order" LIMIT ?2 OFFSET ?3 / 5 20
SELECT name FROM hut WHERE area = $1 ORDER BY `order` LIMIT $2 OFFSET $3 / 5 20
SELECT name FROM hut WHERE area = ? ORDER BY [order] OFFSET ? ROWS FETCH FIRST ? ROWS ONLY / 20 5
""", r.stdout + r.stderr
    # SQL of SQLite does not run on the driver of another database
    with open(path, "w") as f: f.write("""use ext/sqlite@0.1.0

struct Other { n: i64 }

impl SqlDb for Other {
    fn exec(self, _q: SqlQuery) -> i64 = self.n
    fn query(self, _q: SqlQuery) -> Vec<SqlRow> = []
    fn error(self) -> str = ""
}

fn main() {
    sql!(Other { n: 1 }) { PRAGMA user_version = 1 }
}
""")
    r = run([s1_bin, "check", path], cwd=RAMA_DIR)
    assert r.returncode != 0 and "takes a type with `impl SqliteSql`, and `Other` has none" in r.stdout + r.stderr, r.stdout + r.stderr
    ok(f"sql! knows {len(accepted)} kinds of statements, writes them for other databases, and reports {len(rejected) + 4} mistakes")


def run_postgres_tests(s1_bin, td):
    """`ext/postgres` against the recorded answers of a real server, servers that cheat at the login, and its SQL."""
    sys.path.insert(0, os.path.join(RAMA_DIR, "tests"))
    import postgres_server as pg
    program = os.path.join(td, "test_postgres")
    r = run([s1_bin, "build", os.path.join(RAMA_DIR, "tests/test_postgres.rama"), "-o", program], cwd=RAMA_DIR)
    assert r.returncode == 0, r.stdout + r.stderr
    with open(pg.SESSION) as f: session = json.load(f)
    # A password may hold any character
    port, problems, thread = pg.serve("p@ss/w:rd", "", session)
    r = run([program, f"postgres://guide:p%40ss%2Fw%3Ard@localhost:{port}/huts"], cwd=RAMA_DIR)
    thread.join(20)
    assert r.returncode == 0 and r.stdout == "postgres ok\n" and not problems, f"{r.stdout}{r.stderr}{problems}"
    for trick, password, want in (("signature", "x", "did not prove that it knows the password"), ("skip", "x", "did not prove that it knows the password"),
                                  ("nonce", "x", "the login of the server is not valid"), ("", "other", "password authentication failed")):
        port, problems, thread = pg.serve("x", trick)
        r = run([program, f"postgres://guide:{password}@127.0.0.1:{port}/huts"], cwd=RAMA_DIR)
        thread.join(20)
        assert r.returncode == 1 and want in r.stdout, f"{trick}: {r.stdout}{r.stderr}{problems}"
    for address, want in (("postgres://a@localhost/x?sslmode=require", "encrypted connections are not supported"), ("mysql://x", "an address looks like"),
                          ("postgres://a@localhost:99999/x", "is not a port"), ("postgres://a@localhost:1/x", "no PostgreSQL server answers"),
                          ("postgres://a@localhost/x?timeout=3", "the option `timeout` is not supported")):
        r = run([program, address], cwd=RAMA_DIR)
        assert r.returncode == 1 and want in r.stdout, r.stdout + r.stderr
    if os.environ.get("RAMA_TEST_POSTGRES"): # a real server, as in postgres://user:password@127.0.0.1:5432/db
        r = run([program, os.environ["RAMA_TEST_POSTGRES"]], cwd=RAMA_DIR)
        assert r.returncode == 0, r.stdout + r.stderr
    tables = "struct Missing\n@sql.Table struct Hut { id: i64, name: str, price: f64, open: bool, seen: str | Missing, info: str | Missing }\n@sql.Table struct Stay { hut_id: i64, guest: str, since: str }\n\n"
    path = os.path.join(td, "pg_sql.rama")
    accepted = [ # PostgreSQL 18 ran all of these
        'SELECT * FROM hut',
        'SELECT DISTINCT ON (name) name, price FROM hut ORDER BY name, price DESC',
        'SELECT COUNT(*) FILTER (WHERE price > $p), AVG(price)::INT FROM hut',
        'SELECT info -> \'a\' -> 0 ->> $who FROM hut WHERE info @> \'{"a": 1}\'',
        "SELECT name FROM hut WHERE seen > NOW() - INTERVAL '2 days'",
        'SELECT SUBSTRING(name FROM 2 FOR $id) FROM hut',
        "SELECT LEFT(name, $(id + 1)), LPAD(name, 9, '-') FROM hut",
        "SELECT TO_CHAR(seen, 'YYYY-MM') AS month, SUM(price) FROM hut GROUP BY TO_CHAR(seen, 'YYYY-MM')",
        'SELECT h.name, s.guest FROM hut h LEFT JOIN LATERAL (SELECT guest FROM stay WHERE hut_id = h.id LIMIT 1) AS s ON TRUE',
        'INSERT INTO hut (id, name, seen) VALUES ($id, $who, NOW()) ON CONFLICT (id) DO UPDATE SET name = excluded.name RETURNING *',
        'SELECT name FROM hut WHERE open AND NOT $ok',
        'SELECT name FROM hut ORDER BY price NULLS LAST LIMIT $id FOR UPDATE SKIP LOCKED',
        'WITH moved AS (DELETE FROM stay WHERE hut_id = $id RETURNING guest) SELECT guest FROM moved',
        'SELECT RANK() OVER (ORDER BY price DESC), LAG(price, $id) OVER (ORDER BY id) FROM hut',
        "SELECT name, CASE WHEN price > $p THEN $who ELSE 'x' END FROM hut",
        'UPDATE hut SET price = price * $p, seen = $who WHERE id = $id RETURNING id, price',
        'SELECT price * $id, ROUND(price * 2, 1), COALESCE(price, $p) FROM hut',
        'TRUNCATE hut',
        "CREATE TABLE z (a INT GENERATED ALWAYS AS IDENTITY PRIMARY KEY, b UUID NOT NULL DEFAULT gen_random_uuid(), c VARCHAR(20), d TIMESTAMP WITH TIME ZONE); INSERT INTO z (c) VALUES ('q') RETURNING a, c",
        'SELECT CAST($who AS DATE), $id:INT::TEXT, GREATEST(price, $p) FROM hut',
        "CREATE TABLE y (name TEXT, seen TIMESTAMPTZ, tags TEXT[]); SELECT name FROM y WHERE 'a' = ANY(tags) AND seen > NOW()",
        'SELECT name FROM hut WHERE price BETWEEN $id AND $p',
        'SELECT n FROM UNNEST(ARRAY[1, 2]) AS t (n)',
        'SELECT SUM(price) OVER w FROM hut WINDOW w AS (ORDER BY id)',
        'SELECT EXTRACT(EPOCH FROM seen)::BIGINT FROM hut',
        'SELECT name FROM hut WHERE seen::DATE = $who::DATE',
        'SELECT name FROM hut GROUP BY name HAVING SUM(price) > $p',
        "VALUES (1, 'a'), (2, 'b')",
        'SELECT MIN(seen), MAX(open::INT) FROM hut',
        'SELECT COUNT(DISTINCT name) FROM hut',
        'SELECT CONCAT(name, $who::TEXT) FROM hut',
        'SELECT name FROM hut WHERE id = ANY($ids) AND name <> ALL($names)',
        "SELECT t.a FROM (VALUES (1, 'x'), ($id:INT, 'y')) AS t (a, b) WHERE b = $who",
        "INSERT INTO hut (id, name) SELECT a, b FROM (VALUES (7, 'x')) AS t (a, b) RETURNING id",
        'SELECT SPLIT_PART(name, $who:TEXT, $id:INT), CHR($id:INT), ROUND(price, $id), LPAD(name, $id, $who:TEXT) FROM hut',
    ]
    def check(queries):
        fns = "".join(f"fn q{i}(id: i64, who: str, p: f64, ok: bool, ids: Vec<i64>, names: Vec<str>) -> SqlQuery {{\n    return sql! {{ {q} }}\n}}\n\n" for i, q in enumerate(queries))
        with open(path, "w") as f: f.write(f"use ext/postgres@0.1.0\n\n{tables}{fns}fn main() {{ }}\n")
        return run([s1_bin, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
    r = check(accepted)
    assert r.returncode == 0, r.stdout + r.stderr
    rejected = [("SELECT nope FROM hut", "there is no column `nope`"), ("SELECT name FROM hut WHERE id = ANY($who:TEXT)", "is `Vec"), ("INSERT OR IGNORE INTO hut (id, name) VALUES (1, 'a')", "PostgreSQL has no `INSERT OR ..`"),
                ("SELECT IFNULL(name, 'a') FROM hut", "PostgreSQL has no function `IFNULL`"), ("PRAGMA foreign_keys = ON", "does not start a statement"), ("WITH a AS (DELETE FROM stay) SELECT guest FROM a", "there is no column `guest`"),
                ("SELECT a FROM (VALUES (1, 2), (3)) AS t (a, b)", "have 2 and 1 values")]
    for q, want in rejected:
        r = check([q])
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"{q}: {r.stdout}{r.stderr}"
    ok(f"ext/postgres: a recorded session of a real server, SCRAM against 4 wrong logins, {len(accepted)} queries, and {len(rejected)} mistakes")


def run_hash_tests(s1_bin, td):
    """`std/hash` against Python's `hashlib`, around every length where the padding changes."""
    sizes = [0, 1, 3, 55, 56, 63, 64, 65, 119, 120, 128, 1000]
    path = os.path.join(td, "hash.rama")
    with open(path, "w") as f: f.write(f"""use std/encoding
use std/hash

fn main() {{
    for n in {sizes} {{
        let v = Vec<u8>.zeros(n)
        for i in 0..n {{ v[i] = i * 7 % 256 }}
        println(f"{{hex_encode(sha256(v))}} {{hex_encode(hmac_sha256(v, v))}} {{hex_encode(pbkdf2_sha256(v, v, n + 1))}}")
    }}
}}
""")
    want = ""
    for n in sizes:
        v = bytes(i * 7 % 256 for i in range(n))
        want += f"{hashlib.sha256(v).hexdigest()} {hmac.new(v, v, 'sha256').hexdigest()} {hashlib.pbkdf2_hmac('sha256', v, v, n + 1).hex()}\n"
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == want, r.stdout + r.stderr
    ok("std/hash: SHA-256, HMAC, and PBKDF2 agree with Python")


def run_static_c_tests(s1_bin, td):
    """`rama build --static`: C object files become a part of the program."""
    cc = shutil.which("cc")
    if not cc: ok("--static: skipped, there is no C compiler"); return
    folder = os.path.join(td, "static_c")
    os.makedirs(folder)
    flags = [cc, "-O1", "-ffreestanding", "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections", "-c"]
    def compile(name, text, *more):
        with open(os.path.join(folder, name + ".c"), "w") as f: f.write(text)
        r = run([*flags, *(more or ["-fno-pic"]), name + ".c", "-o", name + ".o"], cwd=folder)
        assert r.returncode == 0, r.stderr
    program = os.path.join(folder, "main.rama")
    def build(text, *options):
        with open(program, "w") as f: f.write(text)
        return run([s1_bin, "build", "--allow-unformatted", *options, program, "-o", os.path.join(folder, "out")], cwd=folder)
    # Variables with and without a value, tables of functions and texts, a constant, and a weak name that the other file replaces
    compile("shapes", """
static int calls; static int start = 40; static char big[100000];
extern double unit(double); extern int missing_function(int);
static long twice(long x) { return x * 2; }
static long square(long x) { return x * x; }
static long (*const table[])(long) = { twice, square };
static const char *const names[] = { "round", "flat" };
__attribute__((weak)) int version(void) { return 1; }
long apply(long which, long x) { calls++; big[calls] = 1; return table[which](x) + start; }
long count(void) { return calls + big[1]; }
const char *name_of(long i) { return names[i]; }
double area(double r) { return 3.25 * r * r + unit(r); }
long known(void) { return version(); }
long unused(void) { return missing_function(1); }
""")
    compile("units", "double unit(double x) { return x / 2; }\nint version(void) { return 2; }\n")
    source = """extern "libshapes.so.1" {
    fn apply(which: i64, x: i64) -> i64
    fn count() -> i64
    fn name_of(i: i64) -> str
    fn area(r: f64) -> f64
    fn known() -> i64
}

extern "libunits.so" { fn unit(x: f64) -> f64 }

trusted fn main() {
    println(f"{apply(0, 5)} {apply(1, 5)} {count()} {name_of(1)} {known()}")
    println(f"{area(2.0) == 14.0} {unit(3.0) == 1.5}")
}
"""
    for o in ("-O0", "-O2"):
        r = build(source, "--static", o)
        assert r.returncode == 0, r.stdout + r.stderr
        r = run([os.path.join(folder, "out")])
        assert r.returncode == 0 and r.stdout == "50 65 3 flat 2\ntrue true\n", r.stdout + r.stderr
        with open(os.path.join(folder, "out"), "rb") as f: assert b"ld-linux" not in f.read()
    one = lambda lib, fn: f'extern "{lib}" {{ fn {fn}() -> i64 }}\n\ntrusted fn main() {{ println(f"{{{fn}()}}") }}\n'
    compile("perthread", "static __thread long x; long per_thread(void) { return ++x; }\n")
    compile("pic", "extern long shared_value; long pic(void) { return shared_value; }\nlong shared_value = 3;\n", "-fPIC")
    compile("twin", "long known(void) { return 1; }\n")
    with open(os.path.join(folder, "text.o"), "w") as f: f.write("not an object file, but long enough to look at its first bytes ....")
    for text, want in ((one("libshapes.so", "unused"), "needs `missing_function`, which is in no object file"), (one("libshapes.so", "absent"), "no object file has `absent`"),
                       (one("libnowhere.so.2", "x"), "`--static` needs an object file for `libnowhere.so.2`"), (one("libtext.so", "x"), "is not an object file for x86-64"),
                       (one("libperthread.so", "per_thread"), "variables for each thread"), (one("libpic.so", "pic"), "-fno-pic"),
                       ('extern "libshapes.so" { fn count() -> i64 }\n' + one("libtwin.so", "known"), "have `known`")):
        r = build(text, "--static")
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"{want}: {r.stdout}{r.stderr}"
    sqlite = os.path.join(os.path.expanduser("~"), ".cache/rama/c/sqlite3.o")
    if os.path.exists(sqlite):
        r = run([s1_bin, "run", "--static", os.path.join(RAMA_DIR, "tests/test_sql_tx.rama")], cwd=RAMA_DIR)
        assert r.returncode == 0 and "sql tx ok" in r.stdout, r.stdout + r.stderr
        with open(program, "w") as f: f.write("""use ext/sqlite@0.1.0
use std/sync

@sql.Table
struct T { a: i64, b: str }

fn work(k: i64) -> i64 {
    with sqlite_open(":memory:") as db {
        sql!(db) { CREATE TABLE t (a INT NOT NULL, b TEXT NOT NULL); }
        for i in 0..500 { sql!(db) { INSERT INTO t VALUES ($(i * k), 'x'); } }
        return sql!(db) { SELECT SUM(a), POWER(2, 0.5) FROM t; }[0].col(0).to_int()
    }
}

fn main() {
    let tasks: Vec<Task<i64>> = []
    for k in 0..8 { tasks.push(Task.spawn(work, k)) }
    for t in tasks { println(f"{t.join()}") }
}
""")
        r = run([s1_bin, "run", "--static", program], cwd=folder)
        assert r.returncode == 0 and r.stdout == "".join(f"{124750 * k}\n" for k in range(8)), r.stdout + r.stderr
        if shutil.which("ldconfig") and "libsqlite3.so.0" in run(["ldconfig", "-p"]).stdout: # the library of the system needs threads of `pthread_create`
            for o in ("-O0", "-O2"):
                r = run([s1_bin, "run", o, program], cwd=folder)
                assert r.returncode == 0 and r.stdout == "".join(f"{124750 * k}\n" for k in range(8)), o + r.stdout + r.stderr
    ok(f"--static: links C code into the program, reports 7 mistakes{', and runs SQLite in 8 tasks' if os.path.exists(sqlite) else ''}")


def run_process_tests(s1_bin):
    """`std/process` runs programs with any arguments, and tells how they ended."""
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, "tests/process.rama"], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == "3 22 one two||$HOME|4|5|\n0 true\n143\n136\n137\n127 127\n400\n", f"{o}: {r.stdout}{r.stderr}"
    ok("std/process: arguments, environment, zero bytes, exit codes, signals, and a limit on the output")


def run_condition_tests(s1_bin):
    """A condition is a `bool` or asks whether a value is there. Facts hold on the right of `&&` and after leaving."""
    r = run([s1_bin, "test", "tests/test_conditions.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "4 passed, 0 failed" in r.stdout, r.stdout + r.stderr
    top = """struct Missing
struct Oops { why: str }
impl Error for Oops { fn message(self) -> str = self.why }
fn hut(n: i64) -> i64 | Missing { if n > 0 { return n }; return Missing }
fn off(n: i64) -> bool | Missing { if n > 0 { return n > 5 }; return Missing }
fn load(n: i64) -> i64 | Oops { if n > 0 { return n }; return Oops { why: "no" } }
fn two() -> (i64, i64) = (1, 2)
fn nothing() { }
"""
    whole = "error[type_mismatch]: this is a whole number, and the other one a fraction: write"
    bad = "error[not_a_condition]: a condition is a `bool`, and this is"
    cases = [("if n { }", f"{bad} `i64`: write `n != 0`"), ("while n { }", f"{bad} `i64`: write `n != 0`"),
             ("println(f\"{!n}\")", f"{bad} `i64`: write `n != 0`"), ("println(f\"{true && n}\")", f"{bad} `i64`: write `n != 0`"),
             ("assert(n)", f"{bad} `i64`: write `n != 0`"), ("if s { }", f"{bad} `str`: write `!s.is_empty()`"),
             ("if v { }", f"{bad} `Vec<i64>`: write `v.len() > 0`"), ("if x { }", f"{bad} `f64`: write `x != 0.0`"),
             ("if n & 4 == 0 { }", "error[type_mismatch]: `&` joins a `bool` and a number here, since comparing comes first: write `(a & b) == c`"),
             ("if n >= x { }", f"{whole} `to_f64(n)`"), ("println(f\"{x * 2}\")", f"{whole} `2.0`"),
             ("mut z = 1.5; z += 1; println(f\"{z}\")", f"{whole} `1.0`"), ("mut k = 3; k -= 1.5; println(f\"{k}\")", f"{whole} `to_f64(k)`"), ("if x == 0 { }", f"{whole} `0.0`"),
             ("match n { 1 if n => { }, _ => { } }", f"{bad} `i64`: write `n != 0`"), ("if two() { }", f"{bad} `Tuple<i64,i64>`, which is always there"),
             ("if nothing() { }", "error[not_a_condition]: a condition is a `bool`, and this has no value"),
             ("} fn f(n: i64) -> i64 requires n { return n", f"{bad} `i64`: write `n != 0`"), ("} fn f(n: i64) -> i64 ensures result { return n", f"{bad} `i64`: write `result != 0`"),
             ("if off(1) { }", "error[not_a_condition]: this value is `bool | Missing`, and `false` and a missing value would look alike: ask with `is_a`, or use `match`"),
             ("if load(1) { }", "error[not_a_condition]: this value is `i64 | Oops`, and it can be an error: handle that with `match`, or pass it on with `?`")]
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        for code, want in cases:
            with open(path, "w") as f: f.write(top + 'fn main() {\n    let (n, x, s, v) = (5, 1.5, "a", [1])\n    ' + code + "\n}\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 and want in r.stdout + r.stderr, f"{code}: {r.stdout}{r.stderr}"
    ok(f"conditions: {len(cases)} mistakes are reported, and a missing value is one")


ML_PROGRAM = r'''use ext/ml@0.1.0

struct Missing

enum Level { Low, High(by: i64) }

fn twice(x: i64) -> i64 = x * 2

ml! {
    (* a comment (* inside of one *) *)
    type shape = Circle of float | Box of float * float | Dot
    type mountain_hut = { name : string; beds : int }

    let limit = 30
    let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
    let rec is_even n : bool = if n = 0 then true else is_odd (n - 1)
    and is_odd n : bool = if n = 0 then false else is_even (n - 1)
    let area (s : shape) : float =
        match s with
        | Circle r when r > 100.0 -> 1.0
        | Circle r -> 3.0 *. r *. r
        | Box (w, h) -> w *. h
        | Dot -> 0.0
    let size n : string = match n with 0 -> "none" | 1 | 2 -> "few" | -3 -> "minus" | x when x > limit -> "many" ^ string_of_int x | _ -> "some"
    let by (l : Level) = match l with Low -> 0 | High n -> n
    let hut (n : string) : mountain_hut = { name = n; beds = 12 }
    let grow (h : mountain_hut) = h.beds + 1
    let steps x = let y = x + 1 in let y' = y * 2 in y' - 1
    let hi (n : string) = print_endline ("hi " ^ n); print_endline "{bye}"
    let twist (p : int * string) : string = let (a, b) = p in b ^ string_of_int a
    let add a b = a + b
    let total (xs : int list) = xs |> List.filter (fun x -> x mod 2 = 0) |> List.map (add 3) |> List.fold_left (+) 0
    let show (xs : int list) = List.iter (fun x -> print_endline (string_of_int x)) xs
    let mean (a : float) (b : float) : float = (a +. b) /. 2.0
    let ratio a b : float = float_of_int a /. float_of_int b
    let host x = twice x + twice (-x) + (twice @@ x + 1)
    let greet () = print_endline "greet"
    let flag (b : bool) = match b with true -> 1 | false -> 2
    let shadow n = match n with 0 -> n | n when n > 5 -> n * 2 | m -> m + n
    let apply (f : int -> int) x = List.nth (List.map f [x; 2]) 0
    let letter c = match c with 'a' -> 1 | _ -> 0
}

fn main() {
    println(f"{fact(5)} {is_even(7)} {is_odd(7)} {area(Box(2.0, 3.0))} {area(Circle(2.0))} {area(Dot)}")
    println(f"{size(0)} {size(2)} {size(-3)} {size(31)} {size(9)} {by(High(4))} {by(Low)} {grow(hut("x"))} {hut("q").name} {steps(3)}")
    hi("you")
    println(f"{twist((3, "b"))} {total([1, 2, 3, 4])} {mean(1.0, 2.0)} {ratio(1, 2)} {host(3)} {flag(true)} {flag(false)}")
    show([7, 8])
    greet()
    let base = 4
    let inline = ml! { let b = base + 1 in b |> twice }
    println(f"{inline} {shadow(0)} {shadow(6)} {shadow(2)} {letter('a')} {ml! { limit - 1 }}")
}
'''

ML_OUTPUT = '''120 false true 6.0 12.0 0.0
none few minus many31 some 4 0 13 q 7
hi you
{bye}
b3 12 1.5 0.5 8 1 2
7
8
greet
10 0 12 4 1 29
'''

ML_MISTAKES = [
    ('let f x = match x with 0 -> 1 | 1 -> 2', 'does not cover every value'),
    ('let f (x : float) = x *. 2.0', 'the result is `i64`, not `f64`'),
    ('let f x = x +. 1.0', '`+.` is for fractions'),
    ('let f (x : float) : float = x + 1.5', '`+` is for whole numbers'),
    ('let f x = x ? 2', 'does not know this sign'),
    ('let f x = if x > 1 then 2', 'needs an `else`'),
    ('let f x = x :: []', 'there is no `::` in `ml!` yet'),
    ('let f x = let g y = y + 1 in g x', 'a function inside of a function is not there yet'),
    ('let f x = (x', 'expected `)`'),
    ('let f x = "a" ^ x', 'is `str`, not `i64`'),
    ('let f x = nope x', 'there is no function `nope` here'),
    ('let f x = List.sort x', 'there is no `List.sort` in `ml!` yet'),
    ('let f x = match x with _ -> 1 | 0 -> 2', 'no value reaches this case'),
    ('let f x = match x with [] -> 1 | _ -> 2', 'patterns for lists and records'),
    ('let f x = 1 2', 'only a function can be given values'),
    ('let f x = x == 1', 'write `=` to compare'),
    ('let f x = (* open', 'this comment never ends'),
    ('let f x = { beds = 3 }', 'exactly these fields'),
    ('type shape = Circle of float | Dot let f (s : shape) = match s with Circle r -> 1', "missing variant 'Dot'"),
    ('let f x = ref x', 'there is no `ref` in `ml!` yet'),
    ('let f x y = x let g x = f x', '`f` takes 2 values, not 1'),
    ('let f x = float_of_int "a"', 'is `i64`, not `str`'),
    ('let f (x : bool) = match x with true -> 1', 'does not cover every value'),
    ('let f x = List.fold_left (+) 0', 'needs 3 values here and got 2'),
]

EVERY_VALUE = [
    ('let x = match n { 0 => 1, 1 => 5, _ => 2 }', 1),
    ('let x = match n > 2 { true => 1, false => 5 }', 1),
    ('let x = match n { 0 => 1, 1 => 5 }', 0),
    ('let x = match n > 2 { true => 1 }', 0),
    ('let x = match n > 2 { true => 1, false if n > 1 => 5 }', 0),
    ('let x = match f"{n}" { "a" => 1 }', 0),
    ('let x = match n { 0 => 1, _ if n > 3 => 5 }', 0),
]


def run_ml_tests(s1_bin):
    """`ml!` is OCaml: the forms that it knows give the right values, and it refuses the others."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        with open(path, "w") as f: f.write(ML_PROGRAM)
        for args in ([], ["-O2"]):
            r = run([s1_bin, "run", *args, "--allow-unformatted", path], cwd=tmp)
            assert r.stdout == ML_OUTPUT, r.stdout + r.stderr
        for code, want in ML_MISTAKES:
            with open(path, "w") as f: f.write(f"use ext/ml@0.1.0\n\nml! {{\n{code}\n}}\n\nfn main() {{ }}\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            out = r.stdout + r.stderr
            assert r.returncode == 1 and want in out and "ERR:" not in out, f"{code}: {out}"
    ok(f"ml!: {len(ML_MISTAKES)} mistakes are refused, and types, cases, records, lists, and pipes give the right values")


def run_every_value_tests(s1_bin):
    """A `match` covers every value, and `x.to_f64()` is a method of numbers."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        for code, good in EVERY_VALUE:
            with open(path, "w") as f: f.write(f"fn f(n: i64) -> i64 {{ {code}; return x }}\nfn main() {{ println(f\"{{f(1)}}\") }}\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 - good and (good or "error[non_exhaustive_match]" in r.stdout + r.stderr), f"{code}: {r.stdout}{r.stderr}"
        # More than 64 variants: the last ones count as well
        names = [f"V{i}" for i in range(70)]
        for arms, good in ((names, 1), (names[:-1], 0)):
            with open(path, "w") as f: f.write(f"enum Many {{ {', '.join(names)} }}\nfn f(m: Many) -> i64 = match m {{ {', '.join(f'{n} => {n[1:]}' for n in arms)} }}\nfn main() {{ println(f\"{{f(V68)}}\") }}\n")
            r = run([s1_bin, "run", "--allow-unformatted", path], cwd=tmp)
            assert (r.stdout == "68\n") if good else "missing variant 'V69'" in r.stdout + r.stderr, r.stdout + r.stderr
        with open(path, "w") as f: f.write("struct P { x: i64, y: f64 }\nfn f(p: P, v: Vec<f64>, b: Vec<u8>) -> f64 = p.x.to_f64() / 2.0 + p.y.to_i64().to_f64() + (p.x - 8).to_f64() + v[0].to_i64().to_f64() + b[0].to_f64() + 7.to_f64()\nfn main() { println(f\"{f(P { x: 3, y: 2.9 }, [4.7], [5])} {(-2.9).to_i64()}\") }\n")
        r = run([s1_bin, "run", "--allow-unformatted", path], cwd=tmp)
        assert r.stdout == "14.5 -2\n", r.stdout + r.stderr
        for code, want in (("1.5.to_f64()", "this value is `f64` already"), ("to_f64(1.5)", "this value is `f64` already"), ("to_i64(3)", "this value is `i64` already"), ("{ let n = 4; to_i64(n * 2) }", "this value is `i64` already"), ('"a".to_f64()', "`str` has no method `to_f64`")):
            with open(path, "w") as f: f.write(f"fn main() {{ let x = {code}; println(f\"{{x}}\") }}\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 and want in r.stdout + r.stderr, f"{code}: {r.stdout}{r.stderr}"
    ok("match: numbers, texts, and truth values need an arm for every value, as enums do; `x.to_f64()` works on every number")


MUT_TOP = 'struct Hut { name: str, price: i64 }\nstruct Missing\nfn get(n: i64) -> Hut | Missing { if n > 0 { return Hut { name: "a", price: n } }; return Missing }\nfn clear(mut h: Hut | Missing) -> bool { h = Missing; return true }\n'

MUT_CHANGED = [
    'mut a = get(1); if a { a = get(0); println(a.name) }',
    'mut a = get(1); if a && clear(mut a) { println(a.name) }',
    'mut a = get(1); if a { clear(mut a); println(a.name) }',
    'mut a = get(1); if !a { return }; a = get(0); println(a.name)',
    'mut a = get(1); for i in 0..3 { if a { if i > 1 { a = get(0) }; println(a.name) } }',
    'mut a = get(1); while a { for i in 0..2 { println(a.name); a = get(0) } }',
    'mut a = get(1); let b = get(2); if a { a, b = b, a; println(a.name) }',
    'mut a = get(1); if !a && clear(mut a) { return } else { a = get(0) }; println(a.name)',
    'mut a = get(1); if !a { return } else { a = get(0) }; println(a.name)',
    'mut a = get(1); if !a { a = get(0) }; println(a.name)',
    'mut a = get(1); while a { a = get(0) }; println(a.name)',
]

MUT_KNOWN = [
    ('mut a = get(1); if a { println(a.name); a = get(0) }; println(f"{if a { 1 } else { 0 }}")', 'a\n0\n'),
    ('mut a = get(3); while a { println(f"{a.price}"); let n = a.price - 1; a = get(n) }', '3\n2\n1\n'),
    ('mut a = get(1); if !a { return }; for _ in 0..2 { a.price = a.price * 3 }; println(f"{a.price}")', '9\n'),
    ('mut a = get(1); if a { let a = get(0); println(f"{if a { 1 } else { 0 }}") }', '0\n'),
    ('mut a = get(1); if a { let t = f"{a.name}!"; a = get(0); println(t) }', 'a!\n'),
]

MUT_PROGRAM = '''struct Hut { name: str, price: i64 }
struct Missing
struct Node { x: i64, next: Node | Missing }
fn cheapest(huts: Vec<Hut>) -> Hut | Missing {
    mut best: Hut | Missing = Missing
    for hut in huts { if !best || hut.price < best.price { best = hut } }
    return best
}
fn total(start: Node | Missing) -> i64 {
    mut node = start
    mut sum = 0
    while node { sum += node.x; let y = node.x; sum += y; node = node.next }
    return sum
}
fn find(start: Node | Missing, x: i64) -> i64 {
    mut node = start
    mut at = 0
    while node && node.x != x { at += 1; node = node.next }
    return if node { at } else { -1 }
}
fn rest(h: Hut | Missing) -> i64 {
    mut a = h
    if !a { return 0 }
    mut t = a.price
    t += a.price
    a = Missing
    if a { return -1 }
    return t
}
fn either(h: Hut | Missing) -> str {
    mut a = h
    if a { let n = a.name; a = Missing; return f"{n} {if a { "there" } else { "gone" }}" }
    return "none"
}
fn swap2(h: Hut | Missing) -> i64 { mut a = h; if a { a.price = a.price + 1; println(a.name); return a.price }; return 0 }
fn main() {
    let list = Node { x: 1, next: Node { x: 2, next: Node { x: 3, next: Missing } } }
    let h = Hut { name: "Brisa", price: 35 }
    let b = cheapest([Hut { name: "Alma", price: 42 }, h, Hut { name: "C", price: 50 }])
    println(f"{if b { b.name } else { "-" }} {total(list)} {total(Missing)} {find(list, 3)} {find(list, 9)} {rest(h)} {rest(Missing)} {either(h)} {either(Missing)} {swap2(h)}")
}
'''


RESULT_WORDS_WANT = """a 6
24.0 a0123 5
3.5
bad 3
bad 3
bad 3
true false
1
-
2
5
1 2 7 2 1 6765 10946
624999975000000
"""
SMALL_WANT = """{"a":255,"b":-128,"c":65535,"d":-32768,"e":4294967295,"f":-2147483648,"g":[1,2,255],"h":7}
255 -128 65535 -32768 4294967295 -2147483648 255 7
a: expected a whole number from 0 to 255, found 256
b: expected a whole number from -128 to 127, found -129
g[1]: expected a whole number from 0 to 255, found 300
e: expected a whole number from 0 to 4294967295, found 4294967296
d: expected a whole number, found 1.5
"""
BODIES_TOP = """proto P {
    fn a(self) -> i64
    fn b(self) -> i64 = self.a()
}
struct H { x: i64 }
struct Box<T> { item: T }
impl P for H { fn a(self) -> i64 = 1 }
impl<T: P> P for Box<T> { fn a(self) -> i64 = self.item.a() }
fn f<T: P>(x: T) -> i64 = x.b()
"""
BODIES_MISTAKES = [
    (BODIES_TOP + "fn main() { println(f\"{f(Box { item: 3 })}\") }", "missing_impl", "`Box<i64>` has none"),
    (BODIES_TOP.replace("= self.a()\n", "= self.nowhere()\n") + "fn main() { println(f\"{f(H { x: 1 })}\") }", "undefined_fn", "`H` has no method `nowhere`"),
    (BODIES_TOP.replace("fn b(self) -> i64", "fn b(self) -> str") + "fn main() { println(H { x: 1 }.b()) }", "type_mismatch", "the result is `str`, not `i64`"),
    (BODIES_TOP + "struct K { x: i64 }\nimpl P for K { fn b(self) -> i64 = 1 }\nfn main() { }", "missing_method", "a"),
]


def run_same_variants_tests(s1_bin):
    """Enums may share the names of variants: the type of a place picks the one that is meant, and `Event.Start` always works."""
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    want = """{"first":"Start","last":{"kind":"Start"},"more":["Start",{"Move":3},{"Text":"a"}],"maybe":{"kind":"Stop"}}
1
["Start",{"Text":"t"},{"Move":9},"Start"]
trip starts
trip 4
trip starts
trip stops x
trip 3
{"Text":"many"}
true true true
new
new
"""
    plain = "start move_3 move_x start 1_x_2 stop start start move_4 start start move_y 3_x_4".replace(" ", "\n").replace("_", " ") + "\n"
    with tempfile.TemporaryDirectory() as tmp:
        home = os.path.join(tmp, "same")
        shutil.copytree(os.path.join(RAMA_DIR, "tests", "same_variants"), home)
        for opt in ("-O0", "-O2"):
            r = run([s1_bin, "run", opt, "main.rama"], cwd=home, env=env)
            assert r.stdout == want, r.stdout + r.stderr
            r = run([s1_bin, "run", opt, "plain.rama"], cwd=home, env=env)
            assert r.stdout == plain, r.stdout + r.stderr
        r = run([s1_bin, "check", "bad.rama"], cwd=home, env=env)
        for line, text in ((6, "`Start` is a variant of `Event` and of `Told`: write `Event.Start` or `Told.Start`"), (8, "value 1 of `Event.Move` is `i64`, not `str`"),
                           (9, "value 1 of `Told.Move` is `str`, not `i64`"), (10, "`Event.Move` takes 1 value, not 2"), (11, "`e` of `Box.add` is `Event`, not `Told`")):
            assert re.search(rf"bad.rama:{line}: error\[\w+\]: {re.escape(text)}", r.stdout + r.stderr), (line, r.stdout + r.stderr)
    print("  [PASS] enums with the same names of variants")


def run_result_words_tests(s1_bin):
    """Results with several parts need no memory, and functions in a `proto` can have a body."""
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    with tempfile.TemporaryDirectory() as tmp:
        exe, bodies = os.path.join(tmp, "words"), os.path.join(tmp, "bodies")
        shutil.copytree(os.path.join(RAMA_DIR, "tests", "proto_bodies"), bodies)
        for opt in ("-O0", "-O2"):
            r = run([s1_bin, "build", opt, "--allow-unformatted", os.path.join(RAMA_DIR, "tests", "result_words.rama"), "-o", exe], env=env)
            assert r.returncode == 0, r.stdout + r.stderr
            with open(os.path.join(tmp, "out"), "w+") as out:
                p = subprocess.Popen([exe], stdin=subprocess.DEVNULL, stdout=out)
                used = os.wait4(p.pid, 0)
                p.returncode = used[1]
                out.seek(0)
                text = out.read()
            assert used[1] == 0 and text == RESULT_WORDS_WANT, f"{opt}: {used[1]} {text}"
            assert used[2].ru_maxrss < 512 * 1024, f"{opt}: 50 million results left {used[2].ru_maxrss // 1024} MB"
            for name, want in (("main", "120 120 EUR 5 EUR 120 EUR 120 120 EUR 1\n0 true false true true\n"), ("small", SMALL_WANT)):
                r = run([s1_bin, "run", opt, "--allow-unformatted", os.path.join(bodies, name + ".rama")], env=env)
                assert r.returncode == 0 and r.stdout == want, f"{opt} {name}: {r.stdout}{r.stderr}"
        for code, name, part in BODIES_MISTAKES:
            bad = os.path.join(tmp, "bad.rama")
            with open(bad, "w") as f: f.write(code + "\n")
            r = run([s1_bin, "check", "--allow-unformatted", bad], env=env)
            text = r.stdout + r.stderr
            assert r.returncode == 1 and f"error[{name}]" in text and part in text, f"{code}: {text}"
    ok(f"results with several parts stay out of memory; functions with a body in a `proto`, small numbers as data, and {len(BODIES_MISTAKES)} mistakes")


def run_mut_fact_tests(s1_bin):
    """The type of a `mut` variable is known until something changes the variable."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        for code in MUT_CHANGED:
            with open(path, "w") as f: f.write(MUT_TOP + "fn main() { " + code + " }\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 and "`Hut | Missing`" in r.stdout + r.stderr, f"{code}: {r.stdout}{r.stderr}"
        for code, want in [(MUT_TOP + "fn main() { " + c + " }\n", w) for c, w in MUT_KNOWN] + [(MUT_PROGRAM, "Brisa\nBrisa 12 0 2 -1 70 0 Brisa gone none 36\n")]:
            with open(path, "w") as f: f.write(code)
            for args in ([], ["-O2"]):
                r = run([s1_bin, "run", *args, "--allow-unformatted", path], cwd=tmp)
                assert r.stdout == want, f"{code}: {r.stdout}{r.stderr}"
    ok(f"`mut` variables: their type is known until they change, and {len(MUT_CHANGED)} uses after a change are errors")


def run_readme_tests(s1_bin):
    """The examples of README.md compile and print what it says; their tests and proofs pass."""
    text = open(os.path.join(RAMA_DIR, "README.md")).read()
    found = re.findall(r"```rama\n(.*?)```\n\n```text\n(.*?)```", text, re.S)
    assert len(found) == text.count("```rama\n") == 2, len(found)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        for code, want in found:
            with open(path, "w") as f: f.write(code)
            r = run([s1_bin, "run", path], cwd=tmp)
            assert r.stdout == want and "warning" not in r.stderr, r.stdout + r.stderr
            assert run([s1_bin, "test", path], cwd=tmp).returncode == 0
            r = run([s1_bin, "prove", path], cwd=tmp)
            assert r.returncode == 0 and ("proof " not in code or "1 theorem(s) proved" in r.stdout), r.stdout + r.stderr
    ok(f"README.md: {len(found)} examples print what it says")


SPLIT_TOP = """total fn limit(x: Int, lo: Int, hi: Int) -> Int = if x < lo { lo } else if x > hi { hi } else { x }
total fn limit64(x: i64, lo: i64, hi: i64) -> i64 = if x < lo { lo } else if x > hi { hi } else { x }
total fn discount(price: i64, off: i64) -> i64 = if off > price { 0 } else { price - off }
total fn either(a: bool, b: bool) -> bool = if a { true } else { b }
total fn sign(x: Int) -> Int = if x == 0 { 0 } else if x < 0 { -1 } else { 1 }
total fn days(month: Int) -> Int = match month { 2 => 28, 4 => 30, 6 => 30, _ => 31 }
total fn inside(x: Int, n: Int) -> bool = x >= 0 && x < n
total fn long(m: Int) -> Int = match m { 1 => 31, 2 => 28, 3 => 31, 4 => 30, 5 => 31, 6 => 30, 7 => 31, 8 => 31, 9 => 30, 10 => 31, 11 => 30, _ => 31 }
total fn always(x: Int) -> Int = match x { _ => 3 }
total fn fits(x: i64) -> i64 = if 2 + 3 * 4 == 14 { x } else { 0 }
"""

SPLIT_TRUE = [
    "(x: Int, lo: Int, hi: Int, order: lo <= hi) : limit(x, lo, hi) <= hi { grind }",
    "(x: i64, lo: i64, hi: i64, order: lo <= hi) : lo <= limit64(x, lo, hi) { grind }",
    "(x: Int, lo: Int, hi: Int, order: lo <= hi) : Eq(limit(limit(x, lo, hi), lo, hi), limit(x, lo, hi)) { grind }",
    "(price: i64, off: i64, p: 0 <= price, o: 0 <= off) : discount(price, off) <= price { grind }",
    "(a: bool, b: bool) : Eq(either(a, b), either(b, a)) { grind }",
    "(x: Int, h: Eq(sign(x), 0)) : Eq(x, 0) { grind }",
    "(m: Int) : 28 <= days(m) { grind }",
    "(x: Int, n: Int, h: Eq(inside(x, n), true)) : x < n { grind }",
    "(x: Int, lo: Int, hi: Int, order: lo <= hi) : limit(x, lo, hi) <= hi { if x < lo { order } else if x > hi { omega } else { omega } }",
    "(x: Int, lo: Int, hi: Int, order: lo <= hi) : limit(x, lo, hi) <= hi { if x < lo || x > hi { if x < lo { order } else { grind } } else { grind } }",
    "(x: Int, h: Not(Eq(x, 0)), g: 0 <= x) : 1 <= x { grind }",
    "(x: Int, y: Int) : x <= x { if 0 <= x && x < y && y < 9 { omega } else { grind } }",
    "(x: Int, y: Int, z: Int, h: z <= 0) : z <= 5 { if (0 <= x || x < y) && !(y < 9 && z < 3) { omega } else { grind } }",
    "(p: bool, q: bool) : Eq(p && q, q && p) { grind }",
    "(p: bool, q: bool) : Eq(p != q, q != p) { grind }",
    "(m: Int) : 28 <= long(m) { grind }",
    "(x: Int) : Eq(always(x), 3) { grind }",
    "(x: i64) : Eq(fits(x), x) { grind }",
]

# Functions whose proof would count on beyond 64 bits while the program wraps around
LITERALS = [
    "if (9223372036854775807 + 1) < 0 { 1 } else { x }",
    "if 4294967296 * 4294967296 == 0 { 1 } else { x }",
    "if -(-9223372036854775807 - 1) < 0 { 1 } else { x }",
    "if (if x < 0 { 9223372036854775807 } else { 9223372036854775807 }) + 1 < 0 { 1 } else { x }",
    "match 9223372036854775807 + 2 { -9223372036854775807 => 1, _ => x }",
]

SPLIT_FALSE = [
    ("(x: Int, lo: Int, hi: Int) : limit(x, lo, hi) <= hi { grind }", "grind could not prove"),
    ("(x: Int, lo: Int, hi: Int, order: lo <= hi) : limit(x, lo, hi) < hi { grind }", "grind could not prove"),
    ("(price: i64, off: i64) : discount(price, off) <= price { grind }", "grind could not prove"),
    ("(m: Int) : 29 <= days(m) { grind }", "grind could not prove"),
    ("(x: Int, h: Eq(sign(x), 1)) : x <= 5 { grind }", "grind could not prove"),
    ("(a: bool, b: bool) : Eq(either(a, b), a) { grind }", "grind could not prove"),
    ("(x: Int, lo: Int, hi: Int, order: lo <= hi) : limit(x, lo, hi) <= hi { omega }", "omega does not look into `if` and `match`"),
    ("(x: i64, lo: i64, hi: i64, order: lo <= hi) : limit64(x, lo, hi) <= hi { bv_decide }", "does not know what `limit64(..)` is"),
    ("(x: Int, lo: Int, hi: Int, order: lo <= hi) : limit(x, lo, hi) <= hi { if x < lo { order } }", "needs an `else`"),
    ("(x: Int, h: Not(Eq(x, 0))) : 1 <= x { grind }", "grind could not prove"),
    ("(p: bool, q: bool) : Eq(p && q, q || p) { grind }", "grind could not prove"),
    ("(x: Int) : x <= 3 { if x / x < 1 { omega } else { omega } }", "must be a `bool` whose divisions"),
]


def run_name_tests(s1_bin):
    """Equal names in functions that the optimizer expands: cases, random programs, and the proof of the rule."""
    r = run([s1_bin, "test", "tests/test_names.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "6 passed, 0 failed" in r.stdout, r.stdout + r.stderr
    r = run([sys.executable, "-I", "tests/fuzz_names.py", s1_bin, "200"], cwd=RAMA_DIR, timeout=200)
    assert r.returncode == 0 and " 0 wrong" in r.stdout, r.stdout + r.stderr
    r = run([s1_bin, "prove", "spec-self/inliner.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "20 theorem(s) proved, 0 axiom(s), 0 hole(s)" in r.stdout, r.stdout + r.stderr
    ok("equal names in expanded functions: 6 cases, 200 random programs, 20 theorems about the rule")

def run_case_split_tests(s1_bin):
    """`grind` and `if` in proofs try both cases of a condition, and the independent checker agrees."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        with open(path, "w") as f: f.write(SPLIT_TOP + "".join(f"proof p{i}{p}\n" for i, p in enumerate(SPLIT_TRUE)))
        r = run([s1_bin, "run", "tools/rama_core.rama", "--", path], cwd=RAMA_DIR)
        assert f"proofs={len(SPLIT_TRUE)} axioms=0 holes=0" in r.stdout, r.stdout + r.stderr
        for proof, want in SPLIT_FALSE:
            with open(path, "w") as f: f.write(SPLIT_TOP + f"proof p{proof}\n")
            r = run([s1_bin, "prove", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 and want in r.stdout + r.stderr, f"{proof}: {r.stdout}{r.stderr}"
        bodies = [f"= {b}" for b in LITERALS] + ["{ let k = 9223372036854775807; if k + 1 < 0 { 1 } else { x } }"]
        for body in bodies:
            with open(path, "w") as f: f.write(f"total fn h(x: i64) -> i64 {body}\nproof p() : Eq(h(0), 0) {{ grind }}\n")
            r = run([s1_bin, "prove", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 and "total_fn_literal" in r.stdout + r.stderr, f"{body}: {r.stdout}{r.stderr}"
        # Goals that grow without end stop with a message, in little memory, and leave no process behind.
        vs = [f"v{i}" for i in range(16)]
        deep = vs[0]
        for v in vs[1:]: deep = f"least({deep}, {v})"
        eqs = ", ".join(f"h{i}: Eq({vs[i]}, {vs[i + 1]} + {vs[i * 3 % 10]})" for i in range(9))
        top = "total fn least(a: Int, b: Int) -> Int = if a < b { a } else { b }\n"
        for goal in [f"{deep} <= v15", f"least(v0, v5) <= 0"]:
            with open(path, "w") as f: f.write(f"{top}proof p({', '.join(v + ': Int' for v in vs)}, {eqs}) : {goal} {{ grind }}\n")
            r = run(["bash", "-c", 'ulimit -v 4000000; exec "$0" prove --allow-unformatted "$1"', s1_bin, path], cwd=tmp)
            assert r.returncode == 1 and "proof_too_long" in r.stdout + r.stderr, f"{goal}: {r.returncode} {r.stdout}{r.stderr}"
    ok(f"proofs by cases: {len(SPLIT_TRUE)} proved and checked again by rama_core, {len(SPLIT_FALSE)} wrong ones refused")


NO_VALUE = [
    ("fn f(n: i64) -> i64 { let b = n; b + 1 }", "`f` can end without a `return` of `i64`: write `return` before the last value"),
    ("fn f(n: i64) -> i64 { if n > 5 { return 1 } }", "`f` can end without a `return` of `i64`\n"),
    ("fn f(n: i64) -> str { while n > 3 { return \"a\" } }", "`f` can end without a `return` of `str`\n"),
    ("struct P { x: i64 }\nimpl P { fn size(self) -> i64 { let _ = self.x } }\nfn f(p: P) -> i64 = p.size()", "`P.size` can end without"),
    ("fn f(n: i64) -> i64 = if n > 5 { 1 }", "the value of this `if` is used, so it needs an `else`"),
    ("fn f(n: i64) -> i64 { let x = if n > 5 { 1 }; return x }", "the value of this `if` is used, so it needs an `else`"),
    ("fn g(n: i64) { println(f\"{n}\") }\nfn f(n: i64) -> i64 { let x = g(n); return x }", "`g` has no result that could be used here"),
    ("fn f(n: i64) = n * 2", "`f` gives a value, so write its type before the `=`"),
    ("fn f(n: i64) -> i64 = match n { }", "does not cover every value"),
    ("fn f(n: i64) -> i64 { let x = { let y = n }; return x }", "the value of this block is used, so its last line has to be a value"),
]

HAS_VALUE = """inductive Nat { Z, S(n: Nat) }
enum Bit { A, B }
total fn next(a: i64) -> i64 { let b = a; b + 1 }
total fn len(n: Nat) -> i64 { match n { Z => 0, S(k) => 1 + len(k) } }
total fn other(n: Bit) -> Bit { match n { A => B, B => A } }
proof twice(n: Bit) : Eq(other(other(n)), n) { match n { A => refl, B => refl } }
proof nexts(a: i64) : Eq(next(a), a + 1) { bv_decide }
inductive Never { }
total fn nothing(v: Never) -> i64 { match v { } }
fn forever(n: i64) -> i64 { mut i = n; loop { i += 1; if i > 9 { return i } } }
fn ways(n: i64) -> str { match n { 1 => { return "one" }, _ => { if n > 5 { return "big" } else { return "small" } } } }
fn quit(n: i64) -> i64 { if n > 0 { return n }; exit_proc(3) }
fn say(n: i64) { if n > 1 { println("a") } }
fn main() -> i64 { say(2); println(f"{next(4)} {len(S(S(Z)))} {match other(A) { A => 1, B => 2 }} {forever(3)} {ways(1)} {ways(7)} {quit(8)}") }
"""


def run_no_value_tests(s1_bin):
    """A value that is used is always there, and a `total fn` gives at run time what its proofs say."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        for code, want in NO_VALUE:
            with open(path, "w") as f: f.write(f"{code}\nfn main() {{ }}\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 1 and want in r.stdout + r.stderr, f"{code}: {r.stdout}{r.stderr}"
        with open(path, "w") as f: f.write(HAS_VALUE)
        for args in ([], ["-O2"]):
            r = run([s1_bin, "run", *args, "--allow-unformatted", path], cwd=tmp)
            assert r.returncode == 0 and r.stdout == "a\n5 2 2 10 one big 8\n", r.stdout + r.stderr
        r = run([s1_bin, "prove", "--allow-unformatted", path], cwd=tmp)
        assert "2 theorem(s) proved" in r.stdout, r.stdout + r.stderr
    ok(f"values: {len(NO_VALUE)} places without a value are errors, and a `total fn` gives its last value at run time as in proofs")


def run_noheap_tests(s1_bin):
    """`@noheap` finds what takes memory in the function and in everything that it calls."""
    top = """struct P { x: i64 }
enum Dot { Red, Blue }
struct Missing
proto Area { fn area(self) -> i64 }
impl Area for P { fn area(self) -> i64 = deep(self.x) }
fn numbers(n: i64) -> Vec<i64> { let v: Vec<i64> = []; for i in 0..n { v.push(i) }; return v }
fn deep(n: i64) -> i64 = numbers(n).len()
fn clean(n: i64) -> i64 = if n > 1 { clean(n - 1) + n } else { n }
"""
    good = ["fn f(v: Vec<i64>, s: str) -> i64 { mut t = 0; for x in v { t += x }; for i in 0..v.len() { v[i] = v[i] + clean(i) }; if s == \"hi\" || s.starts_with(\"a\") { t += s.len() }; assert(t > 0); return t }",
            "fn f(v: Vec<f64>, p: P) -> f64 { mut t = 0.0; for x in v { t += sqrt(x) * p.x.to_f64() }; p.x = max(3, 4); return t }",
            "trusted fn f(p: ptr) -> i64 { #store64(p, 0, 4); return #load64(p, 0) }", "fn f(s: str) { println(s); eprintln(s) }", "fn f() -> i64 = clock_ns() + unix_time_sec()"]
    bad = [("fn f(n: i64) -> i64 { let v = numbers(n); return v.len() }", "it calls `numbers`, which has a new list"),
           ("fn f(n: i64) -> i64 = deep(n)", "it calls `deep`, which calls `numbers`, which has a new list"),
           ("fn f(p: P) -> i64 = p.area()", "it calls `P.area`, which calls `deep`, which calls `numbers`, which has a new list"),
           ("fn f(n: i64) -> i64 { let v = [n, 2]; return v.len() }", "it has a new list"), ("fn f(n: i64) -> i64 = f\"{n}\".len()", "it has a new text"),
           ("fn f(n: i64) -> P = P { x: n }", "it has a new `P`"), ("fn f() -> Dot = Blue", "it has a new `Blue`"),
           ("fn f(v: Vec<i64>) { v.push(1) }", "it has `push`, which can make a list longer"), ("fn f(v: Vec<i64>) -> i64 = v.map(|x| x + 1).len()", "it has a new list"),
           ("fn f(n: i64) -> i64 | Missing { if n > 0 { return n }; return Missing }", "it has a new group, or a value of several types"),
           ("fn f(s: str) -> str = s[1..]", "it has a new text"), ("trusted fn f() -> ptr = #alloc(8)", "it has `#alloc`"),
           ("fn f(g: Fn<i64, i64>) -> i64 = g(2)", "it has a call of `g`, and it is not known here which function that is"),
           ("trusted fn f(n: i64) -> i64 = labs(n)\nextern \"libc.so.6\" { fn labs(n: i64) -> i64 }", "it calls `labs`, which has C code, which the compiler cannot look into")]
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "main.rama")
        for code, want in [(c, "") for c in good] + bad:
            with open(path, "w") as f: f.write(f"{top}@noheap\n{code}\nfn main() {{ }}\n")
            r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
            out = r.stdout + r.stderr
            assert (r.returncode == 0) == (want == "") and (want == "" or f"error[takes_memory]: `f` promises `@noheap`, but {want}\n" in out + "\n"), f"{code}: {out}"
        with open(path, "w") as f: f.write(top + "@noheap\nfn f<T: Area>(p: T) -> i64 = p.area()\nfn main() { println(f\"{f(P { x: 1 })}\") }\n")
        r = run([s1_bin, "check", "--allow-unformatted", path], cwd=tmp)
        assert r.returncode == 1 and "takes_memory" in r.stdout + r.stderr, r.stdout + r.stderr
        with open(path, "w") as f: f.write("fn ds_mark(a: str) -> str = a\nfn ds_reset(a: i64, b: i64) -> i64 = a + b\nfn ds_alloc() -> i64 = 1\nfn main() { println(f\"{ds_mark(\"x\")} {ds_reset(1, 2)} {ds_alloc()} {clock_ns() > 0}\") }\n")
        r = run([s1_bin, "run", "--allow-unformatted", path], cwd=tmp)
        assert r.stdout == "x 3 1 true\n", r.stdout + r.stderr
        with open(path, "w") as f: f.write("total fn ds_reset(a: i64, b: i64) -> i64 = a + b\nproof p(a: i64) : Eq(ds_reset(a, 0), a) { omega }\nfn main() { }\n")
        r = run([s1_bin, "prove", "--allow-unformatted", path], cwd=tmp)
        assert r.returncode == 0 and "1 theorem(s) proved" in r.stdout, r.stdout + r.stderr
    ok(f"@noheap: {len(bad) + 1} functions that take memory are refused, also through calls, and {len(good)} others are not")


def run_unicode_tests(s1_bin):
    """`std/unicode` splits texts where Unicode says so."""
    lines = [l.strip() for l in open(os.path.join(RAMA_DIR, "tests/unicode_breaks.txt")) if l[0] != "#"]
    emoji = ["👩‍🚀", "👍🏽", "🇷🇴", "1️⃣", "❤️", "🏴󠁧󠁢󠁳󠁣󠁴󠁿", "👨‍👩‍👧‍👦"]
    plain = [("a", 1), ("中", 2), ("é", 1), ("©", 1), ("☺\ufe0e", 1), ("가", 2)]
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "texts")
        with open(path, "w") as f: f.write("".join(t + "\n" for t in [l.replace("/", "") for l in lines] + [e.encode().hex() for e in emoji] + [p.encode().hex() for p, _ in plain]))
        r = run([s1_bin, "run", "-O2", "tests/unicode_tool.rama", "--", path], cwd=RAMA_DIR)
        assert r.returncode == 0, r.stdout + r.stderr
        got = [l.split(" ") for l in r.stdout.splitlines()]
    assert len(got) == len(lines) + len(emoji) + len(plain), len(got)
    for l, g in zip(lines, got): assert g[:-4] == l.split("/") and g[-4] == str(len(l.split("/"))) and g[-1] == "true", (l, g)
    for e, g in zip(emoji, got[len(lines):]): assert g[-4:] == ["1", "true", "2", "true"], (e, g)
    for (p, width), g in zip(plain, got[len(lines) + len(emoji):]): assert g[-4:] == ["1", "false", str(width), "true"], (p, g)
    ok(f"std/unicode: {len(lines)} official texts are split right, emoji with joiners, skin tones, and flags are one character")


def run_long_text_tests(s1_bin):
    """Decoding takes time with the length of a text, not with its square."""
    r = run([s1_bin, "run", "-O2", "tests/long_texts.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and r.stdout == "true true true\ntrue true\ntrue\n", r.stdout + r.stderr
    ok("std/encoding: texts of a million bytes decode fast, and give back what was encoded")


def run_deflate_tests(s1_bin, td):
    """`std/deflate` against zlib in both directions, and damaged data, which must not crash."""
    import random, zlib
    tool, src, out, back = (os.path.join(td, n) for n in ("deflate_tool", "plain", "packed", "back"))
    assert run([s1_bin, "build", "-O2", "tests/deflate_tool.rama", "-o", tool], cwd=RAMA_DIR).returncode == 0
    rng = random.Random(5)
    with open(os.path.join(RAMA_DIR, "std/prelude.rama"), "rb") as f: cases = [b"", b"x", bytes(300000), rng.randbytes(70000), f.read()]
    fib = [1, 1]
    while len(fib) < 24: fib.append(fib[-1] + fib[-2])
    rare = [k for k, n in enumerate(fib) for _ in range(n)] # needs codes of more than 15 bits
    rng.shuffle(rare)
    cases.append(bytes(rare))
    for _ in range(12):
        words = [rng.randbytes(rng.randrange(1, 40)) for _ in range(8)]
        cases.append(b"".join(rng.choice(words) if rng.random() < 0.6 else rng.randbytes(1) for _ in range(rng.randrange(400))))
    def step(kind, *args):
        r = run([tool, kind, *args])
        assert r.returncode == 0, (kind, r.returncode, r.stderr)
    def write(path, data):
        with open(path, "wb") as f: f.write(data)
    def read(path):
        with open(path, "rb") as f: return f.read()
    for data in cases:
        write(src, data)
        for kind in ("store", "pack"):
            step(kind, src, out)
            assert zlib.decompress(read(out), -15) == data, (kind, len(data))
        assert len(read(out)) <= len(data) + 64
        for level in (1, 9):
            z = zlib.compressobj(level, zlib.DEFLATED, -15)
            write(out, z.compress(data) + z.flush())
            step("unpack", out, back, str(len(data)))
            assert read(back) == data, (level, len(data))
    good = zlib.compress(cases[4][:20000], 9)[2:-4]
    for _ in range(60):
        bad = bytearray(good)
        for _ in range(3): bad[rng.randrange(len(bad))] = rng.randrange(256)
        write(out, bytes(bad[:rng.randrange(1, len(bad))]))
        step("unpack", out, back, "20000")
    ok(f"std/deflate: {len(cases)} files packed and unpacked like zlib, 60 damaged ones without a crash")


def run_embed_tests(s1_bin, td):
    """`#embed` puts a file of the project into the program, and refuses files outside of it."""
    d = os.path.join(td, "embed_app")
    os.makedirs(os.path.join(d, "src")); os.makedirs(os.path.join(d, "ui"))
    with open(os.path.join(d, "project.rama"), "w") as f: f.write('project embed_app { version = "0.1.0" }\n')
    data = bytes(range(256)) * 300
    with open(os.path.join(d, "ui/all.bin"), "wb") as f: f.write(data)
    with open(os.path.join(d, "ui/page.html"), "w") as f: f.write("<p>Hüt</p>")
    main, out = os.path.join(d, "src/main.rama"), os.path.join(d, "app")
    head = "use std/deflate\n\nfn embed(x: i64) -> i64 = x + 1\n\n"
    def build(body, *more):
        with open(main, "w") as f: f.write(head + body)
        return run([s1_bin, "build", "--allow-unformatted", *more, main, "-o", out], cwd=td)
    sizes = []
    for o in ("-O0", "-O2"):
        r = build('fn main(args: Vec<str>) {\n    let page = #embed("ui/page.html").text()\n    println(f"{page} {embed(1)} {#embed("ui/page.html").len()}")\n    write_file(args[0], #embed("ui/all.bin").bytes()) else { println("cannot write") }\n}\n', o)
        assert r.returncode == 0, r.stderr
        os.rename(os.path.join(d, "ui"), os.path.join(d, "gone"))
        r = run([out, os.path.join(d, "back")])
        os.rename(os.path.join(d, "gone"), os.path.join(d, "ui"))
        assert r.returncode == 0 and r.stdout == "<p>Hüt</p> 2 11\n", r.stdout + r.stderr
        with open(os.path.join(d, "back"), "rb") as f: assert f.read() == data
        sizes.append(os.path.getsize(out))
    assert sizes[1] < sizes[0] - 60000, sizes
    for arg, code in (('"ui/none.html"', "embed_missing"), ('"../secret"', "embed_path"), ('"/etc/passwd"', "embed_path"), ("path", "embed_path")):
        r = build(f'fn main() {{\n    let path = "ui/page.html"\n    println(f"{{path}} {{#embed({arg}).len()}}")\n}}\n')
        assert r.returncode != 0 and f"error[{code}]" in r.stderr, (arg, r.stderr)
    ok("#embed: files inside of the program, packed with -O2; missing files and paths outside of the project are errors")


def run_fraction_tests(s1_bin, td):
    """Fractions as text, from text, and in source code agree with Python digit for digit."""
    rng = random.Random(5)
    bits = lambda x: struct.unpack("<q", struct.pack("<d", x))[0]
    xs = [0.1, 1 / 3, 1e300, -2.5e-9, 5.0, 0.0, -0.0, 1e15, 1e16, 123456789012345680.0, 2.675, 0.5, 1.5, 2.5, 0.125, 1e22, 1e23, 5e-324, 1.7976931348623157e308, 99.995, 999999.9999999, 4.35]
    xs += [struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0] for _ in range(700)] + [rng.uniform(-1e4, 1e4) for _ in range(700)]
    xs = [x for x in xs if x == x and abs(x) != float("inf")]
    numbers, path = os.path.join(td, "numbers.txt"), os.path.join(td, "fractions.rama")
    with open(numbers, "w") as f: f.write("\n".join(str(bits(x)) for x in xs))
    literals = [repr(abs(x)) for x in xs[:300]] + ["3.14159265358979323846", "0.1000000000000000055", "1_000.5", "2e3", "1E-2", "9007199254740993.0"]
    with open(path, "w") as f: f.write("""fn is_same(x: f64, text: str) -> bool = text.to_float() == x

fn main(args: Vec<str>) {
    let b = read_file(args[0]) else { return }
    for line in b.to_str().split('\\n') {
        let x = bits_to_f64(line.to_int())
        println(f"{x} {x:.2} {x:.0} {x:.7} {is_same(x, f"{x}")}")
    }
""".replace('is_same(x, f"{x}")', "same(x)") + "".join(f'    println(f"{{f64_bits({v})}}")\n' for v in literals) + """    let r = ["12.5abc".to_float(), "-.5".to_float(), "x".to_float(), "1e".to_float(), "2.5e-3".to_float()]
    println(f"{r[0]} {r[1]} {r[2]} {r[3]} {r[4]} {1.0 / 0.0} {-1.0 / 0.0:.1} {0.0 / 0.0}")
}

fn same(x: f64) -> bool = is_same(x, f"{x}")
""")
    want = [f"{x!r} {x:.2f} {x:.0f} {x:.7f} true" for x in xs] + [str(bits(float(v))) for v in literals] + ["12.5 -0.5 0.0 1.0 0.0025 inf -inf nan"]
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, path, numbers], cwd=RAMA_DIR)
        got = r.stdout.splitlines()
        assert r.returncode == 0 and len(got) == len(want), r.stdout[-400:] + r.stderr
        for g, w in zip(got, want): assert g == w, f"{o}: {g} instead of {w}"
    for hole, error in (("{1.5:.2f}", "`:.2f` is not a format"), ("{1.5:8}", "`:8` is not a format"), ("{1 2}", "holds more than one value"), ("{1:.2}", "is `f64`, not `i64`")):
        with open(path, "w") as f: f.write(f'fn main() {{ println(f"{hole}") }}\n')
        r = run([s1_bin, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and error in r.stdout + r.stderr, f"{hole}: {r.stdout}{r.stderr}"
    with open(os.path.join(td, "fraction_part.rama"), "w") as f: f.write('const LIMIT = 1\n\npub fn part(x: f64) -> str = f"{x:.1} {x} {LIMIT}"\n')
    with open(path, "w") as f: f.write('use fraction_part\n\nconst LIMIT = 2\n\nfn main() { println(f"{part(0.25)} {LIMIT} {2.5:.2} {"1.5".to_float()}") }\n') # the same name in two files
    r = run([s1_bin, "run", path], cwd=td)
    assert r.returncode == 0 and r.stdout == "0.2 0.25 1 2 2.50 1.5\n", r.stdout + r.stderr
    ok(f"fractions: {len(xs)} numbers in 4 forms and {len(literals)} in source code are exact, and {{x:.2}} is checked")


def run_text_in_braces_tests(s1_bin, td):
    """`f"{join(xs, ", ")}"`: code in the braces of a text has its own texts, in the compiler, formatter, and blocks."""
    path = os.path.join(td, "braces.rama")
    code = r'''use std/source
use ext/html/0.1.0

fn join(xs: Vec<str>, sep: str) -> str {
    mut out = ""
    for i in 0..xs.len() { out = if i > 0 { f"{out}{sep}{xs[i]}" } else { xs[i] } }
    return out
}

fn main() {
    let xs = ["a", "b"]
    println(f"{join(xs, ", ")}|{join(xs, "}")}|{join(xs, f"{"{"}-{1 + 1}")}|{{x}}")
    println(f"{join(xs, \", \")} {'}'} {"a\n\"b".len()} {"x,y".split(',').len()} {'\n'} {'\x1b'} {'\u{7d}'} {'é'}")
    println(rf#"{join(xs, r"\n")} \n "q" {join(xs, "#")}"#)
    println(f"""
    "{join(xs, "-")}"
      {join(
    xs, "+")} end
    """)
    println(html! { <p title={f"{join(xs, "}")}"}>{f"{join(xs, " { ")}"}</p> })
    let code = "f\"{names.join(\", \")}\" + x"
    println(code[..literal_end(code, code.len(), 0)])
}
'''
    with open(path, "w") as f: f.write(code)
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, "--allow-unformatted", path], cwd=RAMA_DIR)
        want = 'a, b|a}b|a{-2b|{x}\na, b 125 4 2 10 27 125 233\na\\nb \\n "q" a#b\n"a-b"\n  a+b end\n<p title="a}b">a { b</p>\nf"{names.join(", ")}"\n'
        assert r.returncode == 0 and r.stdout.replace("\n\n<p", "\n<p") == want, f"{o}: {r.stdout}{r.stderr}"
    assert run([s1_bin, "fmt", path], cwd=RAMA_DIR).returncode == 0
    with open(path) as f: assert f.read() == code, "the formatter changed texts in braces"
    for text, error in (('f"a {"', "`{` in a text has no `}`; write `{{` for a brace"), ('f"{1"', "`{` in a text has no `}`"), ('f"{1 2}"', "holds more than one value")):
        with open(path, "w") as f: f.write(f"fn main() {{ println({text}) }}\n")
        r = run([s1_bin, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and error in r.stdout + r.stderr, f"{text}: {r.stdout}{r.stderr}"
    ok("texts inside the braces of a text, also in blocks and the formatter, with clear errors")


def run_field_tests(s1_bin, td):
    """Only a struct has fields: a field of a text, number, or list never reads foreign memory."""
    path = os.path.join(td, "fields.rama")
    with open(path, "w") as f: f.write("""struct A { len: i64, data: i64 }

fn nothing() { }

fn main() {
    let a = A { len: 1, data: 2 }
    let s = "abc"
    let n = 5
    let v = [1, 2]
    println(f"{a.len} {bytes_zeros(3).len()} {[1.5, 2.0].len()}")
    //BAD
}
""")
    r = run([s1_bin, "run", path], cwd=RAMA_DIR)
    assert r.returncode == 0 and r.stdout == "1 3 2\n", r.stdout + r.stderr
    with open(path) as f: good = f.read()
    for bad, error in (("s.len", "the length of a `str` is `.len()`"), ("n.len", "`i64` has no field `len`"), ("v.len", "the length of a `Vec<i64>` is `.len()`"), ("v.data", "`Vec<i64>` has no field `data`"),
                       ("nothing().len", "the type of the value before `.len` is not known"), ("a.nope", "has no field 'nope'"), ("a.len.data", "`i64` has no field `data`")):
        with open(path, "w") as f: f.write(good.replace("//BAD", f'println(f"{{{bad}}}")'))
        r = run([s1_bin, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and error in r.stdout + r.stderr, f"{bad}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(good.replace("//BAD", "v.len = 9"))
    r = run([s1_bin, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
    assert r.returncode != 0 and "no_field" in r.stdout + r.stderr, r.stdout + r.stderr
    ok("fields: only structs have them, and 8 wrong uses are errors that say what to write")


def run_library_threads_tests(s1_bin, td):
    """Tasks in a program with libraries of the system start through `pthread_create`, so the C allocator works in all of them."""
    path = os.path.join(td, "library_threads.rama")
    with open(path, "w") as f: f.write("""use std/sync

extern "libc.so.6" {
    fn malloc(n: i64) -> ptr
    fn free(p: ptr)
}

trusted fn work(k: i64) -> i64 {
    mut sum = 0
    for i in 0..200 {
        let p = malloc(100 + i * 7)
        store64(p, 0, i)
        sum += load64(p, 0)
        free(p)
    }
    let own: Vec<i64> = []
    for i in 0..100 { own.push(i * k) }
    for x in own { sum += x }
    return sum
}

fn main() {
    mut bad = 0
    for _ in 0..300 {
        let tasks: Vec<Task<i64>> = []
        for k in 0..8 { tasks.push(Task.spawn(work, k)) }
        for k in 0..8 { if tasks[k].join() != 19900 + 4950 * k { bad += 1 } }
    }
    println(f"bad {bad}")
}
""")
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == "bad 0\n", o + r.stdout + r.stderr
    with open(path, "w") as f: f.write("fn main() {\n    let sum = 1\n    println(f\"{[1, 2].sum()} {sum}\")\n}\n")
    r = run([s1_bin, "check", path], cwd=RAMA_DIR)
    assert r.returncode != 0 and "`Vec<i64>` has no method `sum`" in r.stdout + r.stderr, r.stdout + r.stderr
    r = run([s1_bin, "build", path, "--fast"], cwd=td)
    assert r.returncode == 2 and "unknown option --fast" in r.stderr, r.stdout + r.stderr
    ok("2,400 tasks call the C allocator at once, missing methods name the type, and unknown options are errors")


def run_change_tests(s1_bin, td):
    """`v[i] += x` and `p.x -= y` on elements and fields of every kind, compared with Python."""
    rng = random.Random(7)
    lines, want = [], []
    kinds = {"f": ("Vec<f64>", [1.5, -2.0, 0.25]), "n": ("Vec<i64>", [10, 20, 30]), "w": ("Vec<i32>", [1, 2, 3]), "b": ("Vec<u8>", [100, 101, 102])}
    for name, (ty, xs) in kinds.items(): lines.append(f"    let {name}: {ty} = {xs}")
    lines.append("    let p = Point { x: 1.0, n: 5, v: [1.0, 2.0], inner: Inner { total: 0.5 } }\n    let calls = [0]\n    let rows = [[1, 2], [3, 4]]\n    mut plain = 0.0\n    let one = 1")
    values = {k: list(v[1]) for k, v in kinds.items()}
    x, n, v, total, calls, rows, plain = 1.0, 5, [1.0, 2.0], 0.5, 0, [[1, 2], [3, 4]], 0.0
    for _ in range(150):
        sign, k = rng.choice((1, -1)), rng.randrange(10)
        op, real, whole = "+=" if sign > 0 else "-=", rng.choice((0.5, 1.25, 3.0)), rng.randrange(1, 5)
        if k < 4:
            name = "fnwb"[k]
            at = rng.randrange(3)
            by = real if name == "f" else whole
            index = rng.choice((str(at), f"one + {at - 1}", f"at({at}, calls)", "one" if at == 1 else str(at)))
            calls += index.startswith("at(")
            lines.append(f"    {name}[{index}] {op} {by}")
            values[name][at] += sign * by
        elif k == 4: lines.append(f"    p.x {op} {real}"); x += sign * real
        elif k == 5: lines.append(f"    p.n {op} {whole}"); n += sign * whole
        elif k == 6: lines.append(f"    p.v[one] {op} half({real})"); v[1] += sign * real / 2
        elif k == 7: lines.append(f"    p.inner.total {op} {real}"); total += sign * real
        elif k == 8: lines.append(f"    rows[at(1, calls)][0] {op} {whole}"); rows[1][0] += sign * whole; calls += 1
        else: lines.append(f"    plain {op} {real}"); plain += sign * real
    shown = [f"f[{i}]" for i in range(3)] + [f"{c}[{i}]" for c in "nwb" for i in range(3)] + ["p.x", "p.n", "p.v[0]", "p.v[1]", "p.inner.total", "rows[0][0]", "rows[1][0]", "calls[0]", "plain"]
    want = values["f"] + values["n"] + values["w"] + values["b"] + [x, n, v[0], v[1], total, rows[0][0], rows[1][0], calls, plain]
    path = os.path.join(td, "changes.rama")
    with open(path, "w") as f: f.write("struct Inner { total: f64 }\n\nstruct Point { x: f64, n: i64, v: Vec<f64>, inner: Inner }\n\nfn half(x: f64) -> f64 = x / 2.0\n\nfn at(i: i64, calls: Vec<i64>) -> i64 {\n    calls[0] += 1\n    return i\n}\n\nfn main() {\n" + "\n".join(lines) + "\n    println(f\"" + " ".join(f"{{{s}}}" for s in shown) + "\")\n}\n")
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout.split() == [str(w) for w in want], f"{o}: {r.stdout}{r.stderr}wanted {want}"
    ok("150 changes of elements and fields with += and -= match Python, and calls in the target run once")


def run_two_bounds_tests(s1_bin, td):
    """`T: Show + Size`"""
    path = os.path.join(td, "two_bounds.rama")
    text = """proto Show { fn show(self) -> str }

proto Size { fn size(self) -> i64 }

struct A { n: i64 }

struct B { n: i64 }

impl Show for A { fn show(self) -> str = "a" }

impl Size for A { fn size(self) -> i64 = self.n }

impl Show for B { fn show(self) -> str = f"b{self.n}" }

fn both<T: Show + Size>(x: T) -> str = f"{x.show()} {x.size()}"

fn main() {
    println(both(A { n: 3 }))
}
"""
    with open(path, "w") as f: f.write(text)
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == "a 3\n", r.stdout + r.stderr
    with open(path, "w") as f: f.write(text.replace("both(A {", "both(B {"))
    r = run([s1_bin, "check", path], cwd=RAMA_DIR)
    assert r.returncode != 0 and "takes a type with `impl Size`, and `B` has none" in r.stdout + r.stderr, r.stdout + r.stderr
    ok("a type parameter can ask for several protos: `T: Show + Size`")


def run_name_check_tests(s1_bin, td):
    """Calls of missing and private functions, and names defined twice."""
    top = os.path.join(td, "name_checks")
    os.makedirs(os.path.join(top, "lib"))
    with open(os.path.join(top, "lib/a.rama"), "w") as f: f.write("""pub struct Box { n: i64 }

proto Size { fn size(self) -> i64 }

impl Size for Box { fn size(self) -> i64 = self.n }

impl Box {
    pub fn open(self) -> i64 = self.secret()
    fn secret(self) -> i64 = hidden(self.n)
}

fn hidden(x: i64) -> i64 = x + 1

pub fn seen() -> i64 = hidden(3)
""")
    path = os.path.join(top, "main.rama")
    lib = "use lib/a\n"
    def go(command, text):
        with open(path, "w") as f: f.write(text)
        r = run([s1_bin, command, "--allow-unformatted", path], cwd="/")
        return r.returncode, r.stdout + r.stderr
    for text, want in ((lib + 'fn main() { println(f"{seen()} {Box { n: 1 }.open()} {Box { n: 5 }.size()}") }\n', "4 2 5\n"),
                       (lib + 'fn hidden(x: i64) -> i64 = x * 100\nfn main() { println(f"{hidden(1)} {seen()}") }\n', "100 4\n")):
        assert go("run", text) == (0, want), text
    for text, want in (("fn f(x: i64) -> i64 = mystery(x)\nfn main() { }\n", "main.rama:1: error[undefined_fn]: there is no function `mystery` here"),
                       ("fn main() { [1].mystery(2) }\n", "`Vec<i64>` has no method `mystery`"),
                       ("use ext/clj@0.1.0\nclj! { (defn f [x] (nope x)) }\nfn main() { }\n", "main.rama:2: error[undefined_fn]: there is no function `nope` here"),
                       (lib + 'fn main() { println(f"{hidden(1)}") }\n', "main.rama:2: error[private_name]: `hidden` is private in "),
                       (lib + 'fn main() { println(f"{Box { n: 1 }.secret()}") }\n', "`Box.secret` is private in "),
                       ("fn a() -> i64 = 1\nfn a() -> i64 = 2\nfn main() { }\n", "main.rama:2: error[defined_twice]: `a` is already defined in line 1"),
                       ("struct A { x: i64 }\nstruct A { y: i64 }\nfn main() { }\n", "`A` is already defined in line 1"),
                       ("const A = 1\nconst A = 2\nfn main() { }\n", "`A` is already defined in line 1")):
        code, out = go("check", text)
        assert code != 0 and want in out, f"{text}: {out}"
    ok("calls of missing and private functions, and names defined twice, are errors")


def run_escape_tests(s1_bin, td):
    """Escapes in strings, templates, and characters, and the errors for wrong ones."""
    path = os.path.join(td, "escapes.rama")
    with open(path, "w") as f: f.write(r'''fn main() {
    println("\u{48}\x69 \u{e9} \u{20AC} \u{1F600} 'a\'b'\0".trim())
    println(f"{1 + 1}\u{2192}{2} {'\x1b'} {'\u{20ac}'} {'€'} {'é'}")
    println("""
        a\x41\u{42}
        b""")
}
''')
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == "Hi \u00e9 \u20ac \U0001f600 'a'b'\n2\u21922 27 8364 8364 233\n        aAB\n        b\n", repr(r.stdout + r.stderr)
    for text, want in ((r'"\q"', "the escapes are"), (r'"\x8"', "two hex digits"), (r'"\xff"', "two hex digits"), (r'"\u41"', "in braces"),
                       (r'"\u{}"', "in braces"), (r'"\u{D800}"', "in braces"), (r'"\u{110000}"', "in braces"), (r"'\q'", "the escapes are"),
                       (r"'\x9'", "two hex digits"), (r'f"\d{1}"', "the escapes are")):
        with open(path, "w") as f: f.write(f"fn main() {{\n    let a = {text}\n    println(f\"{{a}}\")\n}}\n")
        r = run([s1_bin, "check", path], cwd=RAMA_DIR)
        assert r.returncode != 0 and "bad_escape] line 2" in r.stdout + r.stderr and want in r.stdout + r.stderr, f"{text}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write('fn main() {\n    println(r"\\q")\n}\n')
    assert run([s1_bin, "run", path], cwd=RAMA_DIR).stdout == "\\q\n"
    ok("escapes in strings and characters, and the errors for 10 wrong ones")


def run_type_constant_tests(s1_bin, td):
    """Constants in an `impl`, and an `impl` without a type."""
    top = os.path.join(td, "type_constants")
    def write(name, text):
        os.makedirs(os.path.join(top, "lib"), exist_ok=True)
        with open(os.path.join(top, name), "w") as f: f.write(text)
        return os.path.join(top, name)
    hut = """struct Hut { size: i64 }

impl Hut {
    pub const limit = 30
    const name: str = "hut"
    pub const is_open = true
    pub fn f(self) -> i64 = Hut.limit + self.size
}

impl prices { pub const limit = 7 }

fn main() {
    let h = Hut { size: 1 }
    println(f"{h.f()} {Hut.name} {Hut.name.len()} {prices.limit * 2}")
    if Hut.is_open { println("open") }
    let y = Hut.limit
    println(f"{y}")
    println(Hut.name)
}
"""
    write("lib/c.rama", "impl prices {\n    pub const limit = 9\n    pub fn get() -> i64 = prices.limit\n}\n")
    prefixed = "use lib/c as c\n\nfn main() { println(f\"{prices.limit} {prices.get()}\") }\n"
    hidden = "impl prices { pub const limit = 3 }\n\nfn main() {\n    let prices = [5]\n    println(f\"{prices[0]} {prices.len()}\")\n}\n"
    for text, out in ((hut, "31 hut 3 14\nopen\n30\nhut\n"), (prefixed, "9 9\n"), (hidden, "5 1\n")):
        for o in ("-O0", "-O2"):
            r = run([s1_bin, "run", o, write("main.rama", text)], cwd="/")
            assert r.returncode == 0 and r.stdout == out, r.stdout + r.stderr
    for text, want in (("impl prices {\n    const a = 1\n    const a = 2\n}\nfn main() {}\n", "duplicate_const"),
                       ("impl prices { const a = 1 }\nfn main() { println(f\"{prices.b}\") }\n", "`prices` has no constant `b`"),
                       ("impl prices { const a = 1 }\nfn main() { println(f\"{prices.b()}\") }\n", "`prices` has no function `b`"),
                       ("proto Show { fn show(self) -> str }\nimpl<T: Show> Vec<T> { const a = 1 }\nfn main() {}\n", "a generic `impl` cannot have constants")):
        r = run([s1_bin, "check", "--allow-unformatted", write("bad.rama", text)], cwd="/")
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"{text}: {r.stdout}{r.stderr}"
    ok("constants in an `impl`, and groups of functions without a type")


def run_clj_tests(s1_bin, td):
    """`clj!` is Clojure: every form, and a helpful message for what is not."""
    path = os.path.join(td, "clj.rama")
    with open(path, "w") as f: f.write("""use ext/clj@0.1.0

struct Hut { name: str, price: i64 }

fn triple(x: i64) -> i64 = x * 3

clj! {
    ; don't stop at an apostrophe, or a )
    (def limit 30)
    (defn- hidden [x] (+ x limit))
    (defn swap-down [a b] (if (zero? a) b (recur (dec a) (- b 1))))
    (defn fib [n] (loop [a 0 b 1 i n] (if (zero? i) a (recur b (+ a b) (dec i)))))
    (defn between? ^bool [a b c] (< a b c))
    (defn show-all [^Vec<i64> xs]
        (doseq [x xs] (println "item" x))
        (when (> (count xs) 1) (println "many {braces}"))
        (count xs))
    (defn price ^i64 [^Hut h] (:price h))
    (defn loud ^str [^str t] (let [^str u (.to_upper t)] (str u \\! " " (.len t))))
    (defn letter [^str t] (if (= (nth t 0) \\() 1 (if (= (nth t 0) \\a) 2 3)))
    (defn step-mod [a b] (mod a b))
    (defn grade ^str [n] (cond (>= n 90) "A" (>= n 50) (let [x (- n 50)] (str "B" x)) :else "C"))
    (defn total [^Vec<i64> xs] (reduce (fn [a b] (+ a (* 2 b))) 0 xs))
    (defn biggest [^Vec<i64> xs] (reduce max (first xs) (rest xs)))
    (defn thread [x] (-> x inc (- 3) (* 2) triple))
    (defn halves ^f64 [^f64 x] (/ x 2.0))
    (defn save! [x] (do (println "saving") x))
    (defn neg [] (- -7))
    (defn evens ^Vec<i64> [n] (loop [i 0 ^Vec<i64> acc []] (if (>= i n) acc (do (.push acc i) (recur (+ i 2) acc)))))
}

test "all" {
    assert_eq(hidden(1), 31)
    assert_eq(swap_down(3, 10), 7)
    assert_eq(fib(10), 55)
    assert(is_between(1, 2, 3)); assert(!is_between(1, 3, 2))
    assert_eq(show_all([4, 5]), 2)
    assert_eq(price(Hut { name: "a", price: 9 }), 9)
    assert_eq(loud("hey"), "HEY33 3")
    assert_eq(letter("(x"), 1); assert_eq(letter("ab"), 2)
    assert_eq(step_mod(-1, 5), 4); assert_eq(step_mod(1, -5), -4)
    assert_eq(grade(95), "A"); assert_eq(grade(60), "B10"); assert_eq(grade(1), "C")
    assert_eq(total([1, 2]), 6)
    assert_eq(biggest([3, 9, 2]), 9)
    assert_eq(thread(4), 12)
    assert_eq(save(4), 4)
    assert_eq(neg(), 7)
    assert_eq(evens(7), [0, 2, 4, 6])
    assert(halves(3.0) == 1.5)
    let x = 5
    assert_eq(clj! { (let [y (* x 2)] (if (> y 5) (+ y 1) 0)) }, 11)
}
""")
    for o in ("-O0", "-O2"):
        out = os.path.join(td, "clj_bin")
        r = run([s1_bin, "test", o, path], cwd="/")
        assert r.returncode == 0 and "1 passed, 0 failed" in r.stdout and "item 4\nitem 5\nmany {braces}\nsaving\n" in r.stdout, r.stdout + r.stderr
    # Namespaces over several blocks and files
    top = os.path.join(td, "clj_spaces")
    os.makedirs(os.path.join(top, "lib"), exist_ok=True)
    with open(os.path.join(top, "lib/shapes.rama"), "w") as f: f.write("""use ext/clj@0.1.0

clj! {
    (ns shop.shapes "Areas")
    (def unit "cm")
    (defn area "The area" [w h] (* w h))
    (defn cube? ^bool [x] (= x 1))
}
""")
    with open(os.path.join(top, "main.rama"), "w") as f: f.write("""use ext/clj@0.1.0
use lib/shapes

fn round_up(x: i64) -> i64 = x + 1

clj! {
    (ns shop.prices (:require [shop.shapes :as s :refer [cube?]] [user :refer [triple]]))
    (def limit 30)
    (defn rate [^Vec<i64> limits] (let [limit 2] (+ limit (count limits))))
    (defn over? ^bool [x] (> x limit))
    (defn total [^Vec<i64> xs]
        (->> xs (filter over?) (map user/round-up) (map #(s/area % (base))) (reduce + 0)))
    (defn names ^str [] (str s/unit "/" shop.shapes/unit " " (cube? 1)))
    (defn down [n] (if (zero? n) limit (recur (dec n))))
    (defn up [n] (loop [limit 1 i n] (if (zero? i) limit (recur (* 2 limit) (dec i)))))
    (defn thrice [x] (triple x))

    (ns user)
    (defn triple [x] (* 3 x))
}

clj! { (ns shop.prices) (defn base [] 10) }

fn main() {
    println(f"{shop_prices.total([10, 31, 40])} {shop_prices.rate([1])} {shop_prices.names()} {shop_prices.down(3)} {shop_prices.up(5)} {shop_prices.thrice(2)}")
    println(f"{shop_prices.limit} {clj! { (ns shop.prices) (+ (base) limit) }} {shop_shapes.is_cube(2)}")
}
""")
    for o in ("-O0", "-O2"):
        r = run([s1_bin, "run", o, os.path.join(top, "main.rama")], cwd="/")
        assert r.returncode == 0 and r.stdout == "730 3 cm/cm true 30 32 6\n30 40 false\n", r.stdout + r.stderr
    mistakes = [
        ("(ns)", "write `(ns name)`"),
        ("(ns a (:use b))", "write `(ns name)` or `(ns name (:require [other :as short]))`, at `(:use b)`"),
        ("(ns a (:require [b :as]))", "write `[other :as short]`"),
        ("(ns a) (defn f [x] (ns b))", "`ns` stands alone in a block"),
        ("(ns a) (defn f [x] (g x))", "`a` has no function `g`"),
        ("(ns a) (defn f [x] y)", "`a` has no constant `y`"),
        ("(ns a) (defn f [x] x) (defn f [x] x)", "`a` already has a function `f`"),
        ("(define (sq x) (* x x))", "`define` is not Clojure; write `(defn name [a b] body)`, at `(define (sq x) (* x x))`"),
        ("(defn f [x] (let* [y 1] y))", "write `(let [x 1 y 2] body)`, at `(let* [y 1] y)`"),
        ("(defn f [x] (lambda (y) y))", "write `(fn [x] body)`"),
        ("(defn f (x) x)", "the parameters come in square brackets"),
        ("(defn f [x] (let ((a 1)) a))", "write the names in square brackets"),
        ("(defn f [x] (if x 1))", "a value needs both cases"),
        ("(defn f [x] (+ 1 (recur x)))", "`recur` must be the last step"),
        ("(defn f [x] (+ 1 (loop [a 1] a)))", "a `loop` must come last"),
        ("(defn f [x] (loop [a 1] (recur 1 2)))", "`recur` needs one value here and got 2, at `(recur 1 2)`"),
        ("(defn f [x] nil)", "there is no `nil` in Rama"),
        ("(defn f [x] {:a 1})", "there are no maps in `clj!`"),
        ("(defn f [x] (inc 1 2))", "`inc` needs one value and got 2"),
        ("(defn f [x] (* x x)", "the closing bracket is missing"),
        ("(defn f [x] (* x x]))", "another bracket closes this one"),
        ("(defn f [x] x))", "this bracket closes nothing"),
        ("(defn f [x] (1 2))", "a list starts with a function"),
        ("(defn count [x] x)", "`count` is a part of the language"),
        ("(defn f [x] (map inc))", "`map` needs 2 values and got 1"),
        ("(defn f [x] +)", "write `(+ ..)` to use `+`"),
        ("(defmacro f [x] x)", "`defmacro` is not supported"),
        ("(defn f [x])", "this function has no body"),
        ('(defn f [x] "text")', "error[type_mismatch]"),
    ]
    for code, want in mistakes:
        with open(path, "w") as f: f.write(f"use ext/clj@0.1.0\nclj! {{\n{code}\n}}\nfn main() {{}}\n")
        r = run([s1_bin, "check", "--allow-unformatted", path], cwd="/")
        assert r.returncode != 0 and want in r.stdout + r.stderr, f"{code}: {r.stdout}{r.stderr}"
    ok(f"clj! with every form of Clojure it knows, and {len(mistakes)} mistakes")


DATA_NOTES = r"""use ext/json@0.1.0 as json
use money as m

struct Missing

@json.Data
@data.Names("camelCase")
struct Hut {
    id: i64,
    @data.Name("PRICE_EUR") @data.Convert(m.to_text, m.from_text) price: i64,
    @data.Alias("title") hut_name: str,
    @data.OmitEmpty tags: Vec<str>,
    @data.OmitEmpty stars: i64 = 3,
    @data.OmitEmpty is_open: bool,
    @data.Skip password: str,
    @data.Flatten place: Place,
    guide: str | Missing,
    @data.OmitEmpty height: f64 | Missing,
    @data.OmitEmpty area: Place = Place { lat: 1.0, lon: 2.0 },
    @data.OmitEmpty @data.Convert(m.to_text, m.from_text) fee: i64 | Missing
}

@json.Data
struct Place { lat: f64, @data.Name("long") lon: f64 }

@json.Data
@data.Tag("type") @data.Names("snake_case")
enum Shape { Nothing, Circle(Round), @data.Name("box") BigBox(Size) }
@json.Data
struct Round { r: f64 }
@json.Data
@data.Strict struct Size { w: i64, h: i64 }

@json.Data
@data.Tag("kind", "value")
enum Event { Left, Came(str), Moved(i64, i64) }

@json.Data
@data.Names("SCREAMING_SNAKE_CASE")
enum State { Open, @data.Alias("SHUT") ClosedForWinter, Other(i64) }

@json.Data
@data.OmitEmpty struct Small { a: str, b: i64, c: Vec<i64>, d: f64, e: bool, s: State }

fn hut(text: str) {
    let h = json.read<Hut>(text)
    if h is_a json.DataError { println(h.message()); return }
    println(f"{h.id} {h.price} {h.hut_name} {h.tags.len()} {h.stars} {h.is_open} [{h.password}] {h.place.lon} {h.guide is_a Missing} {h.height is_a Missing} {h.area.lat} {h.fee is_a Missing}")
    println(json.write(h))
}
fn shapes(text: str) { let s = json.read<Vec<Shape>>(text); println(if s is_a json.DataError { s.message() } else { json.write(s) }) }
fn events(text: str) { let s = json.read<Vec<Event>>(text); println(if s is_a json.DataError { s.message() } else { json.write(s) }) }
fn states(text: str) { let s = json.read<Vec<State>>(text); println(if s is_a json.DataError { s.message() } else { json.write(s) }) }

fn main() {
    println(json.write(Hut { id: 1, price: 3450, hut_name: "Falcon", tags: [], is_open: false, password: "secret", place: Place { lat: 47.5, lon: 11.0 }, guide: Missing, height: Missing, fee: Missing }))
    println(json.write(Hut { id: 1, price: 3450, hut_name: "Falcon", tags: ["a"], stars: 0, is_open: true, password: "secret", place: Place { lat: 47.5, lon: 11.0 }, guide: "Ann", height: 2.5, area: Place { lat: 1.0, lon: 3.0 }, fee: 5 }))
    hut("{\"id\": 2, \"PRICE_EUR\": \"12.05 EUR\", \"title\": \"Reed\", \"lat\": 1, \"long\": 2}")
    hut("{\"id\": 2, \"PRICE_EUR\": \"12.05 EUR\", \"hutName\": \"Reed\", \"lat\": 1, \"long\": 2, \"guide\": \"Bo\", \"height\": 7, \"fee\": \"0.50 EUR\", \"area\": null, \"stars\": 0}")
    hut("{\"id\": 2, \"PRICE_EUR\": \"12 USD\", \"hutName\": \"Reed\", \"lat\": 1, \"long\": 2}")
    hut("{\"id\": 2, \"PRICE_EUR\": 5, \"hutName\": \"Reed\", \"lat\": 1, \"long\": 2}")
    hut("{\"id\": 2, \"PRICE_EUR\": \"1.00 EUR\", \"title\": 4, \"lat\": 1, \"long\": 2}")
    hut("{\"id\": 2, \"PRICE_EUR\": \"1.00 EUR\", \"title\": \"x\", \"lat\": 1, \"lon\": 2}")
    println(json.write([Nothing, Circle(Round { r: 1.5 }), BigBox(Size { w: 1, h: 2 })]))
    shapes("[{\"type\": \"nothing\"}, {\"r\": 2, \"type\": \"circle\"}, {\"type\": \"box\", \"w\": 1, \"h\": 2}]")
    shapes("[{\"type\": \"box\", \"w\": 1, \"h\": 2, \"d\": 3}]")
    shapes("[{\"type\": \"bax\"}]")
    shapes("[{}]")
    shapes("[4]")
    println(json.write([Left, Came("Ann"), Moved(1, 2)]))
    events("[{\"kind\": \"Left\"}, {\"kind\": \"Came\", \"value\": \"Bo\"}, {\"value\": [3, 4], \"kind\": \"Moved\"}]")
    events("[{\"kind\": \"Moved\", \"value\": [3]}]")
    events("[{\"kind\": \"Came\"}]")
    states("[\"OPEN\", \"CLOSED_FOR_WINTER\", \"SHUT\", {\"OTHER\": 4}]")
    states("[\"Open\"]")
    println(json.write(Small { a: "", b: 0, c: [], d: 0.0, e: false, s: Open }))
    let s = json.read<Small>("{\"s\": \"OPEN\"}")
    if s is_a Small { println(f"[{s.a}] {s.b} {s.c.len()} {s.d} {s.e}") }
}
"""

DATA_NOTES_MONEY = r"""pub struct PriceError { pub text: str }
impl Error for PriceError { fn message(self) -> str = f"`{self.text}` is no price" }
pub fn to_text(cents: i64) -> str = f"{cents / 100}.{cents % 100 / 10}{cents % 10} EUR"
pub fn from_text(text: str) -> i64 | PriceError {
    if !text.ends_with(" EUR") { return PriceError { text } }
    return text.replace(".", "").to_int()
}
"""

DATA_NOTES_WANT = r"""{"id":1,"PRICE_EUR":"34.50 EUR","hutName":"Falcon","lat":47.5,"long":11.0,"guide":null}
{"id":1,"PRICE_EUR":"34.50 EUR","hutName":"Falcon","tags":["a"],"stars":0,"isOpen":true,"lat":47.5,"long":11.0,"guide":"Ann","height":2.5,"area":{"lat":1.0,"long":3.0},"fee":"0.05 EUR"}
2 1205 Reed 0 3 false [] 2.0 true true 1.0 true
{"id":2,"PRICE_EUR":"12.05 EUR","hutName":"Reed","lat":1.0,"long":2.0,"guide":null}
2 1205 Reed 0 0 false [] 2.0 false false 1.0 false
{"id":2,"PRICE_EUR":"12.05 EUR","hutName":"Reed","stars":0,"lat":1.0,"long":2.0,"guide":"Bo","height":7.0,"fee":"0.50 EUR"}
PRICE_EUR: `12 USD` is no price
PRICE_EUR: expected text, found 5
title: expected text, found 4
long: expected a number, found nothing
[{"type":"nothing"},{"type":"circle","r":1.5},{"type":"box","w":1,"h":2}]
[{"type":"nothing"},{"type":"circle","r":2.0},{"type":"box","w":1,"h":2}]
[0].d: there is no field with this name
[0].type: expected `nothing`, `circle` or `box`, found "bax"
[0].type: expected `nothing`, `circle` or `box`, found nothing
[0]: expected a record, found 4
[{"kind":"Left"},{"kind":"Came","value":"Ann"},{"kind":"Moved","value":[1,2]}]
[{"kind":"Left"},{"kind":"Came","value":"Bo"},{"kind":"Moved","value":[3,4]}]
[0].Moved: expected 2 values, found 1
[0].Came: this needs a value
["OPEN","CLOSED_FOR_WINTER","CLOSED_FOR_WINTER",{"OTHER":4}]
[0]: expected `OPEN`, `CLOSED_FOR_WINTER` or `OTHER`, found "Open"
{"s":"OPEN"}
[] 0 0 0.0 false
"""

# Null, missing fields, defaults, and converters with types of other files
DATA_NOTES_MORE = {"more.rama": r"""use ext/json@0.1.0 as json
use m as m
use d as dd
const v = 7
const __r = 8
struct Missing
impl json.Data for m.Hut
@json.Data
struct H { x: i64 | Missing = 3, @data.OmitEmpty y: i64 | Missing = 4, z: i64 = v, @json.Alias("old") k: i64 | Missing = 5 }
@json.Data
struct K { @data.Convert(m.w, m.r) a: i64, @data.Convert(ww, rr) b: i64 | Missing, @data.Convert(ww, rr) c: i64 | Missing = 6 }
fn ww(x: i64 | Missing) -> str = if x is_a Missing { "-" } else { f"{x}" }
fn rr(x: str) -> i64 | Missing { if x == "-" { return Missing }; return x.to_int() }
@json.Data struct P { lat: i64 }
@json.Data
struct F { a: i64, pub @data.Flatten p: P = P { lat: 9 } }
@json.Data
@json.Tag("type", "value") enum E { Any(json.Value), Left }
fn show(v: i64 | Missing) -> str = if v is_a Missing { "-" } else { f"{v}" }
fn h(text: str) { let h = json.read<H>(text); if h is_a H { println(f"{show(h.x)} {show(h.y)} {h.z} {show(h.k)}") } else { println(h.message()) } }
fn k(text: str) { let h = json.read<K>(text); if h is_a K { println(f"{h.a} {show(h.b)} {show(h.c)} {json.write(h)}") } else { println(h.message()) } }
fn main() {
    println(json.write(m.Hut { x: 3 }))
    println(json.write(H { x: Missing, y: Missing, k: Missing }))
    println(json.write(H { x: 1, y: 4, k: 2 }))
    h("{\"x\":null,\"y\":null,\"old\":null}"); h("{}"); h("{\"k\":null,\"old\":3}")
    println(json.write(K { a: 1, b: Missing, c: Missing }))
    k("{\"a\":[{\"n\":5}],\"b\":\"-\"}"); k("{\"a\":[{\"n\":5}],\"b\":null,\"c\":null}"); k("{\"a\":[]}")
    let f = json.read<F>("{\"a\": 1}"); if f is_a F { println(f"{f.p.lat}") }
    println(json.write([Any(json.Null), Left]))
    let e = json.read<Vec<E>>("[{\"type\":\"Any\",\"value\":null},{\"type\":\"Left\",\"value\":null},{\"type\":\"Left\"}]")
    println(if e is_a json.DataError { e.message() } else { json.write(e) })
    let e2 = json.read<E>("{\"type\":\"Left\",\"value\":5}")
    println(if e2 is_a json.DataError { e2.message() } else { json.write(e2) })
}
""",
    "m.rama": r"""use ext/json@0.1.0 as json
use d as d
pub struct PriceError { text: str }
impl Error for PriceError { fn message(self) -> str = f"bad {self.text}" }
pub struct Hut { @data.Convert(up, down) x: i64 }
fn up(x: i64) -> str = f"{x}"
fn down(x: str) -> i64 = x.to_int()
pub fn w(x: i64) -> Vec<d.D> = [d.D { n: x }]
pub fn r(x: Vec<d.D>) -> PriceError | i64 { if x.len() != 1 { return PriceError { text: "len" } }; return x[0].n }
""",
    "d.rama": r"""use ext/json@0.1.0 as json
@json.Data
pub struct D { n: i64 }
"""}

DATA_NOTES_MORE_WANT = r"""{"x":"3"}
{"x":null,"y":null,"z":7,"k":null}
{"x":1,"z":7,"k":2}
- - 7 -
3 4 7 5
3 4 7 -
{"a":[{"n":1}],"b":"-","c":"-"}
5 - 6 {"a":[{"n":5}],"b":"-","c":"6"}
5 - - {"a":[{"n":5}],"b":"-","c":"-"}
a: bad len
9
[{"type":"Any","value":null},{"type":"Left"}]
[{"type":"Any","value":null},{"type":"Left"},{"type":"Left"}]
Left: this takes no value
"""

DATA_NOTES_HEAD = 'struct Missing\n@json.Data\nstruct Place { lat: f64 }\n'

DATA_NOTES_MISTAKES = [
    ('@json.Data\nstruct Hut { @data.Alias("") id: i64 }\n',
     'is empty'),
    ('@json.Data\nstruct In { @data.Alias("title") name: str }\n@json.Data\nstruct Hut { title: str, @data.Flatten i: In }\n',
     '`title` is the name of two fields or variants'),
    ('@json.Data\nstruct In { @data.Flatten p: Place }\n@json.Data\nstruct Hut { lat: i64, @data.Flatten i: In }\n',
     '`lat` is the name of two fields or variants'),
    ('@json.Data\nstruct In { @data.Flatten p: Place }\n@json.Data\n@data.Tag("lat") enum E { One(In), Two }\n',
     '`In` has a field `lat`, which is also the name of the tag'),
    ('struct P { lat: i64 }\nimpl json.Data for P { fn to_data(self) -> json.Value = json.Null; fn from_data(v: json.Value) -> P | json.DataError = P { lat: 1 } }\n@json.Data\nstruct Hut { @data.Flatten p: P }\n',
     'write `@json.Data` before its declaration'),
    ('@json.Nam("x") struct A { a: i64 }', 'have `@json.Data`, `@json.Name`, '),
    ('@json.Data(3) struct B { a: i64 }', '`@json.Data` takes no values'),
    ('struct C { @json.Data a: i64 }', 'stands before a struct or an enum'),
    ('struct D { @json.Name("b") a: i64 }', 'needs `@data.Data`, or that of the format, such as `@json.Data`, before `D`'),
    ('@json.Data\nstruct Hut { @data.Flatten p: Place | Missing }\n',
     '`Place | Missing` is none'),
    ('@json.Data\nstruct Hut { x: i64, @data.Flatten h: Hut }\n',
     '`Hut` contains `Hut` itself'),
    ('fn a(x: str) -> str = x\nfn b(x: str) -> i64 = 1\n@json.Data\nstruct Hut { @data.Convert(a, b) id: i64 }\n',
     '`a` takes `str`, and `id` is `i64`'),
    ('fn a(x: i64) -> str = ""\nfn b(x: str) -> f64 = 1.0\n@json.Data\nstruct Hut { @data.Convert(a, b) id: i64 }\n',
     '`b` returns `f64`, and `id` is `i64`'),
    ('@json.Data\n@data.Name("x") struct Hut { id: i64 }\n',
     '`@data.Name` cannot stand before a struct'),
    ('struct Hut { @data.Name("x") id: i64 }',
     '`@data.Name` needs `@data.Data`, or that of the format, such as `@json.Data`, before `Hut`'),
    ('struct Hut { @data.Name("x") id: i64 }\nimpl json.Data for Hut { fn to_data(self) -> json.Value = json.Null; fn from_data(v: json.Value) -> Hut | json.DataError = Hut { id: 1 } }',
     '`@data.Name` needs `@data.Data`, or that of the format, such as `@json.Data`, before `Hut`'),
    ('@json.Data\nstruct Hut { @data.Name("x") id: i64, x: i64 }\n',
     '`x` is the name of two fields or variants'),
    ('@json.Data\nstruct Hut { @data.Name("") id: i64 }\n',
     'is empty'),
    ('@json.Data\nstruct Hut { @data.Alias("x") id: i64, x: i64 }\n',
     '`x` is the name of two fields or variants'),
    ('@json.Data\nstruct Hut { lat: i64, @data.Flatten p: Place }\n',
     '`lat` is the name of two fields or variants'),
    ('@json.Data\nstruct Hut { @data.Flatten p: i64 }\n',
     '`@data.Flatten` needs a struct, and `i64` is none'),
    ('@json.Data\n@data.Strict struct Hut { @data.Flatten p: Place }\n',
     'does not go together with `@data.Strict`'),
    ('@json.Data\nstruct Hut { @data.Skip p: Place }\n',
     '`p` is `Place`, which has no empty value: give the field a default value'),
    ('@json.Data\nstruct Hut { @data.Skip @data.Name("x") p: i64 }\n',
     '`@data.Name` cannot stand before a field with `@data.Skip`'),
    ('@json.Data\n@data.Names("CamelCase") struct Hut { id: i64 }\n',
     'not `CamelCase`'),
    ('fn a(x: i64) -> str = "a"\nfn b(x: i64) -> i64 = x\n@json.Data\nstruct Hut { @data.Convert(a, b) id: i64 }\n',
     '`a` returns `str`, and `b` takes `i64`'),
    ('fn a(x: i64) -> str = "a"\n@json.Data\nstruct Hut { @data.Convert(a, b) id: i64 }\n',
     'there is no function `b` for `@data.Convert`'),
    ('fn a(x: i64, y: i64) -> str = "a"\nfn b(x: str) -> i64 = 1\n@json.Data\nstruct Hut { @data.Convert(a, b) id: i64 }\n',
     '`a` converts a field, so it takes one value and returns one'),
    ('@json.Data\nstruct Hut { @data.Convert("a", "b") id: i64 }\n',
     'is `Function`, not `str`'),
    ('@json.Data\n@data.Tag("type") enum Shape { Dot(i64) }\n',
     '`@data.Tag` needs a struct, and `i64` is none'),
    ('@json.Data\n@data.Tag("lat") enum Shape { Dot(Place) }\n',
     '`Place` has a field `lat`, which is also the name of the tag'),
    ('@json.Data\n@data.Tag("a", "a") enum Shape { Dot(Place) }\n',
     'and another one for its values'),
    ('@json.Data\nenum Shape { @data.Skip Dot }\n',
     '`@data.Skip` cannot stand before a variant'),
]


# Names of a program do not reach into the prelude, `rama run` passes open files on, and exit codes are no signals.
def run_system_call_tests(rama):
    with tempfile.TemporaryDirectory() as td:
        def put(name, text):
            path = os.path.join(td, name)
            with open(path, "w") as f: f.write(text)
            return path
        names = put("names.rama", """const OS_READ = 77
fn os_open(a: i64) -> i64 = a + 1
fn os_exit(a: i64) -> i64 = a + 2
fn os_write(a: i64) -> i64 = a + 3
fn main() {
    println(f"{os_open(1)} {os_exit(1)} {os_write(1)} {OS_READ} {file_exists("/tmp")}")
}
""")
        r = subprocess.run([rama, "run", names], capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
        assert r.stdout == "2 3 4 77 true\n", r.stdout + r.stderr
        shown = put("shown.rama", "fn main(args: Vec<str>) {\n    let text = read_file(args[0]) else { return }\n    print(text.to_str())\n}\n")
        r = subprocess.run([rama, "run", shown, "--", "/dev/stdin"], capture_output=True, text=True, timeout=60, input="through a pipe")
        assert r.stdout == "through a pipe", r.stdout + r.stderr
        ends = put("ends.rama", 'use std/os/system\n\ntest "one" { exit_proc(130) }\ntest "two" { stop() }\ntrusted fn stop() { os_signal(getpid(), 9) }\n')
        r = subprocess.run([rama, "test", ends], capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
        assert "one (exit 130)" in r.stdout and "two (signal 9)" in r.stdout, r.stdout + r.stderr
        put("old", "x")
        os.utime(os.path.join(td, "old"), ns=(0, -2750000000))
        rgit = os.path.join(td, "rgit")
        r = subprocess.run([rama, "build", os.path.join(RAMA_DIR, "apps/git/main.rama"), "-o", rgit], capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL)
        assert r.returncode == 0, r.stderr
        for words in (["init"], ["add", "old"]): subprocess.run([rgit, *words], capture_output=True, timeout=60, stdin=subprocess.DEVNULL, cwd=td)
        with open(os.path.join(td, ".git", "index"), "rb") as f: entry = f.read()[12:]
        assert struct.unpack(">II", entry[8:16]) == (4294967293, 250000000), entry[:16]


def run_system_tests():
    """Only `std/os/` talks to the operating system itself, so that another system needs only another file there."""
    allowed = {"stage1/perf.rama", "stage1/perf_gpu.rama", "tests/test_intrinsics.rama"}  # the profiler exists on Linux only
    found = []
    for base in ["std", "ext", "apps", "stage1", "examples", "benchmarks", "tests"]:
        for folder, _, names in os.walk(os.path.join(RAMA_DIR, base)):
            for name in names:
                path = os.path.relpath(os.path.join(folder, name), RAMA_DIR)
                if not name.endswith(".rama") or path.startswith("std/os/") or path in allowed or path == "apps/site/book_data.rama": continue
                for i, line in enumerate(open(os.path.join(RAMA_DIR, path), encoding="utf-8")):
                    if re.search(r"\bsyscall[0-6]\(", line.split("//")[0]): found.append(f"{path}:{i + 1}")
    assert not found, "these lines call the system without `std/os/system`: " + ", ".join(found)
    ok("system calls stand only in std/os/")


def run_data_annotation_tests(s1_bin, td):
    """`@data.Name`, `@data.OmitEmpty`, and the others: written, read back, and refused where they mean nothing."""
    folder = os.path.join(td, "data_notes"); os.makedirs(folder, exist_ok=True)
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    for name, text in (("main.rama", DATA_NOTES), ("money.rama", DATA_NOTES_MONEY)):
        with open(os.path.join(folder, name), "w") as f: f.write(text)
    for opt in ("-O0", "-O2"):
        r = run([s1_bin, "run", opt, "--allow-unformatted", os.path.join(folder, "main.rama")], env=env, timeout=30)
        assert r.returncode == 0 and r.stdout == DATA_NOTES_WANT, f"{opt}: {r.stdout}{r.stderr}"
    for name, text in DATA_NOTES_MORE.items():
        with open(os.path.join(folder, name), "w") as f: f.write(text)
    r = run([s1_bin, "run", "--allow-unformatted", os.path.join(folder, "more.rama")], env=env, timeout=30)
    assert r.returncode == 0 and r.stdout == DATA_NOTES_MORE_WANT, r.stdout + r.stderr
    with open(os.path.join(folder, "doc.rama"), "w") as f: f.write('use ext/json@0.1.0 as json\n\n/// A hut\n@json.Data\n@data.Names("camelCase") pub struct Hut { id: i64 }\n\n')
    r = run([s1_bin, "doc", os.path.join(folder, "doc.rama")], env=env, timeout=30)
    assert "struct Hut" in r.stdout and "A hut" in r.stdout, r.stdout + r.stderr
    for body, part in DATA_NOTES_MISTAKES:
        bad = os.path.join(folder, "bad.rama")
        with open(bad, "w") as f: f.write("use ext/json@0.1.0 as json\n" + DATA_NOTES_HEAD + body + "\n")
        r = run([s1_bin, "check", "--allow-unformatted", bad], env=env, timeout=30)
        assert r.returncode != 0 and "error[annotation" in r.stdout + r.stderr or "unknown_annotation" in r.stderr, f"{body}: {r.stdout}{r.stderr}"
        assert part in r.stdout + r.stderr, f"{body}: {r.stdout}{r.stderr}"
    ok(f"annotations of data: names, empty fields, converters, tags, and {len(DATA_NOTES_MISTAKES)} mistakes")


# Type parameters go on to other functions, a method may name its own ones as it likes, and `impl P for Vec<u8>` has none
TYPES_PASSED_ON = """proto Show { fn show(self) -> str; fn show_with<A: Show>(self, a: A) -> str }

impl Show for i64 {
    fn show(self) -> str = f"{self}"
    fn show_with<Other: Show>(self, a: Other) -> str = twice<i64, Other>(self, a)
}

impl Show for Vec<u8> {
    fn show(self) -> str = f"[{self[0]}]"
    fn show_with<B: Show>(self, a: B) -> str = twice<Vec<u8>, B>(self, a)
}

fn twice<A: Show, B: Show>(a: A, b: B) -> str = f"{a.show()} {b.show()}"

struct Hut { id: i64 }

impl Hut { fn both<W: Show>(self, w: W) -> str = twice<i64, W>(self.id, w) }

fn outer<W: Show>(w: W) -> str = twice<i64, W>(3, w)

fn main() {
    println(outer(4))
    println(Hut { id: 1 }.both(2))
    let six: Vec<u8> = []
    six.push(6)
    println(5.show_with<Vec<u8>>(six))
}
"""

def run_data_and_json_tests(s1_bin, td):
    """`impl Data` without a body, `json!` with Rama values, generic `impl` blocks and methods, and exact `f64` text."""
    import struct
    path, nums, exe = (os.path.join(td, f) for f in ("data.rama", "nums.txt", "data_bin"))
    with open(path, "w") as f: f.write(DATA_AND_JSON)
    cases = float_cases(4000)
    with open(nums, "w") as f: f.write("\n".join(cases) + "\n")
    want = []
    for s in cases:
        try: x = float(s)
        except ValueError: x = float("inf")
        want.append("bad" if abs(x) == float("inf") else f"{struct.unpack('<q', struct.pack('<d', x))[0]} {repr(x)}")
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    b = s1_bin
    for opt in ("-O0", "-O2"):
        r = run([b, "test", opt, "--allow-unformatted", path], env=env, timeout=60)
        assert r.returncode == 0 and "9 passed, 0 failed" in r.stdout, f"{b} {opt}: {r.stdout}{r.stderr}"
        r = run([b, "build", opt, "--allow-unformatted", path, "-o", exe], env=env, timeout=60)
        assert r.returncode == 0, r.stderr
        got = run([exe, nums], timeout=60).stdout.splitlines()
        wrong = [(s, g, w) for s, g, w in zip(cases, got, want) if g != w]
        assert len(got) == len(want) and not wrong, f"{b} {opt}: {len(wrong)} wrong, {wrong[:3]}"
        r = run([b, "test", opt, "tests/test_json_direct.rama"], cwd=RAMA_DIR, env=env, timeout=100)
        assert r.returncode == 0 and "6 passed, 0 failed" in r.stdout, f"{b} {opt}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(TYPES_PASSED_ON)
    r = run([b, "run", "--allow-unformatted", path], env=env, timeout=30)
    assert r.stdout == "3 4\n1 2\n5 [6]\n", f"{b}: {r.stdout}{r.stderr}"
    two = os.path.join(td, "data_two"); os.makedirs(two, exist_ok=True)
    with open(os.path.join(two, "home.rama"), "w") as f: f.write(DATA_HOME)
    with open(os.path.join(two, "main.rama"), "w") as f: f.write(DATA_USER)
    r = run([b, "run", "--allow-unformatted", os.path.join(two, "main.rama")], env=env, timeout=30)
    assert r.stdout == DATA_WANT, f"{b}: {r.stdout}{r.stderr}"
    for body, code, part in DATA_MISTAKES:
        bad = os.path.join(td, "data_bad.rama")
        with open(bad, "w") as f: f.write("use ext/json@0.1.0 as json\n" + body + "\n")
        r = run([b, "check", "--allow-unformatted", bad], env=env, timeout=30)
        text = r.stdout + r.stderr
        assert r.returncode != 0 and code in text and part in text, f"{b} {body}: {text}"
    ok(f"types as data, `json!` with Rama values, generic `impl` and methods, and {len(cases)} exact numbers")


def run_fresh_extension_tests(s1_bin, td):
    """Every extension builds without the cache of earlier builds."""
    path = os.path.join(td, "fresh.rama")
    names = []
    for name in sorted(os.listdir(os.path.join(RAMA_DIR, "ext"))):
        for version in sorted(os.listdir(os.path.join(RAMA_DIR, "ext", name)) if os.path.isdir(os.path.join(RAMA_DIR, "ext", name)) else []):
            if os.path.exists(os.path.join(RAMA_DIR, "ext", name, version, "ext.rama")): names.append(f"{name}@{version}")
    b = s1_bin
    env = dict(os.environ, RAMA_CACHE=os.path.join(td, "cache"), RAMA_HOME=RAMA_DIR)
    for name in names:
        with open(path, "w") as f: f.write(f"use ext/{name} as e\nfn main() {{ }}\n")
        r = run([b, "check", "--allow-unformatted", path], env=env, timeout=60)
        assert r.returncode == 0, f"{b} {name}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write('use ext/html@0.1.0\nfn main() { println(html! { <b>hi</b> }) }\n')
    r = run([b, "run", "--allow-unformatted", path], env=env, timeout=60)
    assert r.returncode == 0 and r.stdout == "<b>hi</b>\n", f"{b} html: {r.stdout}{r.stderr}"
    assert len(names) >= 12 and all(n.endswith("@0.1.0") for n in names), names
    ok(f"{len(names)} extensions build with an empty cache")


NULL_LIST_IN_LOOP = """trusted fn guarded(src: Vec<i64>) -> i64 {
    mut s = 0
    mut k = 0
    while k < 16 { s += if src != 0 { src[k] } else { 1 }
        k += 1 }
    return s
}
trusted fn zero_times(v: Vec<i64>, n: i64) -> i64 {
    mut s = 0
    for i in 0..n { s += v[i] }
    return s
}
trusted fn small(v: Vec<i32>, n: i64) -> i64 {
    mut s = 0
    for i in 0..n { s += v[i] * 2 }
    return s
}
trusted fn bytes(v: Vec<u8>, n: i64) -> i64 {
    mut s = 0
    for i in 0..n { s += v[i] }
    return s
}
trusted fn nested(v: Vec<i64>, n: i64) -> i64 {
    mut s = 0
    for i in 0..3 { for j in 0..n { if v != 0 { s += v[j] * i } } }
    return s
}
trusted fn floats(v: Vec<f64>, n: i64) -> f64 {
    mut s = 0.0
    for i in 0..n { s += v[i] }
    return s
}
trusted fn put(v: Vec<i64>, n: i64) { for i in 0..n { v[i] = i } }
trusted fn main() {
    put(0, 0)
    println(f"{guarded(0)} {zero_times(0, 0)} {small(0, 0)} {bytes(0, 0)} {nested(0, 4)} {floats(0, 0)}")
    println(f"{guarded(Vec.fill(16, 2))} {zero_times([1, 2], 2)} {nested([1, 2], 2)}")
}
"""


def run_safety_tests(s1_bin):
    """Programs without `trusted fn` cannot reach memory that is not theirs: each case of `safety_cases.py` is refused or ends as written there."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from safety_cases import CASES, LOCK_HEAD, LOCKS
    limit = lambda: resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))
    def go(text):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "case.rama")
            with open(path, "w") as f: f.write(text)
            r = subprocess.run([s1_bin, "run", "--allow-unformatted", path], capture_output=True, text=True, errors="replace", timeout=60,
                               stdin=subprocess.DEVNULL, preexec_fn=limit, env=dict(os.environ, RAMA_HOME=RAMA_DIR))
            return re.findall(r"error\[(\w+)\]", r.stderr), r
    for name, text, want, out in CASES:
        codes, r = go(text)
        got = codes[0] if codes else r.returncode
        assert got == want and (codes or out is None or r.stdout == out), f"{name}: {got} instead of {want}: {r.stdout}{r.stderr}"
    for fine, body in LOCKS:
        codes, r = go(LOCK_HEAD + "    " + body.replace("}; ", "}\n    ") + '\n    println(f"{out.len()} {all.len()} {m.get().len()} {g.get().len()} {k.get().n}")\n}\n')
        if fine: assert r.returncode == 0 and not codes, f"{body}: {r.stderr}"
        else: assert set(codes) & {"leaves_lock", "enters_lock", "needs_with", "reserved_name", "unsafe_op"}, f"{body}: {r.stdout}{r.stderr}"
    ok(f"{len(CASES)} programs and {len(LOCKS)} uses of a lock: none of them reaches memory that is not its own")
    import collections
    from fuzz_floats import check as check_floats
    ran, bad = check_floats(s1_bin, 60, 1)
    assert not bad and ran == 60, f"fractions: seed {bad[0][0]}: {bad[0][2]}\n{bad[0][1]}"
    ok("60 random programs with fractions, calls of C, and vectors print the same at -O0 and -O2")
    from fuzz_results import check as check_results
    ran, bad = check_results(s1_bin, 60, 1)
    assert not bad and ran == 60, f"results: seed {bad[0][0]}: {bad[0][2]}\n{bad[0][1]}"
    ok("60 random programs with groups and values of several types print the same as in Python")
    from fuzz_safety import check as check_random
    counts = collections.Counter(codes=collections.Counter())
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(1, 101):
            found = check_random(s1_bin, seed, folder, counts)
            assert not found, f"random program {seed}: {found[0]}\n{found[1]}"
    ok("100 random programs without `trusted fn`: no crash, and the same output at -O0 and -O2")


def run_null_list_in_loop_tests(s1_bin, td):
    """At -O2 a loop reads the address of a list ahead, which must not trap for a null that the loop never uses."""
    path = os.path.join(td, "null_list.rama")
    with open(path, "w") as f: f.write(NULL_LIST_IN_LOOP)
    b = s1_bin
    for opt in ("-O0", "-O2"):
        r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
        assert r.returncode == 0 and r.stdout == "16 0 0 0 0 0.0\n32 3 9\n", f"{b} {opt}: {r.returncode} {r.stdout}{r.stderr}"
    ok("loops do not touch a null list that they never use (-O0 and -O2)")


def run_trusted_and_move_tests(s1_bin, td):
    """Raw operations work only in a `trusted fn`, and a value given to an `own` parameter needs `move`."""
    head = """trusted fn peek(v: Vec<i64>) -> i64 = #load64(v, 0) * 0 + v[0]
fn eat(own v: Vec<i64>) -> i64 = v.len()
struct F { n: i64 }
impl F { fn finish(own self) -> i64 = self.n }
"""
    good = head + """fn main() {
    let v = [1, 2]
    let f = F { n: 3 }
    let (a, b) = (1, 2)
    let x: str | i64 = if a < b { 4 } else { "x" }
    let same = F { n: 1 } == F { n: 1 }
    println(f"{peek(v)} {eat(move v)} {eat([1, 2, 3])} {f.finish()} {same} {match x { str => 0, i64 => x }}")
}
"""
    raw = "is a raw operation, which the compiler cannot check: use it only in a `trusted fn`"
    bad = [
        ("fn f(p: ptr) -> i64 = #load64(p, 0)\ntrusted fn main() { f(0) }\n", f"1: error[unsafe_op]: `#load64` {raw}"),
        ("fn main() { #syscall0(39) }\n", f"1: error[unsafe_op]: `#syscall0` {raw}"),
        ("trusted fn f() -> i64 = #syscall0(39)\nfn main() {\n    f()\n    region { let p = #ds_alloc(8)\n        println(f\"{p}\") }\n}\n", f"4: error[unsafe_op]: `#ds_alloc` {raw}"),
        (head + "fn main() {\n    let v = [1]\n    println(f\"{eat(v)}\")\n}\n", "7: error[needs_move]: `eat` takes `v` for itself: write `move` before it"),
    ]
    path = os.path.join(td, "trusted.rama")
    b = s1_bin
    for opt in ("-O0", "-O2"):
        with open(path, "w") as f: f.write(good)
        r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
        assert r.returncode == 0 and r.stdout == "1 2 3 3 true 4\n", f"{b} {opt}: {r.returncode} {r.stdout}{r.stderr}"
    for text, want in bad:
        with open(path, "w") as f: f.write(text)
        r = run([b, "check", "--allow-unformatted", path])
        got = [l.replace(path + ":", "") for l in r.stderr.splitlines() if "error[" in l]
        assert r.returncode != 0 and got == [want], f"{b}\n{text}{got}"
    ok(f"raw operations only in a trusted fn, and `move` for `own` parameters, with {len(bad)} mistakes")


def run_version_tests(s1_bin, td):
    """Every tool and the change list name the same version."""
    with open("CHANGES.md") as f: want = re.search(r"^## (\d+\.\d+\.\d+)", f.read(), re.M).group(1)
    b = s1_bin
    r = run([b, "--version"])
    assert f"rama {want} " in r.stdout + r.stderr, f"{b}: {r.stdout}{r.stderr}, and CHANGES.md starts with {want}"
    ok(f"the version is {want} and in CHANGES.md")


def run_match_needs_tests(s1_bin, td):
    r = run([s1_bin, "run", "tests/match_needs.rama"])
    assert (r.returncode, r.stdout) == (0, "Mia purrs\na dog of 3 barks\nTom purrs\na dog of 5 barks\n"), r.stdout + r.stderr
    ok("what methods need, when they are called on values from patterns")


def run_for_items_tests(s1_bin, td):
    """`for x in list` with lists that grow, change, or get another name in the loop, and names that hide others."""
    want = ("1964 132 1651\n313 2 -1 3\n330625380 1 8.015625\n339180 7 412\n123 1234 115 3\n"
            "FAIL tests/for_items.rama:87: index 3 is outside of the list, which has 3 items\n")
    for opt in ("-O0", "-O2"):
        r = run([s1_bin, "run", opt, "tests/for_items.rama"])
        assert (r.returncode, r.stdout + r.stderr) == (104, want), f"{opt}: {r.returncode} {r.stdout}{r.stderr}"
    ok("`for x in list` in the optimizer: 13 kinds of loops, the same results as without it")


def run_skill_tests(s1_bin, td):
    """The skill for coding agents: every example compiles, and every file it names exists."""
    with open("skills/rama/SKILL.md") as f: text = f.read()
    with open("spec/version.rama") as f: version = re.search(r'"([0-9.]+)"', f.read()).group(1)
    assert f"# Rama language skill ({version})" in text, f"the skill is not for {version}"
    home = os.path.join(td, "skill"); os.makedirs(home)
    os.symlink(os.path.join(RAMA_DIR, "apps"), os.path.join(home, "apps"))
    with open(os.path.join(home, "project.rama"), "w") as f: f.write('const NAME = "skill"\n')
    examples = re.findall(r"```rama\n(.*?)```", text, re.S)
    for n, code in enumerate(examples):
        path = os.path.join(home, f"e{n}.rama")
        with open(path, "w") as f: f.write(code)
        r = run([s1_bin, "check", "--allow-unformatted", path])
        assert r.returncode == 0, f"example {n} of the skill does not compile:\n{code}\n{r.stdout}{r.stderr}"
    folders = "std|apps|tools|ext|spec|spec-self|benchmarks|editors|stage1|stage0|art|examples|tests"
    for path in set(re.findall(rf"`((?:{folders})/[\w./@-]+)", text)) - {"std/name"}:
        full = os.path.join(RAMA_DIR, path.replace("@", "/"))
        assert os.path.exists(full) or os.path.exists(full + ".rama"), f"the skill names {path}, which does not exist"
    ok(f"the skill: {len(examples)} examples compile, and the files it names exist")


def run_list_place_tests(s1_bin, td):
    """Lists in branches and tuples are stored the way their type says, other names of a list keep its bounds checked, and
    a value of several types cannot be used before its type is known."""
    aliases = [ # `push` gives its list back
        """fn main() { let v = [1, 2, 3]; let w = v.push(4); for i in 0..v.len() { w.pop(); println(f"{v[i]}") } }
""",
        """struct S { v: Vec<i64> }
fn main() { let v = [1, 2, 3]; let w = S { v: v.push(4) }; for i in 0..v.len() { w.v.pop(); println(f"{v[i]}") } }
""",
        """fn main() { let v = [1, 2, 3]; let w = [v.push(4).push(5)]; for i in 0..v.len() { w[0].pop(); println(f"{v[i]}") } }
""",
    ]
    programs = [ # without an output: the program must stop at `v[1]`, which is gone by then
        (None, """fn main() { let v = [1, 2, 3]; let w = if v.len() > 0 { v } else { [1] }; for i in 0..v.len() { w.pop(); println(f"{v[i]}") } }
"""),
        (None, """fn main() { let v = [1, 2, 3]; let w = { v }; for i in 0..v.len() { w.pop(); println(f"{v[i]}") } }
"""),
        (None, """struct S { v: Vec<i64> }
fn main() { let v = [1, 2, 3]; let w = S { v: if v.len() > 0 { v } else { [1] } }; for i in 0..v.len() { w.v.pop(); println(f"{v[i]}") } }
"""),
        (None, """fn main() { let v = [1, 2, 3]; let w = match v.len() { 3 => v, _ => [1] }; for i in 0..v.len() { w.pop(); println(f"{v[i]}") } }
"""),
        ('9 9 9 9\n', """fn bare(v: Vec) -> i64 = v[1]
fn give(b: u8) -> Vec = [b, b]
struct H { v: Vec }
fn main() { let b: u8 = 9; let v: Vec = [b, b]; let h = H { v: [b, b] }; println(f"{v[1]} {bare([b, b])} {give(b)[1]} {h.v[1]}") }
"""),
        ('b\nHi\n', """fn show(v: Vec<str> | Vec<u8>) -> str = match v { Vec<str> as s => s[1], Vec<u8> as b => b.to_str() }
fn main() { println(show(["a", "b"])); println(show([72, 105])) }
"""),
        ('6 2 6 4 70000 6\n', """fn main() {
    let b: Vec<u8> = [5, 6]
    let c = b.len()
    let w = if c > 1 { b } else { [1, 2] }
    let x = if c > 2 { b } else { [1, 2] }
    let y = if c > 2 { [1, 2] } else { b }
    let z = match c { 2 => [3, 4], _ => b }
    let e = if c > 2 { [1] } else { [] }
    e.push(70000)
    println(f"{w[1]} {x[1]} {y[1]} {z[1]} {e[0]} {(if c > 2 { [1, 2] } else { b })[1]}")
}
"""),
        ('105 3 200 x 5 5 9\n', """fn two() -> (Vec<u8>, i64) = ([104, 105], 3)
fn none() -> (Vec<u8>, Vec<str>) { return ([], []) }
fn show(t: (Vec<u8>, i64)) -> i64 { let (a, n) = t; return a[1] + n }
fn main() {
    let (a, n) = two()
    let (e, s) = none()
    e.push(200)
    s.push("x")
    let t: (Vec<u8>, i64) = ([1, 2], 3)
    let all: Vec<(Vec<u8>, i64)> = [([7, 8], 1)]
    println(f"{a[1]} {n} {e[0]} {s[0]} {show(([1, 2], 3))} {show(t)} {show(all[0])}")
}
"""),
        ('a\n2 a\n', """fn main() { let c: Vec<Vec<Vec<str>>> = [[[]], [["a"]]]; println(c[1][0][0]); let d = [[[]], [["a"]]]; println(f"{d.len()} {d[1][0][0]}") }
"""),
        ('true false false\nfalse true true\ntrue false\n', """fn main() {
    let mixed: Vec<i64 | str> = [1, "x"]
    let s = "x"
    for item in mixed { println(f"{item == 1} {s == item} {item != 1}") }
    assert_eq(mixed[0], 1)
    assert(mixed[1] == "x")
    let f: Vec<f64 | str> = [1.5, "x"]
    println(f"{f[0] == 1.5} {f[1] == 1.5}")
}
"""),
        ('2 1 2\n', """fn main() { let b: Vec<u8> = [1, 2]; let c = b.len(); let (w, n) = if c > 1 { (b, 1) } else { ([1, 2], 2) }; let (x, _m) = if c > 2 { (b, 1) } else { ([1, 2], 2) }; println(f"{w[1]} {n} {x[1]}") }
"""),
        ('true false\ntrue true\n', """fn main() { let x: Vec<u8> | str = [1, 2]; let s = "a"; println(f"{x == [1, 2]} {x == s}"); let c: Vec<u8> = [1, 2]; println(f"{x == c} {c == x}"); assert_eq(x, [1, 2]) }
"""),
        ('600 6\n', """fn main() { let v: Vec<u8> = [5, 6]; let c = v.len() - 2; let w = if c > 0 { let v = [300, 400]; v } else { [500, 600] }; println(f"{w[1]} {v[1]}") }
"""),
        ('s 4\n', """fn main() { let v: i64 = 4; let w = if v > 3 { let v = "s"; v } else { "t" }; println(f"{w} {v}") }
"""),
        ('1\n', """fn main() { let x: i64 | str = 1; let w = match x { i64 as n => [n], str => [] }; println(f"{w.len()}") }
"""),
        ('2\n', """fn main() { let c = 1; let b: Vec = [7, 8]; let w: Vec = if c > 5 { b } else { [1, 2] }; println(f"{w[1]}") }
"""),
        ('b\na 2\na\n', """struct P { name: str, n: i64 }
fn main() { let ps = [P { name: "a", n: 1 }, P { name: "b", n: 2 }]; let ns = ps.map(|p| p.name); println(ns[1]); println(f"{ns[0]} {ps.map(|p| p.n)[1]}") ; let q = ps.map(|p| p); println(q[0].name) }
"""),
        ('1 a 2.5\n1\n', """fn main() { let t = ([1], "a", 2.5); let (a, b, c) = t; println(f"{a[0]} {b} {c}"); let v = a; let v = v; println(f"{v[0]}") }
"""),
        ('true false true true\nfalse\ntrue\nfalse\ntrue\n', """fn main() { let x: i64 | str = 1; let n = 1; let v = [0, 1]; println(f"{x == n} {x == n + 1} {x == v[1]} {x == n - 0}"); for i in 0..2 { println(f"{x == i}") }; for i in v { println(f"{x == i}") } }
"""),
        ('8 15 true 8\n7 7\n', """struct P { b: u8, k: i64 }
fn g(x: i64) -> u8 = 7
fn main() {
    let ps = [P { b: 7, k: 1 }, P { b: 8, k: 2 }]
    let bs = ps.map(|p| p.b)
    println(f"{bs[1]} {bs.fold(0, |a, b| a + b)} {bs == [7, 8]} {take(bs)}")
    println(f"{[1, 2].map(g)[1]} {[1, 2].map(|_x| ps[0].b)[1]}")
}
fn take(v: Vec<i64>) -> i64 = v[1]
"""),
        ('400 -200 true true\n', """fn main() {
    let b: u8 = 200
    let k: i64 = 6
    println(f"{[b + b][0]} {[-b][0]} {[b + k] == [206]} {[b, b] == [200, 200]}")
}
"""),
        ('true true\ntrue false\n', """fn main() {
    mut a = 0
    mut t = 0
    a = 3
    println(f"{[a, a] == [3, 3]} {[1, 2].map(|x| { t += x; t }) == [1, 3]}")
    let x: i64 | str = 3
    mut n = 0
    let s = "abc"
    n += 3
    println(f"{x == n} {x == s[0]}")
    assert_eq([a, a], [3, 3])
}
"""),
    ]
    mistakes = [
        ("`v` of `f` is `Vec<str | i64>`, not `Vec<str>`", """fn f(v: Vec<str | i64>) -> i64 = v.len()
fn main() { let a = ["a"]; println(f"{f(a)}") }
"""),
        ("each item of the list is `str`, not `i64`", """fn main() { let c = 1; let w = if c > 1 { ["a"] } else { [2, 3] }; println(f"{w[1]}") }
"""),
        ("the type of `[]` is not known here", """fn main() { let c = [[]]; println(f"{c.len()}") }
"""),
        ("each item of the list is `u8`, not `str`", """fn two() -> (Vec<u8>, i64) = (["a"], 3)
fn main() { let (_a, _b) = two() }
"""),
        ("the value of each branch is `str`, not `i64`", """fn main() { let c = 1; let w = if c > 1 { 5 } else { "x" }; println(f"{c}") }
"""),
        ("the result is `Vec<u8>`, not `Vec<i64>`", """enum E { A(v: Vec<i64>), N }
fn f(e: E, b: Vec<u8>) -> Vec<u8> { return match e { A(v) => v, N => b } }
fn main() { let b: Vec<u8> = [1, 2]; println(f"{f(E.A([3, 4]), b)[1]}") }
"""),
        ("the result is `str`, not `i64`", """fn f(c: i64) -> str { return if c > 0 { let n = c * 2; n } else { "a" } }
fn main() { println(f(1)) }
"""),
        ("the value of each branch is `Vec<u8>`, not `Vec<i64>`", """fn main() { let b: Vec<u8> = [1, 2]; let d = [1, 2]; let c = b.len(); println(f"{(if c > 1 { b } else { d })[1]}") }
"""),
        ("the value of each branch is `Vec<u8>`, not `Vec<i64>`", """fn main() { let b: Vec<u8> = [1, 2]; let d = [1, 2]; let c = b.len(); for x in if c > 1 { b } else { d } { println(f"{x}") } }
"""),
        ("the value of each branch is `Vec<u8>`, not `Vec<i64>`", """fn main() { let b: Vec<u8> = [1, 2]; let d = [1, 2]; let m = [1, 2].map(|x| if x > 1 { b } else { d }); println(f"{m[1][1]}") }
"""),
        ("the result is `Tuple<Vec<u8>,i64>`, not `Tuple<Vec<i64>,i64>`", """fn f() -> (Vec<u8>, i64) { let t = ([1, 2], 3); return t }
fn main() { let (a, n) = f(); println(f"{a[1]} {n}") }
"""),
        ("`p` of `f` is `Tuple<Vec<u8>,str>`, not `Tuple<i64,i64>`", """fn f(p: (Vec<u8>, str)) -> str { let (_a, s) = p; return s }
fn main() { let p = (1, 2); println(f(p)) }
"""),
    ]
    for use in ['println(f"{item + 1}")', 'println(f"{2 * item}")', 'println(f"{-item}")', 'println(f"{!item}")', 'n += item', 'n -= item', 'println(f"{item < 3}")', 'if item { n = 2 }', 'while item { n = 2 }', 'println(f"{item && true}")', 'println(f"{mixed[item]}")', 'println(f"{item}")', 'for i in 0..item { n = i }', 'println(item)', 'n = item', 'need(item)']:
        mistakes.append(("i64 | str`", f"fn need(b: bool) {{ }}\nfn main() {{\n    let mixed: Vec<i64 | str> = [1, \"x\"]\n    mut n = 1\n    for item in mixed {{ {use} }}\n    println(f\"{{n}}\")\n}}\n"))
    path = os.path.join(td, "places.rama")
    b = s1_bin
    for want, code in programs:
        with open(path, "w") as f: f.write(code)
        for opt in ("-O0", "-O2"):
            r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
            good = r.returncode == 0 and r.stdout == want if want else r.returncode == 104 and r.stdout == "1\n"
            assert good, f"{b} {opt} {code}: {r.returncode} {r.stdout}{r.stderr}"
    for code in aliases:
        with open(path, "w") as f: f.write(code)
        for opt in ("-O0", "-O2"):
            r = run([b, "run", "--allow-unformatted", opt, path], timeout=20)
            assert r.returncode == 104 and r.stdout == "1\n2\n", f"{b} {opt} {code}: {r.returncode} {r.stdout}{r.stderr}"
    for message, code in mistakes:
        with open(path, "w") as f: f.write(code)
        r = run([b, "check", "--allow-unformatted", path])
        assert r.returncode != 0 and "error[" in r.stderr and message in r.stderr, f"{b} {code}: {r.stdout}{r.stderr}"
    ok(f"lists in branches, tuples, and under other names: {len(programs)} programs and {len(mistakes)} mistakes")


def run_method_value_tests(s1_bin, td):
    """`xs.map(Hut.from_row)`: a method in place of a function keeps its result type and its effects."""
    code = """use points as lib

proto Log { fn line(s: str) -> i64 }
struct P { x: i64 }
impl P {
    fn mk(x: i64) -> P = P { x }
    fn show(self) -> str = f"<{self.x}>"
    fn big(self) -> bool = self.x > 1
    fn add(acc: i64, p: P) -> i64 = acc + p.x
    fn say(self) -> i64 = Log.line(self.show())
}
fn say_all(ps: Vec<P>) { ps.map(P.say) }
fn main() {
    let ps = [1, 2, 3].map(P.mk)
    println(ps.map(P.show)[1])
    println([7].map(lib.Q.mk).map(lib.Q.show)[0])
    println(f"{ps.filter(P.big).len()} {ps.fold(0, P.add)}")
}
"""
    path = os.path.join(td, "method_value.rama")
    with open(os.path.join(td, "points.rama"), "w") as f:
        f.write('pub struct Q { x: i64 }\nimpl Q {\n    pub fn mk(x: i64) -> Q = Q { x }\n    pub fn show(self) -> str = f"q{self.x}"\n}\n')
    b = s1_bin
    with open(path, "w") as f: f.write(code)
    for opt in ("-O0", "-O2"):
        r = run([b, "run", opt, "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stdout == "<2>\nq7\n2 6\n", f"{b} {opt}: {r.stdout}{r.stderr}"
    with open(path, "w") as f: f.write(code.replace("    println(ps.map", "    say_all(ps)\n    println(ps.map"))
    r = run([b, "check", "--allow-unformatted", path], cwd=RAMA_DIR)
    assert r.returncode != 0 and ":15: error[missing_provider]" in r.stdout + r.stderr, f"{b}: {r.stdout}{r.stderr}"
    # Effects of methods on names that are bound together
    with open(path, "w") as f: f.write("""proto Clock { fn now() -> i64 }
struct W { at: i64 }
impl W { fn read(self) -> i64 needs { Clock } = Clock.now() + self.at }
struct Both { w: W }
struct Noon
impl Clock for Noon { fn now() -> i64 = 12 }
fn use_it(b: Both) -> i64 {
    let (w, _n) = (b.w, 1)
    return w.read()
}
fn main() { with Clock = Noon { println(f"{use_it(Both { w: W { at: 3 } })}") } }
""")
    r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    assert r.returncode == 0 and r.stdout == "15\n", f"{b}: {r.stdout}{r.stderr}"
    ok("methods in map, filter, and fold: result types, prefixed modules, and effects")


def run_import_tests(s1_bin, td):
    """`use geometry/shapes` starts at the folder with `project.rama`, wherever the compiler is started."""
    def write(name, text):
        path = os.path.join(td, "imports", name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f: f.write(text)
        return path
    write("shop/project.rama", "")
    write("shop/geometry/shapes.rama", "pub fn area(w: i64) -> i64 = w * w\n")
    write("shop/geometry/area.rama", "use geometry/shapes as s\n\npub fn twice(w: i64) -> i64 = s.area(w) * 2\n")
    write("shop/proof/match.rama", "pub fn p() -> i64 = 7\n") # folders and files may have the names of keywords
    shop = write("shop/geometry/main.rama", """use geometry/area as a
use proof/match // a comment
use std/clock
use ext/json@0.1.0 as json

fn main() {
    let x = json.write(json! { 1 })
    println(f"{a.twice(3)} {p()} {x}")
}
""")
    solo = write("solo/main.rama", 'use lib/a\n\nfn main() { println(f"{a()}") }\n') # no `project.rama`: the folder of the main file
    write("solo/lib/a.rama", "use lib/b\n\npub fn a() -> i64 = b() + 1\n")
    write("solo/lib/b.rama", "pub fn b() -> i64 = 1\n")
    top = os.path.join(td, "imports")
    mistakes = [(u, "invalid_use_spec") for u in ('"lib/a.rama"', "lib/a.rama", "../lib/a", "lib::a", "lib//a", "/lib/a", "./lib/a", "lib/", "ext/json@", "ext/json@../x")]
    mistakes += [(u, "unresolved_use") for u in ("lib/none", "ext/json@9.9.9", "std/none")]
    b = s1_bin
    for cwd in ("/", top, os.path.join(top, "shop"), os.path.join(top, "shop/geometry")):
        for path, out in ((shop, "18 7 1\n"), (os.path.relpath(shop, cwd), "18 7 1\n"), (solo, "2\n"), (os.path.relpath(solo, cwd), "2\n")):
            r = run([b, "run", path], cwd=cwd)
            assert r.returncode == 0 and r.stdout == out, f"{b} {path} in {cwd}: {r.stdout}{r.stderr}"
    for use, code in mistakes:
        r = run([b, "check", write("solo/bad.rama", f"use {use}\nfn main() {{}}\n")], cwd=top)
        assert r.returncode != 0 and f"error[{code}]" in r.stderr + r.stdout, f"{b} use {use}: {r.stdout}{r.stderr}"
    ok(f"imports from the root of the project, from 4 folders, and {len(mistakes)} mistakes")


def run_import_cache_tests(s1_bin, td):
    """A compiled extension is built again after any file it imports has changed, and finds imports like the program does."""
    top = os.path.join(td, "import_cache")
    def write(name, text):
        path = os.path.join(top, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f: f.write(text)
        return path
    def expect(b, path, out, what):
        r = run([b, "run", "--allow-unformatted", path], cwd="/")
        assert r.returncode == 0 and r.stdout == out, f"{b} {what}: {r.stdout}{r.stderr}"
    ext = 'pub comptime fn ext_version() -> str = "1.0.0"\npub comptime fn ext_dsl_name() -> str = "num"\npub comptime fn ext_dsl(name: str, body: str) -> str = int_to_str(%s)\n'
    main = "use ext/num@1.0.0\nfn main() { println(f\"{num! { }}\") }\n"
    chain = {f"lib/c{i}.rama": f"use lib/c{i + 1}\npub fn c{i}() -> i64 = c{i + 1}()\n" for i in range(12)}
    wide = {f"lib/w{i}.rama": f"pub fn w{i}() -> i64 = 0\n" for i in range(40)}
    cases = [(name, f"{use}\n" + ext % call, "lib/h.rama", "pub fn h() -> i64 = %d\n", {}) for name, use, call in (
        ("pub use", "pub use lib/h", "h()"), ("tabs", "use\tlib/h\tas x", "x.h()"), ("semicolon", "use lib/h;", "h()"),
        ("same line", "const Q = 1; use lib/h", "h()"), ("after a comment", "/* c */ use lib/h", "h()"))]
    cases.append(("12 files deep", "use lib/c0\n" + ext % "c0()", "lib/c12.rama", "pub fn c12() -> i64 = %d\n", chain))
    cases.append(("41 files", "".join(f"use lib/w{i}\n" for i in range(40)) + "use lib/h\n" + ext % "h()", "lib/h.rama", "pub fn h() -> i64 = %d\n", wide))
    with open(os.path.join(RAMA_DIR, "std/prelude.rama")) as f: prelude = f.read()
    cases.append(("the prelude", ext % "from_prelude()", "std/prelude.rama", prelude.replace("%", "%%") + "\npub fn from_prelude() -> i64 = %d\n", {}))
    for i, (what, source, changed, text, more) in enumerate(cases):
        b = s1_bin
        d = f"case{i}"
        for name, content in {"ext/num/1.0.0/ext.rama": source, **more}.items(): write(f"{d}/{name}", content)
        path = write(f"{d}/main.rama", main) # no `project.rama`: the extension too finds `lib` next to the main file
        for n in (1, 2):
            write(f"{d}/{changed}", text % n)
            expect(b, path, f"{n}\n", f"{what}, version {n}")

    # A folder with the name of a file is no file, and symbolic links are followed before `..`
    os.makedirs(os.path.join(top, "q/sub/project.rama"))
    os.makedirs(os.path.join(top, "q/lib/d.rama"))
    write("q/project.rama", "")
    write("q/lib/d/ext.rama", "pub fn d() -> i64 = 3\n")
    write("q/sub/x.rama", "use lib/d\nfn main() { println(f\"{d()}\") }\n")
    os.makedirs(os.path.join(top, "q/sub/deep"))
    write("p/project.rama", "")
    os.symlink(os.path.join(top, "q/sub/deep"), os.path.join(top, "p/ln"))
    secret = write("solo/lib/secret.rama", "pub fn s() -> i64 = 1\n")
    bad = [write(f"solo/bad{i}.rama", f"use {u}\nfn main() {{}}\n") for i, u in enumerate(("ext/foo@..", "ext/foo@1..0", "ext/foo@1.0.", "", "lib/secret"))]
    os.chmod(secret, 0)
    texts = []
    b = s1_bin
    expect(b, os.path.join(top, "q/sub/x.rama"), "3\n", "folder named project.rama")
    expect(b, os.path.join(top, "p/ln/../x.rama"), "3\n", "symbolic link")
    for path in bad:
        r = run([b, "check", "--allow-unformatted", path], cwd=top)
        assert r.returncode != 0, f"{b} accepts {path}"
        texts.append(r.stdout + r.stderr)
    assert all("invalid_use_spec" in x for x in texts[:3]) and "parse_ident" in texts[3], texts
    if os.getuid() != 0: assert "error[unresolved_use]: cannot read `" in texts[4], texts[4]
    ok(f"compiled extensions are built again after a change in {len(cases)} kinds of imports, folders and links")


def run_is_a_tests(s1_bin, td):
    """`x is_a T`, `x is_not_a T`, and `fn f<T: Show>`, which are decided at compile time."""
    good = """proto Show { fn show(self) -> str }
struct Dog { age: i64 }
struct Cat { age: i64 }
enum Shape { Circle(i64), Dot }
impl Show for Dog { fn show(self) -> str = f"dog {self.age}" }
impl Show for i64 { fn show(self) -> str = f"number {self}" }
impl Show for Vec<i64> { fn show(self) -> str = f"{self.len()} numbers" }
fn text<T>(x: T) -> str {
    if x is_a Show { return x.show() }
    return "?"
}
fn kind<T>(x: T) -> str = if x is_a Dog || x is_a Cat { "animal" } else if x is_a Vec { "list" } else if x is_a Shape { "shape" } else if x is_not_a Show { "no show" } else { "other" }
fn same<T>(x: T, s: str) -> bool = x is_a Show && x.show() == s
fn loud<T: Show>(x: T) -> str = f"{x.show()}!"
fn pair<A: Show, B>(a: A, b: B) -> str = f"{a.show()} {text(b)}"
fn main() {
    let (d, c, xs, ws, s) = (Dog { age: 3 }, Cat { age: 4 }, [1, 2], ["a"], Circle(4))
    println(f"{text(d)}, {text(c)}, {text(5)}, {text(xs)}, {text(ws)}, {text(true)}")
    println(f"{kind(d)}, {kind(c)}, {kind(xs)}, {kind(ws)}, {kind(s)}, {kind(7)}, {kind(1.5)}")
    let t3 = "dog 3"
    println(f"{same(d, t3)}, {same(c, t3)}, {loud(d)}, {loud(5)}, {loud(xs)}, {pair(d, c)}")
    let b = d is_a Dog
    let n = d is_not_a Dog
    println(f"{b} {n} {!(d is_a Cat)} {d.age is_a i64}")
}
"""
    want = ("dog 3, ?, number 5, 2 numbers, ?, ?\nanimal, animal, list, list, shape, other, no show\n"
            "true, false, dog 3!, number 5!, 2 numbers!, dog 3 ?\ntrue false true true\n")
    head = """proto Show { fn show(self) -> str }
struct Dog { age: i64 }
impl Show for Dog { fn show(self) -> str = "dog" }
fn loud<T: Show>(x: T) -> str = x.show()
enum Shape { Circle(i64), Dot }
"""
    bad = [
        ("fn main() { println(loud(true)) }", 6, "missing_impl", "`loud` takes a type with `impl Show`, and `bool` has none"),
        ("fn all<T>(x: T) -> str = loud(x)\nfn main() { println(all(1.5)) }", 6, "missing_impl", "and `f64` has none"),
        ("fn f<T: Dog>(x: T) -> T = x\nfn main() {}", 6, "unknown_proto", "`Dog` is not a `proto`"),
        ("fn main() { let d = Dog { age: 1 }; if d is_a Dgo { println(loud(d)) } }", 6, "unknown_type", "there is no type `Dgo` here"),
        ("fn main() { if 5 is_a Show { println(\"x\") } }", 6, "is_a_value", "give the value a name first"),
        ("fn main() { let v: Vec = []; if v is_a Vec<str> { println(\"x\") }; if v is_a Dgo { println(\"y\") } }", 6, "unknown_type", "there is no type `Dgo` here"),
    ]
    path = os.path.join(td, "is_a.rama")
    b = s1_bin
    with open(path, "w") as f: f.write(good)
    for o in ("-O0", "-O2"):
        r = run([b, "run", o, "--allow-unformatted", path], cwd=RAMA_DIR)
        assert r.stdout == want, f"{b} {o}: {r.stdout}{r.stderr}"
    for code, line, err, msg in bad:
        with open(path, "w") as f: f.write(f"{head}{code}\n")
        r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
        out = r.stdout + r.stderr
        assert r.returncode != 0 and f":{line}: error[{err}]: " in out and msg in out, f"{b}: {code}\n{out}"
    # In a total function it is the constant that the program uses
    total = "total fn f(x: i64) -> bool { return x is_a i64 }\ntotal fn g(x: i64) -> i64 { if x is_a bool { return 1 } else { return 2 } }\n"
    for code, holds in (("Eq(f(1), true)", True), ("Eq(f(1), false)", False), ("Eq(g(1), 2)", True), ("Eq(g(1), 1)", False)):
        with open(path, "w") as f: f.write(f"{total}proof p() : {code} {{ refl }}\n")
        r = run([b, "prove", path], cwd=RAMA_DIR)
        assert (r.returncode == 0) == holds, f"{b}: {code}\n{r.stdout}{r.stderr}"
    # `--incremental` notices a new `impl`, although no function changed
    inc = os.path.join(td, "is_a_inc.rama"); out_bin = os.path.join(td, "is_a_inc")
    for extra, text in (("", "no\n"), ("impl Show for Dog { fn show(self) -> str = \"dog\" }\n", "yes\n")):
        with open(inc, "w") as f:
            f.write("proto Show { fn show(self) -> str }\nstruct Dog { age: i64 }\n" + extra + "fn main() {\n    let d = Dog { age: 1 }\n    println(if d is_a Show { \"yes\" } else { \"no\" })\n}\n")
        r = run([b, "build", "--allow-unformatted", "--incremental", inc, "-o", out_bin], cwd=RAMA_DIR)
        assert r.returncode == 0, r.stdout + r.stderr
        assert run([out_bin], cwd=RAMA_DIR).stdout == text, f"{b}: stale is_a"
    ok(f"is_a, is_not_a, and bounds such as T: Show, with {len(bad)} mistakes")


def run_short_field_tests(s1_bin, td):
    """`Point { x, y }`, and `rama fmt`, which shortens `x: x`."""
    want = """struct Point { x: i64, y: i64 }

struct Box3 {
    x: i64,
    y: i64,
    z: i64
}

struct Odd { str: str, ptr: i64 }

fn lift(p: Point) -> Box3 {
    let (x, y) = (p.x, p.y)
    return Box3 {
        x, // the left side
        y,
        z: 5
    }
}

fn main() {
    let x = 7
    let y = 2
    let b = lift(Point { x, y })
    if x == 7 { println(f"{b.x}{b.y}{b.z} {Point { x, y: 3 }.y}") }
    println("Point { x: x }") // Point { x: x }
    println(Odd { str: "s", ptr: 0 }.str)
}
"""
    long = want.replace("        x, // the", "        x: x, // the").replace("        y,\n        z: 5", "        y: y,\n        z: 5").replace("{ x, y })", "{x:x, y: y })")
    path = os.path.join(td, "short_fields.rama")
    b = s1_bin
    with open(path, "w") as f: f.write(long)
    r = run([b, "fmt", path], cwd=RAMA_DIR)
    got = open(path).read()
    assert got.replace("Point {x, y }", "Point { x, y }") == want, f"{r.stderr}\n{got}"
    r = run([b, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    assert r.stdout == "725 3\nPoint { x: x }\ns\n", r.stdout + r.stderr
    ok("Point { x, y }: fields with the name of a variable, and the formatter shortens them")


def run_unused_variable_tests(s1_bin, td):
    """Unused names are warnings, `_name` is silent, and the program is still built."""
    path = os.path.join(td, "unused.rama")
    with open(path, "w") as f: f.write("""struct P { a: i64 }

enum E { One(i64), Two }

impl P { fn get(self, k: i64) -> i64 { return self.a } }

fn add(a: i64, b: i64, _c: i64) -> i64 { return a }

@gpu fn scale(x: Vec<f32>, n: i32) { x[0] = 2.0 }

fn main() {
    let x = 1
    let _y = 2
    mut z = 3
    z = 4
    z += 1
    let (p, q) = (1, 2)
    for i in 0..2 { print("") }
    for _ in 0..2 { let x = p }
    let w = P { a: 1 }
    w.a = 3
    println(f"{[1, 2].map(|k| 3).len()} {add(1, 2, 3)}")
    match One(3) { One(n) => println("one"), Two => println("two") }
}
""")
    r = run([s1_bin, "run", "--allow-unformatted", path], cwd=RAMA_DIR)
    got = re.findall(r"unused\.rama:(\d+): warning\[unused_variable\]: '(\w+)' is never used", r.stderr)
    want = [("5", "k"), ("7", "b"), ("9", "n"), ("12", "x"), ("14", "z"), ("17", "q"), ("18", "i"), ("19", "x"), ("22", "k"), ("23", "n")]
    assert r.returncode == 0 and r.stdout == "2 1\none\n" and got == want, f"unused: {r.stdout} {r.stderr}"
    r = run([s1_bin, "check", "stage1/compiler.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "warning" not in r.stderr, r.stderr
    ok("unused variables, parameters, loop variables, and pattern names are warnings unless they start with `_`")


def run_rv64(path):
    """Runs a static RV64IM program and returns its exit code. Only what the compilers emit is supported."""
    img = open(path, "rb").read()
    mem, M = {}, (1 << 64) - 1
    entry, phoff = struct.unpack_from("<QQ", img, 24)
    for i in range(struct.unpack_from("<H", img, 56)[0]):
        kind, _, off, va, _, fsz = struct.unpack_from("<IIQQQQ", img, phoff + i * 56)
        if kind == 1:
            for k in range(fsz): mem[va + k] = img[off + k]
    sx = lambda v, n: (v & ((1 << n) - 1)) - ((v & (1 << (n - 1))) << 1)
    x, pc = [0] * 32, entry
    x[2] = 0x7FFF0000
    for _ in range(2_000_000):
        w = sum(mem[pc + k] << (8 * k) for k in range(4))
        op, rd, f3, r1, r2, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
        a, b, imm, nxt, r = x[r1], x[r2], sx(w >> 20, 12), pc + 4, None
        if op in (0x13, 0x33, 0x1B, 0x3B):
            alt = f7 & 0x20
            if op in (0x13, 0x1B):
                b = (w >> 20 & 63) if f3 in (1, 5) else imm
                alt = alt if f3 == 5 else 0
            sa, sb = sx(a, 64), sx(b, 64)
            if op == 0x33 and f7 == 1:
                q = (abs(sa) // abs(sb) * (1 if (sa < 0) == (sb < 0) else -1)) if sb else -1
                r = {0: sa * sb, 4: q, 6: sa - q * sb if sb else sa}[f3]
            else:
                r = [sa - sb if alt else sa + sb, a << (b & 63), sa < sb, (a & M) < (b & M), a ^ b,
                     sa >> (b & 63) if alt else (a & M) >> (b & 63), a | b, a & b][f3]
            if op in (0x1B, 0x3B): r = sx(r, 32)
        elif op == 0x37: r = sx(w & 0xFFFFF000, 32)
        elif op == 0x17: r = pc + sx(w & 0xFFFFF000, 32)
        elif op == 0x6F:
            r = nxt
            nxt = pc + sx((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21)
        elif op == 0x67: r, nxt = nxt, (a + imm) & M & ~1
        elif op == 0x63:
            t = [a == b, a != b, 0, 0, sx(a, 64) < sx(b, 64), sx(a, 64) >= sx(b, 64), a < b, a >= b][f3]
            if t: nxt = pc + sx((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13)
        elif op == 0x03: r = sx(sum(mem.get((a + imm + k) & M, 0) << (8 * k) for k in range(8)), 64); assert f3 == 3
        elif op == 0x23:
            assert f3 == 3
            at = a + sx(f7 << 5 | rd, 12)
            for k in range(8): mem[(at + k) & M] = b >> (8 * k) & 255
        elif w == 0x73: assert x[17] in (93, 94); return x[10] & 255
        elif w == 0x00100073: return x[10] & 255
        else: raise AssertionError(f"unknown instruction {w:08x} at {pc:x}")
        if r is not None and rd: x[rd] = r & M
        pc = nxt
    raise AssertionError("did not finish")


def run_riscv_execution_tests(s1_bin, td):
    """Runs compiled RISC-V programs and compares them with the x86-64 result."""
    linux = {
        "scope": "fn main() -> i64 {\n    let x = 1\n    if x > 0 {\n        let x = 5\n        if x == 9 { return 9 }\n    }\n    return x\n}\n",
        "shift": "fn half(a: i64) -> i64 { return a >> 1 }\n\nfn main() -> i64 { return if half(-8) > 0 { 6 } else { 7 } }\n",
        "calls": ("fn one(a: i64) -> i64 { return if a > 5 { a - 5 } else { a + 1 } }\n\nfn main() -> i64 {\n    mut s = 0\n"
                  + "".join(f"    s = one(s)\n" for _ in range(60)) + "    return s\n}\n"),
    }
    bare = {
        "large": "fn main() -> i64 {\n    let a = 2147483647\n    return a / 1000000000 + 4\n}\n",
        "minus": "fn main() -> i64 {\n    let a = 100000\n    return a / 50000 - 1\n}\n",
    }
    many = "".join(f"fn f{i}(a: i64) -> i64 {{\n    mut s = a\n" + "    s = one(s)\n" * 30 + "    return s\n}\n\n" for i in range(40))
    linux["many"] = ("fn one(a: i64) -> i64 { return if a > 5 { a - 5 } else { a + 1 } }\n\n" + many + "fn main() -> i64 {\n    mut s = 0\n"
                     + "".join(f"    s = f{i}(s)\n" for i in range(40)) + "    return s\n}\n")
    label, comp = "s1", s1_bin
    for target, cases in (("riscv64-linux", linux), ("riscv64-embedded", bare)):
        for name, src in cases.items():
            path, out = os.path.join(td, f"rv_{name}.rama"), os.path.join(td, f"rv_{name}_{label}")
            with open(path, "w") as f: f.write(src)
            r = run([comp, "build", "--allow-unformatted", "--target", target, path, "-o", out], cwd=RAMA_DIR)
            assert r.returncode == 0, f"{target} {label} {name}: {r.stdout} {r.stderr}"
            got = run_rv64(out)
            want = run([comp, "run", "--allow-unformatted", path], cwd=RAMA_DIR).returncode
            assert got == want, f"{target} {label} {name}: {got}, expected {want}"
    ok("RISC-V programs run correctly: scopes, shifts, more than 1,024 calls, large constants")


def run_c_border_tests(s1_bin, td):
    """Small numbers from C, the stack of a task next to C, and a pipe whose bytes come in parts."""
    def build(name, text, level):
        path = os.path.join(td, name)
        with open(path + ".rama", "w") as f: f.write(text)
        r = run([s1_bin, "build", level, "--allow-unformatted", path + ".rama", "-o", path], cwd=RAMA_DIR, env=dict(os.environ, RAMA_HOME=RAMA_DIR))
        assert r.returncode == 0, r.stderr
        return path
    for level in ("-O0", "-O2"):
        r = run([build("small", 'extern "libc.so.6" {\n    fn abs(x: i64) -> i32\n    fn labs(x: i64) -> u32\n    fn llabs(x: i64) -> u16\n    fn imaxabs(x: i64) -> i16\n    fn atoi(s: str) -> i8\n    fn atol(s: str) -> u8\n    fn atoll(s: str) -> bool\n    fn close(x: i32) -> i32\n}\n\ntrusted fn main() {\n    println(f"{abs(1 << 31)} {labs(-(1 << 40) - 7)} {llabs(70000)} {imaxabs(65535)} {atoi("255")} {atol("513")} {atoll("256")} {close(99)}")\n}\n', level)])
        assert r.stdout == "-2147483648 7 4464 -1 -1 1 false -1\n", r.stdout
        r = run([build("deep", 'use std/sync\n\nextern "libm.so.6" { fn cbrt(x: f64) -> f64 }\n\ntrusted fn down(n: i64) -> i64 = if n == 0 { to_i64(cbrt(27.0)) } else { down(n - 1) + n % 2 }\n\nfn main() { println(f"{Task.spawn(down, 60000).join()}") }\n', level)])
        assert r.stdout == "30003\n", r.stdout + r.stderr
    p = subprocess.Popen([build("parts", 'fn main() {\n    let text = read_file("/dev/stdin") else { println("bad"); return }\n    println(f"{text.len()}")\n}\n', "-O2")], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    p.stdin.write(b"abc"); p.stdin.flush(); time.sleep(0.2)
    assert p.communicate(b"x" * 300000, timeout=20)[0] == b"300003\n"
    ok("C results of 8, 16, and 32 bits keep their sign, tasks next to C have a deep stack, and a pipe is read to its end")

def run_freebsd_tests(s1_bin, td):
    """`--target x86_64-freebsd`. With `RAMA_TEST_FREEBSD="ssh user@host"`, the programs also run there and must do what they do here."""
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    build = lambda path, out, *more: run([s1_bin, "build", "-O2", "--allow-unformatted", *more, path, "-o", out], cwd=RAMA_DIR, env=env)
    folder = os.path.join(td, "freebsd")
    os.makedirs(folder)
    names = ["compiler"] + sorted(n[:-5] for n in os.listdir(os.path.join(RAMA_DIR, "tests")) if n.startswith("test_") and n.endswith(".rama"))
    here, n_refused = {}, 0
    for name in names:
        path = os.path.join(RAMA_DIR, "stage1" if name == "compiler" else "tests", name + ".rama")
        if "fn main(" not in open(path).read() or name == "test_gpu_homoiconic": continue
        r = build(path, os.path.join(folder, name), "--target", "x86_64-freebsd")
        assert r.returncode == 0, name + r.stderr
        with open(os.path.join(folder, name), "rb") as f: assert f.read(8)[4:] == b"\2\1\1\x09", f"{name} is no program for FreeBSD"
        if name != "compiler":
            assert build(path, os.path.join(td, "here")).returncode == 0
            here[name] = run([os.path.join(td, "here")], cwd=RAMA_DIR, timeout=60)
    for more, want in ((["run", "--target", "x86_64-freebsd"], "works with `rama build`"), (["build", "--static", "--target", "x86_64-freebsd"], "(`--static`)")):
        out = ["-o", os.path.join(td, "no")] if more[0] == "build" else []
        r = run([s1_bin, more[0], *more[1:], "tests/test_sql_tx.rama", *out], cwd=RAMA_DIR, env=env)
        assert r.returncode != 0 and want in r.stderr, r.stderr
    machine = os.environ.get("RAMA_TEST_FREEBSD", "").split()
    if machine:
        there = lambda command, data=None: subprocess.run([*machine, command], input=data, stdin=None if data else subprocess.DEVNULL, capture_output=True, timeout=900)
        for path in run(["git", "ls-files", "-co", "--exclude-standard", "spec", "std", "stage1", "ext", "apps", "tests", "project.rama"], cwd=RAMA_DIR).stdout.split():
            if not path.endswith(".rama"): continue
            os.makedirs(os.path.join(folder, "src", os.path.dirname(path)), exist_ok=True)
            shutil.copy(os.path.join(RAMA_DIR, path), os.path.join(folder, "src", path))
        r = there("rm -rf rama-test && mkdir rama-test && tar xzf - -C rama-test", subprocess.run(["tar", "czf", "-", "--exclude=sys_*", "-C", folder, "."], capture_output=True).stdout)
        assert r.returncode == 0, r.stderr
        r = there("cd rama-test/src && RAMA_HOME=$PWD ../compiler build -O2 stage1/compiler.rama -o ../again 2>/dev/null; cmp ../compiler ../again")
        assert r.returncode == 0, f"the compiler that FreeBSD builds is another: {r.stdout}"
        norm = lambda s: re.sub(r"\d+\.?\d* ?(ns|us|ms|s|MB|KB|µs)\b", "T", s)
        for name, want in here.items():
            r = there(f"cd rama-test/src && timeout 60 ../{name} 2>&1")
            assert r.returncode == want.returncode and norm(r.stdout.decode()) == norm(want.stdout + want.stderr), f"{name}: {r.returncode} {r.stdout.decode()[-600:]}"
        there("rm -rf rama-test")
    ok(f"FreeBSD: the compiler and {len(here)} programs build" + (", run there as on Linux, and the compiler builds itself there, byte for byte" if machine else " (not run: no RAMA_TEST_FREEBSD)"))

def run_bits_and_line_ends_tests(s1_bin, td):
    """`~x`, and files that Git for Windows gave other line ends."""
    path, env = os.path.join(td, "bits.rama"), dict(os.environ, RAMA_HOME=RAMA_DIR)
    text = ('const LOW = ~7\n\nstruct P { bits: i64 }\n\nfn clear(x: i64) -> i64 = x & ~7\n\nfn flip(x: u8) -> i64 = ~x\n\n'
            'fn main() {\n    let p = P { bits: 6 }\n    println(f"{~7} {clear(21844)} {flip(5)} {LOW} {~p.bits} {~(1 | 4)} {~clear(9) + 1} {~~3} {-~3} {~-3}")\n'
            '    let raw = """\n        one\n        two\n        """\n    println(f"{raw.len()}")\n}\n')
    for end in ("\n", "\r\n"):
        with open(path, "w", newline="") as f: f.write(text.replace("\n", end))
        for level in ("-O0", "-O2"):
            r = run([s1_bin, "run", level, path], cwd=RAMA_DIR, env=env)
            assert r.stdout == "-8 21840 -6 -8 -7 -6 -8 3 4 2\n7\n", r.stdout + r.stderr
        r = run([s1_bin, "fmt", "--check", path], cwd=RAMA_DIR, env=env)
        assert r.returncode == 0, r.stderr
        assert run([s1_bin, "fmt", path], cwd=RAMA_DIR, env=env).returncode == 0 and open(path, newline="").read() == text.replace("\n", end)
    with open(path, "w", newline="") as f: f.write("fn main() {\r\n  println(\"a\")\r\n}\r\n")
    assert run([s1_bin, "fmt", "--check", path], cwd=RAMA_DIR, env=env).returncode == 1
    ok("~x flips all bits, and lines may end with CRLF")

WINDOWS_SYSTEM = r"""use std/sys
use std/sync

trusted fn open_one(_n: i64) -> i64 { let s = os_socket(true); return if s < 0 { s } else { os_close(s) } }

fn text(path: str) -> str { let t = read_file(path); return if t is_a FileError { t.message() } else { t.to_str() } }

trusted fn main() {
    let first: Vec<Task<i64>> = []
    for _ in 0..4 { first.push(Task.spawn(open_one, 0)) }
    for t in first { println(f"socket {t.join()}") }
    os_make_folder("sys_sub", 493)
    os_make_folder("sys_sub/inner", 493)
    write_file("sys_sub/f.txt", "linked".to_bytes()) else { }
    write_file("sys_sub/inner/g.txt", "deep".to_bytes()) else { }
    println(f"link {os_make_link("sys_sub/f.txt", "sys_l1")} {os_make_link("inner", "sys_sub/l2")} {text("sys_l1")} {text("sys_sub/l2/g.txt")}")
    write_file("sys_old", "old".to_bytes()) else { }
    write_file("sys_new", "new".to_bytes()) else { }
    let (old, b) = (os_open("sys_old", OS_READ, 0), #alloc(64))
    println(f"rename {os_rename("sys_new", "sys_old")} {text("sys_old")} {file_exists("sys_new")} {os_read(old, b, 3)} {#load8(b, 0)} {os_close(old)}")
    let log = os_open("sys_log", OS_WRITE | OS_APPEND | OS_CREATE, 438)
    println(f"lock {os_lock(log, false)} {os_close(log)}")
    let folder = os_open("sys_sub", OS_READ, 0)
    println(f"folder {os_read(folder, b, 8)} {os_close(folder)}")
    mut far = "sys_sub"
    let folders = [far]
    for _ in 0..5 {
        far = f"{far}/a_rather_long_name_for_a_folder_as_build_tools_like_to_make_them"
        folders.push(far)
        os_make_folder(far, 493)
    }
    let at = f"{far}/x.txt"
    write_file(at, "far away".to_bytes()) else { }
    println(f"far {at.len()} {text(at)} {os_remove(at)}")
    for i in 0..5 { os_remove_folder(folders[5 - i]) }
    println(f"{file_exists(folders[1])}")
    let (pair, watcher) = (os_socket_pair(b), os_watcher())
    let (one, two) = (#load32(b, 0), #load32(b, 4))
    #store64(b, 8, 0)
    #store64(b, 16, 50000)
    println(f"time {pair} {os_socket_set(one, OS_READ_TIME, b + 8, 16)} {os_read(one, b, 8)}")
    os_watch(watcher, OS_WATCH_ADD, one, OS_CAN_READ, b)
    os_write(two, "hello", 5)
    println(f"event {os_watch_wait(watcher, b, 1, 1000)} {os_event_kind(b, 0)} {os_read(one, b, 8)}")
    println(f"end {os_close(two)} {os_close(one)} {os_close(watcher)}")
    for name in ["sys_sub/l2", "sys_l1"] { os_remove(name) }
    os_remove_folder("sys_sub/l2") // a link to a folder is one itself in Windows
}
"""

# Programs for Windows alone, and what they print there
WINDOWS_ONLY = {"scripts": (r"""use std/process as process
use std/sys

extern "ws2_32.dll" { fn shutdown(socket: i64, how: i64) -> i32 }

trusted fn main() {
    write_file("some.cmd", "@echo got %1 %2\r\n".to_bytes()) else { }
    let me = process.find("scripts")
    let script = f"{me[..me.len() - "scripts.exe".len()]}some.cmd"
    println(process.run(script, ["a b", "c-d!"], 1000).printed.to_str().trim())
    for bad in ["x\"&echo INJECTED&\"", "%PATH%", "a&b"] { println(f"{process.run(script, [bad], 1000).code} {process.run(f"{script}. ", [bad], 1000).code}") }
    let shell = f"{env_get("SystemRoot")}/System32/cmd.exe"
    for code in ["0", "3", "256", "65536", "-1", "-1073741819"] { println(f"{code}: {process.run(shell, ["/c", f"exit {code}"], 1000).code}") }
    println(f"{exec_status(shell, "/c", "echo hi", "")} {exec_capture(shell, "/c", "echo %SystemRoot%", "").trim().len() > 5}")
    let (b, watcher) = (#alloc(64), os_watcher())
    os_socket_pair(b)
    let (one, two) = (#load32(b, 0), #load32(b, 4))
    os_watch(watcher, OS_WATCH_ADD, one, OS_CAN_READ, b)
    os_write(two, "hello", 5)
    shutdown(two & 0x3fffffff, 1)
    for _ in 0..2 { println(f"{os_watch_wait(watcher, b, 1, 1000)} {os_event_kind(b, 0) == OS_CAN_READ} {os_read(one, b, 8)}") }
}
""", 'got "a b" "c-d!"\n127 127\n127 127\n127 127\n0: 0\n3: 3\n256: 255\n65536: 255\n-1: 255\n-1073741819: 139\n0 true\n1 true 5\n1 true 0\n')}

def run_windows_tests(s1_bin, td):
    """`--target x86_64-windows`. The programs also run and must do what they do here, in Wine with `RAMA_TEST_WINE=FOLDER` (for its files),
    or on a real machine with `RAMA_TEST_WINDOWS="ssh user@host"`."""
    from fuzz_floats import Maker as Floats
    from fuzz_safety import Maker as Safe
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    build = lambda path, out, *more: run([s1_bin, "build", *(more or ["-O2"]), "--allow-unformatted", path, "-o", out], cwd=RAMA_DIR, env=env)
    folder = os.path.join(td, "windows")
    os.makedirs(folder)
    ways = {
        "words": "use std/process as process\nuse std/sys\n\nfn deep(n: i64) -> i64 = if n == -1 { 0 } else { deep(n + 1) + 1 }\n\ntrusted fn touch() -> i64 = #load64(16, 0)\n\n"
                 "fn main(args: Vec<str>) {\n    let first = if args.is_empty() { \"\" } else { args[0] }\n"
                 "    if first == \"deep\" { println(f\"{deep(0)}\") }\n    if first == \"zero\" { println(f\"{7 / (args.len() - 1)}\") }\n    if first == \"touch\" { println(f\"{touch()}\") }\n"
                 "    if first == \"say\" { for a in args { println(f\"<{a}>\") } }\n    if first == \"end\" { exit_proc(7) }\n    if first != \"\" { return }\n"
                 "    let me = process.find(\"words\")\n    for a in [\"deep\", \"zero\", \"touch\", \"end\", \"fine\"] { println(f\"{a} {process.run(me, [a], 1000).code}\") }\n"
                 "    println(process.run(me, [\"say\", \"a b\", \"\", \"q\\\"uo\\\\te\\\\\", \"ü€\", \"\\\\\\\\\", \"x\\\\\\\"y\", \"*\"], 1000).printed.to_str())\n"
                 "    println(f\"{process.run(\"no such program\", [], 10).code}\")\n}\n",
        "files": "use std/sys\n\nfn main() {\n    let path = \"grüße 1.tmp\"\n    write_file(path, \"one\\ntwo ü\".to_bytes()) else { println(\"no\"); return }\n"
                 "    let back = read_file(path) else { println(\"no\"); return }\n    println(back.to_str())\n"
                 "    let names = list_dir(\".\") else { println(\"no\"); return }\n    println(f\"{names.contains_name(path)}\")\n    remove_file(path)\n"
                 "    for p in [path, \"nowhere/x\"] { let gone = read_file(p); println(if gone is_a FileError { gone.message() } else { \"still there\" }) }\n"
                 "    println(f\"{sys_tcp_connect(127, 0, 0, 1, 1, 2)}\")\n}\n\nimpl Vec<str> {\n    fn contains_name(self, name: str) -> bool {\n        for n in self { if n == name { return true } }\n        return false\n    }\n}\n",
        "calls": 'use std/sync\n\nextern "libm.so.6" {\n    fn hypot(x: f64, y: f64) -> f64\n    fn ldexp(x: f64, n: i32) -> f64\n    fn frexp(x: f64, n: ptr) -> f64\n}\n\nextern "libc.so.6" {\n    fn abs(n: i32) -> i32\n'
                 '    fn strtoul(s: str, end: ptr, base: i32) -> u32\n    fn memcmp(a: str, b: str, n: i64) -> i32\n    fn strtod(s: str, end: ptr) -> f64\n}\n\n'
                 'trusted fn down(n: i64) -> i64 = if n == 0 { to_i64(hypot(3.0, 4.0)) } else { down(n - 1) + n % 2 }\n\n'
                 'trusted fn main() {\n    let n = alloc(8)\n    store64(n, 0, 0)\n    println(f"{hypot(3.0, 4.0)} {ldexp(0.75, 5)} {frexp(40.0, n)} {load32(n, 0)} {abs(-5)} {memcmp("a", "b", 1) < 0}")\n'
                 '    println(f"{strtoul("4000000000", 0, 10)} {strtod("2.5", 0)} {Task.spawn(down, 60000).join()}")\n}\n',
    }
    ways["system"] = WINDOWS_SYSTEM
    programs = {name: (text, ["-O2"]) for name, text in [*ways.items(), *((n, t) for n, (t, _want) in WINDOWS_ONLY.items())]}
    for n in range(24):
        programs[f"safe{n}"] = (Safe(n).program(n % 4 == 3), [f"-O{n % 2 * 2}"])
        programs[f"floats{n}"] = (Floats(n, n % 3 == 0).program(), [f"-O{n % 2 * 2}"])
    paths = {"compiler": (os.path.join(RAMA_DIR, "stage1/compiler.rama"), ["-O2"])}
    for name in sorted(os.listdir(os.path.join(RAMA_DIR, "tests"))):
        path = os.path.join(RAMA_DIR, "tests", name)
        # `test_intrinsics` calls Linux itself, and the SQL test needs SQLite
        if name.startswith("test_") and name.endswith(".rama") and "fn main(" in open(path).read() and name not in ("test_gpu_homoiconic.rama", "test_intrinsics.rama", "test_sql_tx.rama", "test_polyglot_dsl.rama"): paths[name[:-5]] = (path, ["-O2"])
    for name, (text, level) in programs.items():
        paths[name] = (os.path.join(folder, name + ".rama"), level)
        with open(paths[name][0], "w") as f: f.write(text)
    here = {}
    for name, (path, level) in paths.items():
        if name != "compiler" and name not in WINDOWS_ONLY:
            r = build(path, os.path.join(folder, name), *level)
            if r.returncode != 0:
                assert name.startswith("safe"), f"{name}: {r.stderr}" # the compiler finds some mistakes of random programs
                continue
            here[name] = run([os.path.join(folder, name)], cwd=folder, timeout=60, env=dict(env, PATH=folder))
        r = build(path, os.path.join(folder, name + ".exe"), *level, "--target", "x86_64-windows")
        assert r.returncode == 0, name + r.stderr
        with open(os.path.join(folder, name + ".exe"), "rb") as f: data = f.read(1024)
        assert data[:2] == b"MZ" and data[64:70] == b"PE\0\0\x64\x86", f"{name} is no program for Windows"
    with open(os.path.join(td, "hi.rama"), "w") as f: f.write('fn main() {\n    println("Hello, world!")\n}\n')
    assert build(os.path.join(td, "hi.rama"), os.path.join(td, "hi.exe"), "-O2", "--target", "windows").returncode == 0
    size = os.path.getsize(os.path.join(td, "hi.exe"))
    assert size <= 5632, size
    for more, want in ((["run", "--target", "windows"], "works with `rama build`"), (["build", "--static", "--target", "windows"], "(`--static`)")):
        out = ["-o", os.path.join(td, "no")] if more[0] == "build" else []
        r = run([s1_bin, more[0], *more[1:], "tests/test_sql_tx.rama", *out], cwd=RAMA_DIR, env=env)
        assert r.returncode != 0 and want in r.stderr, r.stderr

    machine, prefix = os.environ.get("RAMA_TEST_WINDOWS", "").split(), os.environ.get("RAMA_TEST_WINE", "")
    if not machine and not prefix:
        ok(f"Windows: the compiler and {len(here)} programs build; Hello world has {size:,} bytes (not run: no RAMA_TEST_WINE or RAMA_TEST_WINDOWS)")
        return
    for path in run(["git", "ls-files", "-co", "--exclude-standard", "spec", "std", "stage1", "ext", "apps", "tests", "project.rama"], cwd=RAMA_DIR).stdout.split():
        if not path.endswith(".rama") or not os.path.isfile(os.path.join(RAMA_DIR, path)): continue
        os.makedirs(os.path.join(folder, "src", os.path.dirname(path)), exist_ok=True)
        shutil.copy(os.path.join(RAMA_DIR, path), os.path.join(folder, "src", path))
    if machine:
        command = lambda text: subprocess.run([*machine, text], stdin=subprocess.DEVNULL, capture_output=True, timeout=900)
        command("rmdir /s /q rama-test 2>nul & mkdir rama-test")
        r = subprocess.run([*machine, "tar xzf - -C rama-test"], input=subprocess.run(["tar", "czf", "-", "--exclude=sys_*", "-C", folder, "."], capture_output=True).stdout, capture_output=True, timeout=900)
        assert r.returncode == 0, r.stderr
        there = lambda name, args="", at=".": command(f"set PATH=%CD%\\rama-test;%PATH%&& set RAMA_HOME=%CD%\\rama-test\\src&& cd rama-test/{at} && {name}.exe {args}")
    else:
        wine = dict(os.environ, WINEPREFIX=prefix, WINEDEBUG="-all", DISPLAY="", WAYLAND_DISPLAY="", WINEDLLOVERRIDES="mscoree,mshtml,winedbg.exe=", WINEPATH=f"Z:{folder}".replace("/", "\\"), RAMA_HOME=f"Z:{folder}/src")
        there = lambda name, args="", at=".": subprocess.run(["wine", os.path.join(folder, name + ".exe"), *args.split()], cwd=os.path.join(folder, at), env=wine, stdin=subprocess.DEVNULL, capture_output=True, timeout=300)
    r = there("compiler", "build -O2 stage1/compiler.rama -o ../again.exe", "src")
    assert r.returncode == 0, r.stderr.decode()[-900:]
    again = command("cd rama-test && fc /b compiler.exe again.exe >nul").returncode == 0 if machine else open(os.path.join(folder, "compiler.exe"), "rb").read() == open(os.path.join(folder, "again.exe"), "rb").read()
    assert again, "the compiler that Windows builds is another"
    norm = lambda s: re.sub(r"\d+\.?\d* ?(ns|us|ms|s|MB|KB|µs)\b", "T", s)
    numbers = lambda s: [l if not l.lstrip("-").isdigit() or (int(l) >> 52) & 2047 != 2047 or not int(l) & ((1 << 52) - 1) else "nan" for l in s.split()]
    for name, want in here.items():
        r = there(name)
        code = want.returncode if want.returncode >= 0 else 128 - want.returncode
        got = norm(r.stdout.decode())
        # Wine gives another number to calls that go too deep, and does not replace an open file
        if not machine: got = got.replace("deep 1\n", "deep 139\n").replace("rename -13 old true", "rename 0 new false")
        assert numbers(got) == numbers(norm(want.stdout)) and (r.returncode == code or code in (136, 139)), f"{name}: {r.returncode} {code}\n{got[-600:]}\n--- here:\n{want.stdout[-600:]}\n{r.stderr.decode()[-300:]}"
    for name, (_text, want) in WINDOWS_ONLY.items():
        r = there(name)
        assert r.stdout.decode().replace("\r", "") == want, r.stdout.decode() + r.stderr.decode()
    with open(os.path.join(folder, "some_test.rama"), "w") as f:
        f.write('fn twice(n: i64) -> i64 = n * 2\n\ntest "fine" { assert_eq(twice(4), 8) }\n\ntest "wrong" { assert_eq(twice(4), 9) }\n\ntest "index" {\n    let v = [1, 2]\n    println("in the test")\n    assert(v[twice(1)] == 0)\n}\n\n'
                'fuzz "small" (a: i64, b: i64) { assert(a < 1000 || b < 77) }\n\nfuzz "always" (a: i64) { assert(twice(a) % 2 == 0) }\n\ntest "last" { assert(true) }\n')
    if machine: subprocess.run([*machine, "tar xzf - -C rama-test"], input=subprocess.run(["tar", "czf", "-", "-C", folder, "some_test.rama"], capture_output=True).stdout, capture_output=True, timeout=60)
    want = run([s1_bin, "test", "some_test.rama"], cwd=folder, env=env)
    r = there("compiler", "test some_test.rama")
    assert (r.returncode, norm(r.stdout.decode())) == (want.returncode, norm(want.stdout)) and "3 passed, 3 failed" in want.stdout, r.stdout.decode() + r.stderr.decode()
    if not machine:
        with open(os.path.join(td, "rama-wine"), "w") as f: f.write(f'#!/bin/sh\nexec wine "{folder}/compiler.exe" "$@"\n')
        os.chmod(os.path.join(td, "rama-wine"), 0o755)
        r = run([sys.executable, "-B", "-I", os.path.join(RAMA_DIR, "tests/lsp_questions.py"), os.path.join(td, "rama-wine")], env={**wine, "RAMA_TEST_WINE": prefix}, timeout=300)
        assert r.returncode == 0, r.stderr[-1500:]
    ok(f"Windows: the compiler and {len(here)} programs run {'there' if machine else 'in Wine'} as on Linux, the compiler builds itself there, byte for byte, and Hello world has {size:,} bytes")

def run_wasm_tests(s1_bin, td):
    """Programs must do the same on WebAssembly as on x86-64, and a web service must work as a Cloudflare Worker."""
    if not shutil.which("node"):
        print("  [SKIP] WebAssembly (no Node here)")
        return
    from fuzz_safety import Maker
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)
    build = lambda path, out, *more: run([s1_bin, "build", "--allow-unformatted", *more, path, "-o", out], cwd=RAMA_DIR, env=env)
    ways = {
        "files": "fn main() {\n    let path = \"wasm_test.tmp\"\n    write_file(path, \"one\\ntwo ü\".to_bytes()) else { println(\"no\"); return }\n"
                 "    let back = read_file(path) else { println(\"no\"); return }\n    println(back.to_str())\n    remove_file(path)\n"
                 "    let gone = read_file(path)\n    println(if gone is_a FileError { gone.message() } else { \"still there\" })\n}\n",
        "tasks": "use std/sync\nfn twice(n: i64) -> i64 = n * 2\nfn fill(c: Channel<i64>) { for i in 0..1000 { c.send(i) }; c.close() }\nfn main() {\n"
                 "    let all: Vec<Task<i64>> = []\n    for i in 0..5 { all.push(Task.spawn(twice, i)) }\n    mut sum = 0\n    for t in all { sum += t.join() }\n"
                 "    let c = Channel<i64>.new(4)\n    let filler = Task.spawn(fill, c)\n    loop { let n = c.recv(); if n is_a Closed { break } else { sum += n } }\n    filler.join()\n    println(f\"{sum}\")\n}\n",
        "numbers": "fn main() {\n    let (a, b) = (1.0e300, 0.1)\n    println(f\"{a * a} {b + 0.2} {(-7) / 2} {-7 % 3} {1 << 63} {-8 >> 1} {sqrt(2.0)} {to_i64(-2.9)}\")\n    let none: Vec<i64> = []\n    println(f\"{none[3]}\")\n}\n",
        "groups": "fn main() {\n    mut (a, b) = (1, 2)\n    for i in 0..9 { let (x, y) = (a + b, a * i); a = y; b = x }\n    let (c, d) = (b, a)\n    let (a, b) = (d + 1, c)\n    println(f\"{a} {b} {c} {d}\")\n}\n",
    }
    names = []
    for name, text in [*ways.items(), *((f"random_{n}", Maker(n).program(n % 4 == 3)) for n in range(40))]:
        path = os.path.join(td, f"wasm_{name}.rama")
        with open(path, "w") as f: f.write(text)
        if build(path, path[:-5]).returncode == 0: names.append(path[:-5])
        else: assert name not in ways, f"{name} does not compile"
    for folder in sorted(os.path.basename(os.path.dirname(p)) for p in glob.glob(os.path.join(RAMA_DIR, "examples/verified/*/main.rama"))):
        out = os.path.join(td, f"wasm_{folder}")
        r = build(os.path.join(RAMA_DIR, "examples/verified", folder, "main.rama"), out)
        assert r.returncode == 0, r.stderr
        names.append(out)
    for out in names:
        source = out + ".rama" if os.path.isfile(out + ".rama") else os.path.join(RAMA_DIR, "examples/verified", os.path.basename(out)[5:], "main.rama")
        r = build(source, out + ".wasm", "--target", "wasm32")
        assert r.returncode == 0, f"{source}: {r.stdout} {r.stderr}"
    r = run(["node", "--no-warnings", os.path.join(RAMA_DIR, "tests/wasm_run.mjs"), *(n + ".wasm" for n in names)], cwd=td)
    lines = r.stdout.splitlines()
    assert len(lines) == len(names), r.stdout[-500:] + r.stderr[-2000:]
    for out, line in zip(names, lines):
        got = json.loads(line)
        want = subprocess.run([out], cwd=td, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
        text = got["text"].encode("latin1")
        same = got["code"] == want.returncode or want.returncode == -8 and "by zero" in got["trap"] or want.returncode == -11 and "call stack" in got["trap"]
        assert same and text == want.stdout, f"{out}: {got['code']} {got['trap']} {text[-300:]}, expected {want.returncode} {want.stdout[-300:]}"
    ok(f"{len(names)} programs do the same on WebAssembly as on x86-64, 40 of them random")

    app = os.path.join(td, "worker")
    r = build("tests/worker_app.rama", app, "--target", "worker")
    assert r.returncode == 0 and sorted(os.listdir(app)) == ["app.wasm", "index.js", "worker.js", "wrangler.toml"], r.stdout + r.stderr
    settings = os.path.join(app, "wrangler.toml")
    with open(settings) as f: text = f.read()
    assert 'name = "worker-app"' in text, text
    with open(settings, "w") as f: f.write("# mine\n")
    assert build("tests/worker_app.rama", app, "--target", "worker").returncode == 0
    with open(settings) as f: assert f.read() == "# mine\n", "the settings of a Worker were overwritten"
    assert build("apps/web/examples/huts_worker.rama", os.path.join(td, "huts"), "--target", "worker").returncode == 0
    probe = run(["node", "--experimental-wasm-jspi", "-e", "require('node:sqlite'); process.exit(typeof WebAssembly.Suspending == 'function' ? 0 : 1)"])
    if probe.returncode != 0:
        print("  [SKIP] Cloudflare Worker (this Node is too old)")
        return
    r = run(["node", "--no-warnings", "--experimental-wasm-jspi", os.path.join(RAMA_DIR, "tests/worker_host.mjs"), os.path.join(app, "app.wasm")])
    assert r.returncode == 0 and "worker ok" in r.stdout, r.stdout + r.stderr
    ok("a web service runs as a Cloudflare Worker: D1, KV, fetch, a stream, a failing request, 40 at once")


def run_unsupported_target_tests(s1_bin, td):
    """Every target must report code they cannot compile instead of writing a broken program."""
    cases = {
        "print": 'fn main() {\n    println("hi")\n}\n',
        "alloc": "trusted fn main() -> i64 {\n    return #load64(#alloc(8), 0)\n}\n",
        "float": "fn main() -> i64 {\n    let x = 1.5 + 2.0\n    return to_i64(x)\n}\n",
        "vec": "fn main() -> i64 {\n    let v = [1, 2, 3]\n    return v[1]\n}\n",
        "fcmp": "fn main() -> i64 {\n    return if -2.0 < -1.0 { 7 } else { 8 }\n}\n",
        "nested": "fn main() -> i64 {\n    { println(\"1\") }\n    return 6\n}\n",
    }
    kernels = {
        "if": "@gpu\nfn kernel(i: i64) -> i64 {\n    if i > 3 { return 1 }\n    return load(0, i)\n}\n",
        "vec": "@gpu\nfn kernel(a: Vec<i64>, i: i64) -> i64 {\n    return a[i] * 2\n}\n",
    }
    good = "fn add(a: i64, b: i64) -> i64 {\n    return if a > 0 { a + b } else { b }\n}\n\nfn main() -> i64 { return add(2, 3) }\n"
    label, comp = "s1", s1_bin
    for target in ("aarch64-linux", "riscv64-linux", "riscv64-embedded"):
        small = target == "riscv64-embedded"  # these compile only straight-line code in `main`
        loop = {"loop": "fn main() -> i64 {\n    mut s = 0\n    for i in 0..4 { s += i }\n    return s\n}\n"} if small else {}
        ok_src = "fn main() -> i64 {\n    let a = 20\n    return a % 7 + 1\n}\n" if small else good
        for name, src in [*cases.items(), *loop.items(), ("good", ok_src)]:
            path = os.path.join(td, f"tgt_{name}.rama")
            out = os.path.join(td, f"tgt_{name}_{label}_{target}")
            with open(path, "w") as f:
                f.write(src)
            r = run([comp, "build", "--allow-unformatted", "--target", target, path, "-o", out], cwd=RAMA_DIR)
            if name == "good":
                assert r.returncode == 0 and os.path.isfile(out), f"{target} {label} good: {r.stdout} {r.stderr}"
            else:
                assert r.returncode != 0 and f"not supported on {target} yet" in r.stdout + r.stderr, \
                    f"{target} {label} {name}: {r.returncode} {r.stdout} {r.stderr}"
                assert not os.path.exists(out), f"{target} {label} {name} still wrote a program"
    for name, src in kernels.items():
        path, out = os.path.join(td, f"tgt_k_{name}.rama"), os.path.join(td, f"tgt_k_{name}_{label}")
        with open(path, "w") as f: f.write(src)
        r = run([comp, "build", "--allow-unformatted", "--target", "ptx", path, "-o", out], cwd=RAMA_DIR)
        assert r.returncode != 0 and not os.path.exists(out), f"ptx {label} {name}: {r.returncode} {r.stdout} {r.stderr}"
    ok("ARM64, RISC-V, and PTX targets report unsupported code instead of writing a broken program")


def run_field_and_qualified_match_tests(s1_bin, td):
    """Test unknown struct field rejection and qualified Enum.Variant match checking."""
    # Positive: two enums share variant name `Shared` at different tags (0 vs 1)
    qual_ok = os.path.join(td, "qual_match_ok.rama")
    qual_ok_code = (
        "enum First { Shared, OnlyF }\n"
        "enum Second { Other, Shared }\n"
        "enum Boxed { Wrap(i64), Empty }\n"
        "struct Pt { x: i64 }\n"
        "fn Pt__val(p: Pt) -> i64 { return p.x }\n"
        "fn f_tag(x: First) -> i64 {\n"
        "    return match x {\n"
        "        First.Shared => 11\n"
        "        First.OnlyF => 12\n"
        "    }\n"
        "}\n"
        "fn f_or(x: First) -> i64 {\n"
        "    return match x {\n"
        "        First.Shared | First.OnlyF => 33\n"
        "    }\n"
        "}\n"
        "fn s_tag(y: Second) -> i64 {\n"
        "    return match y {\n"
        "        Second.Other => 21\n"
        "        Second.Shared => 22\n"
        "    }\n"
        "}\n"
        "fn unwrap_b(b: Boxed) -> i64 {\n"
        "    return match b {\n"
        "        Boxed.Wrap(v) => v\n"
        "        Boxed.Empty => 0\n"
        "    }\n"
        "}\n"
        "trusted fn main() -> i64 {\n"
        "    let p = alloc(8)\n"
        "    store64(p, 0, 1)\n"
        "    if f_tag(OnlyF) != 12 { return 1 }\n"
        "    if s_tag(Other) != 21 { return 2 }\n"
        "    if s_tag(p) != 22 { return 3 }\n"
        "    let p0 = alloc(8)\n"
        "    store64(p0, 0, 0)\n"
        "    if f_tag(p0) != 11 { return 4 }\n"
        "    if f_or(p0) != 33 || f_or(OnlyF) != 33 { return 5 }\n"
        "    if unwrap_b(Wrap(42)) != 42 || unwrap_b(Empty) != 0 { return 6 }\n"
        "    let pt: Pt = Pt { x: 9 }\n"
        "    if pt.val() != 9 || pt.x != 9 { return 7 }\n"
        '    println("QUAL_OK")\n'
        "    return 0\n"
        "}\n"
    )
    with open(qual_ok, "w") as f:
        f.write(qual_ok_code)

    big_fields = "\n".join(f"    f{i}: i64," for i in range(66))
    big_vars = ", ".join(f"V{i}" for i in range(66))
    big_ok = os.path.join(td, "big_struct_enum.rama")
    with open(big_ok, "w") as f:
        f.write(
            f"struct Big {{\n{big_fields}\n}}\n"
            f"enum BigE {{ {big_vars} }}\n"
            "fn f(b: Big) -> i64 { return b.f65 }\n"
            "fn g(e: BigE) -> i64 { return match e { BigE.V65 => 65, _ => 0 } }\n"
            "fn main() -> i64 { return 0 }\n"
        )

    neg_cases = [
        ("bad_field_get", "struct S { code: i64 }\nfn main() -> i64 {\n    let g = S { code: 1 }\n    return g.cb\n}\n", "unknown_field"),
        ("bad_field_set", "struct S { code: i64 }\nfn main() -> i64 {\n    mut g = S { code: 1 }\n    g.cb = 2\n    return 0\n}\n", "unknown_field"),
        ("bad_field_lit", "struct S { code: i64 }\nfn main() -> i64 {\n    let g = S { cb: 1 }\n    return g.code\n}\n", "unknown_field"),
        ("bad_field_chain", "struct Inner { x: i64 }\nstruct Outer { inner: Inner }\nfn main() -> i64 {\n    let o = Outer { inner: Inner { x: 1 } }\n    return o.inner.nope\n}\n", "unknown_field"),
        ("bad_field_chain_set", "struct Inner { x: i64 }\nstruct Outer { inner: Inner }\nfn main() -> i64 {\n    mut o = Outer { inner: Inner { x: 1 } }\n    o.inner.nope = 2\n    return 0\n}\n", "unknown_field"),
        ("bad_qual_enum", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Nope.Red => 1, _ => 0 }\n}\n", "unknown_variant"),
        ("bad_qual_var", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Color.Nope => 1, _ => 0 }\n}\n", "unknown_variant"),
        ("bad_qual_wild", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Color._ => 1 }\n}\n", "unknown_variant"),
        ("bad_qual_exh", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Color.Red => 1 }\n}\n", "non_exhaustive_match"),
        ("bad_qual_guard_exh", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Color.Red if true => 1, Color.Blue => 2 }\n}\n", "non_exhaustive_match"),
        ("bad_qual_or_enum", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Color.Red | Nope.Blue => 1, _ => 0 }\n}\n", "unknown_variant"),
        ("bad_qual_or_var", "enum Color { Red, Blue }\nfn main() -> i64 {\n    return match Red { Color.Red | Color.Nope => 1, _ => 0 }\n}\n", "unknown_variant"),
        ("bad_qual_mix_enum", "enum First { Shared, OnlyF }\nenum Second { Other, Shared }\nfn main() -> i64 {\n    return match OnlyF { First.Shared => 1, Second.Shared => 2 }\n}\n", "unknown_variant"),
        ("bad_qual_mix_or", "enum First { Shared, OnlyF }\nenum Second { Other, Shared }\nfn main() -> i64 {\n    return match OnlyF { First.Shared | Second.Shared => 1, _ => 0 }\n}\n", "unknown_variant"),
    ]
    label, compiler = "stage1", s1_bin
    out = os.path.join(td, f"qual_ok_{label}")
    assert run([compiler, "build", "--allow-unformatted", qual_ok, "-o", out], cwd=RAMA_DIR).returncode == 0, f"{label} qual_ok build failed"
    r = run([out], cwd=RAMA_DIR)
    assert r.returncode == 0 and "QUAL_OK" in r.stdout, f"{label} qual_ok failed rc={r.returncode}: {r.stdout} {r.stderr}"
    rb = run([compiler, "check", "--allow-unformatted", big_ok], cwd=RAMA_DIR)
    assert rb.returncode == 0, f"{label} big_struct_enum check failed: {rb.stdout} {rb.stderr}"
    for name, code, err_code in neg_cases:
        p = os.path.join(td, f"{name}.rama")
        with open(p, "w") as f:
            f.write(code)
        rn = run([compiler, "check", "--allow-unformatted", p], cwd=RAMA_DIR)
        assert rn.returncode != 0 and err_code in (rn.stdout + rn.stderr), f"{label} {name} missing {err_code}: {rn.stdout} {rn.stderr}"
    ok("unknown struct field rejection (get/set/lit/chain/>64 fields) + qualified Enum.Variant match (scoping/or/guard/payload/cross-enum/>64 variants/exhaustiveness)")

def run_rune_example_tests(b2, td):
    """Test all anomalyco/rune example ports, duplicate-key dedup, and perf_bench under stage1."""
    examples = [
        ("hello_400k", "PASS knob travel=180", "on"),
        ("todo", "PASS progress spring", "timed"),
        ("odometer", "PASS n=10, cost=$10.38", "stepped"),
        ("matched", "PASS 4-axis shared-element flight", "zoomed"),
        ("knobs", "PASS Round preset (r=28)", "round"),
        ("settings", "PASS Light theme + Emerald accent", "light"),
    ]
    for name, needle, alt_scene in examples:
        ex_bin = os.path.join(td, f"rune_{name}")
        ex_tree = os.path.join(td, f"rune_{name}_tree.json")
        ex_alt = os.path.join(td, f"rune_{name}_alt.json")
        assert run([b2, "build", f"apps/rune/examples/{name}.rama", "-o", ex_bin], cwd=RAMA_DIR).returncode == 0
        assert os.path.getsize(ex_bin) < 102400, f"{name} ELF exceeded 100 KiB"
        rt = run([ex_bin, "--test"], cwd=RAMA_DIR)
        assert rt.returncode == 0 and needle in rt.stdout and "idle=true" in rt.stdout, f"{name} test failed: {rt.stdout} {rt.stderr}"
        assert run([ex_bin, "--tree", ex_tree], cwd=RAMA_DIR).returncode == 0
        assert run([ex_bin, "--scene", alt_scene, "--tree", ex_alt], cwd=RAMA_DIR).returncode == 0
        with open(ex_tree) as f:
            tree = json.load(f)
        W, H = tree["width"], tree["height"]
        for nd in tree["nodes"]:
            x, y, w, h = nd["presented"]
            assert x >= -0.5 and y >= -0.5 and x + w <= W + 0.5 and y + h <= H + 0.5, f"{name} OOB node: {nd}"
        assert run([ex_bin, "--bogus"], cwd=RAMA_DIR).returncode == 2
        assert run([ex_bin, "--scene"], cwd=RAMA_DIR).returncode == 2
        assert run([ex_bin, "--scene", "bogus", "--tree", ex_tree], cwd=RAMA_DIR).returncode == 2
    # Duplicate-key deduplication regression in rt_commit / rt_reconcile_keyed
    dup_src = os.path.join(td, "rune_dup_key.rama")
    link_apps(td)
    with open(dup_src, "w") as f:
        f.write(
            'use apps/rune/rune\n'
            'trusted fn main() -> i64 {\n'
            '    let rt = rt_new(200, 100, 1)\n'
            '    let root = el_child(el_child(row(), el_size(el_key(el(), "dup"), 20, 20)), el_size(el_key(el(), "dup"), 40, 20))\n'
            '    rt_commit(rt, root)\n'
            '    if vec_len(rt.tr_keys) != 1 { return 1 }\n'
            '    if vec_get(rt.node_tr, 1) != 0 || vec_get(rt.node_tr, 2) != 0 { return 2 }\n'
            '    return 0\n'
            '}\n'
        )
    assert run([b2, "run", dup_src], cwd=RAMA_DIR).returncode == 0
    # Spatial hit-test index parity test against reverse linear scan oracle
    hit_src = os.path.join(td, "rune_hit_parity.rama")
    link_apps(td)
    with open(hit_src, "w") as f:
        f.write(
            'use apps/rune/rune\n'
            '\n'
            'fn check_pt(rt: RuneRuntime, px: i64, py: i64) -> bool {\n'
            '    return rt_hit_action(rt, px, py) == rt_hit_action_linear(rt, px, py)\n'
            '}\n'
            '\n'
            'trusted fn main() -> i64 {\n'
            '    let rt0 = rt_new(320, 240, 1)\n'
            '    if rt_hit_action(rt0, 10, 10) != 0 { return 1 }\n'
            '    let rt = rt_new(320, 160, 2)\n'
            '    let base = el_on_press(el_size(el(), 200, 100), 10)\n'
            '    let child = el_on_press(el_absolute(el_size(el(), 60, 40), 20, 15), 20)\n'
            '    let neg = el_on_press(el_absolute(el_size(el(), 30, 30), -10, -10), 30)\n'
            '    let off = el_on_press(el_absolute(el_size(el(), 80, 40), 400, 260), 40)\n'
            '    let zero = el_on_press(el_absolute(el_size(el(), 0, 50), 50, 50), 50)\n'
            '    let cross = el_on_press(el_absolute(el_size(el(), 200, 80), 100, 20), 60)\n'
            '    mut root = el_size(el(), 320, 160)\n'
            '    root = el_child(root, el_child(base, child))\n'
            '    root = el_child(root, neg)\n'
            '    root = el_child(root, off)\n'
            '    root = el_child(root, zero)\n'
            '    root = el_child(root, cross)\n'
            '    rt_commit(rt, root)\n'
            '    if rt_hit_action(rt, 25, 20) != 20 { return 2 }\n'
            '    if rt_hit_action(rt, 5, 5) != 30 { return 3 }\n'
            '    if rt_hit_action(rt, -5, -5) != 30 { return 4 }\n'
            '    if rt_hit_action(rt, 120, 50) != 60 { return 5 }\n'
            '    if rt_hit_action(rt, 420, 280) != 40 { return 6 }\n'
            '    if rt_hit_action(rt, 300, 100) != 0 { return 7 }\n'
            '    // Exact cell & rect edge boundaries (-1, 0, 31, 32, 63, 64, 127, 128, 255, 256, 300)\n'
            '    let bx = vec_new()\n'
            '    vec_push(bx, -11); vec_push(bx, -10); vec_push(bx, -1); vec_push(bx, 0); vec_push(bx, 19); vec_push(bx, 20)\n'
            '    vec_push(bx, 79); vec_push(bx, 80); vec_push(bx, 99); vec_push(bx, 100); vec_push(bx, 127); vec_push(bx, 128)\n'
            '    vec_push(bx, 199); vec_push(bx, 200); vec_push(bx, 255); vec_push(bx, 256); vec_push(bx, 299); vec_push(bx, 300)\n'
            '    vec_push(bx, 399); vec_push(bx, 400); vec_push(bx, 479); vec_push(bx, 480)\n'
            '    let by = vec_new()\n'
            '    vec_push(by, -11); vec_push(by, -10); vec_push(by, -1); vec_push(by, 0); vec_push(by, 15); vec_push(by, 20)\n'
            '    vec_push(by, 31); vec_push(by, 32); vec_push(by, 54); vec_push(by, 55); vec_push(by, 63); vec_push(by, 64)\n'
            '    vec_push(by, 99); vec_push(by, 100); vec_push(by, 259); vec_push(by, 260); vec_push(by, 299); vec_push(by, 300)\n'
            '    mut yi = 0\n'
            '    while yi < vec_len(by) {\n'
            '        mut xi = 0\n'
            '        while xi < vec_len(bx) {\n'
            '            if !check_pt(rt, vec_get(bx, xi), vec_get(by, yi)) { return 8 }\n'
            '            xi += 1\n'
            '        }\n'
            '        yi += 1\n'
            '    }\n'
            '    // Re-committing a non-interactive tree must clear stale hits\n'
            '    rt_commit(rt, el_size(el(), 320, 160))\n'
            '    if rt_hit_action(rt, 25, 20) != 0 { return 9 }\n'
            '    // Interactive tree where all targets have zero/negative area (h == 0 path)\n'
            '    rt_commit(rt, el_child(el_size(el(), 320, 160), el_on_press(el_size(el(), 0, 20), 99)))\n'
            '    if rt_hit_action(rt, 0, 0) != 0 { return 10 }\n'
            '    // Viewport edge cases: width <= 0, post-commit resize, and width > 8192 (cols clamp)\n'
            '    let rt_zero = rt_new(0, 0, 1)\n'
            '    rt_commit(rt_zero, el_child(el_size(el(), 0, 0), el_on_press(el_absolute(el_size(el(), 20, 20), 5, 5), 51)))\n'
            '    if !check_pt(rt_zero, 10, 10) || rt_hit_action(rt_zero, 10, 10) != 51 { return 11 }\n'
            '    rt_zero.width = 9000\n'
            '    rt_commit(rt_zero, el_child(el_size(el(), 9000, 100), el_on_press(el_absolute(el_size(el(), 40, 20), 8500, 10), 52)))\n'
            '    if !check_pt(rt_zero, 8510, 15) || rt_hit_action(rt_zero, 8510, 15) != 52 { return 12 }\n'
            '    // Mid-flight spring animation crossing 0 and 128 at 1-pt resolution\n'
            '    let rts = rt_new(300, 120, 2)\n'
            '    let k0 = el_child(el_size(el(), 300, 120), el_on_press(el_motion(el_absolute(el_size(el_key(el(), "mv"), 40, 40), -20, 10), motion_snappy()), 77))\n'
            '    let k1 = el_child(el_size(el(), 300, 120), el_on_press(el_motion(el_absolute(el_size(el_key(el(), "mv"), 40, 40), 160, 10), motion_snappy()), 77))\n'
            '    rt_commit(rts, k0)\n'
            '    rt_commit(rts, k1)\n'
            '    mut step = 0\n'
            '    while step < 8 {\n'
            '        rt_frame(rts, 16)\n'
            '        mut sx = -30\n'
            '        while sx <= 210 {\n'
            '            if !check_pt(rts, sx, 25) { return 13 }\n'
            '            sx += 1\n'
            '        }\n'
            '        step += 1\n'
            '    }\n'
            '    return 0\n'
            '}\n'
        )
    assert run([b2, "run", hit_src], cwd=RAMA_DIR).returncode == 0
    pb_bin = os.path.join(td, "rune_perf_bench")
    assert run([b2, "build", "apps/rune/examples/perf_bench.rama", "-o", pb_bin], cwd=RAMA_DIR).returncode == 0
    rp = run([pb_bin, "--runs", "3", "--json"], cwd=RAMA_DIR)
    assert rp.returncode == 0, f"perf_bench failed: {rp.stdout} {rp.stderr}"
    pdata = json.loads(rp.stdout)
    assert pdata["schema"] == "rama.rune.bench.v1" and len(pdata["results"]) == 8
    hit_entry = [r for r in pdata["results"] if r["name"] == "micro_point_hit"][0]
    assert hit_entry["median"] < 200, f"micro_point_hit regressed: {hit_entry}"
    assert run([pb_bin, "--runs", "0"], cwd=RAMA_DIR).returncode == 2
    assert run([pb_bin, "--runs", "101"], cwd=RAMA_DIR).returncode == 2
    assert run([pb_bin, "--runs"], cwd=RAMA_DIR).returncode == 2
    ok("apps/rune/examples: hello_400k, todo, odometer, matched, knobs, settings (0 OOB, <100 KiB ELF, dup-key dedup) + spatial hit-test parity & perf_bench JSON")
    run_rune_core_ui_tests(b2, td)


def decode_png_rgb(path):
    """Minimal stdlib PNG decoder (8-bit RGB/RGBA, non-interlaced) for GPU pixel assertions."""
    import struct, zlib
    data = open(path, "rb").read()
    assert data[:8] == b"\x89PNG\r\n\x1a\n"
    pos = 8
    w = h = ct = 0
    idat = bytearray()
    while pos < len(data):
        ln = struct.unpack(">I", data[pos:pos + 4])[0]
        kind = data[pos + 4:pos + 8]
        chunk = data[pos + 8:pos + 8 + ln]
        pos += 12 + ln
        if kind == b"IHDR":
            w, h, bd, ct = struct.unpack(">IIBB", chunk[:10])
            assert bd == 8 and ct in (2, 6)
        elif kind == b"IDAT":
            idat.extend(chunk)
        elif kind == b"IEND":
            break
    bpp = 3 if ct == 2 else 4
    stride = w * bpp
    raw = zlib.decompress(bytes(idat))
    out = bytearray(h * stride)
    for y in range(h):
        ft = raw[y * (stride + 1)]
        row = raw[y * (stride + 1) + 1:(y + 1) * (stride + 1)]
        prev = out[(y - 1) * stride:y * stride] if y > 0 else bytes(stride)
        cur = bytearray(stride)
        for i in range(stride):
            a = cur[i - bpp] if i >= bpp else 0
            b = prev[i]
            c = prev[i - bpp] if i >= bpp else 0
            if ft == 0: v = row[i]
            elif ft == 1: v = (row[i] + a) & 255
            elif ft == 2: v = (row[i] + b) & 255
            elif ft == 3: v = (row[i] + ((a + b) >> 1)) & 255
            else:
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                v = (row[i] + pr) & 255
            cur[i] = v
        out[y * stride:(y + 1) * stride] = cur
    return w, h, bpp, out


def run_rune_core_ui_tests(b2, td):
    """Test clipping (nested/empty/neg/RNPT/SVG/PPM/Vulkan pixels), scroll physics, multi-line wrap, and UTF-8 text input."""
    ui_src = os.path.join(td, "rune_core_ui.rama")
    link_apps(td)
    with open(ui_src, "w") as f:
        f.write(
            'use apps/rune/rune\n'
            '\n'
            'fn build_ui_scene(k: Kit, sy: i64, inp: TextInputState) -> El {\n'
            '    mut sc_list = el_fill(el_scroll(el_size(col(), 220, 96), 0, sy), k.layer_01)\n'
            '    mut i = 0\n'
            '    while i < 8 {\n'
            '        let row_bg = if (i % 2) == 0 { k.layer_02 } else { k.layer_01 }\n'
            '        let item = el_child(\n'
            '        el_on_press(el_fill(el_pad_xy(el_size(row(), 220, 32), 8, 6), row_bg), 100 + i),\n'
            '        el_color(el_font(text(f"Scroll row #{i}"), 13, false), k.text_base)\n'
            '        )\n'
            '        sc_list = el_child(sc_list, item)\n'
            '        i += 1\n'
            '    }\n'
            '    let clip_box = el_child(\n'
            '    el_clip(el_fill(el_size(el(), 100, 40), k.layer_01)),\n'
            '    el_on_press(el_absolute(el_fill(el_size(el(), 180, 40), rgb(220, 60, 60)), 0, 0), 77)\n'
            '    )\n'
            '    let para = el_wrap("Rama Rune wraps multi-line paragraphs cleanly across narrow containers.\\nSecond line.", 220, 13, false, k.text_base, 4)\n'
            '    let tb = kit_text_input(k, "edit-box", inp, "Type here...", 220, 88)\n'
            '    let post_bar = el_fill(el_size(el(), 200, 20), rgb(40, 180, 90))\n'
            '    mut root = el_gap(el_pad(el_fill(el_size(col(), 320, 380), k.page), 16), 12)\n'
            '    root = el_child(root, clip_box)\n'
            '    root = el_child(root, sc_list)\n'
            '    root = el_child(root, para)\n'
            '    root = el_child(root, tb)\n'
            '    root = el_child(root, post_bar)\n'
            '    return root\n'
            '}\n'
            '\n'
            'trusted fn main(args: Vec<str>) -> i64 {\n'
            '    let k = kit_neutral(true)\n'
            '    if args.len() >= 1 && args[0] == "--gpu-ipc" {\n'
            '        let inp = text_input_new("Hello λ")\n'
            '        inp.focused = true\n'
            '        let rt = rt_new(320, 380, 2)\n'
            '        rt_commit(rt, build_ui_scene(k, 48, inp))\n'
            '        loop {\n'
            '            let line = str_trim(rune_read_stdin_line())\n'
            '            if str_len(line) == 0 || line == "QUIT" { break }\n'
            '            if rune_write_bytes_stdout(rt_emit_paint_frame(rt, k.page)) < 0 { break }\n'
            '        }\n'
            '        return 0\n'
            '    }\n'
            '    // 1. ScrollState bounds (including negative), set_bounds, dt_ms <= 0, and spring settling\n'
            '    let st = scroll_new(256, 96)\n'
            '    if st.max_scroll != 160 { return 1 }\n'
            '    if scroll_by(st, -50) != 0 || scroll_by(st, 999) != 160 { return 2 }\n'
            '    if scroll_to(st, 64) != 64 { return 3 }\n'
            '    if !scroll_step(st, 0) { return 4 }\n'
            '    mut frames = 0\n'
            '    while frames < 240 && scroll_step(st, 16) { frames += 1 }\n'
            '    if scroll_offset(st) != 64 || frames == 0 || scroll_step(st, 0) { return 5 }\n'
            '    if scroll_set_bounds(st, 120, 96) != 24 || scroll_offset(st) != 24 { return 6 }\n'
            '    let st_neg = scroll_new(-10, -50)\n'
            '    if st_neg.max_scroll != 0 { return 7 }\n'
            '    let st_neg2 = scroll_new(100, -50)\n'
            '    if st_neg2.max_scroll != 100 { return 8 }\n'
            '    // 2. Multi-line text wrapping: words, CRLF, whitespace-only paragraph, UTF-8 hard wrap, max_w <= 0\n'
            '    if vec_len(wrap_text("alpha beta gamma delta epsilon", 90, 13, false)) < 3 { return 9 }\n'
            '    if vec_len(wrap_text("one\\r\\ntwo\\n", 200, 13, false)) != 3 { return 10 }\n'
            '    let ws = wrap_text("   ", 100, 13, false)\n'
            '    if vec_len(ws) != 1 || vec_get(ws, 0) != "" { return 11 }\n'
            '    let wblank = wrap_text("a\\n   \\nb", 100, 13, false)\n'
            '    if vec_len(wblank) != 3 || vec_get(wblank, 1) != "" { return 12 }\n'
            '    if vec_len(wrap_text("λλλλλλλλλλλλλλλλ", 40, 13, false)) < 3 { return 13 }\n'
            '    if vec_len(wrap_text("hi", -10, 13, false)) < 1 { return 14 }\n'
            '    // 3. UTF-8 TextInputState: 2/3/4-byte codepoints, clamp_caret, move_right, mid-insert, placeholder\n'
            '    let inp = text_input_new("ab")\n'
            '    inp.focused = true\n'
            '    text_input_insert(inp, "λ€😀")\n'
            '    if inp.text != "abλ€😀" || inp.caret != 11 { return 15 }\n'
            '    inp.caret = -5; if text_input_clamp_caret(inp) != 0 { return 16 }\n'
            '    inp.caret = 99; if text_input_clamp_caret(inp) != 11 { return 17 }\n'
            '    inp.caret = 3; if text_input_clamp_caret(inp) != 2 { return 18 }\n'
            '    text_input_move_right(inp)\n'
            '    if inp.caret != 4 { return 19 }\n'
            '    text_input_insert(inp, "X")\n'
            '    if inp.text != "abλX€😀" || inp.caret != 5 { return 20 }\n'
            '    text_input_move_left(inp)\n'
            '    text_input_delete(inp)\n'
            '    text_input_backspace(inp)\n'
            '    if inp.text != "ab€😀" || inp.caret != 2 { return 21 }\n'
            '    text_input_home(inp); text_input_end(inp)\n'
            '    if inp.caret != str_len(inp.text) { return 22 }\n'
            '    let empty_inp = text_input_new("")\n'
            '    let ph_rt = rt_new(260, 60, 1)\n'
            '    rt_commit(ph_rt, kit_text_input(k, "ph", empty_inp, "Enter query", 220, 1))\n'
            '    if !str_contains(rt_dump_tree_json(ph_rt), "Enter query") { return 23 }\n'
            '    // 4. Nested, disjoint, zero-size, and negative clip containers (hit parity == linear)\n'
            '    let rcn = rt_new(200, 120, 1)\n'
            '    let inner = el_child(el_clip(el_absolute(el_size(el(), 60, 60), 30, 10)), el_on_press(el_size(el(), 60, 60), 31))\n'
            '    let outer = el_child(el_clip(el_absolute(el_size(el(), 50, 50), 10, 10)), inner)\n'
            '    let disj = el_child(el_clip(el_absolute(el_size(el(), 20, 20), 0, 0)), el_child(el_clip(el_absolute(el_size(el(), 20, 20), 40, 0)), el_on_press(el_size(el(), 20, 20), 32)))\n'
            '    let zclip = el_child(el_clip(el_size(el(), 0, 30)), el_on_press(el_size(el(), 30, 30), 33))\n'
            '    mut nroot = el_size(el(), 200, 120)\n'
            '    nroot = el_child(nroot, outer)\n'
            '    nroot = el_child(nroot, disj)\n'
            '    nroot = el_child(nroot, zclip)\n'
            '    rt_commit(rcn, nroot)\n'
            '    // outer=[10..60,10..60], inner=[40..100,20..80] -> intersection=[40..60,20..60]\n'
            '    if rt_hit_action(rcn, 50, 30) != 31 || rt_hit_action_linear(rcn, 50, 30) != 31 { return 24 }\n'
            '    if rt_hit_action(rcn, 70, 30) != 0 || rt_hit_action_linear(rcn, 70, 30) != 0 { return 25 }\n'
            '    if rt_hit_action(rcn, 45, 5) != 0 || rt_hit_action(rcn, 5, 5) != 0 { return 26 }\n'
            '    // 5. Full scene: clip, scroll, SVG, PPM, and RNPT SET_CLIP + reset inspection\n'
            '    let rt = rt_new(320, 380, 2)\n'
            '    rt_commit(rt, build_ui_scene(k, 64, inp))\n'
            '    if rt_hit_action(rt, 80, 30) != 77 || rt_hit_action_linear(rt, 80, 30) != 77 { return 27 }\n'
            '    if rt_hit_action(rt, 140, 30) != 0 || rt_hit_action_linear(rt, 140, 30) != 0 { return 28 }\n'
            '    if rt_hit_action(rt, 50, 80) != 102 || rt_hit_action_linear(rt, 50, 80) != 102 { return 29 }\n'
            '    if rt_hit_action(rt, 50, 60) != 0 || rt_hit_action_linear(rt, 50, 60) != 0 { return 30 }\n'
            '    if rt_hit_action(rt, 50, 170) != 0 || rt_hit_action_linear(rt, 50, 170) != 0 { return 31 }\n'
            '    let svg = rt_render_svg(rt)\n'
            '    if !str_contains(svg, "<clipPath id=") || !str_contains(svg, "clip-path=\\"url(#cp") { return 32 }\n'
            '    if !str_contains(rt_dump_tree_json(rt), "\\"role\\":\\"textbox\\"") { return 33 }\n'
            '    let ppm = rt_render_ppm(rt)\n'
            '    let hdr_len = str_len("P6\\n320 380\\n255\\n")\n'
            '    if bytes_get(ppm, hdr_len + (30 * 320 + 80) * 3) != 220 { return 34 }\n'
            '    if bytes_get(ppm, hdr_len + (30 * 320 + 140) * 3) == 220 { return 35 }\n'
            '    // Verify RNPT stream contains both non-zero SET_CLIP (kind=2) and unclipped reset SET_CLIP(0,0,0,0)\n'
            '    let rnpt = rt_emit_paint_frame(rt, k.page)\n'
            '    let p = bytes_ptr(rnpt)\n'
            '    let nrec = load32(p, 28)\n'
            '    mut saw_clip_on = false\n'
            '    mut saw_clip_off = false\n'
            '    mut r = 0\n'
            '    while r < nrec {\n'
            '        let off = 40 + r * 64\n'
            '        if load32(p, off + 16) == 2 {\n'
            '            if load32(p, off + 8) > 0 && load32(p, off + 12) > 0 { saw_clip_on = true }\n'
            '            else { saw_clip_off = true }\n'
            '        }\n'
            '        r += 1\n'
            '    }\n'
            '    if !saw_clip_on || !saw_clip_off { return 36 }\n'
            '    return 0\n'
            '}\n'
        )
    ui_bin = os.path.join(td, "rune_core_ui")
    assert run([b2, "build", ui_src, "-o", ui_bin], cwd=RAMA_DIR).returncode == 0
    ru = run([ui_bin], cwd=RAMA_DIR)
    assert ru.returncode == 0, f"rune_core_ui failed rc={ru.returncode}: {ru.stdout} {ru.stderr}"
    rune_gpu_bin = os.path.join(RAMA_DIR, "apps/rune/gpu/rune-gpu")
    if os.path.exists(rune_gpu_bin):
        ui_png = os.path.join(td, "rune_core_ui_gpu.png")
        rg_ui = run([rune_gpu_bin, "--app", ui_bin, "--snap-png", ui_png], cwd=RAMA_DIR)
        assert rg_ui.returncode == 0 and "(OK)" in rg_ui.stdout, f"rune_core_ui GPU render failed: {rg_ui.stdout} {rg_ui.stderr}"
        pw, ph, bpp, px = decode_png_rgb(ui_png)
        assert pw == 640 and ph == 760
        # Inside clip_box (logical 80,30 -> device 160,60): red bar (R > 180, G < 90)
        o_in = (60 * pw + 160) * bpp
        assert px[o_in] > 180 and px[o_in + 1] < 90, f"GPU inside-clip pixel not red: {list(px[o_in:o_in+3])}"
        # Outside clip_box (logical 140,30 -> device 280,60): dark page background (R < 40)
        o_out = (60 * pw + 280) * bpp
        assert px[o_out] < 40, f"GPU outside-clip pixel leaked past clip_rect: {list(px[o_out:o_out+3])}"
    ok("apps/rune core UI: el_clip (nested/empty/RNPT/SVG/PPM/Vulkan GPU pixels), ScrollState, wrap_text, UTF-8 kit_text_input")


def run_rune_gpu_tests(b2, td):
    """Test native Vulkan 1.1+ uber-quad offscreen GPU renderer on apps/rune."""
    rune_gpu_bin = os.path.join(RAMA_DIR, "apps/rune/gpu/rune-gpu")
    if not os.path.exists(rune_gpu_bin):
        return
    st_bin = os.path.join(td, "studio_gpu_bin")
    st_png = os.path.join(td, "studio_gpu.png")
    assert run([b2, "build", "apps/rune/examples/studio.rama", "-o", st_bin], cwd=RAMA_DIR).returncode == 0
    rg = run([rune_gpu_bin, "--app", st_bin, "--scene", "dark", "--snap-png", st_png], cwd=RAMA_DIR)
    assert rg.returncode == 0 and "(OK)" in rg.stdout, f"rune-gpu offscreen failed: {rg.stdout} {rg.stderr}"
    with open(st_png, "rb") as f:
        png_bytes = f.read()
    assert png_bytes.startswith(b"\x89PNG\r\n\x1a\n") and len(png_bytes) > 10000
    # Invalid scene must fail closed (non-zero)
    assert run([rune_gpu_bin, "--app", st_bin, "--scene", "bogus", "--snap-png", st_png], cwd=RAMA_DIR).returncode != 0
    # Render hello + 3 ported anomalyco/rune examples offscreen on Vulkan as well
    hello_bin = os.path.join(td, "rune_hello")
    assert run([b2, "build", "apps/rune/examples/hello.rama", "-o", hello_bin], cwd=RAMA_DIR).returncode == 0
    for ex_name in ("hello", "todo", "matched", "settings"):
        eb = os.path.join(td, f"rune_{ex_name}")
        ep = os.path.join(td, f"rune_{ex_name}_gpu.png")
        r_ex = run([rune_gpu_bin, "--app", eb, "--snap-png", ep], cwd=RAMA_DIR)
        assert r_ex.returncode == 0 and "(OK)" in r_ex.stdout, f"rune-gpu {ex_name} failed: {r_ex.stdout} {r_ex.stderr}"
        with open(ep, "rb") as f:
            pb = f.read()
        assert pb.startswith(b"\x89PNG\r\n\x1a\n") and len(pb) > 4000
    ok(f"apps/rune/gpu native Vulkan 1.1+ uber-quad offscreen render (studio + hello/todo/matched/settings; {rg.stdout.strip()})")

MODULE_FILES = {
    "json.rama": """pub const LIMIT = 7

pub struct Page {
    title: str,
    size: i64
}

impl Page {
    pub fn show(self) -> str = f"{self.title}:{self.size}"

    pub fn make(t: str) -> Page = Page { title: t, size: LIMIT }
}

pub enum Color {
    Red,
    Mix(i64, i64)
}

pub fn escape(s: str) -> str = f"json({helper(s)})"

pub fn twice(x: i64) -> i64 = x * 2

pub fn pick<T>(a: T, b: T, first: bool) -> T { return if first { a } else { b } }

fn helper(s: str) -> str = f"j {s}"
""",
    "html.rama": """pub const LIMIT = 9

pub struct Page {
    title: i64
}

impl Page {
    pub fn show(self) -> str = f"page {self.title}"
}

pub enum Color {
    Blue,
    Red
}

pub fn escape(s: str) -> str = f"html({helper(s)})"

fn helper(s: str) -> str = f"h {s}"
""",
}

def run_module_prefix_tests():
    """`use X as m`, `m.name`, and modules that define the same names, on both compilers."""
    env = dict(os.environ, RAMA_HOME=RAMA_DIR)

    def compile_files(files, args):
        label, comp = "stage1", s1_bin
        with tempfile.TemporaryDirectory() as td:
            for name, text in {**MODULE_FILES, **files}.items():
                path = os.path.join(td, name)
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "w") as f:
                    f.write(text)
            yield label, run([comp, *args, "--allow-unformatted", "main.rama"], cwd=td, env=env), td

    def prints(name, files, expect):
        files = {"main.rama": files} if isinstance(files, str) else files
        for label, r, _ in compile_files(files, ["run"]):
            assert r.returncode == 0 and r.stdout.split("\n")[:-1] == expect, f"{name} ({label}): {r.returncode}\n{r.stdout}\n{r.stderr}"

    def fails(name, files, *expect, mode="build"):
        files = {"main.rama": files} if isinstance(files, str) else files
        for label, r, _ in compile_files(files, [mode]):
            assert r.returncode == 1, f"{name} ({label}) did not fail: {r.returncode} {r.stdout} {r.stderr}"
            for text in expect:
                assert text in r.stderr, f"{name} ({label}): expected {text!r} in:\n{r.stderr}"

    both = 'use json as json\nuse html as html\n\n'

    prints("calls and values", both + """
fn escape(s: str) -> str = f"main({s})"

fn two(v: Vec<str>) -> str = f"{v[0]},{v[1]}"

fn apply(f: Fn<i64, i64>, x: i64) -> i64 = f(x)

fn main() {
    let q = "q"
    println(json.escape("x"))
    println(html.escape("x"))
    println(escape("x"))
    println(f"{json.escape(q)} {html.escape(q)} {json.LIMIT} {html.LIMIT}")
    println(two(["a", "b"].map(json.escape)))
    println(two(["a", "b"].map(|s| html.escape(s))))
    println("p" |> json.escape)
    println("m".escape())
    println(f"{apply(json.twice, 21)} {json.twice(json.LIMIT)}")
    println(json.pick<str>("l", "r", false))
    println(json.pick("l", "r", true))
}
""", ["json(j x)", "html(h x)", "main(x)", "json(j q) html(h q) 7 9", "json(j a),json(j b)",
      "html(h a),html(h b)", "json(j p)", "main(m)", "42 14", "r", "l"])

    prints("types, variants, and patterns", both + """
struct Page {
    own_page: i64,
    inner: json.Page
}

fn show_all(ps: Vec<json.Page>) -> str {
    mut out = ""
    for p in ps { out = f"{out}{p.show()};" }
    return out
}

fn json_name(c: json.Color) -> str {
    return match c {
        json.Red => "red",
        json.Mix(a, b) => f"mix{a + b}",
    }
}

fn html_name(c: html.Color) -> str {
    return match c {
        html.Color.Blue => "blue",
        html.Color.Red => "red",
    }
}

fn limit(x: i64) -> str {
    return match x {
        json.LIMIT => "json",
        html.LIMIT => "html",
        _ => "none",
    }
}

fn main() {
    let p = json.Page { title: "t", size: 3 }
    let h = html.Page { title: 5 }
    let m = Page { own_page: 1, inner: p }
    println(f"{p.show()} {h.show()} {m.own_page} {m.inner.show()}")
    println(json.Page.make("made").show())
    let ps: Vec<json.Page> = []
    ps.push(p)
    ps.push(json.Page.make("b"))
    println(show_all(ps))
    println(f"{json_name(json.Mix(1, 2))} {json_name(json.Red)} {json_name(json.Color.Mix(4, 5))} {json_name(json.Color.Red)}")
    println(f"{html_name(html.Blue)} {html_name(html.Red)}")
    println(f"{limit(7)} {limit(9)} {limit(1)}")
}
""", ["t:3 page 5 1 t:3", "made:7", "t:3;b:7;", "mix3 red mix9 red", "blue red", "json html none"])

    prints("a local variable hides the prefix", 'use json as json\n' + """
struct Box {
    LIMIT: i64
}

impl Box {
    fn escape(self, s: str) -> str = f"box {s}"
}

fn by_param(json: Box) -> str = f"{json.escape("p")} {json.LIMIT}"

fn main() {
    println(json.escape("before"))
    println(by_param(Box { LIMIT: 1 }))
    if true {
        let json = Box { LIMIT: 2 }
        println(f"{json.escape("x")} {json.LIMIT}")
    }
    println(json.escape("after"))
}
""".replace('{json.escape("p")}', "{json.escape(s1())}").replace('{json.escape("x")}', "{json.escape(s1())}")
           + '\nfn s1() -> str = "s"\n',
           ["json(j before)", "box s 1", "box s 2", "json(j after)"])

    prints("the definition in the main file wins", 'use json\n' + """
fn escape(s: str) -> str = f"main({s})"

fn min(a: i64, b: i64) -> i64 = a * 100 + b

fn main() {
    println(escape("x"))
    println(f"{min(1, 2)} {twice(4)} {LIMIT}")
}
""", ["main(x)", "102 8 7"])

    prints("the same file twice", {
        "main.rama": """use json
use json as j
use json as k
use via

fn main() {
    println(f"{escape(one())} {j.escape(one())} {k.escape(one())} {via(one())}")
    let p: j.Page = k.Page { title: "t", size: 1 }
    println(p.show())
}

fn one() -> str = "1"
""", "via.rama": 'use json as js\n\npub fn via(s: str) -> str = js.escape(s)\n', "sub/x.rama": ""},
           ["json(j 1) json(j 1) json(j 1) json(j 1)", "t:1"])

    prints("modules with the same file name, and names through a module", {
        "main.rama": """use a/util as a
use b/util as b
use facade as all

fn main() {
    println(f"{a.name()} {b.name()} {all.twice(4)} {all.of_facade()}")
}
""", "a/util.rama": 'pub fn name() -> str = "a"\n', "b/util.rama": 'pub fn name() -> str = "b"\n',
        "facade.rama": 'use json\n\npub fn of_facade() -> str = escape("f")\n'},
           ["a b 8 json(j f)"])

    prints("imported main is not the program", {
        "main.rama": 'use tool as tool\n\nfn main() { println(tool.name()) }\n',
        "tool.rama": 'pub fn name() -> str = "tool"\n\nfn main() { println("wrong") }\n'}, ["tool"])

    prints("generic and @simd functions", {
        "main.rama": """use v1 as v1
use v2 as v2

fn main() {
    println(f"{v1.scale(3)} {v2.scale(3)}")
    println(f"{v1.wrap<i64>(5)} {v2.wrap(5)}")
}
""",
        "v1.rama": """@simd fn scaled(x: i64) -> i64 { return x * 2 }

pub fn scale(x: i64) -> i64 = scaled(x)

pub fn wrap<T>(x: T) -> T { return inner(x) }

fn inner<T>(x: T) -> T { return x }
""",
        "v2.rama": """@simd fn scaled(x: i64) -> i64 { return x * 4 }

pub fn scale(x: i64) -> i64 = scaled(x)

pub fn wrap(x: i64) -> i64 { return inner(x) }

fn inner(x: i64) -> i64 { return x * 10 }
"""}, ["6 12", "5 50"])

    # Functions of two modules in one kernel: the same code as in one file with two names
    kernel = "use std/deflate\n\n@gpu fn k(x: Vec<i32>) { x[gpu.thread] = %s(gpu.thread) * %s(gpu.thread) }\n\nfn main() { println(#gpu_code().text()) }\n"
    step = "@gpu pub fn step%s(x: i32) -> i32 { return x + %d }\n"
    split = {"main.rama": 'use k1 as a\nuse k2 as b\n\n' + kernel % ("a.step", "b.step"),
             "k1.rama": step % ("", 1), "k2.rama": step % ("", 2)}
    joined = {"main.rama": step % ("1", 1) + step % ("2", 2) + kernel % ("step1", "step2")}
    for (label, r, _), (_, want, _) in zip(compile_files(split, ["run"]), compile_files(joined, ["run"])):
        assert r.returncode == 0 and len(r.stdout) > 100 and r.stdout == want.stdout, f"@gpu fn with prefixes: {r.returncode} {r.stderr} {want.stderr}"

    for label, r, _ in compile_files({"main.rama": both + """
fn escape(s: str) -> str = f"main({s})"

test "prefixes in a test" {
    assert_eq(json.escape("x"), "json(j x)")
    assert_eq(html.escape("x"), "html(h x)")
    assert_eq(escape("x"), "main(x)")
}

fn main() {}
"""}, ["test"]):
        assert r.returncode == 0 and "1 passed, 0 failed" in r.stdout, f"test block ({label}): {r.stdout} {r.stderr}"

    # Proofs: two modules with their own `Nat`, `add`, and `add_zero`
    def nat_module(one, succ):
        return f"""pub inductive Nat {{
    {one},
    {succ}(Nat)
}}

pub total fn add(a: Nat, b: Nat) -> Nat {{
    match a {{
        {one} => b,
        {succ}(n) => {succ}(add(n, b))
    }}
}}

pub proof add_zero(a: Nat) : Eq(add(a, {one}), a) {{
    match a {{
        {one} => refl,
        {succ}(n) => cong({succ}, add_zero(n))
    }}
}}
"""
    for label, r, _ in compile_files({"n1.rama": nat_module("Zero", "Suc"), "n2.rama": nat_module("Zero", "Next"), "main.rama": """use n1 as n1
use n2 as n2

proof first(a: n1.Nat) : Eq(n1.add(a, n1.Zero), a) { n1.add_zero(a) }

proof second(a: n2.Nat) : Eq(n2.add(a, n2.Zero), a) {
    match a {
        n2.Zero => refl,
        n2.Next(n) => cong(n2.Next, second(n))
    }
}

fn main() {}
"""}, ["prove"]):
        assert r.returncode == 0 and "4 theorem(s) proved, 0 axiom(s), 0 hole(s)" in r.stdout, f"proofs with prefixes ({label}): {r.stdout} {r.stderr}"
    ok("use X as m: calls, values, types, patterns, tests, the same file twice, and equal names")

    # Errors
    fails("unknown name", 'use json as json\nfn main() { println(json.foo(1)) }', "error[unknown_name]", "module `json` has no function `foo`")
    fails("unknown value", 'use json as json\nfn main() { println(json.foo) }', "error[unknown_name]", "module `json` has no", "`foo`")
    fails("unknown type", 'use json as json\nfn f(x: json.Foo) {}\nfn main() {}', "error[unknown_name]", "module `json` has no type `Foo`")
    fails("unknown prefix", "fn f(x: nope.Foo) {}\nfn main() {}", "error[unknown_prefix]")
    fails("private name", 'use json as json\nfn main() { println(json.helper("x")) }', "error[private_name]", "`helper` is private in module `json`")
    fails("prefix as a value", 'use json as json\nfn f(x: i64) {}\nfn main() { f(json) }', "error[prefix_value]")
    fails("one prefix, two modules", 'use json as m\nuse html as m\nfn main() {}', "main.rama:2: error[duplicate_prefix]")
    for use in ("escape(\"x\")", "\"x\".escape()", "[\"x\"].map(escape)[0]"):
        two = f'use json\nuse html\nfn main() {{ println({use}) }}'
        fails("ambiguous", two, "main.rama:3: error[ambiguous]", "`escape` is defined in", "json.rama", "html.rama")
        hidden = f'use json as json\nfn main() {{ println({use}) }}'
        fails("not visible", hidden, "main.rama:2: error[not_visible]", "write `json.escape`")
    lib = {"lib.rama": "pub fn len(x: i64) -> i64 = x * 2\n\npub fn min(a: i64, b: i64) -> i64 = 5\n\npub fn four() -> i64 = len(2)\n\nfn abs(x: i64) -> i64 = 9\n"}
    prints("names of the prelude and the compiler with a prefix", {**lib, "main.rama":
           'use lib as l\n\nfn main() { println(f"{l.len(4)} {len([1, 2, 3])} {l.min(1, 2)} {min(1, 2)} {l.four()} {abs(-3)}") }\n'}, ["8 3 5 1 4 3"])
    for call, name in [("len([1, 2])", "len"), ("min(1, 2)", "min")]:
        fails("an import does not replace a known name", {**lib, "main.rama":
              f'use lib\n\nfn main() {{ println(f"{{{call}}}") }}\n'}, "error[ambiguous]", f"`{name}` is defined in")
    prints("a private name gives way to the prelude", {**lib, "main.rama": 'use lib\n\nfn main() { println(f"{abs(-3)} {four()}") }\n'}, ["3 4"])
    cap = {"m.rama": "pub const top = 10\n\npub fn area(n: i64) -> i64 = n * 10\n\npub struct Item { v: i64 }\n\npub fn make(v: i64) -> Item = Item { v: v }\n"}
    prints("a local name does not change what a prefixed name means", {**cap, "main.rama": """use m as m

fn value(top: i64) -> i64 = m.top + top

fn inner() -> i64 {
    fn area(n: i64) -> i64 = n + 1
    return m.area(3) + area(3)
}

fn generic<Item>(x: Item) -> i64 {
    let it: m.Item = m.make(7)
    return it.v
}

fn main() {
    let area = m.area(3)
    println(f"{value(1)} {inner()} {area} {[1, 2].map(m.area)[1]} {[1, 2].map(|top| top + m.top)[0]} {generic(1)}")
}
"""}, ["11 34 30 20 11 7"])
    prints("generic methods of types with the same name", {
        "box.rama": "pub struct Box { v: i64 }\n\nimpl Box {\n    pub fn pick<T>(self, x: T) -> i64 = self.v + 1\n}\n\npub fn mk(v: i64) -> Box = Box { v: v }\n",
        "main.rama": 'use box as q\n\nstruct Box { w: i64, v: i64 }\n\nfn main() { println(f"{q.mk(100).pick(5)} {Box { w: 1, v: 2 }.v}") }\n'}, ["101 2"])
    types = {"t.rama": "pub struct T { v: i64 }\n\npub fn len() -> i64 = 1\n"}
    for uses in ('use t as t', 'use t\nuse u'):
        prints("a type parameter of a method named like an imported type", {**types, "u.rama": types["t.rama"], "main.rama":
               uses + '\n\nstruct Box { v: i64 }\n\nimpl Box {\n    fn pick<T>(self, x: T) -> T { return x }\n}\n\nfn main() { println(f"{Box { v: 1 }.pick(3)}") }\n'}, ["3"])
    prints("a constant of the file comes before a prefix", {**types, "main.rama":
           'use t as xs\n\nconst xs = "hello"\n\nfn main() { println(f"{xs.len()}") }\n'}, ["5"])
    prints("comparisons that look like a type argument", """struct M { LIM: i64 }

fn both(a: bool, b: bool) -> i64 = if a && b { 1 } else { 0 }

fn main() {
    let (c, m) = (1, M { LIM: 3 })
    println(f"{both(c < m.LIM, c > (0))}")
}
""", ["1"])
    for use in ('jsn.escape("x")', "jsn.LIMIT"):
        fails("a mistyped prefix", f'use json as json\n\nfn escape(s: str) -> str = s\n\nfn main() {{\n    let _x = {use}\n}}\n',
              "main.rama:6: error[unknown_prefix]: `jsn` is neither a variable nor a prefix")
    prints("private functions of a module that an extension also uses", {
        "util.rama": "fn priv(x: i64) -> i64 = x + 1\n\npub fn up(x: i64) -> i64 = priv(x)\n",
        "ku.rama": 'use util\n\npub comptime fn ext_dsl_name() -> str = "ku"\n\npub comptime fn ext_dsl(name: str, body: str) -> str { return "1" }\n\npub fn eu(x: i64) -> i64 = up(x)\n',
        "main.rama": 'use ku\nuse util\n\nfn main() { println(f"{eu(1)} {up(2)}") }\n'}, ["2 3"])
    fails("main of an imported file", {"m.rama": "pub fn main() { println(1) }\n", "main.rama": 'use m as m\n\nfn main() { m.main() }\n'},
          "main.rama:3: error[not_visible]", "`main` of")
    prints("a variant of two enums", {
        "m.rama": "pub enum A { X(i64), Y(i64) }\n\npub enum B { Y(i64), X(i64) }\n\npub fn of_a(a: A) -> i64 = match a { X(n) => n, Y(n) => 10 * n }\n\npub fn of_b(b: B) -> i64 = match b { X(n) => 100 * n, Y(n) => 1000 * n }\n",
        "main.rama": 'use m as m\n\nfn main() {\n    println(f"{m.of_b(m.B.X(1))} {m.of_a(m.A.X(1))} {m.of_b(m.B.Y(1))} {m.of_a(m.Y(1))}")\n}\n'}, ["100 1 1000 10"])
    fails("a false proof about a constant with a prefix", {**cap, "main.rama": 'use m as m\n\nproof wrong(top: i64) : Eq(m.top, top) { refl }\n\nfn main() {}\n'}, "error[")
    fails("hidden type", 'use json as json\nfn f(p: Page) {}\nfn main() {}', "error[not_visible]", "write `json.Page`")
    fails("hidden constant", 'use json as json\nfn main() { println(f"{LIMIT}") }', "error[not_visible]", "write `json.LIMIT`")
    fails("hidden variant", 'use json as json\nfn f(c: json.Color) -> i64 = match c { Red => 1, _ => 2 }\nfn main() {}', "error[not_visible]", "write `json.Red`")
    fails("two kernels with one name", {
        "main.rama": 'use k1 as a\nuse k2 as b\nfn main() {}',
        "k1.rama": "@gpu pub fn fill(x: Vec<i32>) { x[gpu.thread] = 1 }\n",
        "k2.rama": "@gpu pub fn fill(x: Vec<i32>) { x[gpu.thread] = 2 }\n"}, "error[ambiguous]", "kernel fill")
    ok("use X as m: unknown, private, hidden, and ambiguous names are errors")

    # Extensions: two versions in one file, each with its own functions and `calc!` block
    def calc_ext(ver, op, bias):
        return (f'pub comptime fn ext_version() -> str {{ return "{ver}" }}\n'
                'pub comptime fn ext_dsl_name() -> str { return "calc" }\n'
                'pub comptime fn ext_dsl(name: str, body: str) -> str {\n'
                "    let (a, b) = body.split_at(str_find_byte(body, 0, ','))\n"
                '    return f"__ext.apply({a}, {b[1..]})"\n'
                '}\n\n'
                f"pub fn apply(a: i64, b: i64) -> i64 = a {op} b + bias()\n\n"
                f"fn bias() -> i64 = {bias}\n\n"
                f'pub fn version() -> str = "{ver}"\n')
    exts = {"ext/calc/1.0.0/ext.rama": calc_ext("1.0.0", "+", 0).replace("fn bias", "pub fn bias"),
            "ext/calc/2.0.0/ext.rama": calc_ext("2.0.0", "*", 100).replace("fn bias", "pub fn bias")}
    prints("two versions of an extension", {**exts, "main.rama": """use ext/calc@1.0.0 as old
use ext/calc@2.0.0 as new

fn apply(a: i64, b: i64) -> i64 = 0

fn main() {
    println(f"{old.apply(3, 4)} {new.apply(3, 4)} {apply(3, 4)}")
    println(f"{old.version()} {new.version()}")
    let x = old.calc! { 5, 6 }
    let y = new.calc! { 5, 6 + apply(1, 2) }
    println(f"{x} {y}")
}
"""}, ["7 112 0", "1.0.0 2.0.0", "11 130"])
    prints("one extension with a prefix", {**exts, "main.rama":
           'use ext/calc@1.0.0 as c\n\nfn main() {\n    let x = calc! { 5, 6 }\n    println(f"{x} {c.apply(1, 1)}")\n}\n'}, ["11 2"])
    fails("a block of two extensions", {**exts, "main.rama":
          "use ext/calc@1.0.0\nuse ext/calc@2.0.0\n\nfn main() { let x = calc! { 5, 6 } }\n"}, "error[ambiguous]", "calc! is handled by")
    fails("a block that the extension does not have", {**exts, "main.rama":
          "use ext/calc@1.0.0 as c\n\nfn main() { let x = c.sum! { 5, 6 } }\n"}, "error[unknown_dsl]")
    ok("use ext/x@1.0.0 as old with use ext/x@2.0.0 as new: functions and blocks of each version")

def run_main_args_tests(s1_bin):
    """`main` with and without the words of the command line, and what it refuses."""
    with tempfile.TemporaryDirectory() as td:
        path = os.path.join(td, "m.rama")
        def go(code, *args, opt="-O2"):
            with open(path, "w") as f: f.write(code)
            return run([s1_bin, "run", "--allow-unformatted", opt, path, "--", *args], cwd=td)
        words = 'fn main(args: Vec<str>) -> i64 {\n    for a in args { println(a) }\n    return args.len()\n}\n'
        for opt in ("-O0", "-O2"):
            r = go(words, "one", "two words", "", opt=opt)
            assert (r.returncode, r.stdout) == (3, "one\ntwo words\n\n"), (r.stdout, r.stderr)
            assert go(words, opt=opt).returncode == 0
            r = go('fn main() { println("none") }', "one", opt=opt)
            assert (r.returncode, r.stdout) == (0, "none\n"), r.stderr
            r = go("fn main(args: Vec<str>) { println(args[1]) }", "one", opt=opt)
            assert r.returncode == 104 and "FAIL m.rama:1: index 1 is outside of the list, which has 1 item" in r.stderr, r.stderr
        r = go('println(f"{args.len()} {args[0]}")', "word") # a script
        assert r.stdout == "1 word\n", r.stderr
        for code in ("fn main(n: i64) { }", "fn main(args: Vec<str>, n: i64) { }", "fn main(args: Vec<i64>) { }", "fn main(args) { }"):
            r = go(code)
            assert r.returncode == 1 and "error[main_args]" in r.stderr, f"{code}: {r.stderr}"
        r = go("fn main() { println(argv(1)) }")
        assert r.returncode == 1 and "fn main(args: Vec<str>)" in r.stderr, r.stderr
    ok("`fn main()` and `fn main(args: Vec<str>)`")


def run_profile_tests(s1_bin):
    """`rama profile` must find costs that are known, and name their lines."""
    if ON_FREEBSD or int(open("/proc/sys/kernel/perf_event_paranoid").read()) > 2:
        print("  [skip] rama profile: this system does not allow to watch programs")
        return
    with tempfile.TemporaryDirectory() as td:
        def profile(name, text, *options):
            src = os.path.join(td, name + ".rama")
            with open(src, "w") as f:
                f.write(text)
            out = os.path.join(td, name + ".json")
            r = run([s1_bin, "profile", *options, "-o", out, src], cwd=RAMA_DIR)
            assert r.returncode == 0, f"profile {name}: {r.stdout} {r.stderr}"
            with open(out) as f:
                return json.load(f), src, r
        def function(d, name):
            return next(f for f in d["functions"] if f["name"] == name)

        # Three times as much work in `slow` as in `fast`, which is inlined or not
        d, src, r = profile("cpu", """fn step(x: i64) -> i64 = (x * 1103515245 + 12345) & 2147483647

fn slow(n: i64) -> i64 {
    mut x = 1
    for _ in 0..n * 3 { x = step(x) }
    return x
}

fn fast(n: i64) -> i64 {
    mut x = 2
    for _ in 0..n { x = step(x) }
    return x
}

fn both(n: i64) -> i64 = slow(n) + fast(n)

fn main() { println(f"{both(60000000)}") }
""")
        assert r.stdout.strip().isdigit(), r.stdout
        all_time = d["events"]["cpu"]
        share = lambda name: function(d, name)["with_calls"] / all_time
        assert 0.70 < share("slow") < 0.80, share("slow")
        assert 0.20 < share("fast") < 0.30, share("fast")
        assert share("both") > 0.97 and share("main") > 0.97, (share("both"), share("main"))
        lines = {(l["file"], l["line"]) for l in d["lines"][:4]}
        assert all(f == src for f, _ in lines) and lines & {(src, 1), (src, 5)}, lines
        assert function(d, "slow")["line"] == 3

        # Two versions: the same one has no clear difference in its instructions, one with half of the work has
        old, new = os.path.join(td, "old.rama"), os.path.join(td, "new.rama")
        for path, n in ((old, 20000000), (new, 10000000)):
            with open(path, "w") as f:
                f.write(f"""fn work(n: i64) -> i64 {{
    mut x = 1
    for _ in 0..n {{ x = (x * 1103515245 + 12345) & 2147483647 }}
    return x
}}

fn main() {{ println(f"{{work({n})}}") }}
""")
        r = run([s1_bin, "profile", "--against", old, new], cwd=RAMA_DIR)
        rows = {line.split()[0]: line for line in r.stderr.splitlines() if line.strip()}
        assert r.returncode == 0 and "less" in rows["processors"], f"{r.stdout} {r.stderr}"
        assert r.stderr.rstrip().endswith("  work"), r.stderr
        r = run([s1_bin, "profile", "--against", old, old], cwd=RAMA_DIR)
        assert r.returncode == 0 and "no function differs clearly" in r.stderr, r.stderr
        r = run([s1_bin, "profile", "--against", old, os.path.join(td, "missing.rama")], cwd=RAMA_DIR)
        assert r.returncode != 0 and "missing.rama" in r.stderr, r.stderr

        # Memory: 80 MB in one piece, and 1,000,000 points of 16 bytes in a list of addresses
        d, src, r = profile("memory", """struct Point { x: i64, y: i64 }

fn table() -> Vec<i64> = Vec.zeros(10000000)

fn points(n: i64) -> Vec<Point> {
    let out = Vec<Point>.with_cap(n)
    for i in 0..n { out.push(Point { x: i, y: i }) }
    return out
}

fn main() { println(f"{table().len() + points(1000000).len()}") }
""", "--memory")
        calls = d["calls"]
        def inside(name, kind):
            return sum(c["all"][kind] for c in calls if c["name"] == name)
        assert 79e6 < inside("table", 2) < 81e6, inside("table", 2)
        assert 23e6 < inside("points", 2) < 25e6, inside("points", 2)
        assert 100e6 < d["totals"][2] < 110e6, d["totals"]

        # Threads, where they wait, and a deep recursion
        d, src, r = profile("threads", """use std/clock
use std/sync

fn spin(n: i64) -> i64 {
    mut s = 0
    for i in 0..n * 100000000 { s += i % 1000003 }
    return s
}

fn nap(ms: i64) -> i64 {
    SystemClock.sleep_ns(ms * 1000000)
    return 0
}

fn deep(n: i64) -> i64 = if n == 0 { spin(1) } else { deep(n - 1) + 1 }

fn main() {
    let a = Task.spawn(spin, 1)
    let b = Task.spawn(nap, 300)
    let c = deep(40)
    println(f"{a.join() + b.join() + c}")
}
""")
        assert len(d["threads"]) == 3, d["threads"]
        calls = d["calls"]
        assert 0.25e9 < inside("nap", 1) < 0.35e9, inside("nap", 1)
        deep = [c for c in calls if c["name"] == "deep"]
        assert len(deep) == 1, deep
        assert 0.35 < deep[0]["all"][0] / d["totals"][0] < 0.65, deep
        up = calls[deep[0]["up"]]
        assert up["name"] == "main", up

        page = os.path.join(td, "page.html")
        r = run([s1_bin, "profile", "-o", page, src], cwd=RAMA_DIR)
        assert r.returncode == 0, r.stderr
        text = open(page).read()
        data = text.split('id="data">', 1)[1].split("</script>", 1)[0]
        assert json.loads(data)["sources"][src].startswith("use std/clock")
        r = run([s1_bin, "profile", src], cwd=RAMA_DIR)
        assert "=== rama profile:" in r.stderr and "where threads wait" in r.stderr and "nap" in r.stderr, r.stderr
        bad = run([s1_bin, "profile", "-o", "x.txt", src], cwd=RAMA_DIR)
        assert bad.returncode == 2 and ".html or .json" in bad.stderr, bad.stderr
        ok("rama profile: time, memory, and waiting by function, line, and call")

        # Reports while the program runs: the page says so, and the last one does not
        src, page = os.path.join(td, "live.rama"), os.path.join(td, "live.html")
        with open(src, "w") as f:
            f.write("""fn work(n: i64) -> i64 {
    mut x = 1
    for i in 0..n { x = x * 31 + i }
    return x
}

fn main() {
    let t = clock_ns()
    mut x = 0
    while clock_ns() - t < 5000000000 { x += work(100000) }
    println(f"{x & 1}")
}
""")
        p = subprocess.Popen([s1_bin, "profile", "--live", "-o", page, src], cwd=RAMA_DIR, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        early = ""
        while p.poll() is None:
            if not early and os.path.exists(page):
                with open(page) as f: early = f.read()
            time.sleep(0.05)
        with open(page) as f: last = f.read()
        assert p.returncode == 0 and 'data-live="1"' in early and '"work"' in early, f"no report while the program runs: {p.stderr.read()}"
        assert 'data-live="1"' not in last and '"work"' in last and os.listdir(td).count("live.html.part") == 0
        r = run([s1_bin, "profile", "--live", "--cpu", src], cwd=RAMA_DIR)
        assert r.returncode == 0 and r.stderr.count("=== rama profile") >= 2 and "exit code" not in r.stderr, r.stdout + r.stderr
        ok("rama profile --live: reports while the program runs")


def main():
    print(f"=== Running Rama v0.4 Test Suite ({s1_bin}) ===")

    # 0. Lean stage0 & minimal-core structural invariants
    for forbidden in ("sql.c", "forge.c", "repl.c", "doc.c", "bench_tool.c", "pkg.c"):
        assert not os.path.exists(os.path.join(RAMA_DIR, "stage0", forbidden)), f"non-compiler C file left in stage0/: {forbidden}"
    assert not os.path.exists(os.path.join(RAMA_DIR, "ext", "d2")), "ext/d2 should not live in core"
    prelude_txt = open(os.path.join(RAMA_DIR, "std", "prelude.rama")).read()
    assert "json_parse" not in prelude_txt and "str_escape_xml" not in prelude_txt, "JSON/XML should not live in std/prelude.rama"
    for root_dir, _, files in os.walk(os.path.join(RAMA_DIR, "ext")):
        for fn in files:
            assert not fn.endswith((".c", ".so")), f"forbidden C plugin artifact in ext/: {root_dir}/{fn}"
    ok("lean stage0 + minimal core (no C app bloat, no ext/d2, no JSON/XML in prelude, zero C/.so plugins)")

    # 1. Core multi-paradigm + incremental in-place ELF patching
    with tempfile.TemporaryDirectory() as td:
        out = os.path.join(td, "test_paradigms")
        r = run([s1_bin, "prove", f"{RAMA_DIR}/tests/test_paradigms.rama"], cwd=RAMA_DIR)
        assert r.returncode == 0 and "0 axiom(s), 0 hole(s)" in r.stdout, f"prove failed: {r.stdout} {r.stderr}"
        ok(r.stdout.strip())

        r = run([s1_bin, "build", f"{RAMA_DIR}/tests/test_paradigms.rama", "-o", out], cwd=RAMA_DIR)
        assert r.returncode == 0, f"build failed: {r.stderr}"
        r = run([out])
        assert r.returncode == 0 and "ALL CORE PARADIGM TESTS PASSED" in r.stdout, f"exec failed: {r.stdout} {r.stderr}"
        ok("test_paradigms static ELF64 build & run")

        inc_src = os.path.join(td, "inc.rama")
        inc_out = os.path.join(td, "inc_bin")
        with open(inc_src, "w") as f:
            f.write(
                "struct Pair { a: i64, b: i64 }\n"
                "fn make_sum(x: i64) -> i64 { let p = Pair { a: x, b: 10 }; return p.a + p.b }\n"
                "fn main() -> i64 { print_int(make_sum(32)); return 0 }\n"
            )
        r = run([s1_bin, "build", "--allow-unformatted", inc_src, "-o", inc_out, "--incremental", "--stats"], cwd=RAMA_DIR)
        assert r.returncode == 0 and run([inc_out]).stdout.strip() == "42"
        with open(inc_src, "w") as f:
            f.write(
                "struct Pair { a: i64, b: i64 }\n"
                "fn make_sum(x: i64) -> i64 { let p = Pair { a: x, b: 68 }; return p.a + p.b }\n"
                "fn main() -> i64 { print_int(make_sum(32)); return 0 }\n"
            )
        r = run([s1_bin, "build", "--allow-unformatted", inc_src, "-o", inc_out, "--incremental", "--stats"], cwd=RAMA_DIR)
        assert r.returncode == 0 and "incremental: 1/" in r.stderr and "patched in-place" in r.stderr, f"inc patch failed: {r.stderr}"
        assert run([inc_out]).stdout.strip() == "100"
        ok("incremental in-place ELF64 slot patching with rt_alloc relocation (42 -> 100)")

    # 2. Homoiconic CPU + GPU parity test
    r = run([SEED, "run", f"{RAMA_DIR}/tests/test_gpu_homoiconic.rama"], cwd=RAMA_DIR)
    assert r.returncode == 0 and "HOMOICONIC CPU+GPU PARITY VERIFIED" in r.stdout, f"GPU test failed: {r.stdout} {r.stderr}"
    dev_line = [l for l in r.stdout.splitlines() if "GPU Device:" in l][0]
    ok(f"test_gpu_homoiconic ({dev_line}, 65536 elements + edge cases, 0 mismatches)")

    # 3. Ownership, borrow, region, extension, proof, and codegen break-gates
    check_negative("use_after_move", "fn main() -> i64 { let own x = 1; let y = move x; return x }", "use_after_move")
    check_negative("immutable_assign", "fn main() -> i64 { let x = 1; x = 2; return x }", "immutable_assign")
    mut_comp = s1_bin
    check_negative("range_value", "fn main() { let r = (0..3) }", "range_value", compiler=mut_comp)
    check_negative("let_mut_rejected", "fn main() { let mut x = 1; x += 1 }", "let_mut", compiler=mut_comp)
    check_negative("aliased_mut_borrow", "fn swap(mut a: i64, mut b: i64) -> i64 { return a + b }\nfn main() -> i64 { mut x = 1; return swap(mut x, mut x) }", "aliased_mut_borrow")
    check_negative("region_escape", "trusted fn bad() -> ptr { region r { let p = ds_alloc(16); return p } }\nfn main() -> i64 { return 0 }", "region_escape")
    check_negative("checkfree_unproven_index", "checkfree fn bad(xs: ptr, k: i64) -> i64 { return xs[k] }\nfn main() -> i64 { return 0 }", "checkfree_violation")
    check_negative("missing_provider", "proto Clock { fn now() -> i64 }\nfn f() -> i64 needs { Clock } { return 1 }\nfn main() -> i64 { return f() }", "missing_provider")
    check_negative("impl_missing_method", "proto T { fn a(x: i64) -> i64; fn b(x: i64) -> i64 }\nstruct S { v: i64 }\nimpl T for S { fn a(x: i64) -> i64 { return x } }\nfn main() -> i64 { return 0 }", "missing_method")
    check_negative("impl_needs_more", "proto A { fn fa() -> i64 }\nproto B { fn fb() -> i64 }\nproto T { fn m(x: i64) -> i64 needs { A } }\nstruct S { v: i64 }\nimpl T for S { fn m(x: i64) -> i64 needs { B } { return x } }\nfn main() -> i64 { return 0 }", "extra_need")
    check_negative("impl_needs_more_in_its_code", "proto A { fn fa() -> i64 }\nproto B { fn fb() -> i64 }\nproto T { fn m(x: i64) -> i64 needs { A } }\nstruct S { v: i64 }\nimpl T for S { fn m(x: i64) -> i64 { return B.fb() } }\nfn main() -> i64 { return 0 }", "extra_need")
    check_negative("impl_needs_more_than_nothing", "proto A { fn fa() -> i64 }\nproto B { fn fb() -> i64 }\nproto T { fn m(x: i64) -> i64 needs { } }\nstruct S { v: i64 }\nimpl T for S { fn m(x: i64) -> i64 { return B.fb() } }\nfn main() -> i64 { return 0 }", "extra_need")
    check_negative("non_exhaustive_match", "enum Color { Red, Green, Blue }\nfn f(c: Color) -> i64 { match c { Red => 1, Green => 2 } }\nfn main() -> i64 { return 0 }", "non_exhaustive_match")
    check_negative("unproved_ext_fail_closed", "use bad_ext\nfn main() -> i64 { return 0 }", "ext_proof_failed", files={
        "bad_ext.rama": 'proof bogus() : Eq(1, 2) { sorry }\npub comptime fn ext_check(src: str) -> str { return "" }\n'})

    run_proof_break_gates(s1_bin)
    run_codegen_and_string_regressions(s1_bin)
    run_versioned_ext_coexistence(s1_bin)
    run_module_prefix_tests()

    # 4. Self-hosted 3-stage bit-identical bootstrap + full parity on self-hosted ramac2
    with tempfile.TemporaryDirectory() as td:
        b1 = os.path.join(td, "ramac1")
        b2 = os.path.join(td, "ramac2")
        b3 = os.path.join(td, "ramac3")
        assert run([SEED, "build", f"{RAMA_DIR}/stage1/compiler.rama", "-o", b1], cwd=RAMA_DIR).returncode == 0
        assert run([b1, "build", f"{RAMA_DIR}/stage1/compiler.rama", "-o", b2], cwd=RAMA_DIR).returncode == 0
        assert run([b2, "build", f"{RAMA_DIR}/stage1/compiler.rama", "-o", b3], cwd=RAMA_DIR).returncode == 0
        with open(b2, "rb") as f2, open(b3, "rb") as f3:
            assert f2.read() == f3.read(), "bootstrap fixed-point mismatch: ramac2 != ramac3"
            f2.seek(0)
            with open(s1_bin, "rb") as f1: assert f1.read() == f2.read(), "stage1/rama was not built from the sources in stage1/"
        ok("the seed builds stage1/, which builds itself bit for bit, and stage1/rama is that compiler")

        # Polyglot single-file interop (Lisp + ML + JSON/jq + XML + Typed SQL + Goose + Blood + Datalog + Proofs)!
        label, comp = "stage1", s1_bin
        rp = run([comp, "run", f"{RAMA_DIR}/tests/test_polyglot_dsl.rama"], cwd=RAMA_DIR)
        assert rp.returncode == 0 and 'polyglot ok=1 f5=120 comb=130 cls=21 lisp=42 ml=14 json=["core","gpu"] xml=rama/self-hosted sql=Rama' in rp.stdout, f"polyglot {label} failed: {rp.stdout} {rp.stderr}"
        ok(f"polyglot single-file interop on {label} (all 7 versioned extensions + Datalog + Proofs)")

        # Pure-Rama proof witness checker + spec linter + mutation fuzzer (tools/spec_fuzz.rama)
        specs = [
            "spec/rama_spec.rama",
            "spec/canonical_proofs.rama",
            "spec/grammar_spec.rama",
            "spec-self/core_spec.rama",
            "apps/git/spec.rama",
            "apps/rune/spec.rama",
            "apps/sql/spec.rama",
            "ext/atelier/0.1.0/ext.rama",
            "ext/ml/0.1.0/ext.rama",
            "examples/paths.rama",
            "ext/sql/0.1.0/ext.rama",
            "ext/xml/0.1.0/ext.rama",
        ]
        rfz = run([b2, "run", "tools/spec_fuzz.rama", "--", "--strict-lint", "--rama", b2] + specs, cwd=RAMA_DIR, timeout=90)
        assert rfz.returncode == 0, f"spec_fuzz failed:\n{rfz.stdout}\n{rfz.stderr}"
        assert rfz.stdout.count("[spec_fuzz] PASS") == len(specs), f"unexpected spec_fuzz output:\n{rfz.stdout}"
        ok(f"tools/spec_fuzz.rama --strict-lint passed all {len(specs)} specs/extensions (0 warnings, 100% mutants killed)")

        # The logo is drawn by a program
        os.makedirs(os.path.join(td, "art"), exist_ok=True)
        rlogo_run = run([b2, "run", os.path.join(RAMA_DIR, "art/rama_wordmark.rama")], cwd=td)
        assert rlogo_run.returncode == 0, f"art/rama_wordmark.rama failed: {rlogo_run.stderr}"
        for name in ["rama_wordmark.svg", "rama_mark.svg"]:
            assert open(os.path.join(td, "art", name)).read() == open(os.path.join(RAMA_DIR, "art", name)).read(), f"art/{name} is not what art/rama_wordmark.rama draws"
        ok("art/rama_wordmark.rama draws art/rama_wordmark.svg and art/rama_mark.svg")

        # Pure-Rama Rune UI framework & demo apps (hello + studio headless tests, SVG, CPU PPM, JSON ARIA tree)
        r_hello1 = run([b2, "run", "apps/rune/examples/hello.rama", "--", "--test"], cwd=RAMA_DIR)
        assert r_hello1.returncode == 0 and "delta=16.0pt, idle=true" in r_hello1.stdout, f"rune hello stage1 failed: {r_hello1.stdout} {r_hello1.stderr}"
        r_st1 = run([b2, "run", "apps/rune/examples/studio.rama", "--", "--test"], cwd=RAMA_DIR)
        assert r_st1.returncode == 0 and "PASS WCAG>=4.5:1" in r_st1.stdout and "idle=true" in r_st1.stdout, f"rune studio failed: {r_st1.stdout} {r_st1.stderr}"
        st_svg = os.path.join(td, "studio_dark.svg")
        st_light = os.path.join(td, "studio_light.svg")
        st_ppm = os.path.join(td, "studio.ppm")
        st_tree = os.path.join(td, "studio_tree.json")
        assert run([b2, "run", "apps/rune/examples/studio.rama", "--", "--snap", st_svg, "--snap-ppm", st_ppm, "--tree", st_tree], cwd=RAMA_DIR).returncode == 0
        assert run([b2, "run", "apps/rune/examples/studio.rama", "--", "--scene", "light", "--snap", st_light], cwd=RAMA_DIR).returncode == 0
        assert open(st_svg).read() == open(os.path.join(RAMA_DIR, "apps/rune/examples/studio_dark.svg")).read(), "studio_dark.svg drifted!"
        assert open(st_light).read() == open(os.path.join(RAMA_DIR, "apps/rune/examples/studio_light.svg")).read(), "studio_light.svg drifted!"
        ppm_data = open(st_ppm, "rb").read()
        assert ppm_data.startswith(b"P6\n880 608\n255\n") and len(ppm_data) == len(b"P6\n880 608\n255\n") + 880 * 608 * 3
        tree_obj = json.load(open(st_tree))
        assert tree_obj["width"] == 880 and tree_obj["height"] == 608 and tree_obj["active_springs"] == 0
        assert any(nd["role"] == "switch" for nd in tree_obj["nodes"])
        assert run([b2, "run", "apps/rune/examples/hello.rama", "--", "--bogus"], cwd=RAMA_DIR).returncode == 2
        assert run([b2, "run", "apps/rune/examples/studio.rama", "--", "--snap"], cwd=RAMA_DIR).returncode == 2
        assert run([b2, "run", "apps/rune/examples/studio.rama", "--", "--port", "99999"], cwd=RAMA_DIR).returncode == 2
        assert run([b2, "run", "apps/rune/examples/studio.rama", "--", "--scene", "nope", "--snap", st_svg], cwd=RAMA_DIR).returncode == 2
        ok("apps/rune (Rama-Rune UI): hello & studio headless tests, springs, WCAG>=4.5:1, SVG/CPU-PPM/JSON ARIA tree")

        # Break-gate for spec_fuzz: a deliberately weak spec where a mutant survives must FAIL!
        weak_spec = os.path.join(td, "weak.rama")
        with open(weak_spec, "w") as f:
            f.write(
                "inductive Pair { Mk(a: i64, b: i64) }\n"
                "total fn score(p: Pair) -> i64 { match p { Mk(a, b) => a + b } }\n"
                "proof weak_goal(a: i64, b: i64) : Eq(score(Mk(a, b)), score(Mk(a, b))) { refl }\n"
            )
        rfz_bad = run([b2, "run", "tools/spec_fuzz.rama", "--", "--strict-lint", "--rama", b2, weak_spec], cwd=RAMA_DIR)
        assert rfz_bad.returncode != 0 and "SURVIVED" in rfz_bad.stdout and "tautology" in rfz_bad.stdout, f"spec_fuzz failed to catch weak spec:\n{rfz_bad.stdout}"
        ok("break-gate: tools/spec_fuzz.rama catches surviving mutant + parameterized tautology in weak spec")

        # Pure-Rama multi-format syntax generator (tools/syntax_gen.rama) determinism, drift, & zero-backspace check
        ed_tmp = os.path.join(td, "editors_gen")
        rsg = run([b2, "run", "tools/syntax_gen.rama", "--", ed_tmp], cwd=RAMA_DIR)
        assert rsg.returncode == 0, f"syntax_gen failed: {rsg.stdout} {rsg.stderr}"
        for rel in (
            "tree-sitter/grammar.js",
            "tree-sitter/queries/highlights.scm",
            "textmate/rama.tmLanguage.json",
            "zed/extension.toml",
            "zed/languages/rama/highlights.scm",
            "nvim/ftdetect/rama.lua",
            "nvim/lsp/rama.lua",
            "sublime/Rama.tmLanguage",
            "emacs/rama-mode.el",
        ):
            g1 = open(os.path.join(ed_tmp, rel)).read()
            g2 = open(os.path.join(RAMA_DIR, "editors", rel)).read()
            assert g1 == g2, f"editors/{rel} drifted from tools/syntax_gen.rama"
        tm_parsed = json.load(open(os.path.join(ed_tmp, "textmate/rama.tmLanguage.json")))
        tm_raw = json.dumps(tm_parsed)
        with open(os.path.join(ed_tmp, "sublime/Rama.tmLanguage"), "rb") as f: assert plistlib.load(f)["scopeName"] == "source.rama"
        assert "\\u0008" not in tm_raw and "\x08" not in open(os.path.join(ed_tmp, "emacs/rama-mode.el")).read(), "backspace escape bug in generated syntax files!"
        ok("tools/syntax_gen.rama generates deterministic Tree-sitter, TextMate, Zed, Neovim, Emacs with 0 drift and valid escapes")

        # Pure-Rama Git compiled by self-hosted ramac2 + git fsck --full
        rgit = os.path.join(td, "rama-git")
        r = run([b2, "build", f"{RAMA_DIR}/apps/git/main.rama", "-o", rgit], cwd=RAMA_DIR)
        assert r.returncode == 0, f"rama-git build failed: {r.stderr}"
        repo = os.path.join(td, "repo")
        os.makedirs(repo)
        assert run([rgit, "init"], cwd=repo).returncode == 0
        with open(os.path.join(repo, "hello.txt"), "w") as f:
            f.write("line1\nline2\n")
        assert run([rgit, "hash-object", "hello.txt"], cwd=repo).stdout.strip() == run(["git", "hash-object", "hello.txt"], cwd=repo).stdout.strip()
        assert run([rgit, "add", ".git/HEAD"], cwd=repo).returncode != 0
        assert run([rgit, "add", "../outside"], cwd=repo).returncode != 0
        assert run([rgit, "add", "./hello.txt"], cwd=repo).returncode == 0
        assert "staged:" in run([rgit, "status"], cwd=repo).stdout
        assert run([rgit, "commit", "-m", "c1"], cwd=repo).returncode == 0
        with open(os.path.join(repo, "hello.txt"), "w") as f:
            f.write("line1\nchanged\n")
        assert "- line1\n- line2\n+ line1\n+ changed\n" in run([rgit, "diff"], cwd=repo).stdout
        with open(os.path.join(repo, "hello.txt"), "w") as f:
            f.write("line1\nline2\n")
        assert run([rgit, "branch", "feat/v1"], cwd=repo).returncode == 0
        with open(os.path.join(repo, "extra.txt"), "w") as f:
            f.write("extra\n")
        assert run([rgit, "add", "extra.txt"], cwd=repo).returncode == 0
        assert run([rgit, "commit", "-m", "c2"], cwd=repo).returncode == 0
        os.remove(os.path.join(repo, "extra.txt"))
        assert "deleted:" in run([rgit, "status"], cwd=repo).stdout
        with open(os.path.join(repo, "extra.txt"), "w") as f:
            f.write("extra\n")
        assert run([rgit, "checkout", "feat/v1"], cwd=repo).returncode == 0
        assert not os.path.exists(os.path.join(repo, "extra.txt"))
        assert run(["git", "fsck", "--full"], cwd=repo).returncode == 0
        assert run(["git", "status", "--porcelain"], cwd=repo).stdout.strip() == ""
        # Names in `packed-refs`, commits without changes, deleted files, and linked folders
        tip = run(["git", "rev-parse", "HEAD"], cwd=repo).stdout
        assert run(["git", "pack-refs", "--all", "--prune"], cwd=repo).returncode == 0
        assert sorted(run([rgit, "branch"], cwd=repo).stdout.split("\n")) == ["", "  main", "* feat/v1"]
        r = run([rgit, "commit", "-m", "no changes"], cwd=repo)
        assert r.returncode != 0 and "nothing staged" in r.stderr and run(["git", "rev-parse", "HEAD"], cwd=repo).stdout == tip
        outside = os.path.join(td, "git_outside")
        os.makedirs(outside)
        with open(os.path.join(outside, "note.txt"), "w") as f: f.write("keep\n")
        os.symlink(outside, os.path.join(repo, "linked"))
        for command in ("add", "rm"):
            r = run([rgit, command, "linked/note.txt"], cwd=repo)
            assert r.returncode != 0 and "beyond a symbolic link" in r.stderr, r.stderr
        assert os.path.exists(os.path.join(outside, "note.txt"))
        os.remove(os.path.join(repo, "linked"))
        with open(os.path.join(repo, "extra.txt"), "w") as f: f.write("extra\n")
        assert run([rgit, "add", "extra.txt"], cwd=repo).returncode == 0
        assert run([rgit, "commit", "-m", "c3"], cwd=repo).returncode == 0
        assert run(["git", "rev-parse", "HEAD~1"], cwd=repo).stdout == tip, "the commit lost its parent"
        os.remove(os.path.join(repo, "extra.txt"))
        assert run([rgit, "add", "extra.txt"], cwd=repo).returncode == 0
        assert run(["git", "status", "--porcelain"], cwd=repo).stdout == "D  extra.txt\n"
        assert run([rgit, "add", "never.txt"], cwd=repo).returncode != 0
        assert run([rgit, "commit", "-m", "c4"], cwd=repo).returncode == 0
        assert run(["git", "fsck", "--full"], cwd=repo).returncode == 0
        ok("rama-git reads packed branch names, stages deletions, and refuses empty commits and linked folders")
        ok("rama-git compiled by ramac2: SHA-1, path norm, staged/deleted status, diff, slash branch, checkout cleanup, git fsck --full")

        # Pure-Rama stage1 doc (CLI + HTML + live HTTP server) / wiki / ticket subcommands
        rd_spec = run([b2, "doc", "spec/rama_spec.rama"], cwd=RAMA_DIR)
        assert rd_spec.returncode == 0 and "The five pillars of Rama" in rd_spec.stdout
        rd_html = run([b2, "doc", "spec/rama_spec.rama", "--html"], cwd=RAMA_DIR)
        assert rd_html.returncode == 0 and "<table><thead>" in rd_html.stdout and "Small, uniform core" in rd_html.stdout
        rd = run([b2, "doc", "std/prelude.rama", "--symbol", "str_find_matching"], cwd=RAMA_DIR)
        assert rd.returncode == 0 and "str_find_matching" in rd.stdout
        rw = run([b2, "wiki", "list"], cwd=RAMA_DIR)
        assert rw.returncode == 0 and "Architecture" in rw.stdout
        assert run([b2, "wiki", "show", "../README"], cwd=RAMA_DIR).returncode != 0
        desk = os.path.join(td, "ticket_desk")
        os.makedirs(os.path.join(desk, "tickets"))
        with open(os.path.join(desk, "tickets/0001-first.txt"), "w") as f: f.write("ID: 0001\nSTATUS: closed\nTITLE: Ship lean Rama\n\nDone.\n")
        rt = run([b2, "ticket", "list"], cwd=desk)
        assert rt.returncode == 0 and "0001" in rt.stdout
        rts = run([b2, "ticket", "show", "0001"], cwd=desk)
        assert rts.returncode == 0 and "TITLE:" in rts.stdout
        ok("self-hosted stage1 CLI tools (doc CLI/HTML, wiki + traversal guard, ticket list/show)")

        # Live HTTP server test for pure-Rama `stage1/rama doc --serve`
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sk:
            sk.bind(("127.0.0.1", 0))
            doc_port = sk.getsockname()[1]
        doc_srv = subprocess.Popen([b2, "doc", "--serve", "--port", str(doc_port)], cwd=RAMA_DIR, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 5.0
            body_idx = ""
            while time.monotonic() < deadline:
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{doc_port}/", timeout=1.0) as resp:
                        body_idx = resp.read().decode("utf-8")
                        break
                except Exception:
                    time.sleep(0.05)
            assert "Rama Documentation Server" in body_idx, f"doc server index failed: {body_idx[:200]}"
            for route, needle in [
                ("/spec", "The five pillars of Rama"),
                ("/spec", "<table><thead>"),
                ("/proofs", "Pythagorean theorem"),
                ("/art", "Rama logo"),
                ("/art/rama_wordmark.svg", "<svg xmlns="),
                ("/art/rama_mark.svg", "<svg xmlns="),
                ("/definition", "Five pillars"),
                ("/ext", "Literate Documentation"),
                ("/ext/ml", "OCaml in Rama"),
                ("/ext/ml@0.1.0", "OCaml in Rama"),
                ("/ext/flow", "data streams in one loop"),
                ("/ext/atelier", "Declarative Vector Graphics"),
            ]:
                with urllib.request.urlopen(f"http://127.0.0.1:{doc_port}{route}", timeout=2.0) as resp:
                    assert resp.status == 200 and needle in resp.read().decode("utf-8")
            # Invalid port must be rejected fail-closed
            assert run([b2, "doc", "--serve", "--port", "70000"], cwd=RAMA_DIR).returncode != 0
            # Malformed HTTP request -> 400; POST -> 405
            with socket.create_connection(("127.0.0.1", doc_port), timeout=2.0) as s400:
                s400.sendall(b"BADREQUEST\r\n\r\n")
                assert b"400 Bad Request" in s400.recv(512)
            with socket.create_connection(("127.0.0.1", doc_port), timeout=2.0) as s405:
                s405.sendall(b"POST / HTTP/1.1\r\nHost: localhost\r\n\r\n")
                assert b"405 Method Not Allowed" in s405.recv(512)
            # Traversal attempt must return 404
            got_404 = False
            try:
                urllib.request.urlopen(f"http://127.0.0.1:{doc_port}/file/../.git/HEAD", timeout=2.0)
            except urllib.error.HTTPError as e:
                got_404 = (e.code == 404)
            assert got_404, "doc server failed to reject path traversal with 404"
            ok("self-hosted pure-Rama `rama doc --serve` HTTP server (/, /spec, /proofs, /art, /art/rama_wordmark.svg, 400/405/404 guards)")
        finally:
            if doc_srv.poll() is None:
                doc_srv.terminate()
                try:
                    doc_srv.wait(timeout=5)
                except Exception:
                    doc_srv.kill()

        run_lsp_tests(b2, td)
        run_lsp_question_tests(b2)
        run_rune_example_tests(b2, td)
        run_rune_gpu_tests(b2, td)

    # 5. Multi-arch target backends (AArch64, RISC-V 64, WASM32, PTX, SPIR-V) + stage1 incremental ELF patching + large impl
    with tempfile.TemporaryDirectory() as td:
        t_src = os.path.join(td, "t.rama")
        with open(t_src, "w") as f:
            f.write("fn main() -> i64 {\n    let a = 20\n    let b = 22\n    return a + b\n}\n")
        label, comp = "stage1", s1_bin
        arm_bin = os.path.join(td, f"t_{label}_arm64")
        rv_bin = os.path.join(td, f"t_{label}_rv64")
        wasm_bin = os.path.join(td, f"t_{label}.wasm")
        ptx_file = os.path.join(td, f"t_{label}.ptx")
        assert run([comp, "build", "--allow-unformatted", t_src, "--no-prelude", "--target", "aarch64-linux", "-o", arm_bin]).returncode == 0
        assert "AArch64" in run(["readelf", "-h", arm_bin]).stdout
        assert run([comp, "build", "--allow-unformatted", t_src, "--no-prelude", "--target", "riscv64-embedded", "-o", rv_bin]).returncode == 0
        assert "RISC-V" in run(["readelf", "-h", rv_bin]).stdout
        assert run([comp, "build", "--allow-unformatted", t_src, "--target", "wasm32", "-o", wasm_bin]).returncode == 0
        assert "i64.add" in run(["llvm-objdump", "-d", wasm_bin]).stdout
        assert run([comp, "build", "--allow-unformatted", t_src, "--no-prelude", "--target", "ptx", "-o", ptx_file]).returncode == 0
        if os.path.exists("/opt/cuda/bin/ptxas"):
            cubin = os.path.join(td, f"t_{label}.cubin")
            assert run(["/opt/cuda/bin/ptxas", "-arch=sm_80", ptx_file, "-o", cubin]).returncode == 0
        if label == "stage1":
            spv_file = os.path.join(td, "t_stage1.spv")
            assert run([comp, "build", "--allow-unformatted", t_src, "--no-prelude", "--target", "spirv", "-o", spv_file]).returncode == 0
            with open(spv_file, "rb") as sf:
                assert sf.read(4) == b"\x03\x02\x23\x07"
            if shutil.which("spirv-val"):
                assert run(["spirv-val", spv_file]).returncode == 0
            # Stage1 deeper multi-arch checks: FP-relative locals, 64-bit & negative immediates, div/rem, @gpu saxpy, unsupported op error
            t_deep = os.path.join(td, "t_deep.rama")
            with open(t_deep, "w") as f:
                f.write("fn main() -> i64 {\n    let a = 20\n    let b = 22\n    let c = -5\n    let d = 5000000000\n    return ((a + b) % 10) + (d / 1000000000) + c\n}\n")
            arm_d = os.path.join(td, "t_deep_arm64")
            rv_d = os.path.join(td, "t_deep_rv64")
            wasm_d = os.path.join(td, "t_deep.wasm")
            assert run([comp, "build", "--allow-unformatted", t_deep, "--no-prelude", "--target", "aarch64-linux", "-o", arm_d]).returncode == 0
            assert run([comp, "build", "--allow-unformatted", t_deep, "--no-prelude", "--target", "riscv64-embedded", "-o", rv_d]).returncode == 0
            assert run([comp, "build", "--allow-unformatted", t_deep, "--target", "wasm32", "-o", wasm_d]).returncode == 0
            w_dis = run(["llvm-objdump", "-d", wasm_d]).stdout
            assert "5000000000" in w_dis and "i64.rem_s" in w_dis and "i64.div_s" in w_dis, w_dis
            if shutil.which("llvm-mc"):
                a64_raw = open(arm_d, "rb").read()[256:]
                a64_dis = subprocess.run(["llvm-mc", "--disassemble", "--triple=aarch64-linux-gnu"], input=" ".join(f"0x{b:02x}" for b in a64_raw) + "\n", capture_output=True, text=True, check=True).stdout
                assert "sdiv" in a64_dis and "msub" in a64_dis and "lsl #32" in a64_dis and "ret" in a64_dis, a64_dis
                rv_raw = open(rv_d, "rb").read()[256:]
                rv_dis = subprocess.run(["llvm-mc", "--disassemble", "--triple=riscv64-unknown-elf", "--mattr=+m"], input=" ".join(f"0x{b:02x}" for b in rv_raw) + "\n", capture_output=True, text=True, check=True).stdout
                assert "(s0)" in rv_dis and "div" in rv_dis and "rem" in rv_dis and "slli" in rv_dis, rv_dis
            gpu_src = os.path.join(td, "g_saxpy.rama")
            with open(gpu_src, "w") as f:
                f.write("@gpu\nfn saxpy() -> i64 {\n    let x = load(0, gid)\n    let y = load(1, gid)\n    let s = x * 3 + y\n    return s / 2\n}\n")
            g_ptx = os.path.join(td, "g_saxpy.ptx")
            g_spv = os.path.join(td, "g_saxpy.spv")
            assert run([comp, "build", "--allow-unformatted", gpu_src, "--no-prelude", "--target", "ptx", "-o", g_ptx]).returncode == 0
            ptx_txt = open(g_ptx).read()
            assert "ld.global.u32" in ptx_txt and "mul.lo.u32" in ptx_txt and "div.s32" in ptx_txt
            if os.path.exists("/opt/cuda/bin/ptxas"):
                assert run(["/opt/cuda/bin/ptxas", "-arch=sm_80", g_ptx, "-o", os.path.join(td, "g_saxpy.cubin")]).returncode == 0
            assert run([comp, "build", "--allow-unformatted", gpu_src, "--no-prelude", "--target", "spirv", "-o", g_spv]).returncode == 0
            if shutil.which("spirv-val"):
                assert run(["spirv-val", g_spv]).returncode == 0
            bad_op_src = os.path.join(td, "bad_op.rama")
            with open(bad_op_src, "w") as f:
                f.write("fn main() -> i64 {\n    return 1 << 2\n}\n")
            rb_op = run([comp, "build", "--allow-unformatted", bad_op_src, "--no-prelude", "--target", "riscv64-embedded", "-o", os.path.join(td, "bad_op")])
            assert rb_op.returncode != 0 and "unsupported_op" in (rb_op.stdout + rb_op.stderr)
            rb_tgt = run([comp, "build", "--allow-unformatted", t_src, "--no-prelude", "--target", "bogus-arch", "-o", os.path.join(td, "bad_t")])
            assert rb_tgt.returncode != 0 and "unknown_target" in (rb_tgt.stdout + rb_tgt.stderr)
        ok("multi-arch targets verified (aarch64-linux, riscv64-embedded, wasm32, ptx + stage1 spirv, FP-locals, 64-bit imms, @gpu saxpy)")

        # Stage1 incremental ELF64 in-place slot patching (cold -> noop -> 1-fn patch w/ alloc+ds_alloc+provide+str -> multi-fn patch -> -O0 invalidation -> non-inc stale cache cleanup -> corrupt cache recovery -> slot-overflow / new-str / sig fallbacks)
        inc_s1 = os.path.join(td, "inc_s1.rama")
        inc_out = os.path.join(td, "inc_s1_bin")
        inc_cache = inc_out + ".ramacache"
        def write_inc_s1(val, val2=5, tag_lit='"OK"', extra_param="", extra_call="", extra_body="", arg0=10):
            with open(inc_s1, "w") as f:
                f.write(
                    f"proto Adder {{\n    fn add_one(x: i64) -> i64\n}}\n"
                    f"struct ImplAdder {{ k: i64 }}\n"
                    f"impl Adder for ImplAdder {{\n    fn add_one(x: i64) -> i64 {{ return x + {val2} }}\n}}\n"
                    f"trusted fn helper(x: i64{extra_param}) -> i64 needs {{ Adder }} {{\n"
                    f"    let b = alloc(16)\n"
                    f"    let d = ds_alloc(16)\n"
                    f"    store64(d, 0, {val})\n"
                    f"    store64(b, 0, Adder.add_one(x) + load64(d, 0))\n"
                    f"    let t = {tag_lit}\n"
                    f"    if str_len(t) == 0 {{ return 0 }}\n"
                    f"{extra_body}"
                    f"    return load64(b, 0)\n"
                    f"}}\n"
                    f"fn main() -> i64 {{\n"
                    f"    let t = {tag_lit}\n"
                    f"    provide {{ Adder = ImplAdder }} {{\n"
                    f"        println(f\"{{t}}={{helper({arg0}{extra_call})}}\")\n"
                    f"    }}\n"
                    f"    return 0\n"
                    f"}}\n"
                )
        write_inc_s1(32, 5)
        assert run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR).returncode == 0
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "OK=47"
        r_noop = run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR)
        assert r_noop.returncode == 0 and "no-op" in (r_noop.stdout + r_noop.stderr)
        # 1-fn in-place patch with alloc + ds_alloc + service call + existing string
        write_inc_s1(90, 5)
        r_pat = run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR)
        assert r_pat.returncode == 0 and "1/" in (r_pat.stdout + r_pat.stderr) and "patched in-place" in (r_pat.stdout + r_pat.stderr)
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "OK=105"
        # Multi-function simultaneous patch (ImplAdder__add_one, helper, AND main with provide/fnaddr_pos dirty)
        write_inc_s1(80, 10, arg0=12)
        r_pat2 = run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR)
        assert r_pat2.returncode == 0 and "3/" in (r_pat2.stdout + r_pat2.stderr) and "patched in-place" in (r_pat2.stdout + r_pat2.stderr)
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "OK=102"
        # opt_lvl change (-O0) invalidates cache instead of no-op
        r_o0 = run([s1_bin, "build", "--allow-unformatted", "-O0", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR)
        assert r_o0.returncode == 0 and "no-op" not in (r_o0.stdout + r_o0.stderr)
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "OK=102"
        # Non-incremental rebuild removes stale .ramacache and future --incremental does clean full emit
        assert run([s1_bin, "build", "--allow-unformatted", inc_s1, "-o", inc_out], cwd=RAMA_DIR).returncode == 0
        assert not os.path.exists(inc_cache), "non-incremental build left stale .ramacache"
        assert run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR).returncode == 0
        # Corrupt / truncated .ramacache recovers cleanly without crashing
        with open(inc_cache, "wb") as cf:
            cf.write(b"\x32\x43\x41\x43\x41\x4d\x41\x52" + b"\xff" * 72)
        assert run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR).returncode == 0
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "OK=102"
        # Slot-overflow fallback when dirty body grows past padded slot capacity
        big_body = "".join(f"    store64(b, 0, load64(b, 0) + {k})\n" for k in range(1, 35))
        write_inc_s1(80, 10, extra_body=big_body, arg0=12)
        r_ovf = run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR)
        assert r_ovf.returncode == 0 and "patched in-place" not in (r_ovf.stdout + r_ovf.stderr)
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == f"OK={102 + sum(range(1, 35))}"
        # New string literal falls back cleanly to full emit
        write_inc_s1(91, 5, tag_lit='"NEW"')
        assert run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR).returncode == 0
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "NEW=106"
        # Signature change falls back cleanly to full emit
        write_inc_s1(92, 5, tag_lit='"NEW"', extra_param=", y: i64", extra_call=", 0")
        assert run([s1_bin, "build", "--allow-unformatted", "--incremental", "--stats", inc_s1, "-o", inc_out], cwd=RAMA_DIR).returncode == 0
        assert run([inc_out], cwd=RAMA_DIR).stdout.strip() == "NEW=107"
        ok("stage1 self-hosted --incremental ELF64 (no-op, 1-fn & multi-fn patches, -O0/stale/corrupt/overflow/str/sig fallbacks)")

        # Stage1 sema fn_ht sizing + rehash stress test: single impl block with 270 methods (>256 initial buckets)
        big_impl = os.path.join(td, "big_impl.rama")
        big_impl_bin = os.path.join(td, "big_impl_bin")
        with open(big_impl, "w") as f:
            f.write("struct Big { v: i64 }\nimpl Big {\n")
            for k in range(270):
                f.write(f"    fn m{k}(self: Big) -> i64 {{ return self.v + {k} }}\n")
            f.write("}\nfn main() -> i64 {\n    let b = Big { v: 10 }\n    println(int_to_str(b.m269()))\n    return 0\n}\n")
        assert run([s1_bin, "build", "--allow-unformatted", big_impl, "-o", big_impl_bin], cwd=RAMA_DIR).returncode == 0
        assert run([big_impl_bin], cwd=RAMA_DIR).stdout.strip() == "279"
        ok("stage1 sema fn_ht handles impl with >256 methods (270 methods compiled & executed)")

        # -O0 vs -O2 semantic equivalence:
        # const-fn chains, nested/2-stmt/static-method leaf inlining, lexical hygiene against enum variants,
        # side-effecting arg evaluation order, load8/32/64 & store8/32/64 (including expr return value),
        # 32/64-bit imm boundaries, negative logical >>, 6-arg direct register calls, fused compare-branch
        opt_src = os.path.join(td, "opt_equiv.rama")
        with open(opt_src, "w") as f:
            f.write(
                "enum Tag { Alpha, Beta }\n"
                "proto Calc { fn bump(self: BoxVal, d: i64) -> i64 }\n"
                "struct BoxVal { v: i64 }\n"
                "impl Calc for BoxVal {\n"
                "    fn bump(self: BoxVal, d: i64) -> i64 { return self.v + d }\n"
                "}\n"
                "fn C1() -> i64 { return 7 }\n"
                "fn C2() -> i64 { return C1() * 4 + 2 }\n"
                "fn get_beta(x: i64) -> Tag { return Beta }\n"
                "fn add_pair(a: i64, b: i64) -> i64 { return a * 8 + b }\n"
                "trusted fn nested_in(v: ptr, idx: i64) -> i64 { return load64(v, idx * 8) }\n"
                "trusted fn two_stmt_put(p: ptr, val: i64) -> i64 { store64(p, 0, val); return val + 1 }\n"
                "trusted fn side_zero(p: ptr) -> i64 { store64(p, 0, load64(p, 0) + 1); return 99 }\n"
                "fn sum6(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> i64 { return a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 }\n"
                "fn id1(x: i64) -> i64 { mut t = x; t += 300; t -= 300; t += 0; return t }\n"
                "trusted fn main() -> i64 {\n"
                "    let buf = alloc(64)\n"
                "    mut i = 0\n"
                "    while i < 8 {\n"
                "        store64(buf, i * 8, i * 16 + C2())\n"
                "        i += 1\n"
                "    }\n"
                "    mut x = 10\n"
                "    let r1 = add_pair(x, { x = 50; 3 })\n"
                "    let cnt = alloc(8)\n"
                "    let st_ret = store64(cnt, 0, 0)\n"
                "    let r2 = side_zero(cnt) * 0\n"
                "    let Beta = 777\n"
                "    let t = get_beta(Beta)\n"
                "    let tv = match t { Alpha => 1, Beta => 2 }\n"
                "    mut y = 4\n"
                "    let r3 = { y = 9; 100 } + y\n"
                "    mut acc = 0\n"
                "    mut k = 0\n"
                "    while k < 8 {\n"
                "        let v = nested_in(buf, k)\n"
                "        if v != 0 && (v & 1) == 0 { acc += (v >> 1) ^ 3 }\n"
                "        k += 1\n"
                "    }\n"
                "    // load8/store8 & load32/store32 (const + local offsets, zero-extension)\n"
                "    let mb = alloc(16)\n"
                "    let o1 = 1\n"
                "    let o4 = 4\n"
                "    store8(mb, 0, 200)\n"
                "    store8(mb, o1, 55)\n"
                "    store32(mb, 4, 0 - 1)\n"
                "    let m8 = load8(mb, 0) + load8(mb, o1)\n"
                "    let m32 = load32(mb, 4) - load32(mb, o4)\n"
                "    // 32/64-bit immediate boundaries & negative logical right shift\n"
                "    let neg1 = 0 - 1\n"
                "    let sh_cf = ((0 - 1) >> 1) - (neg1 >> 1) + (neg1 >> 0) - neg1\n"
                "    let big_b = (0 - 2147483648) + 2147483648\n"
                "    let big_p = alloc(8)\n"
                "    let ts = two_stmt_put(big_p, 41)\n"
                "    let bv = BoxVal { v: 12 }\n"
                "    let s6 = sum6(1, 2, 3, 4, 5, 6) + id1(bv.bump(8))\n"
                "    println(f\"{r1},{x},{r2},{load64(cnt, 0)},{tv},{r3},{acc},{C2()},{st_ret},{m8},{m32},{sh_cf},{big_b},{ts},{load64(big_p, 0)},{s6}\")\n"
                "    return 0\n"
                "}\n"
            )
        expected_opt = None
        label, comp = "stage1", s1_bin
        for opt in ["-O0", "-O2"]:
            ob = os.path.join(td, f"opt_{label}_{opt[1:]}")
            assert run([comp, "build", "--allow-unformatted", opt, opt_src, "-o", ob], cwd=RAMA_DIR).returncode == 0
            got = run([ob], cwd=RAMA_DIR).stdout.strip()
            if expected_opt is None:
                expected_opt = got
            else:
                assert got == expected_opt, f"-O0/-O2 mismatch ({label} {opt}): got {got!r} != expected {expected_opt!r}"
        assert expected_opt == "83,50,0,1,2,109,320,30,0,255,0,0,0,42,41,111", f"unexpected opt_equiv output: {expected_opt!r}"
        ok(f"-O0 vs -O2 semantic equivalence verified ({expected_opt})")

        # --incremental -O2 soundness: editing a 0-arg const fn and a 1-line leaf helper updates output
        inc_cf_src = os.path.join(td, "inc_cf.rama")
        label, comp = "stage1", s1_bin
        inc_cf_bin = os.path.join(td, f"inc_cf_{label}")
        with open(inc_cf_src, "w") as f:
            f.write("fn K() -> i64 { return 10 }\nfn addk(x: i64) -> i64 { return x + K() }\nfn main() -> i64 { println(int_to_str(addk(5))); return 0 }\n")
        assert run([comp, "build", "--allow-unformatted", "-O2", "--incremental", inc_cf_src, "-o", inc_cf_bin], cwd=RAMA_DIR).returncode == 0
        assert run([inc_cf_bin], cwd=RAMA_DIR).stdout.strip() == "15"
        with open(inc_cf_src, "w") as f:
            f.write("fn K() -> i64 { return 40 }\nfn addk(x: i64) -> i64 { return x + K() + 2 }\nfn main() -> i64 { println(int_to_str(addk(5))); return 0 }\n")
        assert run([comp, "build", "--allow-unformatted", "-O2", "--incremental", inc_cf_src, "-o", inc_cf_bin], cwd=RAMA_DIR).returncode == 0
        assert run([inc_cf_bin], cwd=RAMA_DIR).stdout.strip() == "47"
        ok("--incremental -O2 const-fn & leaf-helper edit soundness verified (15 -> 47)")

    # 6. Canonical formatting enforced by default + idempotent
    r_fc1 = run([s1_bin, "fmt", "--check", "."], cwd=RAMA_DIR)
    assert r_fc1.returncode == 0, f"repo fmt --check failed:\n{r_fc1.stdout}\n{r_fc1.stderr}"
    with tempfile.TemporaryDirectory() as td:
        uf = os.path.join(td, "messy.rama")
        with open(uf, "w") as f:
            f.write('fn   main()  -> i64  {\nlet s = r#"raw\n  indent"#\nreturn   0\n}\n')
        check_negative("default_rejects_unformatted", "fn   main()  -> i64  {\nreturn   0\n}\n", "unformatted", mode="check", allow_unformatted=False)
        assert run([s1_bin, "fmt", uf], cwd=RAMA_DIR).returncode == 0
        once = open(uf).read()
        assert '  indent"#' in once, f"fmt mangled multiline raw string:\n{once}"
        assert run([s1_bin, "fmt", uf], cwd=RAMA_DIR).returncode == 0
        assert open(uf).read() == once, "fmt is not idempotent"
        assert run([s1_bin, "check", uf], cwd=RAMA_DIR).returncode == 0
        with open(uf, "w") as f:
            f.write("//! Top\n\nuse src/b\nuse std/web as w\n\nuse apps/x\nuse ext/sql\nuse src/b\npub use std/sync\n\n// apart\nuse std/math\nuse std/io\n\n/// Doc\nfn f() -> i64 = 1\n")
        sorted_text = "//! Top\n\npub use std/sync\nuse std/web as w\nuse ext/sql\nuse apps/x\nuse src/b\n\n// apart\nuse std/io\nuse std/math\n\n/// Doc\nfn f() -> i64 = 1\n"
        for _ in range(2):
            assert run([s1_bin, "fmt", uf], cwd=RAMA_DIR).returncode == 0
            assert open(uf).read() == sorted_text, f"imports not sorted:\n{open(uf).read()}"
    ok("canonical formatter enforced by default + preserves raw/multiline strings + idempotent")

    # 7. Instant-JIT scripting (`-e` including quoted strings, `#!` executable, zero-boilerplate top-level, ext/json, eval_code)
    r_eval = run([s1_bin, "-e", "6 * 7"], cwd=RAMA_DIR)
    assert r_eval.returncode == 0 and r_eval.stdout.strip() == "42", f"-e failed: {r_eval.stdout} {r_eval.stderr}"
    r_eval_s = run([s1_bin, "-e", 'str_concat("ra", "ma")'], cwd=RAMA_DIR)
    assert r_eval_s.returncode == 0 and r_eval_s.stdout.strip() == "rama", f"-e quoted string failed: {r_eval_s.stdout} {r_eval_s.stderr}"
    with tempfile.TemporaryDirectory() as td:
        sc = os.path.join(td, "hello.rama")
        with open(sc, "w") as f:
            f.write(
                f"#!{s1_bin}\n"
                "use ext/json@0.1.0 as json\n"
                'let doc = json! { "tool": "rama", "ok": true }\n'
                "let k = '(3 * (10 + 4))\n"
                'let tool = json.write(jq!(doc) { .tool })\nprintln(f"{tool}:{eval_code(k)}:{args[0]}")\n'
            )
        os.chmod(sc, 0o755)
        r_sc = run([sc, "cli_arg"], cwd=RAMA_DIR)
        assert r_sc.returncode == 0 and r_sc.stdout.strip() == '"rama":42:cli_arg', f"shebang script failed: {r_sc.stdout} {r_sc.stderr}"
    ok("instant-JIT scripting (`#!` executable, `-e`, zero-boilerplate, ext/json@0.1.0, eval_code)")

    with tempfile.TemporaryDirectory() as td:
        run_str_ops_and_match_tests(s1_bin, td)
        run_memory_tests(s1_bin, td)
        run_wasm_tests(s1_bin, td)
        run_freebsd_tests(s1_bin, td)
        run_windows_tests(s1_bin, td)
        run_bits_and_line_ends_tests(s1_bin, td)
        run_c_border_tests(s1_bin, td)
        run_unsupported_target_tests(s1_bin, td)
        run_riscv_execution_tests(s1_bin, td)
        run_simd_tests(s1_bin, td)
        run_gpu_kernel_tests(s1_bin, td)
        run_unused_variable_tests(s1_bin, td)
        run_template_tests(s1_bin, td)
        run_short_field_tests(s1_bin, td)
        run_proto_tests(s1_bin, td)
        run_is_a_tests(s1_bin, td)
        run_arg_count_tests(s1_bin, td)
        run_wrong_type_tests(s1_bin, td)
        run_equality_tests(s1_bin, td)
        run_several_types_tests(s1_bin, td)
        run_field_default_tests(s1_bin, td)
        run_method_value_tests(s1_bin, td)
        run_list_literal_tests(s1_bin, td)
        run_list_place_tests(s1_bin, td)
        run_version_tests(s1_bin, td)
        run_skill_tests(s1_bin, td)
        run_for_items_tests(s1_bin, td)
        run_match_needs_tests(s1_bin, td)
        run_trusted_and_move_tests(s1_bin, td)
        run_null_list_in_loop_tests(s1_bin, td)
        run_safety_tests(s1_bin)
        run_name_and_type_review_tests(s1_bin, td)
        run_fresh_extension_tests(s1_bin, td)
        run_data_and_json_tests(s1_bin, td)
        run_data_annotation_tests(s1_bin, td)
        run_clj_tests(s1_bin, td)
        run_type_constant_tests(s1_bin, td)
        run_escape_tests(s1_bin, td)
        run_name_check_tests(s1_bin, td)
        run_annotation_tests(s1_bin, td)
        run_sql_tests(s1_bin, td)
        run_postgres_tests(s1_bin, td)
        run_hash_tests(s1_bin, td)
        run_fraction_tests(s1_bin, td)
        run_process_tests(s1_bin)
        run_condition_tests(s1_bin)
        run_system_tests()
        run_system_call_tests(s1_bin)
        run_noheap_tests(s1_bin)
        run_ml_tests(s1_bin)
        run_every_value_tests(s1_bin)
        run_no_value_tests(s1_bin)
        run_mut_fact_tests(s1_bin)
        run_result_words_tests(s1_bin)
        run_same_variants_tests(s1_bin)
        run_case_split_tests(s1_bin)
        run_name_tests(s1_bin)
        run_readme_tests(s1_bin)
        run_unicode_tests(s1_bin)
        run_long_text_tests(s1_bin)
        run_deflate_tests(s1_bin, td)
        run_embed_tests(s1_bin, td)
        run_change_tests(s1_bin, td)
        run_library_threads_tests(s1_bin, td)
        run_field_tests(s1_bin, td)
        run_text_in_braces_tests(s1_bin, td)
        run_static_c_tests(s1_bin, td)
        run_two_bounds_tests(s1_bin, td)
        run_private_path_tests()
        run_project_tests(s1_bin, td)
        run_plain_struct_tests(s1_bin, td)
        run_narrowing_tests(s1_bin, td)
        run_word_as_name_tests(s1_bin, td)
        run_import_tests(s1_bin, td)
        run_import_cache_tests(s1_bin, td)
        run_cleanup_and_try_tests(s1_bin, td)
        run_doc_example_tests(s1_bin, td)
        run_field_and_qualified_match_tests(s1_bin, td)

        # 8. First-class `rama test`: MockClock DI, parameterized tables, deterministic shrinking fuzz,
        # power-assert single-eval & proof erasure, @abortfree, @checkfree bounds, zero-byte erasure in build
        t_dir = os.path.join(td, "fc_tests")
        os.makedirs(t_dir, exist_ok=True)
        suite_p = os.path.join(t_dir, "suite.rama")
        with open(suite_p, "w") as f:
            f.write(
                'use std/clock\n'
                'fn clamp(x: i64, lo: i64, hi: i64) -> i64 {\n'
                '    if x < lo { return lo }\n'
                '    if x > hi { return hi }\n'
                '    return x\n'
                '}\n'
                'fn is_expired(deadline: i64) -> bool {\n'
                '    return Clock.now_ns() >= deadline\n'
                '}\n'
                '@abortfree\n'
                'fn safe_inc(x: i64) -> i64 {\n'
                '    assert(1 + 1 == 2)\n'
                '    assert_eq(x, x)\n'
                '    mut s = 0\n'
                '    for i in 0..3 {\n'
                '        assert(i >= 0)\n'
                '        s += i\n'
                '    }\n'
                '    return x + 1 + s - 3\n'
                '}\n'
                '@checkfree\n'
                'fn safe_read(buf: Vec<i64>, i: i64) -> i64 requires i >= 0 && i < buf.len() {\n'
                '    assert(i >= 0)\n'
                '    return buf[i]\n'
                '}\n'
                'fn new_counter() -> Vec<i64> = [0]\n\n'
                'fn count_of(c: Vec<i64>) -> i64 = c[0]\n\n'
                'fn bump_counter(c: Vec<i64>) -> i64 {\n'
                '    c[0] += 1\n'
                '    return c[0]\n'
                '}\n'
                'trusted fn main() -> i64 {\n'
                '    println("PROD_ONLY_OK")\n'
                '    return 0\n'
                '}\n'
                'test "mock clock advances and sleeps instantly" with Clock = MockClock {\n'
                '    assert_eq(Clock.now_ns(), 0)\n'
                '    MockClock.set(1_000)\n'
                '    assert(!is_expired(6_000))\n'
                '    MockClock.advance(5_000)\n'
                '    assert(is_expired(6_000))\n'
                '    Clock.sleep_ns(60_000_000_000)\n'
                '    assert_eq(Clock.now_ns(), 60_000_006_000)\n'
                '}\n'
                'test "mock clock auto-resets and single-eval power-assert" provide { Clock = MockClock } {\n'
                '    assert_eq(Clock.now_ns(), 0)\n'
                '    let c = new_counter()\n'
                '    assert(bump_counter(c) == 1)\n'
                '    assert_eq(count_of(c), 1)\n'
                '    assert("rama" == "rama")\n'
                '    assert("abc" < "abd")\n'
                '    assert_eq("hello", "hello")\n'
                '    let v = [77]\n'
                '    assert_eq(safe_read(v, 0), 77)\n'
                '    assert_eq(safe_inc(41), 42)\n'
                '}\n'
                'test "clamp table" for (x: i64, lo: i64, hi: i64, want: i64) in [\n'
                '    (-5, 0, 10, 0),\n'
                '    (5, 0, 10, 5),\n'
                '    (25, 0, 10, 10)\n'
                '] {\n'
                '    assert_eq(clamp(x, lo, hi), want)\n'
                '}\n'
                'fuzz "clamp stays within range" (x: i64, lo: i64, hi: i64) {\n'
                '    if lo <= hi {\n'
                '        let r = clamp(x, lo, hi)\n'
                '        assert(r >= lo && r <= hi)\n'
                '    }\n'
                '}\n'
                'fuzz "str concat length" (a: str, b: str, flag: bool) {\n'
                '    let c = if flag { str_concat(a, b) } else { str_concat(b, a) }\n'
                '    assert_eq(str_len(c), str_len(a) + str_len(b))\n'
                '}\n'
            )
        fail_p = os.path.join(td, "fail_suite.rama")
        with open(fail_p, "w") as f:
            f.write(
                'fn must_pos(x: i64) -> i64 requires x > 0 { return x }\n'
                'test "contract trap isolated" { must_pos(0) }\n'
                'test "str assert diag" { assert_eq("got_val", "want_val", "mismatch") }\n'
                'test "subsequent test still runs" { assert(1 + 2 == 3) }\n'
                'fuzz "bug above 100" (x: i64, y: i64) { assert(x <= 100, "cap 100") }\n'
                'fuzz "no letter z" (s: str) { assert(!str_contains(s, "z")) }\n'
            )
        bad_af = os.path.join(td, "bad_abortfree.rama")
        with open(bad_af, "w") as f:
            f.write('@abortfree\nfn f(x: i64) -> i64 { assert(x > 5); return x }\nfn main() -> i64 { return 0 }\n')
        bad_af_call = os.path.join(td, "bad_af_call.rama")
        with open(bad_af_call, "w") as f:
            f.write('fn may_trap(x: i64) -> i64 { assert(x > 0); return x }\n@abortfree\nfn f(x: i64) -> i64 { return may_trap(x) }\nfn main() -> i64 { return 0 }\n')
        bad_af_div = os.path.join(td, "bad_af_div.rama")
        with open(bad_af_div, "w") as f:
            f.write('@abortfree\nfn f(a: i64, b: i64) -> i64 { return a / b }\nfn main() -> i64 { return 0 }\n')
        bad_af_req = os.path.join(td, "bad_af_req.rama")
        with open(bad_af_req, "w") as f:
            f.write('@abortfree\nfn f(x: i64) -> i64 requires x >= 0 { return x }\nfn main() -> i64 { return 0 }\n')
        bad_row = os.path.join(td, "bad_row.rama")
        with open(bad_row, "w") as f:
            f.write('test "bad" for (a: i64, b: i64) in [(1)] { assert_eq(a, b) }\n')
        bad_mix = os.path.join(td, "bad_mix.rama")
        with open(bad_mix, "w") as f:
            f.write('fn main() -> i64 { let s = "hi"; assert_eq(s, 42); return 0 }\n')
        bad_cfree_mut = os.path.join(td, "bad_cfree_mut.rama")
        with open(bad_cfree_mut, "w") as f:
            f.write('@checkfree\nfn bad(buf: ptr, i: i64) -> i64 { assert(i >= 0 && i < vec_len(buf)); vec_pop(buf); return buf[i] }\nfn main() -> i64 { return 0 }\n')
        bad_fuzz_ty = os.path.join(td, "bad_fuzz_ty.rama")
        with open(bad_fuzz_ty, "w") as f:
            f.write('struct Foo { x: i64 }\nfuzz "bad ty" (f: Foo) { assert(true) }\n')

        # Soundness & edge-case suite: mutation/branch invalidation, INT64_MIN, SystemClock,
        # single-col expr row, provide on fuzz, special chars in path/name, SIGFPE & ensures isolation, env inheritance
        edge_dir = os.path.join(td, "dir with {braces}")
        os.makedirs(edge_dir)
        edge_p = os.path.join(edge_dir, "edge {file}.rama")
        with open(edge_p, "w") as f:
            f.write(
                'use std/clock\n'
                'fn get_t() -> i64 needs { Clock } { return Clock.now_ns() }\n'
                'fn bad_ens(x: i64) -> i64 ensures result > 0 { return x }\n'
                'fn do_div(a: i64, b: i64) -> i64 { return a / b }\n'
                'test "mut invalidates assert" {\n'
                '    mut x = 1\n'
                '    assert(x >= 0)\n'
                '    x = 0 - 5\n'
                '    assert(x >= 0)\n'
                '}\n'
                'test "branch does not leak assert" {\n'
                '    let flag = false\n'
                '    let x = 0 - 1\n'
                '    if flag { assert(x >= 0) }\n'
                '    assert(x >= 0)\n'
                '}\n'
                'test "ensures trap isolated" { bad_ens(0) }\n'
                'test "sigfpe crash isolated" { let z = do_div(10, 0); assert_eq(z, 0) }\n'
                'test "int64_min and sysclock and env \\"q\\" {b}" provide { Clock = SystemClock } {\n'
                '    let mn = (0 - 9223372036854775807) - 1\n'
                '    assert_eq(int_to_str(mn), "-9223372036854775808")\n'
                '    assert(Clock.now_ns() > 0)\n'
                '    assert_eq(Clock.sleep_ns(0), 0)\n'
                '    assert_eq(Clock.sleep_ns(0 - 5), 0)\n'
                '    assert_eq(Clock.sleep_ns(1000), 1000)\n'
                '    assert_eq(env_get("RAMA_TEST_ENV_SENTINEL"), "alive_42")\n'
                '}\n'
                'test "single col expr row" for (v: i64) in [(1 + 2) * 3, (4 + 5) * 2] {\n'
                '    assert(v > 0)\n'
                '}\n'
                'fuzz "fuzz with provide" with Clock = MockClock (d: i64) {\n'
                '    MockClock.set(0)\n'
                '    if d > 0 && d < 1000 {\n'
                '        Clock.sleep_ns(d)\n'
                '        assert_eq(get_t(), d)\n'
                '    }\n'
                '}\n'
                'fuzz "neg shrink" (x: i64) { assert(x > (0 - 50)) }\n'
            )
        proved_p = os.path.join(td, "proved_erasure.rama")
        with open(proved_p, "w") as f:
            f.write(
                'fn main() -> i64 {\n'
                '    assert(1 + 1 == 2, "erased_sentinel_1")\n'
                '    assert_eq(10 * 4, 40, "erased_sentinel_2")\n'
                '    return 0\n'
                '}\n'
            )
        empty_p = os.path.join(td, "empty_tests.rama")
        with open(empty_p, "w") as f:
            f.write('fn helper() -> i64 { return 1 }\n')

        env_with_sentinel = dict(os.environ, RAMA_TEST_ENV_SENTINEL="alive_42")
        label, comp = "stage1", s1_bin
        # fmt idempotency
        assert run([comp, "fmt", suite_p], cwd=RAMA_DIR).returncode == 0
        once_t = open(suite_p).read()
        assert run([comp, "fmt", suite_p], cwd=RAMA_DIR).returncode == 0
        assert open(suite_p).read() == once_t, f"test fmt not idempotent ({label})"
        # Zero-byte test erasure in production build
        prod_b = os.path.join(td, f"prod_{label}")
        assert run([comp, "build", suite_p, "-o", prod_b], cwd=RAMA_DIR).returncode == 0
        assert run([prod_b], cwd=RAMA_DIR).stdout.strip() == "PROD_ONLY_OK"
        assert b"mock clock advances" not in open(prod_b, "rb").read(), f"test string leaked into prod binary ({label})"
        # Proof erasure at -O2 vs -O0
        b_o0 = os.path.join(td, f"pr_o0_{label}")
        b_o2 = os.path.join(td, f"pr_o2_{label}")
        assert run([comp, "build", "--allow-unformatted", "-O0", proved_p, "-o", b_o0], cwd=RAMA_DIR).returncode == 0
        assert run([comp, "build", "--allow-unformatted", "-O2", proved_p, "-o", b_o2], cwd=RAMA_DIR).returncode == 0
        assert b"erased_sentinel_1" in open(b_o0, "rb").read()
        assert b"erased_sentinel_1" not in open(b_o2, "rb").read(), f"-O2 did not erase proved assert ({label})"
        assert b"erased_sentinel_2" not in open(b_o2, "rb").read(), f"-O2 did not erase proved assert_eq ({label})"
        # Full suite + JSON + filter + list + directory mode
        rj = run([comp, "test", suite_p, "--json"], cwd=RAMA_DIR)
        assert rj.returncode == 0, f"{label} test failed: {rj.stdout} {rj.stderr}"
        dj = json.loads(rj.stdout.strip())
        assert dj["passed"] == 7 and dj["failed"] == 0 and dj["skipped"] == 0, dj
        rf_flt = run([comp, "test", suite_p, "--filter", "clamp table", "--json"], cwd=RAMA_DIR)
        df = json.loads(rf_flt.stdout.strip())
        assert df["passed"] == 3 and df["skipped"] == 4, df
        rl = run([comp, "test", suite_p, "--list"], cwd=RAMA_DIR)
        assert rl.returncode == 0 and len(rl.stdout.strip().splitlines()) == 7
        rd = run([comp, "test", t_dir], cwd=RAMA_DIR)
        assert rd.returncode == 0 and "7 passed, 0 failed" in rd.stdout
        # --seed 0, --fuzz-runs 0, empty test file, --no-prelude rejection parity
        r0 = run([comp, "test", suite_p, "--seed", "0", "--fuzz-runs", "0", "--json"], cwd=RAMA_DIR)
        assert r0.returncode == 0, f"{label}: {r0.stdout} {r0.stderr}"
        d0 = json.loads(r0.stdout.strip())
        fuzz_entries = [t for t in d0["tests"] if t.get("kind") == "fuzz"]
        assert fuzz_entries and all(t["seed"] == 0 and t["runs"] == 0 for t in fuzz_entries), d0
        remp = run([comp, "test", empty_p, "--json"], cwd=RAMA_DIR)
        assert remp.returncode == 0 and json.loads(remp.stdout.strip())["passed"] == 0
        rnopre = run([comp, "test", suite_p, "--no-prelude"], cwd=RAMA_DIR)
        assert rnopre.returncode != 0
        # Fork isolation + power-assert str diagnostics + binary-search fuzz shrinking
        rfail = run([comp, "test", fail_p, "--seed", "42", "--fuzz-runs", "300"], cwd=RAMA_DIR)
        assert rfail.returncode == 1
        assert "[FAIL] contract trap isolated (requires violation (exit 101))" in rfail.stdout, rfail.stdout
        assert "[PASS] subsequent test still runs" in rfail.stdout, rfail.stdout
        assert 'shrunk=(101, 0)' in rfail.stdout and 'shrunk=("z")' in rfail.stdout, rfail.stdout
        assert '"got_val" == "want_val" (mismatch)' in rfail.stderr, rfail.stderr
        assert '101 <= 100 (cap 100)' in rfail.stderr, rfail.stderr
        assert "1 passed, 4 failed, 0 skipped" in rfail.stdout, rfail.stdout
        # Edge-case suite: mutation/branch bounds soundness at -O2, ensures 102, SIGFPE, INT64_MIN, SystemClock, env_get, brace path, negative shrink, valid JSON
        redge = subprocess.run([comp, "test", edge_p, "--seed", "7", "--fuzz-runs", "200", "--json"],
                               cwd=RAMA_DIR, env=env_with_sentinel, capture_output=True, text=True, timeout=60)
        assert redge.returncode == 1, f"{label}: {redge.stdout} {redge.stderr}"
        de = json.loads(redge.stdout.strip())
        by_name = {t["name"]: t for t in de["tests"]}
        assert by_name["mut invalidates assert"]["status"] == "fail" and "103" in by_name["mut invalidates assert"]["reason"], de
        assert by_name["branch does not leak assert"]["status"] == "fail" and "103" in by_name["branch does not leak assert"]["reason"], de
        assert by_name["ensures trap isolated"]["status"] == "fail" and "102" in by_name["ensures trap isolated"]["reason"], de
        assert by_name["sigfpe crash isolated"]["status"] == "fail" and "signal" in by_name["sigfpe crash isolated"]["reason"], de
        assert by_name['int64_min and sysclock and env "q" {b}']["status"] == "pass", de
        assert by_name["single col expr row[0]"]["status"] == "pass" and by_name["single col expr row[1]"]["status"] == "pass", de
        assert by_name["fuzz with provide"]["status"] == "pass", de
        assert by_name["neg shrink"]["status"] == "fail" and by_name["neg shrink"]["shrunk"] == "-50", de
        # Non-JSON mode on path with `{braces}` must compile and print quoted replay
        redge_txt = subprocess.run([comp, "test", edge_p, "--filter", "neg shrink", "--seed", "7", "--fuzz-runs", "200"],
                                   cwd=RAMA_DIR, env=env_with_sentinel, capture_output=True, text=True, timeout=60)
        assert redge_txt.returncode == 1 and 'shrunk=(-50)' in redge_txt.stdout and 'replay: rama test "' in redge_txt.stdout, redge_txt.stdout
        # Negative checks: @abortfree (assert/call/div), row arity, mixed str/i64 assert_eq, @checkfree container mutation, unsupported fuzz type
        for bad_f, want_err in [
            (bad_af, "abortfree_violation"),
            (bad_af_call, "abortfree_violation"),
            (bad_af_div, "abortfree_violation"),
            (bad_af_req, "abortfree_violation"),
            (bad_row, "test_row_arity"),
            (bad_mix, "type_mismatch"),
            (bad_cfree_mut, "checkfree_violation"),
        ]:
            rb = run([comp, "check", "--allow-unformatted", bad_f], cwd=RAMA_DIR)
            assert rb.returncode != 0 and want_err in (rb.stdout + rb.stderr), f"{label} {bad_f}: {rb.stdout} {rb.stderr}"
        rfbad = run([comp, "test", bad_fuzz_ty], cwd=RAMA_DIR)
        assert rfbad.returncode != 0 and "unsupported_fuzz_type" in (rfbad.stdout + rfbad.stderr), f"{label}: {rfbad.stderr}"
        ok("first-class `rama test` (MockClock/SystemClock DI, param tables, shrinking fuzz, power-assert soundness/erasure, @abortfree, @checkfree, 0-byte build erasure)")

    # 9. v0.16 minimal-keyword ergonomics: inherent impl Type, contextual `with`, automatic transitive `needs` inference & `@pure`
    with tempfile.TemporaryDirectory() as td:
        ergo_p = os.path.join(td, "ergo.rama")
        with open(ergo_p, "w") as f:
            f.write(
                'use std/clock\n'
                'proto Counter {\n'
                '    fn bump() -> i64\n'
                '}\n'
                'struct MemCounter { _tag: i64 }\n'
                'impl Counter for MemCounter {\n'
                '    trusted fn bump() -> i64 {\n'
                '        let v = bss_get(62) + 1\n'
                '        bss_set(62, v)\n'
                '        return v\n'
                '    }\n'
                '}\n'
                'impl MemCounter {\n'
                '    pub trusted fn reset() -> i64 { bss_set(62, 0); return 0 }\n'
                '}\n'
                'struct Boxed { val: i64 }\n'
                'impl Boxed {\n'
                '    pub fn make(v: i64) -> Boxed { return Boxed { val: v } }\n'
                '    @pure pub fn doubled(self: Boxed) -> i64 { return self.val * 2 }\n'
                '    pub fn stamp(self: Boxed) -> i64 { return self.val + Clock.now_ns() }\n'
                '}\n'
                'struct Empty { _x: i64 }\n'
                'impl Empty {}\n'
                'struct CountingClock { _tag: i64 }\n'
                'impl Clock for CountingClock {\n'
                '    fn now_ns() -> i64 { return Counter.bump() * 10 }\n'
                '    fn sleep_ns(ns: i64) -> i64 { return ns }\n'
                '}\n'
                '// Unrelated top-level fn with same name as a service method must not collide with op == 3\n'
                'fn now_ns() -> i64 { return 999999 }\n'
                '// Inferred capabilities across constructor-initialized locals, provider impls, contracts, and recursion\n'
                'fn elapsed(start: i64) -> i64 { return Clock.now_ns() - start }\n'
                'fn use_boxed_stamp(v: i64) -> i64 {\n'
                '    let b = Boxed.make(v)\n'
                '    return b.stamp()\n'
                '}\n'
                'fn use_counting_clock() -> i64 {\n'
                '    with Clock = CountingClock { return Clock.now_ns() + elapsed(0) }\n'
                '}\n'
                'fn with_contract_srv(x: i64) -> i64 requires x <= Clock.now_ns() ensures result >= Clock.now_ns() {\n'
                '    return Clock.now_ns()\n'
                '}\n'
                'fn rec_a(n: i64) -> i64 {\n'
                '    if n <= 0 { return Clock.now_ns() + Counter.bump() }\n'
                '    return rec_b(n - 1)\n'
                '}\n'
                'fn rec_b(n: i64) -> i64 {\n'
                '    if n <= 0 { return elapsed(0) }\n'
                '    return rec_a(n - 1)\n'
                '}\n'
                '@pure pub fn pure_discharged() -> i64 {\n'
                '    with Clock = MockClock {\n'
                '        MockClock.set(500)\n'
                '        Clock.sleep_ns(250)\n'
                '        return elapsed(500)\n'
                '    }\n'
                '}\n'
                'fn id_val(v: i64) -> i64 { return v }\n'
                'fn main() -> i64 {\n'
                '    with Clock = MockClock, Counter = MemCounter {\n'
                '        MockClock.set(1_000)\n'
                '        MemCounter.reset()\n'
                '        println(f"BUILD_O2_OK={use_boxed_stamp(5)}:{use_counting_clock()}:{with_contract_srv(0)}")\n'
                '    }\n'
                '    return 0\n'
                '}\n'
                'test "inherent impl, contextual with, inferred needs, var named with" {\n'
                '    mut with = 40\n'
                '    with = with + 2\n'
                '    mut x = 0\n'
                '    with\n'
                '    x = 7\n'
                '    assert_eq(with, 42)\n'
                '    assert_eq(id_val(with), 42)\n'
                '    assert_eq(x, 7)\n'
                '    assert_eq(now_ns(), 999999)\n'
                '    let b = Boxed.make(21)\n'
                '    assert_eq(b.doubled(), 42)\n'
                '    {\n'
                '        let Clock = Boxed.make(11)\n'
                '        assert_eq(Clock.doubled(), 22)\n'
                '    }\n'
                '    assert_eq(pure_discharged(), 250)\n'
                '    with Clock = MockClock, Counter = MemCounter {\n'
                '        MockClock.set(1_000)\n'
                '        MemCounter.reset()\n'
                '        Clock.sleep_ns(500)\n'
                '        assert_eq(elapsed(1_000), 500)\n'
                '        assert_eq(use_boxed_stamp(5), 1_505)\n'
                '        assert_eq(use_counting_clock(), 30)\n'
                '        assert_eq(with_contract_srv(1_000), 1_500)\n'
                '        assert_eq(rec_a(2), 1_503)\n'
                '        assert_eq(MockClock.now(), 1_500)\n'
                '        MockClock.reset()\n'
                '        assert_eq(MockClock.now(), 0)\n'
                '    }\n'
                '    with { Clock = MockClock } {\n'
                '        MockClock.set(77)\n'
                '        assert_eq(elapsed(70), 7)\n'
                '    }\n'
                '}\n'
                'test "param trailing with" for (d: i64) in [10, 20] with Clock = MockClock {\n'
                '    MockClock.set(d)\n'
                '    assert_eq(elapsed(0), d)\n'
                '}\n'
            )
        bad_inferred_main = os.path.join(td, "bad_inf_main.rama")
        with open(bad_inferred_main, "w") as f:
            f.write('use std/clock\nfn elapsed() -> i64 { return Clock.now_ns() }\nfn main() -> i64 { return elapsed() }\n')
        bad_direct_srv = os.path.join(td, "bad_direct_srv.rama")
        with open(bad_direct_srv, "w") as f:
            f.write('use std/clock\nfn main() -> i64 { return Clock.now_ns() }\n')
        bad_pure = os.path.join(td, "bad_pure.rama")
        with open(bad_pure, "w") as f:
            f.write('use std/clock\nfn elapsed() -> i64 { return Clock.now_ns() }\n@pure\nfn p() -> i64 { return elapsed() }\nfn main() -> i64 { return 0 }\n')
        bad_pure_needs = os.path.join(td, "bad_pure_needs.rama")
        with open(bad_pure_needs, "w") as f:
            f.write('use std/clock\n@pure\nfn p() -> i64 needs { Clock } { return Clock.now_ns() }\nfn main() -> i64 { return 0 }\n')
        bad_empty_needs = os.path.join(td, "bad_empty_needs.rama")
        with open(bad_empty_needs, "w") as f:
            f.write('use std/clock\nfn elapsed() -> i64 { return Clock.now_ns() }\nfn p() -> i64 needs {} { return elapsed() }\nfn main() -> i64 { return 0 }\n')
        bad_partial_needs = os.path.join(td, "bad_partial_needs.rama")
        with open(bad_partial_needs, "w") as f:
            f.write('use std/clock\nproto Counter { fn bump() -> i64 }\nfn both() -> i64 { return Clock.now_ns() + Counter.bump() }\nfn only_clk() -> i64 needs { Clock } { return both() }\nfn main() -> i64 { return 0 }\n')
        bad_ensures_srv = os.path.join(td, "bad_ensures_srv.rama")
        with open(bad_ensures_srv, "w") as f:
            f.write('use std/clock\nfn main() -> i64 ensures result <= Clock.now_ns() { return 0 }\n')
        bad_inferred_test = os.path.join(td, "bad_inf_test.rama")
        with open(bad_inferred_test, "w") as f:
            f.write('use std/clock\nfn elapsed() -> i64 { return Clock.now_ns() }\ntest "forgot with" { assert_eq(elapsed(), 0) }\n')
        # A program that is running can be built again, and other failures are reported.
        busy_p, busy = os.path.join(td, "busy.rama"), os.path.join(td, "busy")
        with open(busy_p, "w") as f: f.write('fn main() { println("new") }\n')
        shutil.copy(shutil.which("sleep"), busy)
        os.chmod(busy, 0o755)
        sleeper = subprocess.Popen([busy, "60"])
        try:
            time.sleep(0.05)
            rb = run([s1_bin, "build", busy_p, "-o", busy], cwd=RAMA_DIR)
            assert rb.returncode == 0 and sleeper.poll() is None, f"build over a running program: {rb.stdout} {rb.stderr}"
        finally:
            sleeper.kill(); sleeper.wait()
        assert run([busy]).stdout == "new\n"
        rb = run([s1_bin, "build", busy_p, "-o", os.path.join(td, "none", "x")], cwd=RAMA_DIR)
        assert rb.returncode != 0 and "there is no such file or folder" in rb.stderr, f"build into a missing folder: {rb.stdout} {rb.stderr}"
        # What a method needs is also known when its value comes out of a list.
        items_p = os.path.join(td, "needs_items.rama")
        with open(items_p, "w") as f:
            f.write("""proto Files { fn close_file(fd: i64) -> i64 }
struct Real
impl Files for Real { fn close_file(fd: i64) -> i64 { print(f"{fd} "); return 0 } }
struct A { n: i64 }
impl A { fn close(self) { Files.close_file(self.n) } }
struct W { all: Vec<A> }
impl W {
    fn first(self) { self.all[0].close() }
    fn last(self) { self.all.pop().close() }
    fn each(self) { for a in self.all { a.close() } }
    fn some(self) { self.all[1..2][0].close() }
}
fn main() {
    let w = W { all: [A { n: 1 }, A { n: 2 }, A { n: 3 }] }
    with Files = Real { w.first(); w.last(); w.each(); w.some() }
}
""")
        ri = run([s1_bin, "run", items_p], cwd=RAMA_DIR)
        assert ri.returncode == 0 and ri.stdout.strip() == "1 3 1 2 2", f"needs of list items: {ri.stdout} {ri.stderr}"
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", ergo_p], cwd=RAMA_DIR).returncode == 0
        once_e = open(ergo_p).read()
        assert run([comp, "fmt", ergo_p], cwd=RAMA_DIR).returncode == 0
        assert open(ergo_p).read() == once_e, f"ergo fmt not idempotent ({label})"
        re_run = run([comp, "test", ergo_p, "--json"], cwd=RAMA_DIR)
        assert re_run.returncode == 0, f"{label}: {re_run.stdout} {re_run.stderr}"
        assert json.loads(re_run.stdout.strip())["passed"] == 3
        eb = os.path.join(td, f"ergo_o2_{label}")
        assert run([comp, "build", "-O2", ergo_p, "-o", eb], cwd=RAMA_DIR).returncode == 0
        assert run([eb], cwd=RAMA_DIR).stdout.strip() == "BUILD_O2_OK=1005:30:1000"
        for bf, want_c in [
            (bad_inferred_main, "missing_provider"),
            (bad_direct_srv, "missing_provider"),
            (bad_pure, "missing_provider"),
            (bad_pure_needs, "pure_with_needs"),
            (bad_empty_needs, "missing_provider"),
            (bad_partial_needs, "missing_provider"),
            (bad_ensures_srv, "missing_provider"),
            (bad_inferred_test, "missing_provider"),
        ]:
            r_bad = run([comp, "check", "--allow-unformatted", bf], cwd=RAMA_DIR)
            assert r_bad.returncode != 0 and want_c in (r_bad.stdout + r_bad.stderr), f"{label} {bf}: {r_bad.stdout} {r_bad.stderr}"
        r_bad_t = run([comp, "test", bad_inferred_test], cwd=RAMA_DIR)
        assert r_bad_t.returncode != 0 and "missing_provider" in (r_bad_t.stdout + r_bad_t.stderr), f"{label} test: {r_bad_t.stdout} {r_bad_t.stderr}"
        ok("v0.16 minimal-keyword ergonomics (inherent impl, contextual with, transitive inferred needs, @pure)")

    # 10. Milestone v0.17: canonical rf-only raw-interpolated strings, fluent chaining, s[i], for b in s / vec, impl str
    with tempfile.TemporaryDirectory() as td:
        rf_p = os.path.join(td, "rf_fluent.rama")
        with open(rf_p, "w") as f:
            f.write(
                'struct Acc {\n'
                '    val: i64\n'
                '}\n'
                'impl Acc {\n'
                '    pub fn new(v: i64) -> Acc { return Acc { val: v } }\n'
                '    pub fn add(self: Acc, d: i64) -> Acc { self.val += d; return self }\n'
                '    pub fn get(self: Acc) -> i64 { return self.val }\n'
                '}\n'
                'test "rf raw-interpolated strings, fluent chaining, s[i], for-in, impl str" {\n'
                '    let id = "rama"\n'
                '    let n = Acc.new(10).add(20).add(12).get()\n'
                '    assert_eq(n, 42)\n'
                '    assert_eq(rf#"{{"id":"{id}","n":{n},"win":"C:\\\\Users"}}"#, "{\\"id\\":\\"rama\\",\\"n\\":42,\\"win\\":\\"C:\\\\\\\\Users\\"}")\n'
                '    assert_eq(rf"raw\\n{id}", "raw\\\\nrama")\n'
                '    assert_eq(f#"hi "{id}"\\n{n}"#, "hi \\"rama\\"\\n42")\n'
                '    let ml = rf#"""line1\\t{id}\nline2="{n}""""#\n'
                '    assert(ml.starts_with("line1\\\\trama"))\n'
                '    assert(ml.contains("line2=\\"42\\""))\n'
                '    assert_eq(id[0], \'r\')\n'
                '    assert_eq(id[3], \'a\')\n'
                '    mut cnt_a = 0\n'
                '    for b in id { if b == \'a\' { cnt_a += 1 } }\n'
                '    assert_eq(cnt_a, 2)\n'
                '    let xs = vec_new()\n'
                '    vec_push(xs, 10); vec_push(xs, 20); vec_push(xs, 12)\n'
                '    mut sum = 0\n'
                '    for x in xs { sum += x }\n'
                '    assert_eq(sum, 42)\n'
                '    assert("  Hello  ".trim().eq_ci("hello"))\n'
                '    assert("App.HTML".ends_with_ci(".html"))\n'
                '    assert("Keep-Alive, Close".contains_ci("close"))\n'
                '    let fr = 7\n'
                '    let rf = 35\n'
                '    assert_eq(fr + rf, 42)\n'
                '    mut grow = vec_new()\n'
                '    vec_push(grow, 1); vec_push(grow, 2)\n'
                '    mut gsum = 0\n'
                '    for gx in grow { gsum += gx; if gx < 2 { vec_push(grow, 10) } }\n'
                '    assert_eq(gsum, 13)\n'
                '}\n'
            )
        bad_fr = os.path.join(td, "bad_fr.rama")
        with open(bad_fr, "w") as f:
            f.write('fn main() -> i64 { let s = fr#"nope"#; return 0 }\n')
        bad_str_assign = os.path.join(td, "bad_str_assign.rama")
        with open(bad_str_assign, "w") as f:
            f.write('fn main() -> i64 { let s = "abc"; s[0] = 65; return 0 }\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", rf_p], cwd=RAMA_DIR).returncode == 0
        once_rf = open(rf_p).read()
        assert run([comp, "fmt", rf_p], cwd=RAMA_DIR).returncode == 0
        assert open(rf_p).read() == once_rf, f"rf fmt not idempotent ({label})"
        r_rf = run([comp, "test", rf_p, "--json"], cwd=RAMA_DIR)
        assert r_rf.returncode == 0, f"{label}: {r_rf.stdout} {r_rf.stderr}"
        assert json.loads(r_rf.stdout.strip())["passed"] == 1
        r_fr = run([comp, "check", "--allow-unformatted", bad_fr], cwd=RAMA_DIR)
        assert r_fr.returncode != 0 and "invalid_str_prefix" in (r_fr.stdout + r_fr.stderr), f"{label} should reject non-canonical fr string"
        r_sa = run([comp, "check", "--allow-unformatted", bad_str_assign], cwd=RAMA_DIR)
        assert r_sa.returncode != 0 and "immutable_str_index" in (r_sa.stdout + r_sa.stderr), f"{label} should reject s[0] = x"
        ok("v0.17 canonical rf-only strings, fluent chaining, s[i], for-in (str & vec), impl str")

    # 11. Milestone v0.17: rama-web full framework (34 proofs, 25 tests, live non-blocking epoll TCP, <160 KiB ELF)
    with tempfile.TemporaryDirectory() as td:
        label, comp = "stage1", s1_bin
        rp = run([comp, "prove", "apps/web/core.rama"], cwd=RAMA_DIR)
        assert rp.returncode == 0 and "34 theorem(s) proved, 0 axiom(s), 0 hole(s)" in (rp.stdout + rp.stderr), f"{label} prove: {rp.stdout} {rp.stderr}"
        rt = run([comp, "test", "apps/web/test_web.rama", "--json"], cwd=RAMA_DIR)
        assert rt.returncode == 0, f"{label} test_web: {rt.stdout} {rt.stderr}"
        tj = json.loads(rt.stdout.strip())
        assert tj["passed"] == 26 and tj["failed"] == 0, f"{label} test_web counts: {tj}"
        eb = os.path.join(td, f"express_rest_{label}")
        rb = run([comp, "build", "-O2", "apps/web/examples/express_rest.rama", "-o", eb], cwd=RAMA_DIR)
        assert rb.returncode == 0, f"{label} express_rest build: {rb.stdout} {rb.stderr}"
        assert os.path.getsize(eb) < 160 * 1024, f"{label} express_rest binary too large: {os.path.getsize(eb)}"
        ok("v0.17 rama-web (34 proofs, 25 tests + 3 fuzzers + live epoll HTTP/1.1 + static ELF)")

    # 12. Milestone v0.18: Bytes/Vec indexing & methods, load16/store16, checkfree BCE, zero raw load/store in apps/web
    with tempfile.TemporaryDirectory() as td:
        bv_p = os.path.join(td, "bytes_vec_v18.rama")
        with open(bv_p, "w") as f:
            f.write(
                '@checkfree\n'
                'fn sum_bytes_cf(b: Bytes) -> i64 {\n'
                '    mut s = 0\n'
                '    for i in 0..b.len() { s += b[i] }\n'
                '    return s\n'
                '}\n'
                '@checkfree\n'
                'trusted fn sum_vec_cf(v: Vec) -> i64 {\n'
                '    mut s = 0\n'
                '    for i in 0..v.len() { s += v[i] }\n'
                '    return s\n'
                '}\n'
                'test "Bytes/Vec indexing, for-in, methods, load16/store16, and checkfree BCE" {\n'
                '    let b = Bytes.zeros(4)\n'
                '    b[0] = 0x12; b[1] = 0x34; b[2] = 0x56; b[3] = 0x78\n'
                '    assert_eq(b.read_u16_be(0), 0x1234)\n'
                '    assert_eq(b.read_u32_be(0), 0x12345678)\n'
                '    assert_eq(sum_bytes_cf(b), 0x12 + 0x34 + 0x56 + 0x78)\n'
                '    mut bsum = 0\n'
                '    for byte in b { bsum += byte }\n'
                '    assert_eq(bsum, 0x12 + 0x34 + 0x56 + 0x78)\n'
                '    let v = Vec.fill(3, 10)\n'
                '    v[1] = 22\n'
                '    assert_eq(sum_vec_cf(v), 42)\n'
                '    low_level()\n'
                '}\n\n'
                '// load16 and store16 with constant, simple, and computed offsets\n'
                'trusted fn low_level() {\n'
                '    let p = alloc(16)\n'
                '    store16(p, 0, 0xBEEF)\n'
                '    let off = 2\n'
                '    store16(p, off, 0xCAFE)\n'
                '    store16(p, off + 2, 0x1337)\n'
                '    assert_eq(load16(p, 0), 0xBEEF)\n'
                '    assert_eq(load16(p, off), 0xCAFE)\n'
                '    assert_eq(load16(p, off + 2), 0x1337)\n'
                '}\n'
            )
        bad_cf = os.path.join(td, "bad_cf_field_mut.rama")
        with open(bad_cf, "w") as f:
            f.write(
                '@checkfree\n'
                'fn bad(b: Bytes) -> i64 {\n'
                '    mut s = 0\n'
                '    for i in 0..b.len() { b.len = 0; s += b[i] }\n'
                '    return s\n'
                '}\n'
                'fn main() -> i64 { return 0 }\n'
            )
        l16_p = os.path.join(td, "l16_opt.rama")
        with open(l16_p, "w") as f:
            f.write(
                'trusted fn main() -> i64 {\n'
                '    let p = alloc(16)\n'
                '    store16(p, 0, 0x1234)\n'
                '    let off = 2\n'
                '    store16(p, off, 0x5678)\n'
                '    store16(p, off + 2, 0x9ABC)\n'
                '    if load16(p, 0) != 0x1234 || load16(p, off) != 0x5678 || load16(p, off + 2) != 0x9ABC { return 1 }\n'
                '    return 0\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        rbv = run([comp, "test", bv_p, "--json"], cwd=RAMA_DIR)
        assert rbv.returncode == 0, f"{label} bytes_vec_v18: {rbv.stdout} {rbv.stderr}"
        assert json.loads(rbv.stdout.strip())["passed"] == 1
        rcf = run([comp, "check", "--allow-unformatted", bad_cf], cwd=RAMA_DIR)
        assert rcf.returncode != 0 and "checkfree_violation" in (rcf.stdout + rcf.stderr), f"{label} should reject b.len=0 in checkfree"
        for opt in ["-O0", "-O2"]:
            l16_b = os.path.join(td, f"l16_{label}_{opt[1:]}")
            rl = run([comp, "build", "--allow-unformatted", opt, l16_p, "-o", l16_b], cwd=RAMA_DIR)
            assert rl.returncode == 0, f"{label} {opt} load16 build: {rl.stdout} {rl.stderr}"
            assert run([l16_b], cwd=RAMA_DIR).returncode == 0, f"{label} {opt} load16 run failed"
        # Architecture fitness check: zero raw load*/store* and canonical .len() in apps/web/
        import re
        raw_mem_re = re.compile(r"\b(?:load|store)(?:8|16|32|64)\s*\(")
        raw_len_re = re.compile(r"\b(?:str_len|vec_len|bytes_len)\s*\(")
        for root_d, _, files in os.walk(os.path.join(RAMA_DIR, "apps", "web")):
            for fn in files:
                if fn.endswith(".rama"):
                    fp = os.path.join(root_d, fn)
                    txt = open(fp).read()
                    assert not raw_mem_re.search(txt), f"raw load/store found in application code: {fp}"
                    assert not raw_len_re.search(txt), f"non-canonical *_len() found in application code: {fp}"
        ok("v0.18 Bytes/Vec indexing & methods, load16/store16, checkfree BCE, and zero raw load/store in apps/web/")

    # 13. Milestone v0.19: multiline """ closing-delimiter dedent + .crlf().to_bytes()
    with tempfile.TemporaryDirectory() as td:
        ml_p = os.path.join(td, "ml_dedent.rama")
        with open(ml_p, "w") as f:
            f.write(
                'test "multiline closing-delimiter dedent, blank lines, escaped nl, .crlf().to_bytes()" {\n'
                '    let http = """\n'
                '        HTTP/1.1 400 Bad Request\n'
                '        Connection: close\n'
                '\n'
                '        {"error":"bad"}\n'
                '        """.crlf()\n'
                '    assert_eq(http, "HTTP/1.1 400 Bad Request\\r\\nConnection: close\\r\\n\\r\\n{\\"error\\":\\"bad\\"}")\n'
                '    assert_eq(http.crlf(), http)\n'
                '    let hb = http.to_bytes()\n'
                '    assert_eq(hb.len(), http.len())\n'
                '    assert_eq(hb[0], \'H\')\n'
                '    let esc = """\n'
                '        a\\nb\n'
                '        """\n'
                '    assert_eq(esc, "a\\nb")\n'
                '    let empty = """\n'
                '        """\n'
                '    assert_eq(empty, "")\n'
                '    let name = "rama"\n'
                '    let interp = rf#"""\n'
                '        hi\\t{name}\n'
                '          indented\n'
                '        """#\n'
                '    assert_eq(interp, "hi\\\\trama\\n  indented")\n'
                '}\n'
            )
        bad_ind = os.path.join(td, "bad_indent.rama")
        with open(bad_ind, "w") as f:
            f.write(
                'trusted fn main() -> i64 {\n'
                '    let s = """\n'
                '      too_short\n'
                '        """\n'
                '    return 0\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", ml_p], cwd=RAMA_DIR).returncode == 0
        once_ml = open(ml_p).read()
        assert run([comp, "fmt", ml_p], cwd=RAMA_DIR).returncode == 0
        assert open(ml_p).read() == once_ml, f"ml_dedent fmt not idempotent ({label})"
        rml = run([comp, "test", ml_p, "--json"], cwd=RAMA_DIR)
        assert rml.returncode == 0, f"{label} ml_dedent: {rml.stdout} {rml.stderr}"
        assert json.loads(rml.stdout.strip())["passed"] == 1
        rbi = run([comp, "check", "--allow-unformatted", bad_ind], cwd=RAMA_DIR)
        assert rbi.returncode != 0 and "multiline_indent" in (rbi.stdout + rbi.stderr), f"{label} should reject under-indented multiline string"
        ok("v0.19 multiline closing-delimiter dedent, multiline_indent diagnostic, and .crlf().to_bytes()")

    # 20. Milestone v0.20: `#name(...)` for compiler primitives
    with tempfile.TemporaryDirectory() as td:
        at_p = os.path.join(td, "at_intrinsics.rama")
        with open(at_p, "w") as f:
            f.write(
                'test "#primitive calls (alloc, ds_alloc, load/store 8/16/32/64, #same, syscall0)" {\n'
                '    primitives()\n'
                '}\n\n'
                'trusted fn primitives() {\n'
                '    let p = #alloc(32)\n'
                '    #store8(p, 0, 0xAB)\n'
                '    #store16(p, 2, 0xCDEF)\n'
                '    #store32(p, 4, 0x12345678)\n'
                '    #store64(p, 8, 0x1122334455667788)\n'
                '    assert_eq(#load8(p, 0), 0xAB)\n'
                '    assert_eq(#load16(p, 2), 0xCDEF)\n'
                '    assert_eq(#load32(p, 4), 0x12345678)\n'
                '    assert_eq(#load64(p, 8), 0x1122334455667788)\n'
                '    assert(#same(p, p))\n'
                '    assert(#syscall0(39) > 0)\n'
                '    region r {\n'
                '        let dp = #ds_alloc(8)\n'
                '        #store64(dp, 0, 42)\n'
                '        assert_eq(#load64(dp, 0), 42)\n'
                '    }\n'
                '}\n'
            )
        bad_at = os.path.join(td, "bad_intrinsic.rama")
        with open(bad_at, "w") as f:
            f.write('fn main() -> i64 { return #not_a_real_intrinsic(1) }\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", at_p], cwd=RAMA_DIR).returncode == 0
        once_at = open(at_p).read()
        assert run([comp, "fmt", at_p], cwd=RAMA_DIR).returncode == 0
        assert open(at_p).read() == once_at, f"#primitive fmt not idempotent ({label})"
        rat = run([comp, "test", at_p, "--json"], cwd=RAMA_DIR)
        assert rat.returncode == 0, f"{label} at_intrinsics: {rat.stdout} {rat.stderr}"
        assert json.loads(rat.stdout.strip())["passed"] == 1
        rbad = run([comp, "check", "--allow-unformatted", bad_at], cwd=RAMA_DIR)
        assert rbad.returncode != 0 and "unknown_intrinsic" in (rbad.stdout + rbad.stderr), f"{label} should reject #not_a_real_intrinsic"
        ok("#name(...) syntax of primitives and unknown_intrinsic validation")

    # 21. Milestone v0.21: scoped resource `with expr as name { ... }` (auto-close / transactions)
    with tempfile.TemporaryDirectory() as td:
        wr_p = os.path.join(td, "with_resource.rama")
        with open(wr_p, "w") as f:
            f.write(
                'struct Tx {\n'
                '    id: i64,\n'
                '    log: Vec,\n'
                '    rolled_back: bool\n'
                '}\n'
                'impl Tx {\n'
                '    pub fn begin(id: i64, log: Vec) -> Tx {\n'
                '        log.push(id * 10 + 1)\n'
                '        return Tx { id: id, log: log, rolled_back: false }\n'
                '    }\n'
                '    pub fn rollback(self: Tx) -> i64 {\n'
                '        self.rolled_back = true\n'
                '        self.log.push(self.id * 10 + 9)\n'
                '        return 0\n'
                '    }\n'
                '    pub fn close(self: Tx) -> i64 {\n'
                '        if !self.rolled_back { self.log.push(self.id * 10 + 2) }\n'
                '        return 0\n'
                '    }\n'
                '}\n'
                'fn do_early_return(log: Vec, ok: bool) -> i64 {\n'
                '    with Tx.begin(3, log) as tx {\n'
                '        if !ok { tx.rollback(); return 77 }\n'
                '        return 42\n'
                '    }\n'
                '    return 0\n'
                '}\n'
                'test "with expr as name auto-closes on normal exit, early return, rollback, and multi LIFO" {\n'
                '    let log: Vec = []\n'
                '    with Tx.begin(1, log) as a, Tx.begin(2, log) as b {\n'
                '        assert_eq(a.id, 1)\n'
                '        assert_eq(b.id, 2)\n'
                '    }\n'
                '    // begin(1)=11, begin(2)=21, close(2)=22, close(1)=12\n'
                '    assert_eq(log.len(), 4)\n'
                '    assert_eq(log[0], 11); assert_eq(log[1], 21)\n'
                '    assert_eq(log[2], 22); assert_eq(log[3], 12)\n'
                '    let log2: Vec = []\n'
                '    assert_eq(do_early_return(log2, true), 42)\n'
                '    assert_eq(log2.len(), 2); assert_eq(log2[0], 31); assert_eq(log2[1], 32)\n'
                '    let log3: Vec = []\n'
                '    assert_eq(do_early_return(log3, false), 77)\n'
                '    assert_eq(log3.len(), 2); assert_eq(log3[0], 31); assert_eq(log3[1], 39)\n'
                '    // Contextual `with` remains usable as a variable name\n'
                '    let with = 42\n'
                '    assert_eq(with, 42)\n'
                '}\n'
            )
        bad_nc = os.path.join(td, "bad_no_close.rama")
        with open(bad_nc, "w") as f:
            f.write(
                'struct NoClose { x: i64 }\n'
                'fn mk() -> NoClose { return NoClose { x: 1 } }\n'
                'fn main() -> i64 {\n'
                '    with mk() as r { return r.x }\n'
                '    return 0\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", wr_p], cwd=RAMA_DIR).returncode == 0
        once_wr = open(wr_p).read()
        assert run([comp, "fmt", wr_p], cwd=RAMA_DIR).returncode == 0
        assert open(wr_p).read() == once_wr, f"with_resource fmt not idempotent ({label})"
        rwr = run([comp, "test", wr_p, "--json"], cwd=RAMA_DIR)
        assert rwr.returncode == 0, f"{label} with_resource: {rwr.stdout} {rwr.stderr}"
        assert json.loads(rwr.stdout.strip())["passed"] == 1
        rnc = run([comp, "check", "--allow-unformatted", bad_nc], cwd=RAMA_DIR)
        assert rnc.returncode != 0 and "missing_close" in (rnc.stdout + rnc.stderr), f"{label} should reject missing close()"
        ok("v0.21 scoped resource `with expr as name` (auto-close, LIFO, early return, missing_close)")

    # 22. Milestone v0.22: top-level `const` declarations (int/bool/str/derived) & bare `self` in `impl`
    with tempfile.TemporaryDirectory() as td:
        cs_p = os.path.join(td, "const_self.rama")
        with open(cs_p, "w") as f:
            f.write(
                'pub const BASE = 10\n'
                'const NEG = -1\n'
                'const MASK = (1 << 4) | BASE\n'
                'const FLAG = true && !false\n'
                'const GREET: str = "hello"\n'
                'struct Counter { n: i64 }\n'
                'impl Counter {\n'
                '    pub fn new(n: i64) -> Counter { return Counter { n: n } }\n'
                '    pub fn add(self, d: i64) -> Counter { self.n += d; return self }\n'
                '    pub fn val(self) -> i64 { return self.n }\n'
                '}\n'
                'fn shadow_const(BASE: i64) -> i64 { return BASE }\n'
                'test "const declarations (int/neg/expr/bool/str) and bare self in impl" {\n'
                '    assert_eq(BASE, 10)\n'
                '    assert_eq(NEG, -1)\n'
                '    assert_eq(MASK, 26)\n'
                '    assert(FLAG)\n'
                '    assert_eq(GREET.len(), 5)\n'
                '    assert_eq(GREET, "hello")\n'
                '    assert(GREET == "hello")\n'
                '    assert_eq(shadow_const(99), 99)\n'
                '    assert_eq(Counter.new(BASE).add(MASK).add(NEG).val(), 35)\n'
                '}\n'
            )
        bad_c = os.path.join(td, "bad_const.rama")
        with open(bad_c, "w") as f:
            f.write('fn f() -> i64 { return 1 }\nconst X = f()\nfn main() -> i64 { return X }\n')
        bad_ty = os.path.join(td, "bad_const_ty.rama")
        with open(bad_ty, "w") as f:
            f.write('const X: str = 42\nfn main() -> i64 { return 0 }\n')
        bad_dup = os.path.join(td, "bad_const_dup.rama")
        with open(bad_dup, "w") as f:
            f.write('const X = 1\nconst X = 2\nfn main() -> i64 { return X }\n')
        bad_div = os.path.join(td, "bad_const_div.rama")
        with open(bad_div, "w") as f:
            f.write('const X = (1 << 63) / -1\nfn main() -> i64 { return X }\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", cs_p], cwd=RAMA_DIR).returncode == 0
        once_cs = open(cs_p).read()
        assert run([comp, "fmt", cs_p], cwd=RAMA_DIR).returncode == 0
        assert open(cs_p).read() == once_cs, f"const_self fmt not idempotent ({label})"
        rcs = run([comp, "test", cs_p, "--json"], cwd=RAMA_DIR)
        assert rcs.returncode == 0, f"{label} const_self: {rcs.stdout} {rcs.stderr}"
        assert json.loads(rcs.stdout.strip())["passed"] == 1
        for bp, code in [(bad_c, "non_const_expr"), (bad_ty, "type_mismatch"), (bad_dup, "defined_twice"), (bad_div, "non_const_expr")]:
            rbc = run([comp, "check", "--allow-unformatted", bp], cwd=RAMA_DIR)
            assert rbc.returncode != 0 and code in (rbc.stdout + rbc.stderr), f"{label} {bp} expected {code}, got: {rbc.stdout} {rbc.stderr}"
        ok("v0.22 top-level `const` declarations (type/dup/overflow guards) & bare `self` in `impl`")

    # 16. Milestone v0.22: parallel assignment `a, b = b, a` (swaps, rotation, fields, Vec/Bytes, quicksort)
    with tempfile.TemporaryDirectory() as td:
        ma_p = os.path.join(td, "multi_assign.rama")
        with open(ma_p, "w") as f:
            f.write(
                'struct Pair { x: i64, y: i64 }\n'
                'fn qsort(a: Vec, lo: i64, hi: i64) -> i64 {\n'
                '    if lo >= hi { return 0 }\n'
                '    let pivot = a[lo + ((hi - lo) >> 1)]\n'
                '    mut i = lo\n'
                '    mut j = hi\n'
                '    while i <= j {\n'
                '        while a[i] < pivot { i += 1 }\n'
                '        while a[j] > pivot { j -= 1 }\n'
                '        if i <= j { a[i], a[j] = a[j], a[i]; i += 1; j -= 1 }\n'
                '    }\n'
                '    if lo < j { qsort(a, lo, j) }\n'
                '    if i < hi { qsort(a, i, hi) }\n'
                '    return 0\n'
                '}\n'
                'test "parallel assignment on locals, fib, 3-way rotate, fields, Bytes, Vec quicksort" {\n'
                '    mut x = 10\n'
                '    mut y = 20\n'
                '    x, y = y, x\n'
                '    assert_eq(x, 20)\n'
                '    assert_eq(y, 10)\n'
                '    mut fa = 0\n'
                '    mut fb = 1\n'
                '    for _ in 0..7 { fa, fb = fb, fa + fb }\n'
                '    assert_eq(fa, 13)\n'
                '    mut r0 = 1\n'
                '    mut r1 = 2\n'
                '    mut r2 = 3\n'
                '    r0, r1, r2 = r1, r2, r0\n'
                '    assert_eq(r0, 2); assert_eq(r1, 3); assert_eq(r2, 1)\n'
                '    let p = Pair { x: 3, y: 7 }\n'
                '    p.x, p.y = p.y, p.x\n'
                '    assert_eq(p.x, 7)\n'
                '    assert_eq(p.y, 3)\n'
                '    let b = Bytes.from_str("ab")\n'
                '    b[0], b[1] = b[1], b[0]\n'
                '    assert_eq(b.to_str(), "ba")\n'
                '    let a = Vec.with_cap(6)\n'
                '    a.push(5); a.push(1); a.push(4); a.push(2); a.push(3); a.push(0)\n'
                '    qsort(a, 0, a.len() - 1)\n'
                '    for k in 0..6 { assert_eq(a[k], k) }\n'
                '}\n'
            )
        bad_arity = os.path.join(td, "bad_ma_arity.rama")
        with open(bad_arity, "w") as f:
            f.write('fn main() -> i64 { mut a = 1; mut b = 2; a, b = 3; return 0 }\n')
        bad_lval = os.path.join(td, "bad_ma_lval.rama")
        with open(bad_lval, "w") as f:
            f.write('fn main() -> i64 { 1, 2 = 2, 1; return 0 }\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", ma_p], cwd=RAMA_DIR).returncode == 0
        once_ma = open(ma_p).read()
        assert run([comp, "fmt", ma_p], cwd=RAMA_DIR).returncode == 0
        assert open(ma_p).read() == once_ma, f"multi_assign fmt not idempotent ({label})"
        rma = run([comp, "test", ma_p, "--json"], cwd=RAMA_DIR)
        assert rma.returncode == 0, f"{label} multi_assign: {rma.stdout} {rma.stderr}"
        assert json.loads(rma.stdout.strip())["passed"] == 1
        for bp, code in [(bad_arity, "multi_assign_arity"), (bad_lval, "invalid_multi_assign")]:
            rb = run([comp, "check", "--allow-unformatted", bp], cwd=RAMA_DIR)
            assert rb.returncode != 0 and code in (rb.stdout + rb.stderr), f"{label} {bp} expected {code}"
        ok("v0.22 parallel assignment `a, b = b, a` (swaps, fib, rotate, fields, Vec/Bytes quicksort)")

    # 17. Milestone v0.23: zero-copy slices `a[lo..hi]` + `<->` swap (single & multi) + slice-based qsort
    with tempfile.TemporaryDirectory() as td:
        sl_p = os.path.join(td, "slices_swap.rama")
        with open(sl_p, "w") as f:
            f.write(
                'fn qsort(a: Vec) {\n'
                '    if a.len() <= 1 { return }\n'
                '    let pivot = a[a.len() >> 1]\n'
                '    mut i = 0\n'
                '    mut j = a.len() - 1\n'
                '    while i <= j {\n'
                '        while a[i] < pivot { i += 1 }\n'
                '        while a[j] > pivot { j -= 1 }\n'
                '        if i <= j { a[i] <-> a[j]; i += 1; j -= 1 }\n'
                '    }\n'
                '    if j > 0 { qsort(a[..j + 1]) }\n'
                '    if i < a.len() - 1 { qsort(a[i..]) }\n'
                '}\n'
                'test "zero-copy slices on Vec, Bytes, str + <-> single/multi swap + qsort" {\n'
                '    mut x = 1; mut y = 2; mut u = 10; mut v = 20\n'
                '    x, y <-> u, v\n'
                '    assert_eq(x, 10); assert_eq(y, 20); assert_eq(u, 1); assert_eq(v, 2)\n'
                '    let a = Vec.with_cap(8)\n'
                '    a.push(7); a.push(2); a.push(6); a.push(1); a.push(5); a.push(3); a.push(4); a.push(0)\n'
                '    let mid = a[2..5]\n'
                '    assert_eq(mid.len(), 3)\n'
                '    assert_eq(mid[0], 6)\n'
                '    assert_eq(a[-2..].len(), 2)\n'
                '    assert_eq(a[-2..][0], 4)\n'
                '    assert_eq(a[..-1].len(), 7)\n'
                '    assert_eq(a[..].len(), 8)\n'
                '    let grown = a[1..3]\n'
                '    grown.push(99)\n'
                '    assert_eq(grown.len(), 3)\n'
                '    assert_eq(a[3], 1)\n'
                '    qsort(a)\n'
                '    for k in 0..8 { assert_eq(a[k], k) }\n'
                '    let b = Bytes.from_str("abcdef")\n'
                '    let bs = b[1..4]\n'
                '    assert_eq(bs.to_str(), "bcd")\n'
                '    bs[0] <-> bs[2]\n'
                '    assert_eq(b.to_str(), "adcbef")\n'
                '    let s = "hello world"\n'
                '    assert_eq(s[..5], "hello")\n'
                '    assert_eq(s[6..], "world")\n'
                '    assert_eq(s[-5..], "world")\n'
                '    assert_eq(s[1..-1], "ello worl")\n'
                '}\n'
            )
        bad_sw = os.path.join(td, "bad_sw.rama")
        with open(bad_sw, "w") as f:
            f.write('fn main() -> i64 { 1 <-> 2; return 0 }\n')
        bad_swa = os.path.join(td, "bad_swa.rama")
        with open(bad_swa, "w") as f:
            f.write('fn main() -> i64 { mut a = 1; mut b = 2; a, b <-> a; return 0 }\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", sl_p], cwd=RAMA_DIR).returncode == 0
        once_sl = open(sl_p).read()
        assert run([comp, "fmt", sl_p], cwd=RAMA_DIR).returncode == 0
        assert open(sl_p).read() == once_sl, f"slices_swap fmt not idempotent ({label})"
        rsl = run([comp, "test", sl_p, "--json"], cwd=RAMA_DIR)
        assert rsl.returncode == 0, f"{label} slices_swap: {rsl.stdout} {rsl.stderr}"
        assert json.loads(rsl.stdout.strip())["passed"] == 1
        for bp, code in [(bad_sw, "invalid_swap"), (bad_swa, "swap_arity")]:
            rb = run([comp, "check", "--allow-unformatted", bp], cwd=RAMA_DIR)
            assert rb.returncode != 0 and code in (rb.stdout + rb.stderr), f"{label} {bp} expected {code}"
        ok("v0.23 zero-copy slices `a[lo..hi]` (Vec/Bytes/str) + `<->` swap + slice-based qsort")

    # 18. Milestone v0.24: non-capturing inner `fn` (scoped to enclosing fn) + expression-body `fn f(...) -> T = expr`
    with tempfile.TemporaryDirectory() as td:
        ifn_p = os.path.join(td, "inner_expr_fn.rama")
        with open(ifn_p, "w") as f:
            f.write(
                'struct Boxed { v: i64 }\n'
                'impl Boxed {\n'
                '    pub fn new(v: i64) -> Boxed = Boxed { v: v }\n'
                '    pub fn get(self) -> i64 = self.v\n'
                '    pub fn scaled(self, k: i64) -> i64 {\n'
                '        fn mul(a: i64, b: i64) -> i64 = a * b\n'
                '        return mul(self.v, k)\n'
                '    }\n'
                '}\n'
                'fn qsort(a: Vec) {\n'
                '    fn partition(v: Vec) -> i64 {\n'
                '        let pivot = v[(v.len() - 1) >> 1]\n'
                '        mut i = 0\n'
                '        mut j = v.len() - 1\n'
                '        while i <= j {\n'
                '            while v[i] < pivot { i += 1 }\n'
                '            while v[j] > pivot { j -= 1 }\n'
                '            if i <= j { v[i] <-> v[j]; i += 1; j -= 1 }\n'
                '        }\n'
                '        return i\n'
                '    }\n'
                '    if a.len() <= 1 { return }\n'
                '    let p = partition(a)\n'
                '    if p > 1 && p < a.len() { qsort(a[..p]) }\n'
                '    if p > 0 && p < a.len() - 1 { qsort(a[p..]) }\n'
                '}\n'
                'fn factorial(n: i64) -> i64 {\n'
                '    fn go(k: i64, acc: i64) -> i64 = if k <= 1 { acc } else { go(k - 1, acc * k) }\n'
                '    return go(n, 1)\n'
                '}\n'
                'test "inner fn encapsulation, recursion, and expression-body fn = expr" {\n'
                '    assert_eq(Boxed.new(7).get(), 7)\n'
                '    assert_eq(Boxed.new(7).scaled(6), 42)\n'
                '    assert_eq(factorial(5), 120)\n'
                '    let a = Vec.with_cap(6)\n'
                '    a.push(4); a.push(1); a.push(5); a.push(0); a.push(3); a.push(2)\n'
                '    qsort(a)\n'
                '    for k in 0..6 { assert_eq(a[k], k) }\n'
                '}\n'
            )
        bad_scope = os.path.join(td, "bad_inner_scope.rama")
        with open(bad_scope, "w") as f:
            f.write(
                'fn outer() -> i64 {\n'
                '    fn secret(x: i64) -> i64 = x + 1\n'
                '    return secret(1)\n'
                '}\n'
                'fn main() -> i64 { return secret(2) }\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", ifn_p], cwd=RAMA_DIR).returncode == 0
        once_i = open(ifn_p).read()
        assert run([comp, "fmt", ifn_p], cwd=RAMA_DIR).returncode == 0
        assert open(ifn_p).read() == once_i, f"inner_expr_fn fmt not idempotent ({label})"
        rif = run([comp, "test", ifn_p, "--json"], cwd=RAMA_DIR)
        assert rif.returncode == 0, f"{label} inner_expr_fn: {rif.stdout} {rif.stderr}"
        assert json.loads(rif.stdout.strip())["passed"] == 1
        rbs = run([comp, "build", "--allow-unformatted", bad_scope, "-o", os.path.join(td, f"bad_{label}")], cwd=RAMA_DIR)
        assert rbs.returncode != 0 and "undefined_fn" in (rbs.stdout + rbs.stderr), f"{label} inner fn leaked outside scope: {rbs.stdout} {rbs.stderr}"
        ok("v0.24 inner `fn` encapsulation (recursive, impl, private scope) + expression-body `fn = expr`")

    # 19. Milestone v0.24: `rama fmt` cleans up redundant inferred types (`self: T` in `impl T`, `let` literal/ctor stutter)
    with tempfile.TemporaryDirectory() as td:
        ft_p = os.path.join(td, "fmt_types.rama")
        src_in = (
            'struct Pt { x: i64, y: i64 }\n'
            'impl Pt {\n'
            '    pub fn sum(self: Pt) -> i64 = self.x + self.y\n'
            '}\n'
            'fn main() -> i64 {\n'
            '    let n: i64 = 42\n'
            '    mut flag: bool = true\n'
            '    let s: str = "hello"\n'
            '    let p: Pt = Pt { x: n, y: 1 }\n'
            '    let v: Vec = []\n'
            '    v.push(s)\n'
            '    let kept: str = v[0]\n'
            '    if flag && kept == "hello" { return p.sum() }\n'
            '    return 0\n'
            '}\n'
        )
        label, comp = "stage1", s1_bin
        with open(ft_p, "w") as f:
            f.write(src_in)
        assert run([comp, "fmt", ft_p], cwd=RAMA_DIR).returncode == 0
        got = open(ft_p).read()
        assert "pub fn sum(self) -> i64" in got, f"{label}: expected bare self, got:\n{got}"
        assert "let n = 42\n" in got, f"{label}: expected stripped i64, got:\n{got}"
        assert "mut flag = true\n" in got, f"{label}: expected stripped bool, got:\n{got}"
        assert 'let s = "hello"\n' in got, f"{label}: expected stripped str, got:\n{got}"
        assert "let p = Pt { x: n, y: 1 }\n" in got, f"{label}: expected stripped struct ctor, got:\n{got}"
        assert "let v: Vec = []\n" in got, f"{label}: the type of `[]` must stay, got:\n{got}"
        assert "let kept: str = v[0]\n" in got, f"{label}: must preserve disambiguating annotation, got:\n{got}"
        assert run([comp, "fmt", "--check", ft_p], cwd=RAMA_DIR).returncode == 0, f"{label}: fmt not idempotent"
        ok("v0.24 `rama fmt` cleans up redundant inferred types while preserving disambiguating annotations")

    # 20. Milestone v0.25: monomorphized generics (`Vec<T>`, `fn qsort<T>(a: Vec<T>)`, `for w in words` without casts)
    with tempfile.TemporaryDirectory() as td:
        gn_p = os.path.join(td, "generics.rama")
        with open(gn_p, "w") as f:
            f.write(
                'fn qsort<T>(a: Vec<T>) {\n'
                '    if a.len() <= 1 { return }\n'
                '    let last = a.len() - 1\n'
                '    let pivot = a[last]\n'
                '    mut i = 0\n'
                '    for j in 0..last {\n'
                '        if a[j] < pivot { a[i] <-> a[j]; i += 1 }\n'
                '    }\n'
                '    a[i] <-> a[last]\n'
                '    qsort(a[..i])\n'
                '    qsort(a[i + 1..])\n'
                '}\n'
                'fn first_or<T>(a: Vec<T>, def: T) -> T = if a.len() > 0 { a[0] } else { def }\n'
                'test "monomorphized generics Vec<T>, qsort<T> on i64 and str, explicit <T>, for-in" {\n'
                '    let nums: Vec<i64> = []\n'
                '    nums.push(5); nums.push(1); nums.push(4); nums.push(2); nums.push(3); nums.push(0)\n'
                '    qsort(nums)\n'
                '    for k in 0..6 { assert_eq(nums[k], k) }\n'
                '    assert_eq(first_or(nums, -1), 0)\n'
                '    let words: Vec<str> = []\n'
                '    words.push("pear"); words.push("apple"); words.push("mango"); words.push("banana")\n'
                '    qsort<str>(words)\n'
                '    assert_eq(words[0], "apple")\n'
                '    assert_eq(words[1], "banana")\n'
                '    assert_eq(words[2], "mango")\n'
                '    assert_eq(words[3], "pear")\n'
                '    assert_eq(first_or(words, "none"), "apple")\n'
                '    mut total_len = 0\n'
                '    for w in words { total_len += w.len() }\n'
                '    assert_eq(total_len, 20)\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", gn_p], cwd=RAMA_DIR).returncode == 0
        once_g = open(gn_p).read()
        assert run([comp, "fmt", gn_p], cwd=RAMA_DIR).returncode == 0
        assert open(gn_p).read() == once_g, f"generics fmt not idempotent ({label})"
        rgn = run([comp, "test", gn_p, "--json"], cwd=RAMA_DIR)
        assert rgn.returncode == 0, f"{label} generics: {rgn.stdout} {rgn.stderr}"
        assert json.loads(rgn.stdout.strip())["passed"] == 1
        ok("v0.25 monomorphized generics (`Vec<T>`, `fn qsort<T>`, call-site inference, `for w in words`)")

    # 21. Milestone v0.26: flat-memory open-addressed `Map` (set/get/del/resize/tombstone/keys/clone)
    with tempfile.TemporaryDirectory() as td:
        mp_p = os.path.join(td, "flat_map.rama")
        with open(mp_p, "w") as f:
            f.write(
                'test "flat-memory Map insert, update, resize past 100 entries, del, tombstones, keys, clone" {\n'
                '    let m = Map.new().set("a", "alpha").set("b", "beta")\n'
                '    assert_eq(m.len(), 2)\n'
                '    assert_eq(m.get("a"), "alpha")\n'
                '    assert_eq(m.get_or("missing", "def"), "def")\n'
                '    m.set("a", "ALPHA")\n'
                '    assert_eq(m.len(), 2)\n'
                '    assert_eq(m.get("a"), "ALPHA")\n'
                '    assert(m.del("b"))\n'
                '    assert(!m.del("b"))\n'
                '    assert(!m.has("b"))\n'
                '    assert_eq(m.len(), 1)\n'
                '    for i in 0..120 { m.set_i64(f"k{i}", i * 10) }\n'
                '    assert_eq(m.len(), 121)\n'
                '    assert_eq(m.get_i64("k0", -1), 0)\n'
                '    assert_eq(m.get_i64("k119", -1), 1190)\n'
                '    for i in 0..60 { assert(m.del(f"k{i}")) }\n'
                '    assert_eq(m.len(), 61)\n'
                '    assert_eq(m.get_i64("k59", -1), -1)\n'
                '    assert_eq(m.get_i64("k60", -1), 600)\n'
                '    let cp = m.clone()\n'
                '    cp.set("a", "CLONE")\n'
                '    assert_eq(m.get("a"), "ALPHA")\n'
                '    assert_eq(cp.get("a"), "CLONE")\n'
                '    mut klen = 0\n'
                '    for k in m.keys() { klen += k.len() }\n'
                '    assert(klen > 100)\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", mp_p], cwd=RAMA_DIR).returncode == 0
        rmp = run([comp, "test", mp_p, "--json"], cwd=RAMA_DIR)
        assert rmp.returncode == 0, f"{label} flat_map: {rmp.stdout} {rmp.stderr}"
        assert json.loads(rmp.stdout.strip())["passed"] == 1
        ok("v0.26 flat-memory open-addressed `Map` (set/get/del/resize/keys/clone + MjCtx)")

    # 22. Milestone v0.27: `?` error propagation on `Result` & `Option` (happy path, chained `?`, early return + defer cleanup)
    with tempfile.TemporaryDirectory() as td:
        tr_p = os.path.join(td, "try_op.rama")
        with open(tr_p, "w") as f:
            f.write(
                'struct Guard { log: Vec }\n'
                'impl Guard {\n'
                '    pub fn new(log: Vec) -> Guard = Guard { log: log }\n'
                '    pub fn close(self) { self.log.push(99) }\n'
                '}\n'
                'enum Result { Ok(i64), Err(str) }\n'
                'enum Option { Some(i64), None }\n'
                'fn safe_div(a: i64, b: i64) -> Result {\n'
                '    if b == 0 { return Err("div_by_zero") }\n'
                '    return Ok(a / b)\n'
                '}\n'
                'fn compute(a: i64, b: i64, c: i64, log: Vec) -> Result {\n'
                '    with Guard.new(log) as g {\n'
                '        let x = safe_div(a, b)? + safe_div(a, c)?\n'
                '        return Ok(x)\n'
                '    }\n'
                '}\n'
                'fn find_pos(v: Vec, target: i64) -> Option {\n'
                '    for i in 0..v.len() { if v[i] == target { return Some(i) } }\n'
                '    return None\n'
                '}\n'
                'fn sum_pos(v: Vec, a: i64, b: i64) -> Option {\n'
                '    let i = find_pos(v, a)?\n'
                '    let j = find_pos(v, b)?\n'
                '    return Some(i + j)\n'
                '}\n'
                'test "? error propagation on Result, Option, chained ?, and with-resource cleanup" {\n'
                '    let log: Vec = []\n'
                '    let r1 = compute(100, 5, 4, log)\n'
                '    match r1 {\n'
                '        Result.Ok(v) => assert_eq(v, 45),\n'
                '        Result.Err(_) => assert(false)\n'
                '    }\n'
                '    assert_eq(log.len(), 1)\n'
                '    let r2 = compute(100, 5, 0, log)\n'
                '    match r2 {\n'
                '        Result.Ok(_) => assert(false),\n'
                '        Result.Err(msg) => assert(str_eq(msg, "div_by_zero"))\n'
                '    }\n'
                '    assert_eq(log.len(), 2)\n'
                '    assert_eq(log[1], 99)\n'
                '    let v: Vec = []; v.push(10); v.push(20); v.push(30)\n'
                '    match sum_pos(v, 20, 30) {\n'
                '        Option.Some(s) => assert_eq(s, 3),\n'
                '        Option.None => assert(false)\n'
                '    }\n'
                '    match sum_pos(v, 20, 99) {\n'
                '        Option.Some(_) => assert(false),\n'
                '        Option.None => assert(true)\n'
                '    }\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", tr_p], cwd=RAMA_DIR).returncode == 0
        rtr = run([comp, "test", tr_p, "--json"], cwd=RAMA_DIR)
        assert rtr.returncode == 0, f"{label} try_op: {rtr.stdout} {rtr.stderr}"
        assert json.loads(rtr.stdout.strip())["passed"] == 1
        ok("v0.27 `?` error propagation on `Result` & `Option` (chained ?, with-resource cleanup)")

    # 23. Milestone v0.29: Clojure-style Vec/Map literals `[1, 2, 3]`, `{"k": "v"}` + Nim-style UFCS `nums.qsort()`
    with tempfile.TemporaryDirectory() as td:
        lu_p = os.path.join(td, "lit_ufcs.rama")
        with open(lu_p, "w") as f:
            f.write(
                'fn qsort<T>(a: Vec<T>) {\n'
                '    if a.len() <= 1 { return }\n'
                '    let last = a.len() - 1\n'
                '    let pivot = a[last]\n'
                '    mut i = 0\n'
                '    for j in 0..last {\n'
                '        if a[j] < pivot { a[i] <-> a[j]; i += 1 }\n'
                '    }\n'
                '    a[i] <-> a[last]\n'
                '    qsort(a[..i])\n'
                '    qsort(a[i + 1..])\n'
                '}\n'
                'fn double(x: i64) -> i64 = x * 2\n'
                'fn add(x: i64, y: i64) -> i64 = x + y\n'
                'test "Vec literals, Map literals, and Nim-style UFCS" {\n'
                '    let nums = [5, 1, 4, 2, 3, 0]\n'
                '    nums.qsort()\n'
                '    for k in 0..6 { assert_eq(nums[k], k) }\n'
                '    let words = ["pear", "apple", "mango", "banana"]\n'
                '    words.qsort()\n'
                '    assert_eq(words[0], "apple")\n'
                '    assert_eq(words[3], "pear")\n'
                '    let empty: Vec<i64> = []\n'
                '    assert_eq(empty.len(), 0)\n'
                '    let cfg = {"host": "127.0.0.1", "port": "8080"}\n'
                '    assert_eq(cfg.get("host"), "127.0.0.1")\n'
                '    assert_eq(cfg.get("port"), "8080")\n'
                '    let counts = {"a": 10, "b": 32}\n'
                '    assert_eq(counts.get_i64("a", 0) + counts.get_i64("b", 0), 42)\n'
                '    assert_eq(10.double().add(22), 42)\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", lu_p], cwd=RAMA_DIR).returncode == 0
        rlu = run([comp, "test", lu_p, "--json"], cwd=RAMA_DIR)
        assert rlu.returncode == 0, f"{label} lit_ufcs: {rlu.stdout} {rlu.stderr}"
        assert json.loads(rlu.stdout.strip())["passed"] == 1
        ok("v0.29 Vec/Map literals (`[1, 2, 3]`, `{\"k\": \"v\"}`) + Nim-style UFCS (`nums.qsort()`, `10.double().add(22)`)")

    # 24. Milestone v0.30: OCaml-style tuples `(a, b)`, `let (left, right) = expr`, `.split_at(i)`, typed `match` payloads
    with tempfile.TemporaryDirectory() as td:
        tp_p = os.path.join(td, "tuples_match.rama")
        with open(tp_p, "w") as f:
            f.write(
                'fn qsort<T>(a: Vec<T>) {\n'
                '    if a.len() <= 1 { return }\n'
                '    let last = a.len() - 1\n'
                '    let pivot = a[last]\n'
                '    mut i = 0\n'
                '    for j in 0..last {\n'
                '        if a[j] < pivot { a[i] <-> a[j]; i += 1 }\n'
                '    }\n'
                '    a[i] <-> a[last]\n'
                '    let (left, right) = a.split_at(i)\n'
                '    left.qsort()\n'
                '    right[1..].qsort()\n'
                '}\n'
                'fn min_max(a: i64, b: i64) -> (i64, i64) = if a < b { (a, b) } else { (b, a) }\n'
                'enum Result { Ok(i64), Err(str) }\n'
                'fn fail_msg() -> Result = Err("boom")\n'
                'test "tuples, let (a, b) destructuring, split_at, and typed match payloads" {\n'
                '    let (mut lo, hi) = min_max(9, 2)\n'
                '    assert_eq(lo, 2)\n'
                '    assert_eq(hi, 9)\n'
                '    lo += 3\n'
                '    assert_eq(lo, 5)\n'
                '    let (head, tail) = "hello:world".split_at(5)\n'
                '    assert_eq(head, "hello")\n'
                '    assert_eq(tail, ":world")\n'
                '    let words = ["pear", "apple", "mango", "banana"]\n'
                '    words.qsort()\n'
                '    assert_eq(words[0], "apple")\n'
                '    assert_eq(words[3], "pear")\n'
                '    match fail_msg() {\n'
                '        Result.Ok(_) => assert(false),\n'
                '        Result.Err(msg) => assert_eq(msg, "boom")\n'
                '    }\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", tp_p], cwd=RAMA_DIR).returncode == 0
        rtp = run([comp, "test", tp_p, "--json"], cwd=RAMA_DIR)
        assert rtp.returncode == 0, f"{label} tuples_match: {rtp.stdout} {rtp.stderr}"
        assert json.loads(rtp.stdout.strip())["passed"] == 1
        ok("v0.30 tuples `(a, b)`, `let (left, right) = expr`, `.split_at(i)`, & typed `match` payloads")

    # 25. Milestone v0.31: zero-overhead inline lambdas (`|x| expr`, `|a, b| expr`, `_` placeholder) for filter/map/fold
    with tempfile.TemporaryDirectory() as td:
        lm_p = os.path.join(td, "lambdas.rama")
        with open(lm_p, "w") as f:
            f.write(
                'test "inline lambdas (_ placeholder & |x| syntax) for filter, map, fold + outer capture" {\n'
                '    let nums = [1, 2, 3, 4, 5, 6]\n'
                '    let scale = 10\n'
                '    let evens = nums.filter(_ % 2 == 0).map(_ * scale)\n'
                '    assert_eq(evens.len(), 3)\n'
                '    assert_eq(evens[0], 20)\n'
                '    assert_eq(evens[1], 40)\n'
                '    assert_eq(evens[2], 60)\n'
                '    let sum = evens.fold(0, |acc, x| acc + x)\n'
                '    assert_eq(sum, 120)\n'
                '    let sq = [2, 3, 4].map(|x| x * x)\n'
                '    assert_eq(sq[0], 4)\n'
                '    assert_eq(sq[2], 16)\n'
                '    let words = ["hi", "apple", "ok", "banana"]\n'
                '    let long_sum = words.filter(_.len() > 2).map(_.len()).fold(0, |a, b| a + b)\n'
                '    assert_eq(long_sum, 11)\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", lm_p], cwd=RAMA_DIR).returncode == 0
        rlm = run([comp, "test", lm_p, "--json"], cwd=RAMA_DIR)
        assert rlm.returncode == 0, f"{label} lambdas: {rlm.stdout} {rlm.stderr}"
        assert json.loads(rlm.stdout.strip())["passed"] == 1
        ok("v0.31 inline lambdas (`_ % 2 == 0`, `|x| x * x`, `|acc, x| acc + x`) for filter/map/fold")

    # 26. Milestone v0.36: native f64 SSE2 math + packed Vec<i32> (4B) & Vec<u8> (1B, unified with Bytes)
    with tempfile.TemporaryDirectory() as td:
        fp_p = os.path.join(td, "f64_vec.rama")
        with open(fp_p, "w") as f:
            f.write(
                'test "f64 SSE2 math, Vec<f64>, packed Vec<i32>, and unified Vec<u8>" {\n'
                '    mut a = 3.5\n'
                '    let b = 2.0\n'
                '    assert(a + b == 5.5)\n'
                '    assert(a - b == 1.5)\n'
                '    assert(a * b == 7.0)\n'
                '    assert(7.0 / b == 3.5)\n'
                '    assert(-a == -3.5)\n'
                '    assert(b < a && a > b && b <= 2.0 && a >= 3.5 && a != b)\n'
                '    a += 0.5\n'
                '    assert(a == 4.0)\n'
                '    a -= 1.0\n'
                '    assert(a == 3.0)\n'
                '    assert(sqrt(9.0) == 3.0)\n'
                '    assert_eq(to_i64(sqrt(16.0) + to_f64(2)), 6)\n'
                '    assert_eq(f"{3.25}", "3.25")\n'
                '    let vf = Vec<f64>.with_cap(4)\n'
                '    vf.push(1.5)\n'
                '    vf.push(2.5)\n'
                '    assert(vf[0] + vf[1] == 4.0)\n'
                '    let v32 = Vec<i32>.with_cap(4)\n'
                '    v32.push(-7)\n'
                '    v32.push(42)\n'
                '    v32.push(100)\n'
                '    assert_eq(v32.len(), 3)\n'
                '    assert_eq(v32[0], -7)\n'
                '    assert_eq(v32[1], 42)\n'
                '    v32[1] = -99\n'
                '    assert_eq(v32[1], -99)\n'
                '    mut s32 = 0\n'
                '    for x in v32 { s32 += x }\n'
                '    assert_eq(s32, -6)\n'
                '    let sub = v32[1..3]\n'
                '    assert_eq(sub.len(), 2)\n'
                '    assert_eq(sub[0], -99)\n'
                '    assert_eq(sub[1], 100)\n'
                '    let vu8 = Vec<u8>.with_cap(8)\n'
                '    vu8.push(72)\n'
                '    vu8.push(105)\n'
                '    vu8.append("!")\n'
                '    assert_eq(vu8.len(), 3)\n'
                '    assert_eq(vu8[0], 72)\n'
                '    assert_eq(vu8.to_str(), "Hi!")\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", fp_p], cwd=RAMA_DIR).returncode == 0
        rfp = run([comp, "test", fp_p, "--json"], cwd=RAMA_DIR)
        assert rfp.returncode == 0, f"{label} f64_vec: {rfp.stdout} {rfp.stderr}"
        assert json.loads(rfp.stdout.strip())["passed"] == 1
        ok("v0.36 native f64 SSE2 math, Vec<f64>, packed Vec<i32> (4B), & unified Vec<u8> (1B)")

    # 27. Milestone v0.37: "Ho! " * 3, n.times(...), and std/cli.rama (flags, .env, validation)
    with tempfile.TemporaryDirectory() as td:
        cli_p = os.path.join(td, "cli_test.rama")
        with open(cli_p, "w") as f:
            f.write(
                f'use std/cli\n'
                'fn parse_port(cli: Cli) -> i64 | CliError {\n'
                '    return cli.int_range("port", 8080, 1, 65535)\n'
                '}\n'
                'test "str repeat, n.times, Cli flag/pos parsing & Env dotenv validation" {\n'
                '    assert_eq("Ho! " * 3, "Ho! Ho! Ho! ")\n'
                '    assert_eq("x" * 0, "")\n'
                '    mut acc = 0\n'
                '    4.times(|i| { acc += i })\n'
                '    assert_eq(acc, 6)\n'
                '    let b = Vec<u8>.with_cap(16)\n'
                '    3.times(|| b.append("Ho! "))\n'
                '    assert_eq(b.to_str(), "Ho! Ho! Ho! ")\n'
                '    let cli = Cli.parse(["--port=9090", "-v", "--host", "127.0.0.1", "serve", "--", "--raw"])\n'
                '    assert(cli.has("v"))\n'
                '    assert_eq(cli.str("host", "0.0.0.0"), "127.0.0.1")\n'
                '    assert_eq(cli.pos_len(), 2)\n'
                '    assert_eq(cli.pos(0), "serve")\n'
                '    assert_eq(cli.pos(1), "--raw")\n'
                '    let p_ok = parse_port(cli) else { -1 }\n'
                '    assert_eq(p_ok, 9090)\n'
                '    let bad = Cli.parse(["--port=99999"])\n'
                '    let p_bad = parse_port(bad) else { -1 }\n'
                '    assert_eq(p_bad, -1)\n'
                '    let env = Env.parse_dotenv("# comment\\nexport APP_PORT=4000\\nAPP_NAME=\\"rama-app\\"\\n")\n'
                '    assert_eq(env.get("APP_NAME", ""), "rama-app")\n'
                '    let ep = env.int("APP_PORT", 80) else { -1 }\n'
                '    assert_eq(ep, 4000)\n'
                '    let miss = env.req("MISSING_KEY_XYZ")\n'
                '    assert(miss is_a CliError)\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", cli_p], cwd=RAMA_DIR).returncode == 0
        rc = run([comp, "test", cli_p, "--json"], cwd=RAMA_DIR)
        assert rc.returncode == 0, f"{label} cli_test: {rc.stdout} {rc.stderr}"
        assert json.loads(rc.stdout.strip())["passed"] == 1
        ok("v0.37 str * n, n.times(...), and std/cli.rama (flags, .env, Result validation)")

    # 28. Milestone v0.38: Native ELF64 .symtab/.strtab/.shstrtab (nm/perf/gdb)
    with tempfile.TemporaryDirectory() as td:
        prof_src = os.path.join(td, "prof_demo.rama")
        with open(prof_src, "w") as f:
            f.write(
                'fn hotspot_work(n: i64) -> i64 {\n'
                '    mut s = 0\n'
                '    for i in 0..n { s += (i * 3) ^ (i >> 1) }\n'
                '    return s\n'
                '}\n'
                'fn main() -> i64 {\n'
                '    println(f"{hotspot_work(10000)}")\n'
                '    return 0\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        out_bin = os.path.join(td, f"prof_{label}")
        rb = run([comp, "build", "--allow-unformatted", prof_src, "-o", out_bin], cwd=RAMA_DIR)
        assert rb.returncode == 0, f"{label} build: {rb.stderr}"
        rnm = run(["nm", out_bin], cwd=RAMA_DIR)
        assert rnm.returncode == 0, f"{label} nm: {rnm.stderr}"
        assert " T _start" in rnm.stdout, f"{label} missing _start in nm: {rnm.stdout}"
        assert " T main" in rnm.stdout, f"{label} missing main in nm: {rnm.stdout}"
        assert " T hotspot_work" in rnm.stdout, f"{label} missing hotspot_work in nm: {rnm.stdout}"
        ok("v0.38 ELF64 .symtab/.strtab/.shstrtab (nm/perf/gdb)")

    run_main_args_tests(s1_bin)
    run_profile_tests(s1_bin)

    # 29. Milestone v0.39: Crystal-style safe `extern` FFI (needs { Ffi }, JIT + dynamic ELF64) & concurrency (std/sync.rama)
    with tempfile.TemporaryDirectory() as td:
        ffi_ok = os.path.join(td, "ffi_ok.rama")
        with open(ffi_ok, "w") as f:
            f.write(
                'extern "libm.so.6" {\n'
                '    fn cos(x: f64) -> f64\n'
                '    fn pow(x: f64, y: f64) -> f64\n'
                '}\n'
                'extern "libc.so.6" {\n'
                '    fn labs(x: i64) -> i64\n'
                '    fn strlen(s: str) -> i64\n'
                '}\n'
                'trusted fn unit() -> f64 { return cos(0.0) }\n'
                'fn hundred() -> i64 { return to_i64(unit() * 100.0) }\n'
                'fn declared() -> i64 needs { Ffi } { return hundred() }\n'
                'trusted fn size(x: i64) -> i64 { return labs(x) }\n'
                'fn sizes() -> i64 { let x = -3; return [-1, -2].map(size)[1] + x.size() - 5 }\n'
                'trusted fn main() -> i64 {\n'
                '    let c = declared()\n'
                '    let p = to_i64(pow(2.0, 10.0))\n'
                '    let a = labs(-42)\n'
                '    let n = strlen("hello rama") + sizes()\n'
                '    println(f"{c}|{p}|{a}|{n}")\n'
                '    return 0\n'
                '}\n'
            )
        # `Ffi` is inferred, but a written `needs` list and `@pure` are promises that exclude it
        ffi_bads = []
        for bi, bad_src in enumerate([
            'trusted fn f() -> i64 needs {} { return labs(-1) }\nfn main() {}\n',
            'trusted fn g() -> i64 { return labs(-1) }\nfn f() -> i64 needs {} { return g() }\nfn main() {}\n',
            'trusted fn g() -> i64 { return labs(-1) }\n@pure\nfn f() -> i64 { return g() }\nfn main() {}\n',
            'proto Clk { fn now() -> i64 }\ntrusted fn g() -> i64 { return labs(-1) }\nfn f() -> i64 needs { Clk } { return g() + Clk.now() }\nfn main() {}\n',
            'fn f() -> i64 needs {} { return main() }\ntrusted fn main() -> i64 { return labs(-1) }\n',
            'trusted fn main() -> i64 needs {} { return labs(-1) }\n',
            'proto Clk { fn now() -> i64 }\ntrusted fn g() -> i64 { return labs(-1) + Clk.now() }\nfn main() -> i64 { return g() }\n',
        ]):
            ffi_bads.append(os.path.join(td, f"ffi_bad{bi}.rama"))
            with open(ffi_bads[-1], "w") as f:
                f.write('extern "libc.so.6" { fn labs(x: i64) -> i64 }\n' + bad_src)
        ffi_cf_bad = os.path.join(td, "ffi_cf_bad.rama")
        with open(ffi_cf_bad, "w") as f:
            f.write(
                'extern "libc.so.6" {\n'
                '    fn labs(x: i64) -> i64\n'
                '}\n'
                '@checkfree trusted fn bad(x: i64) -> i64 needs { Ffi } {\n'
                '    return labs(x)\n'
                '}\n'
                'fn main() -> i64 needs { Ffi } { return bad(-1) }\n'
            )
        sync_p = os.path.join(td, "sync_test.rama")
        with open(sync_p, "w") as f:
            f.write(
                f'use std/sync\n'
                'fn producer(ch: Channel<i64>) -> i64 {\n'
                '    for i in 1..101 { ch.send(i) }\n'
                '    return 100\n'
                '}\n'
                'fn inc_worker(counter: AtomicInt) -> i64 {\n'
                '    for i in 0..500 { counter.add(1) }\n'
                '    return 500\n'
                '}\n'
                'fn main() -> i64 {\n'
                '    let ch = Channel<i64>.new(8)\n'
                '    let t = Task.spawn(producer, ch)\n'
                '    mut sum = 0\n'
                '    for i in 0..100 { sum += ch.recv_or(0) }\n'
                '    let sent = t.join()\n'
                '    ch.close()\n'
                '    assert_eq(ch.recv_or(-1), -1)\n'
                '    let counter = AtomicInt.new(0)\n'
                '    with Scope.new() as s {\n'
                '        s.spawn(inc_worker, counter)\n'
                '        s.spawn(inc_worker, counter)\n'
                '        s.spawn(inc_worker, counter)\n'
                '        s.spawn(inc_worker, counter)\n'
                '    }\n'
                '    let total_inc = counter.load()\n'
                '    println(f"{sum}|{sent}|{total_inc}")\n'
                '    return 0\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        # 1. FFI run + AOT build
        rr = run([comp, "run", ffi_ok], cwd=RAMA_DIR)
        assert rr.returncode == 0 and rr.stdout.strip() == "100|1024|42|10", f"{label} ffi run: {rr.stdout} {rr.stderr}"
        fbin = os.path.join(td, f"ffi_{label}")
        assert run([comp, "build", "--allow-unformatted", ffi_ok, "-o", fbin], cwd=RAMA_DIR).returncode == 0
        rfb = run([fbin], cwd=RAMA_DIR)
        assert rfb.returncode == 0 and rfb.stdout.strip() == "100|1024|42|10", f"{label} ffi bin: {rfb.stdout} {rfb.stderr}"
        # 2. FFI safety gates
        for ffi_bad in ffi_bads:
            rbad = run([comp, "check", "--allow-unformatted", ffi_bad], cwd=RAMA_DIR)
            assert rbad.returncode != 0 and "missing_provider" in rbad.stderr, f"{label} {ffi_bad}: {rbad.stderr}"
        rcfb = run([comp, "check", "--allow-unformatted", ffi_cf_bad], cwd=RAMA_DIR)
        assert rcfb.returncode != 0 and "checkfree_violation" in rcfb.stderr, f"{label} ffi_cf_bad: {rcfb.stderr}"
        # 3. Concurrency (Task.spawn + Channel + structured Scope + AtomicInt)
        sbin = os.path.join(td, f"sync_{label}")
        assert run([comp, "build", "--allow-unformatted", sync_p, "-o", sbin], cwd=RAMA_DIR).returncode == 0
        rsb = run([sbin], cwd=RAMA_DIR)
        assert rsb.returncode == 0 and rsb.stdout.strip() == "5050|100|2000", f"{label} sync: {rsb.stdout} {rsb.stderr}"
        ok("v0.39 Crystal-style safe `extern` FFI (inferred `Ffi`, JIT + dynamic ELF64) & std/sync.rama (Task/Channel/Scope/AtomicInt)")

    # 30. Milestones v0.40-v0.42: Julia broadcasting (`.+`, `.*`), `par_for`/`ThreadPool`, `riscv64-linux` ELF64, `ext/quantum/` & `ext/accel/`
    with tempfile.TemporaryDirectory() as td:
        jl_p = os.path.join(td, "julia_par.rama")
        with open(jl_p, "w") as f:
            f.write(
                f'use std/sync\n'
                'trusted fn sum_chunk(r: ParRange) -> i64 {\n'
                '    mut loc = 0\n'
                '    for i in r.start..r.end { loc += i + 1 }\n'
                '    atomic_add(r.ctx, 0, loc)\n'
                '    return loc\n'
                '}\n'
                'fn pool_add(cell: AtomicInt) -> i64 {\n'
                '    cell.add(7)\n'
                '    return 0\n'
                '}\n'
                'trusted fn main() -> i64 {\n'
                '    let a = Vec<f64>.with_cap(4)\n'
                '    let b = Vec<f64>.with_cap(4)\n'
                '    for i in 1..5 { a.push(to_f64(i)); b.push(to_f64(i * 10)) }\n'
                '    let c = a .+ b .* 2.0\n'
                '    let d = vec_f64_dot(a, c)\n'
                '    let vi = [1, 2, 3, 4]\n'
                '    let vj = vi .* 3 .+ 1\n'
                '    let acc = AtomicInt.new(0)\n'
                '    par_for(100, 4, sum_chunk, acc.cell)\n'
                '    let par_sum = acc.load()\n'
                '    let pcell = AtomicInt.new(0)\n'
                '    with ThreadPool.new(2) as pool {\n'
                '        for k in 0..10 { pool.submit(pool_add, pcell) }\n'
                '    }\n'
                '    let pool_sum = pcell.load()\n'
                '    println(f"{to_i64(c[0])}|{to_i64(c[3])}|{to_i64(d)}|{vj[3]}|{par_sum}|{pool_sum}")\n'
                '    return 0\n'
                '}\n'
            )
        rv_src = os.path.join(td, "rv_linux.rama")
        with open(rv_src, "w") as f:
            f.write('fn main() -> i64 { let x = 20; return x + 22 }\n')
        acc_p = os.path.join(td, "accel_demo.rama")
        with open(acc_p, "w") as f:
            f.write(
                f'use ext/accel/tt_metal\n'
                f'use ext/accel/csl\n'
                'test "Tenstorrent TT-Metal & Cerebras CSL codegen" {\n'
                '    let tt = TtKernel.new("vec_add", 8, 8, 16).add_tiles(0, 1, 16).finish()\n'
                '    assert(tt.contains("add_tiles(0, 1, 0, 0, 0)"))\n'
                '    let csl = CslLayout.new(16, 16, "pe.csl").bind_pe_grid(256).finish()\n'
                '    assert(csl.contains("@set_rectangle(width, height)"))\n'
                '    assert(csl.contains("@set_tile_code"))\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        # 1. Julia broadcasting + par_for + ThreadPool
        jbin = os.path.join(td, f"jl_{label}")
        assert run([comp, "build", "--allow-unformatted", jl_p, "-o", jbin], cwd=RAMA_DIR).returncode == 0
        rjb = run([jbin], cwd=RAMA_DIR)
        assert rjb.returncode == 0 and rjb.stdout.strip() == "21|84|630|13|5050|70", f"{label} julia_par: {rjb.stdout} {rjb.stderr}"
        # 2. riscv64-linux ELF64
        rv_bin = os.path.join(td, f"rv_{label}")
        rrv = run([comp, "build", "--allow-unformatted", "--target", "riscv64-linux", rv_src, "-o", rv_bin], cwd=RAMA_DIR)
        assert rrv.returncode == 0, f"{label} riscv64-linux: {rrv.stderr}"
        hdr = open(rv_bin, "rb").read(64)
        assert hdr[:4] == b"\x7fELF" and int.from_bytes(hdr[18:20], "little") == 243, f"{label} bad EM_RISCV"
        assert int.from_bytes(hdr[24:32], "little") == 0x10100, f"{label} bad riscv64-linux entry"
        # 3. Formal proofs on ext/quantum & ext/accel
        for pf, want in [
            ("ext/quantum/quantum.rama", "7 theorem(s) proved"),
            ("ext/accel/tt_metal.rama", "3 theorem(s) proved"),
            ("ext/accel/csl.rama", "2 theorem(s) proved"),
            ("ext/accel/dgx_nccl.rama", "2 theorem(s) proved"),
        ]:
            rp = run([comp, "prove", pf], cwd=RAMA_DIR)
            assert rp.returncode == 0 and want in rp.stdout, f"{label} prove {pf}: {rp.stdout} {rp.stderr}"
        # 4. Quantum & Accel tests
        rq = run([comp, "test", "ext/quantum/demo.rama", "--json"], cwd=RAMA_DIR)
        assert rq.returncode == 0 and json.loads(rq.stdout.strip())["passed"] == 1
        ra = run([comp, "test", acc_p, "--json"], cwd=RAMA_DIR)
        assert ra.returncode == 0 and json.loads(ra.stdout.strip())["passed"] == 1
        ok("v0.40-v0.42 Julia broadcasting (`.+`/`.*`), `par_for`/`ThreadPool`, `riscv64-linux`, `ext/quantum` & `ext/accel`")

    # 31. Milestone v0.43: AVX2 256-bit SIMD (`simd for`, `simd_i32_sum`, `simd_i64_sum`, `simd_f64_dot`, AVX2 `.+`/`.-`/`.*`/`./`)
    with tempfile.TemporaryDirectory() as td:
        simd_p = os.path.join(td, "simd_avx2.rama")
        with open(simd_p, "w") as f:
            f.write(
                'test "AVX2 simd for reductions and vectorized f64 broadcasting with scalar tails" {\n'
                '    let v32 = Vec<i32>.with_cap(17)\n'
                '    mut want32 = 0\n'
                '    for i in 0..17 {\n'
                '        let x = i * 3 - 20\n'
                '        v32.push(x)\n'
                '        want32 += x\n'
                '    }\n'
                '    mut got32 = 0\n'
                '    simd for x in v32 { got32 += x }\n'
                '    assert_eq(got32, want32)\n'
                '    let v64 = Vec.with_cap(19)\n'
                '    mut want64 = 0\n'
                '    for i in 0..19 {\n'
                '        let x = (i - 7) * 100000\n'
                '        v64.push(x)\n'
                '        want64 += x\n'
                '    }\n'
                '    mut got64 = 0\n'
                '    simd for x in v64 { got64 += x }\n'
                '    assert_eq(got64, want64)\n'
                '    let a = Vec<f64>.with_cap(11)\n'
                '    let b = Vec<f64>.with_cap(11)\n'
                '    for i in 1..12 { a.push(to_f64(i)); b.push(to_f64(i * 2)) }\n'
                '    let c = (a .+ b .* 3.0 .- 1.0) ./ 2.0\n'
                '    assert_eq(c.len(), 11)\n'
                '    assert_eq(to_i64(c[0] * 10.0), 30)\n'
                '    assert_eq(to_i64(c[10] * 10.0), 380)\n'
                '    let dot = vec_f64_dot(a, b)\n'
                '    assert_eq(to_i64(dot), 1012)\n'
                '}\n'
            )
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", simd_p], cwd=RAMA_DIR).returncode == 0
        rs = run([comp, "test", simd_p, "--json"], cwd=RAMA_DIR)
        assert rs.returncode == 0, f"{label} simd_avx2: {rs.stdout} {rs.stderr}"
        assert json.loads(rs.stdout.strip())["passed"] == 1
        ok("v0.43 AVX2 256-bit SIMD (`simd for`, `simd_i32_sum`, `simd_i64_sum`, `simd_f64_dot`, AVX2 `.+`/`.*`/`./`)")

    # 32. Milestone v0.47: Multi-Architecture Linear-Scan IR Backends (`aarch64-linux` & `riscv64-linux`)
    with tempfile.TemporaryDirectory() as td:
        m_src = os.path.join(td, "multi_ir.rama")
        with open(m_src, "w") as f:
            f.write(
                'fn dead_fn(x: i64) -> i64 {\n'
                '    let a = x * 1234567\n'
                '    return a + 999\n'
                '}\n'
                'fn fib(n: i64) -> i64 {\n'
                '    if n <= 1 { return n }\n'
                '    return fib(n - 1) + fib(n - 2)\n'
                '}\n'
                'fn sum_loop(n: i64) -> i64 {\n'
                '    mut s = 0\n'
                '    for i in 1..n + 1 { s += i }\n'
                '    return s\n'
                '}\n'
                'fn main() -> i64 {\n'
                '    return fib(10) + sum_loop(10)\n'
                '}\n'
            )

        def s64(x):
            x &= 0xFFFFFFFFFFFFFFFF
            return x - 0x10000000000000000 if x & 0x8000000000000000 else x

        def sext(v, bits):
            m = 1 << (bits - 1)
            return (v & (m - 1)) - (v & m)

        def exec_a64(code):
            r = [0] * 32
            r[31] = 0x10000  # sp
            mem = {}
            pc = 0
            nzcv = (0, 0, 0, 0)
            for _ in range(20000):
                ins = int.from_bytes(code[pc:pc + 4], "little")
                npc = pc + 4
                if ins == 0xD4000001:  # svc #0
                    assert r[8] == 94, f"unexpected a64 syscall {r[8]}"
                    return s64(r[0])
                elif (ins & 0xFC000000) == 0x94000000:  # bl
                    r[30] = pc + 4
                    npc = pc + sext(ins & 0x3FFFFFF, 26) * 4
                elif (ins & 0xFC000000) == 0x14000000:  # b
                    npc = pc + sext(ins & 0x3FFFFFF, 26) * 4
                elif ins == 0xD65F03C0:  # ret
                    npc = r[30]
                elif (ins & 0xFF800000) == 0xD2800000:  # movz
                    rd = ins & 31
                    imm = (ins >> 5) & 0xFFFF
                    sh = ((ins >> 21) & 3) * 16
                    if rd != 31:
                        r[rd] = (imm << sh) & 0xFFFFFFFFFFFFFFFF
                elif (ins & 0xFF800000) == 0xF2800000:  # movk
                    rd = ins & 31
                    imm = (ins >> 5) & 0xFFFF
                    sh = ((ins >> 21) & 3) * 16
                    if rd != 31:
                        r[rd] = (r[rd] & ~(0xFFFF << sh)) | (imm << sh)
                elif (ins & 0xFF800000) == 0x92800000:  # movn
                    rd = ins & 31
                    imm = (ins >> 5) & 0xFFFF
                    sh = ((ins >> 21) & 3) * 16
                    if rd != 31:
                        r[rd] = (~(imm << sh)) & 0xFFFFFFFFFFFFFFFF
                elif (ins & 0xFFE0FFE0) == 0xAA0003E0:  # mov/orr rd, xzr, rm
                    rd, rm = ins & 31, (ins >> 16) & 31
                    if rd != 31:
                        r[rd] = 0 if rm == 31 else r[rm]
                elif (ins & 0xFF000000) == 0xD1000000:  # sub imm (sp)
                    rd, rn, imm = ins & 31, (ins >> 5) & 31, (ins >> 10) & 0xFFF
                    r[rd] = (r[rn] - imm) & 0xFFFFFFFFFFFFFFFF
                elif (ins & 0xFF000000) == 0x91000000:  # add imm (sp/fp)
                    rd, rn, imm = ins & 31, (ins >> 5) & 31, (ins >> 10) & 0xFFF
                    r[rd] = (r[rn] + imm) & 0xFFFFFFFFFFFFFFFF
                elif ins == 0xA9007BFD:  # stp x29, x30, [sp]
                    mem[r[31]] = r[29]
                    mem[r[31] + 8] = r[30]
                elif ins == 0xA9407BFD:  # ldp x29, x30, [sp]
                    r[29] = mem[r[31]]
                    r[30] = mem[r[31] + 8]
                elif (ins & 0xFFC00000) == 0xF9000000:  # str rt, [rn, #uimm*8]
                    rt, rn, imm = ins & 31, (ins >> 5) & 31, ((ins >> 10) & 0xFFF) * 8
                    mem[r[rn] + imm] = 0 if rt == 31 else r[rt]
                elif (ins & 0xFFC00000) == 0xF9400000:  # ldr rt, [rn, #uimm*8]
                    rt, rn, imm = ins & 31, (ins >> 5) & 31, ((ins >> 10) & 0xFFF) * 8
                    if rt != 31:
                        r[rt] = mem[r[rn] + imm]
                elif (ins & 0xFFE0FC00) == 0x8B000000:  # add
                    rd, rn, rm = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31
                    if rd != 31:
                        r[rd] = ((0 if rn == 31 else r[rn]) + (0 if rm == 31 else r[rm])) & 0xFFFFFFFFFFFFFFFF
                elif (ins & 0xFFE0FC00) == 0xCB000000:  # sub
                    rd, rn, rm = ins & 31, (ins >> 5) & 31, (ins >> 16) & 31
                    if rd != 31:
                        r[rd] = ((0 if rn == 31 else r[rn]) - (0 if rm == 31 else r[rm])) & 0xFFFFFFFFFFFFFFFF
                elif (ins & 0xFFE0FC1F) == 0xEB00001F:  # cmp rn, rm
                    rn, rm = (ins >> 5) & 31, (ins >> 16) & 31
                    a = s64(0 if rn == 31 else r[rn])
                    b = s64(0 if rm == 31 else r[rm])
                    res = s64(a - b)
                    nzcv = (1 if res < 0 else 0, 1 if res == 0 else 0, 1 if (a & 0xFFFFFFFFFFFFFFFF) >= (b & 0xFFFFFFFFFFFFFFFF) else 0, 1 if ((a ^ b) < 0 and (a ^ res) < 0) else 0)
                elif (ins & 0xFF000010) == 0x54000000:  # b.cc
                    cc = ins & 15
                    off = sext((ins >> 5) & 0x7FFFF, 19) * 4
                    N, Z, C, V = nzcv
                    take = {0: Z == 1, 1: Z == 0, 0xA: N == V, 0xB: N != V, 0xC: Z == 0 and N == V, 0xD: Z == 1 or N != V}[cc]
                    if take:
                        npc = pc + off
                else:
                    raise AssertionError(f"unhandled a64 ins 0x{ins:08x} at {pc}")
                pc = npc
            raise AssertionError("a64 interpreter step limit exceeded")

        def exec_rv64(code):
            r = [0] * 32
            r[2] = 0x10000  # sp
            mem = {}
            pc = 0
            for _ in range(20000):
                ins = int.from_bytes(code[pc:pc + 4], "little")
                npc = pc + 4
                op = ins & 0x7F
                rd = (ins >> 7) & 31
                f3 = (ins >> 12) & 7
                rs1 = (ins >> 15) & 31
                rs2 = (ins >> 20) & 31
                f7 = (ins >> 25) & 0x7F
                if ins == 0x00000073:  # ecall
                    assert r[17] == 94, f"unexpected rv64 syscall {r[17]}"
                    return s64(r[10])
                elif op == 0x6F:  # jal
                    imm = (((ins >> 31) & 1) << 20) | (((ins >> 21) & 0x3FF) << 1) | (((ins >> 20) & 1) << 11) | (((ins >> 12) & 0xFF) << 12)
                    if rd != 0:
                        r[rd] = pc + 4
                    npc = pc + sext(imm, 21)
                elif op == 0x67:  # jalr
                    imm = sext((ins >> 20) & 0xFFF, 12)
                    t = (r[rs1] + imm) & ~1
                    if rd != 0:
                        r[rd] = pc + 4
                    npc = t
                elif op == 0x63:  # branch
                    imm = (((ins >> 31) & 1) << 12) | (((ins >> 7) & 1) << 11) | (((ins >> 25) & 0x3F) << 5) | (((ins >> 8) & 0xF) << 1)
                    a, b = s64(r[rs1]), s64(r[rs2])
                    take = {0: a == b, 1: a != b, 4: a < b, 5: a >= b}[f3]
                    if take:
                        npc = pc + sext(imm, 13)
                elif op == 0x13 and f3 == 0:  # addi
                    if rd != 0:
                        r[rd] = (r[rs1] + sext((ins >> 20) & 0xFFF, 12)) & 0xFFFFFFFFFFFFFFFF
                elif op == 0x33:  # add/sub
                    if rd != 0:
                        if f3 == 0 and f7 == 0:
                            r[rd] = (r[rs1] + r[rs2]) & 0xFFFFFFFFFFFFFFFF
                        elif f3 == 0 and f7 == 0x20:
                            r[rd] = (r[rs1] - r[rs2]) & 0xFFFFFFFFFFFFFFFF
                        else:
                            raise AssertionError(f"unhandled rv64 R-op f3={f3} f7={f7}")
                elif op == 0x23 and f3 == 3:  # sd
                    imm = sext((((ins >> 25) & 0x7F) << 5) | ((ins >> 7) & 0x1F), 12)
                    mem[r[rs1] + imm] = r[rs2]
                elif op == 0x03 and f3 == 3:  # ld
                    imm = sext((ins >> 20) & 0xFFF, 12)
                    if rd != 0:
                        r[rd] = mem[r[rs1] + imm]
                else:
                    raise AssertionError(f"unhandled rv64 ins 0x{ins:08x} at {pc}")
                r[0] = 0
                pc = npc
            raise AssertionError("rv64 interpreter step limit exceeded")

        a64_bytes = {}
        rv_bytes = {}
        label, comp = "stage1", s1_bin
        ab = os.path.join(td, f"a64_{label}")
        rb = os.path.join(td, f"rv_{label}")
        assert run([comp, "build", "--allow-unformatted", "--target", "aarch64-linux", m_src, "-o", ab], cwd=RAMA_DIR).returncode == 0
        assert run([comp, "build", "--allow-unformatted", "--target", "riscv64-linux", m_src, "-o", rb], cwd=RAMA_DIR).returncode == 0
        a64_bytes[label] = open(ab, "rb").read()
        rv_bytes[label] = open(rb, "rb").read()
        assert a64_bytes[label][:4] == b"\x7fELF" and int.from_bytes(a64_bytes[label][18:20], "little") == 183
        assert rv_bytes[label][:4] == b"\x7fELF" and int.from_bytes(rv_bytes[label][18:20], "little") == 243
        assert len(a64_bytes[label]) < 1024 and len(rv_bytes[label]) < 1024
        for triple, extra, raw in [
            ("aarch64-linux-gnu", [], a64_bytes["stage1"][256:]),
            ("riscv64-linux-gnu", ["--mattr=+m"], rv_bytes["stage1"][256:]),
        ]:
            hex_in = " ".join(f"0x{b:02x}" for b in raw) + "\n"
            dmc = subprocess.run(["llvm-mc", "--disassemble", f"--triple={triple}"] + extra, input=hex_in, text=True, capture_output=True, timeout=15)
            assert dmc.returncode == 0 and dmc.stderr.strip() == "", f"llvm-mc {triple}: {dmc.stderr}"
        assert exec_a64(a64_bytes["stage1"][256:]) == 110
        assert exec_rv64(rv_bytes["stage1"][256:]) == 110
        ok(f"v0.47 multi-arch linear-scan IR (`aarch64-linux` {len(a64_bytes['stage1'])}B & `riscv64-linux` {len(rv_bytes['stage1'])}B, llvm-mc clean, fib(10)+sum_loop(10)==110)")

    # 33. Milestone v0.48: Provable Memory Safety (`spec/memory_safety.rama` 60 proofs, 100% mutant kill, 500-run fuzz, & runtime OOB exit 104 traps)
    with tempfile.TemporaryDirectory() as td:
        oob_p = os.path.join(td, "oob_fuzz.rama")
        with open(oob_p, "w") as f:
            f.write(
                'fn p_int(s: str) -> i64 {\n'
                '    let n = s.len()\n'
                '    mut i = 0\n'
                '    mut neg = 0\n'
                '    if n > 0 && s[0] == \'-\' { neg = 1; i = 1 }\n'
                '    mut v = 0\n'
                '    while i < n {\n'
                '        v = v * 10 + (s[i] - \'0\')\n'
                '        i += 1\n'
                '    }\n'
                '    return if neg != 0 { -v } else { v }\n'
                '}\n'
                'fn main(args: Vec<str>) -> i64 {\n'
                '    let mode = p_int(args[0])\n'
                '    let idx = p_int(args[1])\n'
                '    let v64 = [10, 20, 30, 40]\n'
                '    let v32 = Vec<i32>.with_cap(4)\n'
                '    for i in 0..4 { v32.push(i * 10 + 1) }\n'
                '    let v8 = Vec<u8>.with_cap(4)\n'
                '    for i in 0..4 { v8.push(i + 65) }\n'
                '    if mode == 0 { return v64[idx] }\n'
                '    if mode == 1 { v64[idx] = 99; return v64[idx] }\n'
                '    if mode == 2 { return v32[idx] }\n'
                '    if mode == 3 { v32[idx] = 77; return v32[idx] }\n'
                '    if mode == 4 { return v8[idx] }\n'
                '    v8[idx] = 90\n'
                '    return v8[idx]\n'
                '}\n'
            )
        rsf = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "spec/memory_safety.rama"], cwd=RAMA_DIR)
        assert rsf.returncode == 0 and "100% killed" in rsf.stdout and "lint_warnings=0" in rsf.stdout, f"spec_fuzz memory_safety: {rsf.stdout} {rsf.stderr}"
        label, comp = "stage1", s1_bin
        rp = run([comp, "prove", "spec/memory_safety.rama"], cwd=RAMA_DIR)
        assert rp.returncode == 0 and "60 theorem(s) proved, 0 axiom(s), 0 hole(s)" in rp.stdout, f"{label} prove memory_safety: {rp.stdout} {rp.stderr}"
        rt = run([comp, "test", "spec/memory_safety.rama", "--fuzz-runs", "500", "--json"], cwd=RAMA_DIR)
        assert rt.returncode == 0 and json.loads(rt.stdout.strip())["passed"] == 3, f"{label} test memory_safety: {rt.stdout} {rt.stderr}"
        obin = os.path.join(td, f"oob_{label}")
        assert run([comp, "build", "--allow-unformatted", oob_p, "-o", obin], cwd=RAMA_DIR).returncode == 0
        # Valid accesses across all 6 modes (i64/i32/u8 read & write)
        for mode, idx, want in [(0, 2, 30), (1, 1, 99), (2, 3, 31), (3, 0, 77), (4, 0, 65), (5, 3, 90)]:
            r_ok = run([obin, str(mode), str(idx)], cwd=RAMA_DIR)
            assert r_ok.returncode == want, f"{label} mode={mode} idx={idx}: got {r_ok.returncode}, want {want}"
        # Fuzz OOB accesses: negative, exact len, large positive -> deterministic trap exit 104 (never SIGSEGV)
        for mode in range(6):
            for bad_idx in [-1, -999999, 4, 5, 100000]:
                r_oob = run([obin, str(mode), str(bad_idx)], cwd=RAMA_DIR)
                assert r_oob.returncode == 104, f"{label} OOB mode={mode} idx={bad_idx}: got {r_oob.returncode}, want 104"
        ok("v0.48 provable memory safety (`spec/memory_safety.rama`: 60 zero-axiom proofs, 100% mutants killed, 500-run fuzz, & runtime OOB exit-104 traps)")

    # 34. Milestone v0.49: `trusted fn`, `@safe fn` raw-pointer gate (`unsafe_op`), & slice escape/invalidation guards
    with tempfile.TemporaryDirectory() as td:
        ok_p = os.path.join(td, "trusted_ok.rama")
        with open(ok_p, "w") as f:
            f.write(
                'trusted fn box_read(v: i64) -> i64 {\n'
                '    let p = alloc(8)\n'
                '    store64(p, 0, v * 2)\n'
                '    return load64(p, 0)\n'
                '}\n'
                '@safe\n'
                'fn safe_caller() -> i64 {\n'
                '    let v = [10, 20, 30]\n'
                '    let s = v[0..2]\n'
                '    return box_read(s[1])\n'
                '}\n'
                'test "trusted fn boundary callable from @safe fn" {\n'
                '    assert_eq(safe_caller(), 40)\n'
                '}\n'
            )
        bad_unsafe = os.path.join(td, "bad_unsafe.rama")
        with open(bad_unsafe, "w") as f:
            f.write('@safe\nfn f() -> i64 { let p = alloc(8); return load64(p, 0) }\n')
        bad_escape = os.path.join(td, "bad_escape.rama")
        with open(bad_escape, "w") as f:
            f.write('@safe\nfn f() -> Vec { let v = [1, 2, 3]; let s = v[0..2]; return s }\n')
        bad_inval = os.path.join(td, "bad_inval.rama")
        with open(bad_inval, "w") as f:
            f.write('@safe\nfn f() -> i64 { let v = [1, 2, 3]; let s = v[0..2]; v.push(4); return s[0] }\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "fmt", ok_p], cwd=RAMA_DIR).returncode == 0
        rt = run([comp, "test", ok_p, "--json"], cwd=RAMA_DIR)
        assert rt.returncode == 0 and json.loads(rt.stdout.strip())["passed"] == 1, f"{label} trusted_ok: {rt.stdout} {rt.stderr}"
        r1 = run([comp, "check", "--allow-unformatted", bad_unsafe], cwd=RAMA_DIR)
        assert r1.returncode != 0 and "unsafe_op" in r1.stderr, f"{label} bad_unsafe: {r1.stderr}"
        r2 = run([comp, "check", "--allow-unformatted", bad_escape], cwd=RAMA_DIR)
        assert r2.returncode != 0 and "slice_escape" in r2.stderr, f"{label} bad_escape: {r2.stderr}"
        r3 = run([comp, "check", "--allow-unformatted", bad_inval], cwd=RAMA_DIR)
        assert r3.returncode != 0 and "slice_invalidation" in r3.stderr, f"{label} bad_inval: {r3.stderr}"
        ok("v0.49 `trusted fn` boundary, `@safe fn` raw-pointer gate (`unsafe_op`), `slice_escape`, & `slice_invalidation`")

    # 35. Milestone v0.50: Multi-Driver GPU Compute (`std/gpu.rama` CUDA Blackwell `sm_120` + `--target ptx-sm120`)
    with tempfile.TemporaryDirectory() as td:
        p1 = os.path.join(td, "aff_s1.ptx")
        m1 = os.path.join(td, "mix_s1.ptx")
        label, comp = "stage1", s1_bin
        assert run([comp, "build", "--target", "ptx-sm120", "benchmarks/gpu_suite/kernel_affine.rama", "-o", p1], cwd=RAMA_DIR).returncode == 0
        assert run([comp, "build", "--target", "ptx-sm120", "benchmarks/gpu_suite/kernel_mix16.rama", "-o", m1], cwd=RAMA_DIR).returncode == 0
        assert ".version 8.7" in open(p1).read() and ".target sm_120" in open(p1).read()
        if os.path.exists("/opt/cuda/bin/ptxas"):
            assert run(["/opt/cuda/bin/ptxas", "-arch=sm_120", p1, "-o", os.path.join(td, "a.cubin")], cwd=RAMA_DIR).returncode == 0
            assert run(["/opt/cuda/bin/ptxas", "-arch=sm_120", m1, "-o", os.path.join(td, "m.cubin")], cwd=RAMA_DIR).returncode == 0
        gpu_note = "ptx-sm120"
        if os.path.exists("/usr/lib/libcuda.so.1"):
            cbin = os.path.join(td, "rama_cuda_t")
            assert run([s1_bin, "build", "-O2", "benchmarks/gpu_suite/rama_cuda_bench.rama", "-o", cbin], cwd=RAMA_DIR).returncode == 0
            rcu = run([cbin, p1], cwd=RAMA_DIR)
            assert rcu.returncode == 0 and "|3925868544" in rcu.stdout, f"cuda blackwell run: {rcu.stdout} {rcu.stderr}"
            gpu_note = rcu.stdout.strip()
        ok(f"v0.50 CUDA Blackwell `sm_120` (`std/gpu.rama` + `--target ptx-sm120`, zero nvcc, {gpu_note})")

    # 36. Milestone v0.51: Clojure-style STM (`std/stm.rama`) & Arena-Backed Persistent Data Structures (`std/pds.rama`)
    with tempfile.TemporaryDirectory() as td:
        sp_p = os.path.join(td, "stm_pds_test.rama")
        with open(sp_p, "w") as f:
            f.write(
                f'use std/stm\n'
                f'use std/pds\n'
                'struct BankCtx { a: StmRef, b: StmRef, c: StmRef, d: StmRef, id: i64 }\n'
                'fn bank_worker(ctx: BankCtx) -> i64 {\n'
                '    for i in 0..80 {\n'
                '        let amt = (i & 7) + 1\n'
                '        if (ctx.id & 1) == 0 {\n'
                '            stm_transfer(ctx.a, ctx.b, amt)\n'
                '            stm_transfer(ctx.b, ctx.c, amt)\n'
                '            stm_transfer(ctx.c, ctx.d, amt)\n'
                '            stm_transfer(ctx.d, ctx.a, amt)\n'
                '        } else {\n'
                '            stm_transfer(ctx.d, ctx.c, amt)\n'
                '            stm_transfer(ctx.c, ctx.b, amt)\n'
                '            stm_transfer(ctx.b, ctx.a, amt)\n'
                '            stm_transfer(ctx.a, ctx.d, amt)\n'
                '        }\n'
                '    }\n'
                '    return 1\n'
                '}\n'
                'fn main() -> i64 {\n'
                '    // 1. Multi-threaded STM stress test (4 OS threads x 320 atomic transfers = 1,280 txns)\n'
                '    let a = StmRef.new(1000)\n'
                '    let b = StmRef.new(1000)\n'
                '    let c = StmRef.new(1000)\n'
                '    let d = StmRef.new(1000)\n'
                '    let t0 = Task.spawn(bank_worker, BankCtx { a: a, b: b, c: c, d: d, id: 0 })\n'
                '    let t1 = Task.spawn(bank_worker, BankCtx { a: a, b: b, c: c, d: d, id: 1 })\n'
                '    let t2 = Task.spawn(bank_worker, BankCtx { a: a, b: b, c: c, d: d, id: 2 })\n'
                '    let t3 = Task.spawn(bank_worker, BankCtx { a: a, b: b, c: c, d: d, id: 3 })\n'
                '    let done = t0.join() + t1.join() + t2.join() + t3.join()\n'
                '    let tot = a.read_now() + b.read_now() + c.read_now() + d.read_now()\n'
                '    // 2. Arena-backed Persistent PVec & PMap (immutable snapshots + structural sharing)\n'
                '    let ar = PdsArena.new(4096)\n'
                '    let v0 = PVec.empty(ar)\n'
                '    let v1 = v0.push(10).push(20).push(30).push(40)\n'
                '    let v2 = v1.set(1, 99).push(50)\n'
                '    let m0 = PMap.empty(ar)\n'
                '    let m1 = m0.set(101, 777).set(202, 888)\n'
                '    let m2 = m1.set(101, 999).set(303, 555)\n'
                '    println(f"{done}|{tot}|{v1.len}:{v1.get(1)}|{v2.len}:{v2.get(1)}:{v2.get(4)}|{m1.get_or(101, 0)}:{m2.get_or(101, 0)}:{m2.get_or(303, 0)}:{m1.get_or(303, -9)}")\n'
                '    return 0\n'
                '}\n'
            )
        rsf = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "std/stm.rama", "std/pds.rama"], cwd=RAMA_DIR)
        assert rsf.returncode == 0 and "100% killed" in rsf.stdout and "lint_warnings=0" in rsf.stdout, f"spec_fuzz stm/pds: {rsf.stdout} {rsf.stderr}"
        label, comp = "stage1", s1_bin
        assert "10 theorem(s) proved" in run([comp, "prove", "std/stm.rama"], cwd=RAMA_DIR).stdout
        assert "13 theorem(s) proved" in run([comp, "prove", "std/pds.rama"], cwd=RAMA_DIR).stdout
        sbin = os.path.join(td, f"stm_pds_{label}")
        assert run([comp, "build", "--allow-unformatted", sp_p, "-o", sbin], cwd=RAMA_DIR).returncode == 0
        rsb = run([sbin], cwd=RAMA_DIR)
        assert rsb.returncode == 0 and rsb.stdout.strip() == "4|4000|4:20|5:99:50|777:999:555:-9", f"{label} stm_pds: {rsb.stdout} {rsb.stderr}"
        ok("v0.51 Clojure-style STM (`std/stm.rama`, 4-thread 1,280-tx conservation + 10 proofs) & Persistent `PVec`/`PMap` (`std/pds.rama`, 13 proofs)")

    # 37. Milestone v0.52: Data Science (`std/linalg.rama`, `std/df.rama`) & Interactive Notebook (`apps/notebook/notebook.rama`)
    rsf_ds = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "std/linalg.rama", "std/df.rama"], cwd=RAMA_DIR)
    assert rsf_ds.returncode == 0 and "100% killed" in rsf_ds.stdout and "lint_warnings=0" in rsf_ds.stdout, f"spec_fuzz ds: {rsf_ds.stdout} {rsf_ds.stderr}"
    label, comp = "stage1", s1_bin
    assert "13 theorem(s) proved" in run([comp, "prove", "std/linalg.rama"], cwd=RAMA_DIR).stdout
    assert "9 theorem(s) proved" in run([comp, "prove", "std/df.rama"], cwd=RAMA_DIR).stdout
    rnb = run([comp, "run", "apps/notebook/notebook.rama", "--", "--self-test"], cwd=RAMA_DIR)
    assert rnb.returncode == 0 and "NOTEBOOK_OK|1,3|25|2" in rnb.stdout, f"{label} notebook: {rnb.stdout} {rnb.stderr}"
    ok("v0.52 Data Science (`std/linalg.rama` 13 proofs, `std/df.rama` 9 proofs) & Reactive Notebook (`apps/notebook/notebook.rama`)")

    # 38. Proofs of `examples/paths.rama` & `tools/rama_core.rama`, the independent checker
    rsf_p2 = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "examples/paths.rama", "tools/rama_core.rama"], cwd=RAMA_DIR)
    assert rsf_p2.returncode == 0 and "lint_warnings=0" in rsf_p2.stdout, f"spec_fuzz p2: {rsf_p2.stdout} {rsf_p2.stderr}"
    assert "19 theorem(s) proved" in run([s1_bin, "prove", "examples/paths.rama"], cwd=RAMA_DIR).stdout
    rc_aud = run([s1_bin, "run", "tools/rama_core.rama", "--", "spec/memory_safety.rama", "examples/paths.rama"], cwd=RAMA_DIR)
    assert rc_aud.returncode == 0 and "VERIFIED spec/memory_safety.rama: proofs=60" in rc_aud.stdout, f"rama_core: {rc_aud.stdout} {rc_aud.stderr}"
    ok("`examples/paths.rama` (19 proofs) and `tools/rama_core.rama`, the independent checker")

    # 39. Milestone v0.54: Content-Addressed SHA-256 Package Registry (`apps/pkg/pkg.rama`)
    rsf_pk = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "apps/pkg/pkg.rama"], cwd=RAMA_DIR)
    assert rsf_pk.returncode == 0 and "100% killed" in rsf_pk.stdout and "lint_warnings=0" in rsf_pk.stdout, f"spec_fuzz pkg: {rsf_pk.stdout} {rsf_pk.stderr}"
    label, comp = "stage1", s1_bin
    assert "37 theorem(s) proved" in run([comp, "prove", "apps/pkg/pkg.rama"], cwd=RAMA_DIR).stdout
    rpk = run([comp, "run", "apps/pkg/pkg.rama", "--", "--self-test"], cwd=RAMA_DIR)
    assert rpk.returncode == 0 and "PKG_OK|" in rpk.stdout and "|tamper_rejected" in rpk.stdout, f"{label} pkg: {rpk.stdout} {rpk.stderr}"
    ok("v0.54 Content-Addressed SHA-256 Package Registry (`apps/pkg/pkg.rama`, tamper detection + proofs)")

    # 40. Milestone v0.55 & v0.58: Pure-Rama Fossil-Style Forge, SHA-256 Package CDN & OpenCode oc-2 UI Shell (`apps/web/ui_shell.rama`, `apps/forge/forge.rama`)
    rsf_fg = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "apps/web/ui_shell.rama", "apps/forge/forge.rama"], cwd=RAMA_DIR)
    assert rsf_fg.returncode == 0 and "100% killed" in rsf_fg.stdout and "lint_warnings=0" in rsf_fg.stdout, f"spec_fuzz forge: {rsf_fg.stdout} {rsf_fg.stderr}"
    label, comp = "stage1", s1_bin
    assert "6 theorem(s) proved" in run([comp, "prove", "apps/web/ui_shell.rama"], cwd=RAMA_DIR).stdout
    assert "68 theorem(s) proved" in run([comp, "prove", "apps/forge/forge.rama"], cwd=RAMA_DIR).stdout
    rfg = run([comp, "run", "apps/forge/forge.rama", "--", "--self-test"], cwd=RAMA_DIR)
    assert rfg.returncode == 0 and "FORGE_OK|" in rfg.stdout and "|tamper_blocked" in rfg.stdout, f"{label} forge: {rfg.stdout} {rfg.stderr}"
    ok("v0.55+v0.58 Pure-Rama Fossil Forge, SHA-256 Package CDN & OpenCode oc-2 Web UI Shell (`apps/web/ui_shell.rama` 6 proofs, `apps/forge/forge.rama` 68 proofs + tamper rejection)")

    # 41. Milestone v0.56: Cross-Arch SIMD (`vec_add4` on x86-64 SSE2, AArch64 NEON, RV64 RVV 1.0), `@safe fn` gate & Native Linux Syscalls (`svc #0` / `ecall`)
    with tempfile.TemporaryDirectory() as td:
        ms_src = os.path.join(td, "simd_sys.rama")
        with open(ms_src, "w") as f:
            f.write(
                "trusted fn add_vec(dst: ptr, a: ptr, b: ptr) -> ptr {\n"
                "    mut d = dst\n"
                "    let r = vec_add4(d, a, b)\n"
                "    d = a\n"
                "    return r\n"
                "}\n"
                "trusted fn write_raw(fd: i64, buf: ptr, n: i64) -> i64 {\n"
                "    return syscall3(64, fd, buf, n)\n"
                "}\n"
                "trusted fn swap_sys6(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, nr: i64) -> i64 {\n"
                "    let keep = a0 + a5\n"
                "    let rc = syscall6(nr, a5, a4, a3, a2, a1, a0)\n"
                "    return rc + keep\n"
                "}\n"
                "trusted fn main() -> i64 {\n"
                "    let p = add_vec(0, 0, 0)\n"
                "    let w = write_raw(1, p, 0)\n"
                "    return w + swap_sys6(1, 2, 3, 4, 5, 6, 93)\n"
                "}\n"
            )
        x64_vec = os.path.join(td, "x64_vec_add4.rama")
        with open(x64_vec, "w") as f:
            f.write(
                "trusted fn run_add(dst: ptr, a: ptr, b: ptr) -> ptr {\n"
                "    return #vec_add4(dst, a, b)\n"
                "}\n"
                "trusted fn main() -> i64 {\n"
                "    let a = alloc(16); let b = alloc(16); let d = alloc(16)\n"
                "    store32(a, 0, 10); store32(a, 4, 20); store32(a, 8, 30); store32(a, 12, 40)\n"
                "    store32(b, 0, 1);  store32(b, 4, 2);  store32(b, 8, 3);  store32(b, 12, 4)\n"
                "    let r = run_add(d, a, b)\n"
                "    assert(#same(r, d))\n"
                "    assert_eq(load32(d, 0), 11); assert_eq(load32(d, 4), 22)\n"
                "    assert_eq(load32(d, 8), 33); assert_eq(load32(d, 12), 44)\n"
                "    // Aliased dst == a must preserve both inputs before storing\n"
                "    vec_add4(a, a, b)\n"
                "    assert_eq(load32(a, 0), 11); assert_eq(load32(a, 12), 44)\n"
                "    println(\"X64_VEC_ADD4_OK\")\n"
                "    return 0\n"
                "}\n"
            )
        bad_safe_vec = os.path.join(td, "bad_safe_vec.rama")
        with open(bad_safe_vec, "w") as f:
            f.write("@safe fn f(p: ptr) -> ptr { return vec_add4(p, p, p) }\nfn main() -> i64 { return 0 }\n")
        a64_s, rv_s = {}, {}
        label, comp = "stage1", s1_bin
        # Native x86-64 SSE2 vec_add4 execution at -O0 and -O2
        for opt in ("-O0", "-O2"):
            xb = os.path.join(td, f"x64_v_{label}_{opt}")
            assert run([comp, "build", "--allow-unformatted", opt, x64_vec, "-o", xb], cwd=RAMA_DIR).returncode == 0
            rx = run([xb], cwd=RAMA_DIR)
            assert rx.returncode == 0 and rx.stdout.strip() == "X64_VEC_ADD4_OK", f"{label} {opt} x64 vec_add4: {rx.stdout} {rx.stderr}"
        # @safe fn must reject vec_add4 with unsafe_op
        rbv = run([comp, "check", "--allow-unformatted", bad_safe_vec], cwd=RAMA_DIR)
        assert rbv.returncode != 0 and "unsafe_op" in (rbv.stdout + rbv.stderr), f"{label} safe vec_add4 gate: {rbv.stdout} {rbv.stderr}"
        # AArch64 NEON + RV64 RVV 1.0 + syscalls (including cconf==true syscall6)
        ab = os.path.join(td, f"simd_{label}.a64")
        rb = os.path.join(td, f"simd_{label}.rv64")
        ra = run([comp, "build", "--allow-unformatted", "--no-prelude", "--target", "aarch64-linux", ms_src, "-o", ab], cwd=RAMA_DIR)
        assert ra.returncode == 0, f"{label} a64 simd/sys: {ra.stderr}"
        rr = run([comp, "build", "--allow-unformatted", "--no-prelude", "--target", "riscv64-linux", ms_src, "-o", rb], cwd=RAMA_DIR)
        assert rr.returncode == 0, f"{label} rv64 simd/sys: {rr.stderr}"
        a64_s[label] = open(ab, "rb").read()
        rv_s[label] = open(rb, "rb").read()
        if shutil.which("llvm-mc"):
            a64_hex = " ".join(f"0x{b:02x}" for b in a64_s["stage1"][256:]) + "\n"
            da = subprocess.run(["llvm-mc", "--disassemble", "--triple=aarch64-linux-gnu"], input=a64_hex, text=True, capture_output=True, timeout=15)
            assert da.returncode == 0 and da.stderr.strip() == "", f"llvm-mc a64: {da.stderr}"
            for tok in ("ldr\tq0, [x", "ldr\tq1, [x", "add\tv0.4s, v0.4s, v1.4s", "str\tq0, [x", "ldr\tx8, [sp]", "svc\t#0"):
                assert tok in da.stdout, f"missing AArch64 NEON/svc `{tok}`:\n{da.stdout}"
            rv_hex = " ".join(f"0x{b:02x}" for b in rv_s["stage1"][256:]) + "\n"
            dr = subprocess.run(["llvm-mc", "--disassemble", "--triple=riscv64-linux-gnu", "--mattr=+m,+v"], input=rv_hex, text=True, capture_output=True, timeout=15)
            assert dr.returncode == 0 and dr.stderr.strip() == "", f"llvm-mc rv64: {dr.stderr}"
            for tok in ("vsetivli", "vle32.v\tv1, (", "vle32.v\tv2, (", "vadd.vv\tv1, v1, v2", "vse32.v\tv1, (", "ld\ta7, 0(sp)", "ecall"):
                assert tok in dr.stdout, f"missing RV64 RVV/ecall `{tok}`:\n{dr.stdout}"
        ok(f"v0.56 cross-arch `vec_add4` (x86-64 SSE2 + `@safe` gate + `aarch64-linux` {len(a64_s['stage1'])}B NEON/`svc #0` + `riscv64-linux` {len(rv_s['stage1'])}B RVV/`ecall`)")

    # 42. Milestone v0.57: Swarm Formal Invariants (`spec/swarm_invariants.rama`) & Multi-Threaded STM/PDS Benchmark (`benchmarks/stm_pds_bench.rama`)
    rsf_sw = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "spec/swarm_invariants.rama"], cwd=RAMA_DIR)
    assert rsf_sw.returncode == 0 and "100% killed" in rsf_sw.stdout and "lint_warnings=0" in rsf_sw.stdout, f"spec_fuzz swarm: {rsf_sw.stdout} {rsf_sw.stderr}"
    with tempfile.TemporaryDirectory() as td:
        label, comp = "stage1", s1_bin
        assert "70 theorem(s) proved" in run([comp, "prove", "spec/swarm_invariants.rama"], cwd=RAMA_DIR).stdout
        assert run([comp, "test", "spec/swarm_invariants.rama"], cwd=RAMA_DIR).returncode == 0
        rc_sw = run([comp, "run", "tools/rama_core.rama", "--", "spec/swarm_invariants.rama"], cwd=RAMA_DIR)
        assert rc_sw.returncode == 0 and "VERIFIED spec/swarm_invariants.rama: proofs=70" in rc_sw.stdout, f"{label} rama_core swarm: {rc_sw.stdout} {rc_sw.stderr}"
        bb = os.path.join(td, f"stm_pds_bench_{label}")
        assert run([comp, "build", "-O2", "benchmarks/stm_pds_bench.rama", "-o", bb], cwd=RAMA_DIR).returncode == 0
        rb = run([bb], cwd=RAMA_DIR)
        assert rb.returncode == 0 and "STM_PDS_BENCH_OK|tx=4000|total=40000|pvec=1000|pmap=1000|" in rb.stdout, f"{label} stm_pds_bench: {rb.stdout} {rb.stderr}"
    ok("v0.57 Formal Swarm Invariants (`spec/swarm_invariants.rama`, 70 proofs + rama-core) & 4-thread barrier-synced 4,000-tx STM/PDS Benchmark (`benchmarks/stm_pds_bench.rama`)")

    # 43. Milestone v0.59 (Wave 0): `std/math.rama`, `ParPool`, 11 hardware bit/f32/AVX2+FMA builtins, & `ptx-f32-sm120` Blackwell GPU f32
    rsf_m = run([s1_bin, "tools/spec_fuzz.rama", "--strict-lint", "std/math.rama"], cwd=RAMA_DIR)
    assert rsf_m.returncode == 0 and "100% killed" in rsf_m.stdout and "lint_warnings=0" in rsf_m.stdout, f"spec_fuzz math: {rsf_m.stdout} {rsf_m.stderr}"
    with tempfile.TemporaryDirectory() as td:
        w0_src = os.path.join(td, "w0_hw.rama")
        with open(w0_src, "w") as f:
            f.write(
                f'use std/sync\n'
                'trusted fn check_hw() -> i64 {\n'
                '    assert_eq(popcnt64(0xF0F0F0F0), 16)\n'
                '    assert_eq(clz64(0), 64)\n'
                '    assert_eq(ctz64(0), 64)\n'
                '    assert_eq(ctz64(40), 3)\n'
                '    let fma = fma_f64(3.0, 4.0, 5.0)\n'
                '    assert_eq(to_i64(fma), 17)\n'
                '    let a = alloc(17 * 4); let b = alloc(17 * 4); let d = alloc(17 * 8); let x = alloc(17 * 8)\n'
                '    for i in 0..17 {\n'
                '        store_f32(a, i * 4, to_f64(i + 1))\n'
                '        store_f32(b, i * 4, 2.0)\n'
                '        store64(d, i * 8, f64_bits(1.0))\n'
                '        store64(x, i * 8, f64_bits(to_f64(i + 1)))\n'
                '    }\n'
                '    assert_eq(to_i64(load_f32(a, 16 * 4)), 17)\n'
                '    assert_eq(to_i64(simd_f32_sum(a, 17)), 153)\n'
                '    assert_eq(to_i64(simd_f32_dot(a, b, 17)), 306)\n'
                '    simd_f32_axpy(a, b, 3.0, 17)\n'
                '    assert_eq(to_i64(simd_f32_sum(a, 17)), 255)\n'
                '    simd_f64_axpy(d, x, 2.0, 17)\n'
                '    assert_eq(to_i64(simd_f64_sum(d, 17)), 323)\n'
                '    return 1\n'
                '}\n'
                'trusted fn par_acc(r: ParRange) -> i64 {\n'
                '    mut s = 0\n'
                '    for i in r.start..r.end { s += i + 1 }\n'
                '    store64(r.ctx, r.tid * 8, s)\n'
                '    return 0\n'
                '}\n'
                'trusted fn main() -> i64 {\n'
                '    assert_eq(check_hw(), 1)\n'
                '    let sums = alloc(64)\n'
                '    let pool = ParPool.new(4)\n'
                '    for _ in 0..8 { pool.run(1000, par_acc, sums) }\n'
                '    pool.close()\n'
                '    let tot = load64(sums, 0) + load64(sums, 8) + load64(sums, 16) + load64(sums, 24)\n'
                '    assert_eq(tot, 500500)\n'
                '    println("W0_HW_OK")\n'
                '    return 0\n'
                '}\n'
            )
        w0_bad = os.path.join(td, "w0_bad.rama")
        with open(w0_bad, "w") as f:
            f.write("@safe fn f(p: ptr) -> f64 { return simd_f32_dot(p, p, 8) }\nfn main() -> i64 { return 0 }\n")
        ptx_f32_src = os.path.join(td, "k_f32.rama")
        with open(ptx_f32_src, "w") as f:
            f.write(
                "@gpu fn kernel(a: f64, b: f64) -> f64 {\n"
                "    mut acc = a\n"
                "    for _ in 0..4 { acc = fma_f64(acc, 0.5, b) }\n"
                "    return sqrt(fmax(acc, 0.001))\n"
                "}\n"
            )
        ptx_out = {}
        label, comp = "stage1", s1_bin
        assert "19 theorem(s) proved" in run([comp, "prove", "std/math.rama"], cwd=RAMA_DIR).stdout
        assert run([comp, "test", "std/math.rama"], cwd=RAMA_DIR).returncode == 0
        wb = os.path.join(td, f"w0_{label}")
        assert run([comp, "build", "--allow-unformatted", "-O2", w0_src, "-o", wb], cwd=RAMA_DIR).returncode == 0
        rw = run([wb], cwd=RAMA_DIR)
        assert rw.returncode == 0 and rw.stdout.strip() == "W0_HW_OK", f"{label} w0: {rw.stdout} {rw.stderr}"
        rb = run([comp, "check", "--allow-unformatted", w0_bad], cwd=RAMA_DIR)
        assert rb.returncode != 0 and "unsafe_op" in (rb.stdout + rb.stderr), f"{label} safe simd_f32_dot: {rb.stderr}"
        pf = os.path.join(td, f"k_{label}.ptx")
        rp = run([comp, "build", "--allow-unformatted", "--target", "ptx-f32-sm120", ptx_f32_src, "-o", pf], cwd=RAMA_DIR)
        assert rp.returncode == 0, f"{label} ptx-f32-sm120: {rp.stderr}"
        ptx_out[label] = open(pf, "rb").read()
        if os.path.exists("/opt/cuda/bin/ptxas"):
            pa = run(["/opt/cuda/bin/ptxas", "-arch=sm_120", os.path.join(td, "k_stage1.ptx"), "-o", os.path.join(td, "k.cubin")], cwd=RAMA_DIR)
            assert pa.returncode == 0, f"ptxas f32: {pa.stderr}"
    ok("v0.59 `std/math.rama` (19 proofs), `ParPool`, 11 hardware bit/f32/AVX2+FMA builtins + `@safe` gate, & `ptx-f32-sm120`")

    # 44. Milestone v0.60: 51-Package Verified Scientific Suite (`examples/verified/`) & Blackwell `ptx-f32-sm120` GPU Suite (`benchmarks/goose_antt_suite/`)
    v_pkgs = sorted(d for d in os.listdir(os.path.join(RAMA_DIR, "examples/verified")) if os.path.isfile(os.path.join(RAMA_DIR, "examples/verified", d, "main.rama")))
    assert len(v_pkgs) == 51, f"expected 51 verified packages, found {len(v_pkgs)}"
    # Representative 1-per-category fast verification (all 51 exhaustively verified by benchmarks/goose_antt_suite/run_suite.py --verify-only)
    rep_pkgs = ["rounding", "dna_align", "molecular_dynamics", "hodgkin_huxley", "seismic_fdtd", "ct_recon", "pq_ann"]
    with tempfile.TemporaryDirectory() as td:
        for pkg in rep_pkgs:
            src = f"examples/verified/{pkg}/main.rama"
            label, comp = "stage1", s1_bin
            rp = run([comp, "prove", src], cwd=RAMA_DIR)
            assert rp.returncode == 0 and "0 axiom(s), 0 hole(s)" in rp.stdout, f"{label} prove {pkg}: {rp.stdout} {rp.stderr}"
            b = os.path.join(td, f"rep_{pkg}")
            assert run([s1_bin, "build", "-O2", src, "-o", b], cwd=RAMA_DIR).returncode == 0
            rr = run([b], cwd=RAMA_DIR)
            assert rr.returncode == 0 and f"PASS {pkg}" in rr.stdout, f"smoke {pkg}: {rr.stdout} {rr.stderr}"
        # Verify all 5 Blackwell ptx-f32-sm120 GPU kernels assemble cleanly with ptxas
        for kname in ("kernel_hh_f32", "kernel_boys_f32", "kernel_pme_f32", "kernel_sinkhorn_f32", "kernel_rkl2_f32"):
            ksrc = f"benchmarks/goose_antt_suite/{kname}.rama"
            p1 = os.path.join(td, f"{kname}_s1.ptx")
            assert run([s1_bin, "build", "--target", "ptx-f32-sm120", ksrc, "-o", p1], cwd=RAMA_DIR).returncode == 0
            if os.path.exists("/opt/cuda/bin/ptxas"):
                pa = run(["/opt/cuda/bin/ptxas", "-arch=sm_120", p1, "-o", os.path.join(td, f"{kname}.cubin")], cwd=RAMA_DIR)
                assert pa.returncode == 0, f"ptxas {kname}: {pa.stderr}"
    ok("v0.60 51-package verified scientific suite (`examples/verified/`, 7-category proofs + `-O2` smoke) & 5 Blackwell `ptx-f32-sm120` GPU kernels")

    # 45. Milestone v0.61: Best-in-Class Prover Soundness, Independent De Bruijn Kernel, Tier-3 Dependent Core & Self-Hosted Metatheory
    with tempfile.TemporaryDirectory() as td:
        # 45a. Negative prover soundness cases (36 cases: Tier 1-3 + all 15 mathematical audit findings; MUST reject)
        bad_proofs = [
            ("div_zero_tfn", "total fn bad_div(a: i64, b: i64) -> i64 { return a / b }\n"),
            ("shadow_ctor", "inductive Nat { Z, S(n: Nat) }\nproof bad(Z: Nat) : Eq(Z, Z) { refl }\n"),
            ("dup_param", "proof bad(x: Int, x: Int) : Eq(x, x) { refl }\n"),
            ("non_exh_match", "inductive Bit { B0, B1 }\nproof bad(b: Bit) : Eq(b, b) { match b { B0 => refl } }\n"),
            ("non_struct_rec", "inductive Nat { Z, S(n: Nat) }\nproof bad(n: Nat) : False { bad(n) }\n"),
            ("i64_ov_omega", "proof bad(x: i64) : x < x + 1 { omega }\n"),
            ("i64_ov_absurd", "proof bad(x: i64, h: x + 1 < x) : False { absurd(omega) }\n"),
            ("bv_ov_cex", "proof bad(x: i64) : x < x + 1 { bv_decide }\n"),
            ("ring_false", "proof bad(a: Int, b: Int, h: Eq(a, b)) : Eq(a, b + 1) { ring }\n"),
            ("girard_t0_t0", "inductive Bad : Type0 { Mk(t: Type0) }\n"),
            ("girard_t1_t0", "inductive Bad : Type0 { Mk(t: Type1) }\n"),
            ("cantor_neg_pos", "inductive Bad { Mk(f: Fn<Bad, i64>) }\n"),
            ("fam_neg_pos", "inductive U { U0 }\ninductive Bad(u: U) : Prop { Mk(h: Not(Bad(U0))) : Bad(U0) }\n"),
            ("fam_non_exh", "inductive M { M0, M1 }\ninductive D(m: M) : Prop { D0() : D(M0), D1() : D(M1) }\nproof bad(m: M, d: D(m)) : False { match d {} }\n"),
            ("unknown_attr", "@nonexistent_attr fn f() -> i64 { return 0 }\nfn main() -> i64 { return f() }\n"),
            ("f1_imatch_pred_occurs", "inductive N { Z, S(k: N) }\ntotal fn pred(n: N) -> N { match n { Z => Z, S(k) => k } }\ninductive D(a: N, b: N) : Prop { Same(x: N) : D(x, x) }\nproof boom(n: N, h: D(n, S(pred(n)))) : False { match h {} }\n"),
            ("f2_num_int_bv", "proof no(x: Int, h: x + 1 < x) : False { absurd(omega) }\nproof closed() : False { no(9223372036854775807, bv_decide) }\n"),
            ("f2_num_subst_rev", "proof boom(x: i64, h: Eq(x, 0), g: 0 < 9223372036854775807 + 1) : False { let g2 = subst_rev(h, g); bv_decide }\nproof closed() : False { boom(0, refl, omega) }\n"),
            ("f2_ov_num_rhs", "proof boom(x: i64, h: Eq(x, 0)) : x < 9223372036854775807 + 1 { omega }\n"),
            ("f3_rw_ill_typed", "proof bad(x: i64, v: Int, h: Eq(1, v)) : x < x + 1 { rw(h, omega) }\n"),
            ("f4_ov_goal_32", "total fn pad(x: i64) -> i64 { let a = x - x; let b = a + a; let c = b + b; let d = c + c; let e = d + d; return e + x }\nproof bad(x: i64) : pad(x) < x + 1 { omega }\n"),
            ("f4_ov_hyps_32", "total fn pad(x: i64) -> i64 { let a = x - x; let b = a + a; let c = b + b; let d = c + c; let e = d + d; return e + x }\nproof bad(x: i64, h: pad(x) + 1 < x) : False { absurd(omega) }\n"),
            ("f5_let_shadow_ind", "inductive D(i: i64) : Prop { D0() : D(0), D1(h: D(0)) : D(1) }\nproof spin(h: D(0), g: D(1)) : False { let h = g; match h { D1(q) => spin(q, g) } }\n"),
            ("f6_redecl_i64", "inductive i64 {}\nproof bad(x: i64) : False { match x {} }\n"),
            ("f6_redecl_type0", "inductive Type0 : Type0 { U }\n"),
            ("f7_dep_binder_subst", "proof wrong(T: Type0, x: T) : (T: Type0) -> Exists(y: T, True) { |Y| exists(x, refl) }\n"),
            ("f8_mutual_neg_fam", "inductive A(i: i64) : Prop { Ma(h: Not(B(0))) : A(0) }\ninductive B(i: i64) : Prop { Mb(h: A(0)) : B(0) }\n"),
            ("f8_mutual_neg_data", "inductive A { Ma(f: Fn<B, Int>) }\ninductive B { Mb(a: A) }\n"),
            ("f9_alpha_collision", "proof bad(__a0: Int, h: (x: Int) -> Eq(x, x)) : (y: Int) -> Eq(y, __a0) { h }\n"),
            ("f10_17_field_ctor", "inductive K17 { K(a0: Int, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int, a7: Int, a8: Int, a9: Int, a10: Int, a11: Int, a12: Int, a13: Int, a14: Int, a15: Int, a16: Int) }\nproof bad() : Eq(K(1 + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), K(1 + 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1)) { refl }\n"),
            ("f11_dup_tfn_param", "inductive N { Z, S(k: N) }\ntotal fn spin(n: N, n: N) -> N { match n { Z => Z, S(k) => spin(k, n) } }\n"),
            ("f11_let_shadow_dec", "inductive N { Z, S(k: N) }\ntotal fn spin(n: N) -> N { match n { Z => Z, S(k) => { let k = n; return spin(k) } } }\n"),
            ("f12_ho_shadow", "total fn cb(x: i64) -> i64 { return 0 }\ntotal fn invoke(cb: Fn<i64, i64>, x: i64) -> i64 { return cb(x) }\nproof wrong(f: Fn<i64, i64>) : Eq(invoke(f, 1), 0) { refl }\n"),
            ("f13_unknown_field", "inductive Bad { Mk(t: Mystery) }\n"),
            ("f13_prop_large_elim", "inductive Big : Type1 { Mk(t: Type0) }\ninductive P : Prop { Hide(x: Big) }\ntotal fn out(p: P) -> Big { match p { Hide(x) => x } }\n"),
            ("f13_fam_non_prop", "inductive Bad(i: Int) : Type0 { Mk() : Bad(0) }\n"),
            ("f15_ring_i64_int", "proof eq(x: i64, h: Eq(x + 9223372036854775807 + 1, x - 9223372036854775807 - 1)) : Eq(9223372036854775807 + 1, -9223372036854775807 - 1) { ring }\n"),
            ("r2_term_subst_ty", "inductive E {}\nproof bad() : (E: Int) -> Exists(x: E, True) { |Int| exists(0, refl) }\n"),
            ("r2_tyvar_shadow_ind", "inductive E {}\nproof boom(E: Type0, x: E) : False { match x {} }\n"),
            ("r2_empty_proof", "proof bogus() : Eq(0, 1) {}\nproof boom() : False { absurd(bogus) }\n"),
            ("r2_num_lit_ind", "inductive __num_lit {}\nproof bad(x: __num_lit) : False { match x {} }\n"),
            ("r2_wild_let_ind", "inductive D(i: i64) : Prop { D0() : D(0), D1(h: D(0)) : D(1) }\nproof spin(_: D(0), g: D(1)) : False { let _ = g; match _ { D1(q) => spin(q, g) } }\n"),
            ("r2_ho_shadow_bv", "total fn cb(x: i64) -> i64 { return x }\ntotal fn invoke(cb: Fn<Int, Int>) -> Int { return cb(9223372036854775807) }\nproof bad(f: Fn<Int, Int>) : invoke(f) + invoke(f) < invoke(f) { bv_decide }\n"),
            ("r2_dep_param_bad", "proof good(A: Type0, x: A) : Exists(y: A, True) { exists(x, refl) }\nproof bad(A: Type0, B: Type0, x: A) : Exists(y: B, True) { good(B, x) }\n"),
            ("r2_sim_subst", "proof f(A: Type0, B: Type0, x: A) : Exists(y: A, True) { exists(x, refl) }\nproof bad(B: Type0, C: Type0, x: B) : Exists(y: C, True) { f(B, C, x) }\n"),
            ("r2_imatch_dep_field", "inductive D(i: Int) : Prop { Mk(A: Type0, x: A) : D(0) }\nproof wrong(A: Type0, h: D(0)) : Exists(y: A, True) { match h { Mk(B, x) => exists(x, refl) } }\n"),
            ("r2_quant_fn_shadow", "total fn cb(x: Int) -> Int { return 0 }\nproof bad() : (cb: Fn<Int, Int>) -> Eq(cb(0), 0) { |f| refl }\n"),
            ("r2_ctor_25_neg", "inductive Bad25 { Mk25(" + ", ".join(f"a{i}: Int" for i in range(24)) + ", bad: Fn<Bad25, Int>) }\n"),
            ("r2_dup_fam_param", "inductive D(i: Int) : Prop { Mk(x: Int, x: Int) : D(x) }\nproof bad() : D(0) { Mk(0, 1) }\n"),
            ("r3_ho_shadow", "inductive X { X0 }\ninductive N { Z, S(k: N, f: Fn<X, N>) }\ntotal fn f(n: N) -> X { match n { Z => X0, S(k, f) => f(k) } }\nproof boom() : Eq(f(S(Z, |z| Z)), X0) { refl }\n"),
            ("r3_dep_idty", "total fn idTy(A: Type0) -> Type0 { return A }\ninductive Inhab(T: Type0) : Prop { Mk(T: Type0, x: T) : Inhab(T) }\nproof bad(T: Type0, t: T, B: Type0) : Inhab(B) { Mk(idTy(B), t) }\n"),
            ("r3_dep_opaque", "@opaque total fn opTy(A: Type0) -> Type0 { return A }\ninductive Inhab(T: Type0) : Prop { Mk(T: Type0, x: T) : Inhab(T) }\nproof bad(T: Type0, t: T, B: Type0) : Inhab(opTy(B)) { Mk(opTy(B), t) }\n"),
            ("r3_grind_gv1", "proof bad(_gv1: Int) : (x: Int) -> Eq(x, _gv1) { grind }\n"),
            ("r4_ctor_shadow_eval", "inductive D { Z }\ntotal fn run(g: Fn<D, D>) -> D { let f = g; return f(Z) }\ninductive P(d: D) : Prop { f(a: D) : P(a) }\nproof unique(d: D) : Eq(d, Z) { match d { Z => refl } }\nproof boom() : False { absurd(unique(run(|x: D| x))) }\n"),
            ("r4_lam_escape_ty", "proof esc(B: Type0) : Eq(app(|A: Type0| |x: A| x, B), |x: B| x) { refl }\n"),
            ("r4_tfn_wild_param", "total fn bad(_: i64) -> i64 { return 0 }\nproof p() : Eq(bad(1), 0) { refl }\n"),
            ("r5_lam_shadow_ctx", "proof bad(A: Type0, B: Type0, f: Fn<Fn<A, bool>, bool>) : Eq(app(|A: Type0| app(f, |y: A| true), B), app(f, |y: B| true)) { refl }\n"),
            ("r5_tfn_ctor_collide", "inductive T { Good }\ntotal fn Good() -> T { return Good }\nproof p() : Eq(Good, Good) { refl }\n"),
            ("r6_ctor_wild", "inductive W { W0 }\ninductive T { A, _(w: W) }\ntotal fn h(k: T) -> W { match k { A => W0, _(k) => k } }\nproof uw(w: W) : Eq(w, W0) { match w { W0 => refl } }\nproof boom() : False { absurd(uw(h(_(W0)))) }\n"),
            ("r6_tfn_wild_name", "inductive U { U0 }\ntotal fn _(u: U) -> U { return U0 }\nproof p() : Eq(_(U0), U0) { refl }\n"),
            ("r6_let_wild", "total fn f(x: Int) -> Int { let _ = x; return x }\nproof p() : Eq(f(1), 1) { refl }\n"),
            ("r7_c1_quant_dom", "total fn f(g: Fn<i64,i64>) -> i64 { return app(g, 9223372036854775807 + 1) }\ntotal fn f2(g: Fn<i64,i64>) -> i64 { return app(g, 0 - 9223372036854775807 - 1) }\nproof wrap(x: i64, h: x == 9223372036854775807) : x + 1 == 0 - 9223372036854775807 - 1 { bv_decide }\nproof lem(g: Fn<i64,i64>) : f(g) == f2(g) { rw(wrap(9223372036854775807, refl), refl) }\nproof all(g: Fn<i64,i64>) : (g: Fn<i64,i64>) -> f(g) == f2(g) { |h| lem(h) }\nproof boom() : False { let s = all(|x: i64| x); let e = s(|x: i64| x); absurd(e) }\n"),
            ("r7_c2_enum_match", "enum Bad { X(f64), Y }\nproof oops() : False { match nothing {} }\n"),
            ("r7_c2b_unbound_match", "proof oops() : False { match nothing {} }\n"),
            ("r7_h1_app_lit_leak", "total fn ap(g: Fn<i64,bool>) -> bool { return app(g, 9223372036854775807) }\ntotal fn gtt(y: Int) -> bool { return y + y > y }\nproof gen(g: Fn<i64,bool>) : ap(g) == app(g, 9223372036854775807) { refl }\nproof leak() : ap(|x: i64| x + x > x) == gtt(9223372036854775807) { refl }\nproof wrap(x: i64, h: x == 9223372036854775807) : x + x == 0 - 2 { bv_decide }\nproof cmp(x: i64, h: x == 9223372036854775807) : (x + x > x) == false { rw(wrap(x, h), rw(h, refl)) }\nproof cmpc() : app(|x: i64| x + x > x, 9223372036854775807) == false { cmp(9223372036854775807, refl) }\nproof wrong() : gtt(9223372036854775807) == false { trans(sym(leak), trans(gen(|x: i64| x + x > x), cmpc)) }\n"),
            ("r7_h1b_direct_lit_leak", "total fn f_i64(x: i64) -> bool { return x + x > x }\ntotal fn f_int(y: Int) -> bool { return y + y > y }\nproof leak2() : f_i64(9223372036854775807) == f_int(9223372036854775807) { refl }\n"),
            ("r7_thm_wild", "proof _() : 1 == 1 { refl }\n"),
            ("r7_axiom_wild", "axiom _() : 1 == 1\n"),
            ("r7_bad_lam_ty", "proof bad() : (x: i64) -> x == x { |x: Int| refl }\n"),
            ("r7_stray_hash", "#\nproof ok() : 1 == 1 { refl }\n"),
            ("r8_ce1_lam_cong", "total fn idm(x: i64) -> i64 { return x }\nproof wrap() : Eq(idm(9223372036854775807 + 1), idm((0 - 9223372036854775807) - 1)) { bv_decide }\nproof pos(z: Int, hz: Eq(app(|x: i64| 9223372036854775807 + 1, 0), z)) : app(|x: i64| 0, 0) < z { omega }\nproof bad(z: Int, hz: Eq(app(|x: i64| 9223372036854775807 + 1, 0), z)) : False { let h1 = cong(idm, hz); let h2 = trans(sym(wrap), h1); let hp = pos(z, hz); let hf = subst_rev(h2, hp); absurd(hf) }\nproof closed_false() : False { bad(9223372036854775807 + 1, omega) }\n"),
            ("r8_ce2_imatch_mul0", "total fn neg(x: i64) -> bool { let y = 9223372036854775807 + 1 + x * 0; return y > 0 }\ntotal fn gt(a: Int, b: Int) -> bool { return a > b }\ntotal fn idm(x: i64) -> i64 { return x }\ninductive F(b: bool) : Prop { Mk(x: i64) : F(neg(x)) }\nproof wrap() : Eq(idm(9223372036854775807 + 1), idm((0 - 9223372036854775807) - 1)) { bv_decide }\nproof neg_false(x: i64) : Eq(neg(x), false) { rw(wrap, refl) }\nproof leak(v: bool, h: F(v)) : Eq(v, gt(9223372036854775807 + 1, 0)) { match h { Mk(x) => refl } }\nproof hf() : F(false) { rw_rev(neg_false(0), Mk(0)) }\nproof two63_not_positive() : Eq(gt(9223372036854775807 + 1, 0), false) { sym(leak(false, hf)) }\n"),
            ("r8_ce3_let_if", "total fn f(b: bool, x: i64) -> bool { let y = if b { 9223372036854775807 + 1 } else { x }; return y > 0 }\ntotal fn gt(a: Int, b: Int) -> bool { return a > b }\nproof bad(x: i64) : Eq(f(true, x), gt(9223372036854775807 + 1, 0)) { refl }\n"),
            ("r8_ce3_bare_if", "total fn f(b: bool, x: i64) -> bool { return (if b { 9223372036854775807 + 1 } else { x }) > 0 }\ntotal fn gt(a: Int, b: Int) -> bool { return a > b }\nproof bad(x: i64) : Eq(f(true, x), gt(9223372036854775807 + 1, 0)) { refl }\n"),
            ("r8_ce3_bare_match", "inductive C { A, B }\ntotal fn f(c: C, x: i64) -> bool { return (match c { A => 9223372036854775807 + 1, B => x }) > 0 }\ntotal fn gt(a: Int, b: Int) -> bool { return a > b }\nproof bad(x: i64) : Eq(f(A, x), gt(9223372036854775807 + 1, 0)) { refl }\n"),
            ("r9_ce1_ctx_limit_positivity",
             "inductive Bad(n: i64) : Prop { Mk(h: And(Not(Bad(0)), Or(True, " + "".join(f"(z{i}: i64) -> " for i in range(1, 258)) + "True))) : Bad(0) }\n"
             "proof no(b: Bad(0)) : False { match b { Mk(h) => { let f = fst(h); f(Mk(h)) } } }\n"
             "proof yes() : Bad(0) { Mk(pair(|b| no(b), inl(refl))) }\n"
             "proof boom() : False { no(yes) }\n"),
            ("r9_ce2_dropped_proof",
             "proof ok() : Eq(1, 1) { refl }\n"
             "proof bad() : " + "".join(f"Exists(z{i}: i64, " for i in range(1, 258)) + "False" + (")" * 257) + " { refl }\n"),
            ("r9_ce3_long_type_alpha_eq",
             "proof th(A: Type0) : (B: Type0) -> And(Or(True, (x: Fn<Fn<A,A>,B>) -> True), True) { |B| pair(inl(refl), refl) }\n"
             "proof usex(A: Type0, h: (C: Type0) -> And(Or(True, (x: Fn<Fn<A,A>,C>) -> True), False)) : False { let hh = h(A); snd(hh) }\n"
             "proof boom(" + ("L" * 515) + ": Type0) : False { usex(" + ("L" * 515) + ", th(" + ("L" * 515) + ")) }\n"),
        ]
        for bname, bsrc in bad_proofs:
            bp = os.path.join(td, f"bad_{bname}.rama")
            open(bp, "w").write(bsrc)
            label, comp = "stage1", s1_bin
            cmd = [comp, "check", "--allow-unformatted", bp] if bname == "unknown_attr" else [comp, "prove", bp]
            rb = run(cmd, cwd=RAMA_DIR)
            out_all = rb.stdout + rb.stderr
            assert rb.returncode != 0, f"{label} FAILED TO REJECT soundness case `{bname}`!"
            assert "parse_expected" not in out_all, f"{label} soundness case `{bname}` failed vacuously with parse_expected: {out_all}"

        # 45b. Runtime -O2 soundness (Vec IR/LICM OOB, str index OOB, mut arg OOB, f64 NaN assert/assert_eq, nested-inline const scope)
        rt_oob_cases = [
            ("oob_vec_ir", "fn f(v: Vec<i64>) -> i64 { return v[10] }\nfn main() -> i64 { let v = [1, 2, 3]; return f(v) }\n", 104),
            ("oob_vec_licm", "fn main() -> i64 { let v = [1, 2]; mut s = 0; for i in 0..5 { s += v[i] }; return s }\n", 104),
            ("oob_str", 'fn main() -> i64 { let s = "hi"; return s[5] }\n', 104),
            ("oob_mut_arg", "fn touch(mut x: i64) -> i64 { return x }\nfn main() -> i64 { let v = [1, 2]; return touch(mut v[9]) }\n", 104),
            ("nan_assert", "fn main() -> i64 { let z = 0.0 / 0.0; assert(z == z); return 0 }\n", 103),
            ("nan_assert_eq", "fn main() -> i64 { let z = 0.0 / 0.0; assert_eq(z, z); return 0 }\n", 103),
            ("main_implicit_ret0_void", 'fn main() {\n    println("ok")\n}\n', 0),
            ("range_methods", "fn add1(c: Vec) -> i64 { c.push(1); return 4 }\nfn main() -> i64 { let acc = 4; let c: Vec = []; let p = (1..acc + 1).fold(1, |acc, x| acc * x); let e = (0..10).filter(_ % 2 == 0); let s = (0..add1(c)).sum() + (0..add1(c)).fold(0, |a, b| a + b); mut t = 0; for i in (0..3) { t += i }; return p + e[4] + s + c.len() + t + (3..0).sum() + (0..3).map(_ * 2).len() }\n", 52),
            ("mut_binding", "fn pair() -> (i64, i64) { return (1, 2) }\nfn main() -> i64 { mut x: i64 = 1; x += 1; mut (a, b) = pair(); a += 10; b += x; let (mut c, d) = pair(); c += d; return x + a + b + c }\n", 20),
            ("main_implicit_ret0_i64", 'fn main() -> i64 {\n    println("ok")\n}\n', 0),
        ]
        for rname, rsrc, want_rc in rt_oob_cases:
            rp_file = os.path.join(td, f"rt_{rname}.rama")
            open(rp_file, "w").write(rsrc)
            label, comp = "stage1", s1_bin
            rb_bin = os.path.join(td, f"rt_{rname}_{label}")
            assert run([comp, "build", "-O2", "--allow-unformatted", rp_file, "-o", rb_bin], cwd=RAMA_DIR).returncode == 0
            if rname.startswith("main_implicit_ret0"):
                rb0 = os.path.join(td, f"rt_{rname}_{label}_O0")
                assert run([comp, "build", "-O0", "--allow-unformatted", rp_file, "-o", rb0], cwd=RAMA_DIR).returncode == 0
                assert run([rb0], cwd=RAMA_DIR).returncode == 0
                assert run([comp, "run", "--allow-unformatted", rp_file], cwd=RAMA_DIR).returncode == 0
            rr = run([rb_bin], cwd=RAMA_DIR)
            assert rr.returncode == want_rc, f"{label} {rname}: expected rc={want_rc}, got {rr.returncode}"
            if want_rc == 104: assert f"FAIL {os.path.basename(rp_file)}:" in rr.stderr and " index " in rr.stderr, f"{rname}: {rr.stderr}"

        rt_ok_src = os.path.join(td, "rt_ok.rama")
        open(rt_ok_src, "w").write(
            'trusted fn inner_pick(v: ptr, i: i64) -> i64 { return vec_get(v, i) }\n'
            'trusted fn outer_pick(v: ptr, i: i64) -> i64 { return inner_pick(v, i) }\n'
            'trusted fn main() -> i64 {\n'
            '    assert_eq(0.0, -0.0)\n'
            '    let v = vec_new(); vec_push(v, 11); vec_push(v, 22); vec_push(v, 33)\n'
            '    assert_eq(outer_pick(v, 0), 11)\n'
            '    assert_eq(outer_pick(v, 1), 22)\n'
            '    assert_eq(outer_pick(v, 2), 33)\n'
            '    let s = "abc"; assert_eq(s[2], 99)\n'
            '    println("RT_SOUND_OK")\n'
            '    return 0\n'
            '}\n'
        )
        label, comp = "stage1", s1_bin
        rb_bin = os.path.join(td, f"rt_ok_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", rt_ok_src, "-o", rb_bin], cwd=RAMA_DIR).returncode == 0
        rr = run([rb_bin], cwd=RAMA_DIR)
        assert rr.returncode == 0 and rr.stdout.strip() == "RT_SOUND_OK", f"{label} rt_ok: {rr.stdout} {rr.stderr}"

        # 45c. Tier-2 + Tier-3 full feature suite + independent zero-tactic tools/rama_core.rama + Anneal receipts
        t23_src = os.path.join(td, "t23_suite.rama")
        open(t23_src, "w").write(
            'inductive Nat { Z, S(n: Nat) }\n'
            'inductive Box : Type1 { MkBox(t: Type0) }\n'
            '@opaque total fn dbl(x: Int) -> Int { return x + x }\n'
            'proof lia_parity_cut(x: Int, h: Eq(x + x, 1)) : False { absurd(omega) }\n'
            'proof bounded_i64_ok(x: i64, h0: 0 <= x, h1: x <= 1000) : x < x + 1 { omega }\n'
            'proof ring_ideal_sq(a: Int, b: Int, h: Eq(a, b)) : Eq(a * a, b * b) { ring }\n'
            'proof bv_wrap_add_sub(x: i64, y: i64) : Eq((x + y) - y, x) { bv_decide }\n'
            'proof opaque_unfold(x: Int) : Eq(dbl(x), x + x) { unfolding(dbl); refl }\n'
            'proof logic_forall_exists(a: Int) : (x: Int) -> Exists(y: Int, Eq(y, x + a)) { |x| exists(x + a, refl) }\n'
            'proof simp_chain(a: Int, b: Int, c: Int, h1: Eq(a, b), h2: Eq(b, c)) : Eq(a, c) { simp }\n'
            'proof grind_trans(x: Int, y: Int, h1: 0 <= x, h2: x <= y) : 0 <= y { grind }\n'
            'proof ho_cong(f: Fn<Int, Int>, x: Int, y: Int, h: Eq(x, y)) : Eq(app(f, x), app(f, y)) { rw(h, refl) }\n'
        )
        rc_bin = os.path.join(td, "rama_core_bin")
        assert run([s1_bin, "build", "-O2", "tools/rama_core.rama", "-o", rc_bin], cwd=RAMA_DIR).returncode == 0
        label, comp = "stage1", s1_bin
        c_t23 = os.path.join(td, f"t23_{label}.ramacert")
        rp = run([comp, "prove", t23_src, f"--emit-cert={c_t23}"], cwd=RAMA_DIR)
        assert rp.returncode == 0 and "9 theorem(s) proved, 0 axiom(s), 0 hole(s)" in rp.stdout, f"{label} t23: {rp.stdout} {rp.stderr}"
        rv = run([rc_bin, c_t23], cwd=RAMA_DIR)
        assert rv.returncode == 0 and "VERIFIED" in rv.stdout and "proofs=9 axioms=0 holes=0" in rv.stdout, f"{label} rama_core t23: {rv.stdout} {rv.stderr}"

        # 45d. Full 109-theorem self-hosted Core-Rama metatheory (`spec-self/metatheory.rama`) + byte-exact cert parity
        c_meta = os.path.join(td, f"meta_{label}.ramacert")
        rm = run([comp, "prove", "spec-self/metatheory.rama", f"--emit-cert={c_meta}"], cwd=RAMA_DIR)
        assert rm.returncode == 0 and "109 theorem(s) proved, 0 axiom(s), 0 hole(s)" in rm.stdout, f"{label} metatheory: {rm.stdout} {rm.stderr}"
        rvm = run([rc_bin, c_meta], cwd=RAMA_DIR)
        assert rvm.returncode == 0 and "VERIFIED" in rvm.stdout and "proofs=109 axioms=0 holes=0" in rvm.stdout, f"{label} rama_core metatheory: {rvm.stdout} {rvm.stderr}"

        meta_cert = open(os.path.join(td, "meta_stage1.ramacert")).read()
        rc_rec = run([rc_bin, "--receipt", "spec-self/metatheory.rama", "examples/paths.rama", "tools/rama_core.rama"], cwd=RAMA_DIR)
        assert rc_rec.returncode == 0 and rc_rec.stdout.count("waivers=0 status=CLEAN_TCB") == 3, f"receipt failed: {rc_rec.stdout} {rc_rec.stderr}"

        # 45e. Direct .ramacert negative replay tests against zero-tactic tools/rama_core.rama
        t23_cert = open(os.path.join(td, "t23_stage1.ramacert")).read()
        assert "(ARM Ms00 () (FAM_CTOR Ms00))" in meta_cert, "expected ARM Ms00 in meta_cert"
        tampers = [
            ("univ_t0_t0", "RAMACERT 1\nIND Bad 1 1\n  CTOR Mk 1 Type0\nEND\n"),
            ("neg_pos_fn", "RAMACERT 1\nIND Bad 1 1\n  CTOR Mk 1 Fn<Bad,i64>\nEND\n"),
            ("fam_neg_pos", "RAMACERT 1\nIND U 1 1\n  CTOR U0 0\nFAM Bad 0 1 U 1\n  FCTOR Mk 1\n    HYP h (NOT (FAM Bad (C U0)))\n    RET (C U0)\nEND\n"),
            ("forged_refl", "RAMACERT 1\nTHM fake 0\n  GOAL (EQ (I 0) (I 1))\n  PROOF (REFL)\nEND\n"),
            ("forged_omega", t23_cert.replace("(ABSURD_OMEGA", "(REFL) ; (ABSURD_OMEGA")),
            ("forged_imatch", meta_cert.replace("(ARM Ms00 () (FAM_CTOR Ms00))", "")),
            ("imatch_pred", "RAMACERT 1\nIND N 1 2 CTOR Z 0 CTOR S 1 N\nTFN pred 0 N 1 PARAM n N BODY (EMATCH (V n) (ARM CTOR Z () (V Z)) (ARM CTOR S (k) (V k)))\nFAM D 0 2 N N 1 FCTOR Same 1 PARAM x N RET (V x) (V x)\nTHM boom 2 PARAM n N HYP h (FAM D (V n) (C S (A pred (V n)))) GOAL (FALSE) PROOF (IMATCH h)\nEND\n"),
            ("bv_on_int", "RAMACERT 1\nTHM bad 0 GOAL (LT (OP + (I 9223372036854775807) (I 1)) (I 9223372036854775807)) PROOF (BV 1 1 1 (RUP ()))\nEND\n"),
            ("rw_mixed_dom", "RAMACERT 1\nTHM bad 3 PARAM x i64 PARAM v Int HYP h (EQ (I 1) (V v)) GOAL (LT (V x) (OP + (V x) (I64 1))) PROOF (RW (VAR h) (OMEGA (OV_HYPS) (OV_GOAL) (LIA 0)))\nEND\n"),
            ("let_shadow_ind", "RAMACERT 1\nFAM D 0 1 i64 2 FCTOR D0 0 RET (I64 0) FCTOR D1 1 HYP h (FAM D (I64 0)) RET (I64 1)\nTHM spin 2 HYP h (FAM D (I64 0)) HYP g (FAM D (I64 1)) GOAL (FALSE) PROOF (LET h (VAR g) (IMATCH h (ARM D1 (q) (THM spin (VAR q) (VAR g)))))\nEND\n"),
            ("redecl_i64", "RAMACERT 1\nIND i64 1 0\nEND\n"),
            ("dep_binder", "RAMACERT 1\nTHM wrong 2 PARAM T Type0 PARAM x T GOAL (FORALL T Type0 (EXISTS y T (TRUE))) PROOF (FORALL_INTRO Y Type0 (EXISTS_INTRO (V x) (REFL)))\nEND\n"),
            ("internal_q1", "RAMACERT 1\nTHM bad 2 PARAM #q1 Int HYP h (FORALL x Int (EQ (V x) (V x))) GOAL (FORALL y Int (EQ (V y) (V #q1))) PROOF (VAR h)\nEND\n"),
            ("tfn_dup_param", "RAMACERT 1\nIND N 1 2 CTOR Z 0 CTOR S 1 N\nTFN spin 0 N 2 PARAM n N PARAM n N BODY (EMATCH (V n) (ARM CTOR Z () (V Z)) (ARM CTOR S (k) (CALL spin (V k) (V n))))\nEND\n"),
            ("tfn_elet_shadow", "RAMACERT 1\nIND N 1 2 CTOR Z 0 CTOR S 1 N\nTFN spin 0 N 1 PARAM n N BODY (EMATCH (V n) (ARM CTOR Z () (V Z)) (ARM CTOR S (k) (ELET k (V n) (CALL spin (V k)))))\nEND\n"),
            ("prop_large_elim", "RAMACERT 1\nIND Big 2 1 CTOR Mk 1 Type0\nIND P 0 1 CTOR Hide 1 Big\nTFN out 0 Big 1 PARAM p P BODY (EMATCH (V p) (ARM CTOR Hide (x) (V x)))\nEND\n"),
            ("decide_neg_min", "RAMACERT 1\nTHM bad 0 GOAL (LT (OP - (I 0) (I -9223372036854775808)) (I 0)) PROOF (DECIDE)\nEND\n"),
            ("decide_div_zero", "RAMACERT 1\nTHM bad 0 GOAL (EQ (OP / (I 1) (I 0)) (I 0)) PROOF (DECIDE)\nEND\n"),
            ("ring_i64_to_int", "RAMACERT 1\nTHM bad 2 PARAM x i64 HYP h (EQ (OP + (OP + (V x) (I64 9223372036854775807)) (I64 1)) (OP - (OP - (V x) (I64 9223372036854775807)) (I64 1))) GOAL (EQ (OP + (I 9223372036854775807) (I 1)) (OP - (OP - (I 0) (I 9223372036854775807)) (I 1))) PROOF (RING 1 1 ((1 -1 (0))))\nEND\n"),
            ("r2_c1_term_ty", "RAMACERT 1\nIND E 1 0\nTHM bad 0 GOAL (FORALL E Int (EXISTS x E (TRUE))) PROOF (FORALL_INTRO Int Int (EXISTS_INTRO (I 0) (REFL)))\nEND\n"),
            ("r2_c1b_tyvar_ind", "RAMACERT 1\nIND E 1 0\nTHM boom 2 PARAM E Type0 PARAM x E GOAL (FALSE) PROOF (MATCH x)\nEND\n"),
            ("r2_c2_alpha_i64", "RAMACERT 1\nTHM no 2 PARAM x Int HYP h (LT (OP + (V x) (I 1)) (V x)) GOAL (FALSE) PROOF (ABSURD_OMEGA (OV_HYPS) (OC 1 1 0 0))\nTHM wrap 0 GOAL (LT (OP + (I64 9223372036854775807) (I64 1)) (I64 9223372036854775807)) PROOF (BV 1 2 1 (RUP ()))\nTHM boom 0 GOAL (FALSE) PROOF (THM no (I 9223372036854775807) (THM wrap))\nEND\n"),
            ("r2_m1_dep_param", "RAMACERT 1\nTHM good 2 PARAM A Type0 PARAM x A GOAL (EXISTS y A (TRUE)) PROOF (EXISTS_INTRO (V x) (REFL))\nTHM bad 3 PARAM A Type0 PARAM B Type0 PARAM x A GOAL (EXISTS y B (TRUE)) PROOF (THM good (V B) (V x))\nEND\n"),
            ("r2_m2_sim_subst", "RAMACERT 1\nTHM f 3 PARAM A Type0 PARAM B Type0 PARAM x A GOAL (EXISTS y A (TRUE)) PROOF (EXISTS_INTRO (V x) (REFL))\nTHM bad 3 PARAM B Type0 PARAM C Type0 PARAM x B GOAL (EXISTS y C (TRUE)) PROOF (THM f (V B) (V C) (V x))\nEND\n"),
            ("r2_m3_imatch_dep", "RAMACERT 1\nFAM D 0 1 Int 1 FCTOR Mk 2 PARAM A Type0 PARAM x A RET (I 0)\nTHM wrong 2 PARAM A Type0 HYP h (FAM D (I 0)) GOAL (EXISTS y A (TRUE)) PROOF (IMATCH h (ARM Mk (B x) (EXISTS_INTRO (V x) (REFL))))\nEND\n"),
            ("r2_c6_ho_i64_bad", "RAMACERT 1\nTFN cb 0 i64 1 PARAM x i64 BODY (V x)\nTFN invoke 0 Int 1 PARAM cb Fn<Int,Int> BODY (CALL cb (I 9223372036854775807))\nTHM bad 0 GOAL (EQ (A invoke (LAM x Int (V x))) (I64 9223372036854775807)) PROOF (REFL)\nEND\n"),
            ("r3_empty_fn_ind", "RAMACERT 1\nIND Fn<Int,Int> 1 0\nTHM nofun 1 PARAM f Fn<Int,Int> GOAL (FALSE) PROOF (MATCH f)\nTHM boom 0 GOAL (FALSE) PROOF (THM nofun (LAM x Int (V x)))\nEND\n"),
            ("r3_empty_cert", "RAMACERT 1\nEND\n"),
            ("r3_ho_shadow_cert", "RAMACERT 1\nIND X 1 1 CTOR X0 0\nIND N 1 2 CTOR Z 0 CTOR S 2 N Fn<X,N>\nTFN f 0 X 1 PARAM n N BODY (EMATCH (V n) (ARM CTOR Z () (CALL X0)) (ARM CTOR S (k f) (CALL f (V k))))\nTHM s 1 PARAM w X GOAL (EQ (V w) (C X0)) PROOF (MATCH w (ARM X0 () (REFL)))\nTHM boom 0 GOAL (FALSE) PROOF (ABSURD (THM s (A f (C S (C Z) (LAM z X (C Z))))))\nEND\n"),
            ("r3_dep_idty_cert", "RAMACERT 1\nTFN idTy 0 Type0 1 PARAM A Type0 BODY (V A)\nFAM Inhab 0 1 Type0 1 FCTOR Mk 2 PARAM T Type0 PARAM x T RET (V T)\nTHM bad 3 PARAM T Type0 PARAM t T PARAM B Type0 GOAL (FAM Inhab (V B)) PROOF (FAM_CTOR Mk (A idTy (V B)) (V t))\nEND\n"),
            ("r4_ctor_shadow_cert", "RAMACERT 1\nIND D 1 1 CTOR Z 0\nTFN run 0 D 1 PARAM g Fn<D,D> BODY (ELET f (V g) (CALL f (V Z)))\nFAM P 0 1 D 1 FCTOR f 1 PARAM a D RET (V a)\nTHM unique 1 PARAM d D GOAL (EQ (V d) (C Z)) PROOF (MATCH d (ARM Z () (REFL)))\nTHM boom 0 GOAL (FALSE) PROOF (ABSURD (THM unique (A run (LAM x D (V x)))))\nEND\n"),
            ("r4_replay_ctx_leak", "RAMACERT 1\nIND Void 1 0\nTHM leak 1 PARAM X Type0 GOAL (TRUE) PROOF (REFL)\nIND N 1 1 CTOR Neg 1 Fn<X,Void>\nIND X 1 1 CTOR Wrap 1 N\nTFN out 0 Void 1 PARAM w X BODY (EMATCH (V w) (ARM CTOR Wrap (n) (EMATCH (V n) (ARM CTOR Neg (f) (CALL f (V w))))))\nTHM boom 0 GOAL (FALSE) PROOF (MATCH (A out (C Wrap (C Neg (LAM x X (A out (V x)))))))\nEND\n"),
            ("r4_lam_escape_cert", "RAMACERT 1\nTHM esc 1 PARAM B Type0 GOAL (EQ (HAPP (LAM A Type0 (LAM x A (V x))) (V B)) (LAM x B (V x))) PROOF (REFL)\nEND\n"),
            ("r4_div_neg1_cert", "RAMACERT 1\nTFN divm1 0 i64 1 PARAM x i64 BODY (OP / (V x) (I -1))\nTHM t 1 PARAM x i64 GOAL (EQ (A divm1 (V x)) (A divm1 (V x))) PROOF (REFL)\nEND\n"),
            ("r5_late_ctor_hijack", "RAMACERT 1\nIND T 1 1 CTOR Good 0\nTFN f 0 T 0 BODY (V Good)\nTFN g 0 T 0 BODY (CALL f)\nTHM before 0 GOAL (EQ (A g) (C Good)) PROOF (REFL)\nIND U 1 1 CTOR f 0\nTHM bad 0 GOAL (FALSE) PROOF (ABSURD (THM before))\nEND\n"),
            ("r5_empty_list_binder", "RAMACERT 1\nIND T 1 1 CTOR T0 0\nIND Box 1 1 CTOR Mk 1 T\nIND Void 1 0\nTFN loop 0 Void 1 PARAM n T BODY (ELET n (V n) (ELET () (CALL Mk (V n)) (EMATCH (V ()) (ARM CTOR Mk (m) (CALL loop (V m))))))\nTHM boom 0 GOAL (FALSE) PROOF (MATCH (A loop (C T0)))\nEND\n"),
            ("r5_lam_shadow_ctx_cert", "RAMACERT 1\nTHM bad 3 PARAM A Type0 PARAM B Type0 PARAM f Fn<Fn<A,bool>,bool> GOAL (EQ (HAPP (LAM A Type0 (HAPP (V f) (LAM y A (B 1)))) (V B)) (HAPP (V f) (LAM y B (B 1)))) PROOF (REFL)\nEND\n"),
            ("r6_tfn_wild_cert", "RAMACERT 1\nIND U 1 1 CTOR U0 0\nIND W 1 1 CTOR W0 0\nIND Box 1 1 CTOR Mk 1 Fn<U,W>\nTFN _ 0 U 1 PARAM u U BODY (V U0)\nTFN g 0 U 1 PARAM b Box BODY (EMATCH (V b) (ARM CTOR Mk (_) (CALL _ (V U0))))\nTHM uniq 1 PARAM u U GOAL (EQ (V u) (C U0)) PROOF (MATCH u (ARM U0 () (REFL)))\nTHM boom 0 GOAL (FALSE) PROOF (ABSURD (THM uniq (A g (C Mk (LAM x U (C W0))))))\nEND\n"),
            ("r7_h1_cert", "RAMACERT 1\nTFN ap 0 bool 1 PARAM g Fn<i64,bool> BODY (CALL app (V g) (I 9223372036854775807))\nTFN gtt 0 bool 1 PARAM y Int BODY (OP > (OP + (V y) (V y)) (V y))\nTHM leak 0 GOAL (EQ (A ap (LAM x i64 (OP > (OP + (V x) (V x)) (V x)))) (A gtt (I 9223372036854775807))) PROOF (REFL)\nEND\n"),
            ("r7_thm_wild_cert", "RAMACERT 1\nTHM _ 0 GOAL (EQ (I 1) (I 1)) PROOF (REFL)\nEND\n"),
            ("r7_axiom_wild_cert", "RAMACERT 1\nAXIOM _ 0 GOAL (EQ (I 1) (I 1))\nEND\n"),
            ("r7_trailing_end_cert", "RAMACERT 1\nTHM ok 0 GOAL (EQ (I 1) (I 1)) PROOF (REFL)\nEND\nGARBAGE\n"),
            ("r8_ce2_imatch_cert", "RAMACERT 1\nTFN neg 0 bool 1 PARAM x i64 BODY (ELET y (OP + (OP + (I 9223372036854775807) (I 1)) (OP * (V x) (I 0))) (OP > (V y) (I 0)))\nTFN gt 0 bool 2 PARAM a Int PARAM b Int BODY (OP > (V a) (V b))\nFAM F 0 1 bool 1 FCTOR Mk 1 PARAM x i64 RET (A neg (V x))\nTHM leak 2 PARAM v bool HYP h (FAM F (V v)) GOAL (EQ (V v) (A gt (OP + (I 9223372036854775807) (I 1)) (I 0))) PROOF (IMATCH h (ARM Mk (x) (REFL)))\nEND\n"),
            ("r8_ce3_let_if_cert", "RAMACERT 1\nTFN f 0 bool 2 PARAM b bool PARAM x i64 BODY (ELET y (IF (V b) (OP + (I 9223372036854775807) (I 1)) (V x)) (OP > (V y) (I 0)))\nTFN gt 0 bool 2 PARAM a Int PARAM b Int BODY (OP > (V a) (V b))\nTHM bad 1 PARAM x i64 GOAL (EQ (A f (B 1) (V x)) (A gt (OP + (I 9223372036854775807) (I 1)) (I 0))) PROOF (REFL)\nEND\n"),
            ("r8_str_ctor_cert", "RAMACERT 1\nIND S 1 1 CTOR Mk 1 str\nTHM ok 0 GOAL (EQ (I 1) (I 1)) PROOF (REFL)\nEND\n"),
        ]
        # `SPLIT`: one honest certificate, so that the forged ones below fail for what they claim and not for their form
        sign = "RAMACERT 1\nTFN f 0 Int 1 PARAM x Int BODY (IF (OP < (V x) (I 0)) (I 0) (I 1))\n"
        x_neg = "(SPLIT (OP < (V x) (I 0)) c "
        honest = sign + f"THM ok 1 PARAM x Int GOAL (OR (EQ (A f (V x)) (I 0)) (EQ (A f (V x)) (I 1))) PROOF {x_neg}(INL (REFL)) (INR (REFL)))\nEND\n"
        tampers += [
            ("split_wrong_case", sign + f"THM bad 1 PARAM x Int GOAL (EQ (A f (V x)) (I 0)) PROOF {x_neg}(REFL) (REFL))\nEND\n"),
            ("split_swapped", sign + f"THM bad 1 PARAM x Int GOAL (OR (EQ (A f (V x)) (I 0)) (EQ (A f (V x)) (I 1))) PROOF {x_neg}(INR (REFL)) (INL (REFL)))\nEND\n"),
            ("split_capture", sign + f"THM bad 1 PARAM x Int GOAL (OR (FORALL y Int (EQ (A f (V y)) (I 0))) (FORALL y Int (EQ (A f (V y)) (I 1)))) PROOF {x_neg}(INL (FORALL_INTRO y Int (REFL))) (INR (FORALL_INTRO y Int (REFL))))\nEND\n"),
            ("split_capture_same_name", sign + f"THM bad 1 PARAM x Int GOAL (OR (FORALL x Int (EQ (A f (V x)) (I 0))) (FORALL x Int (EQ (A f (V x)) (I 1)))) PROOF {x_neg}(INL (FORALL_INTRO y Int (REFL))) (INR (FORALL_INTRO y Int (REFL))))\nEND\n"),
            ("split_leak", sign + f"THM bad 1 PARAM x Int GOAL (AND (TRUE) (EQ (A f (V x)) (I 0))) PROOF (PAIR {x_neg}(REFL) (REFL)) (REFL))\nEND\n"),
            ("split_leak_thm", honest.replace("END\n", "THM bad 1 PARAM x Int GOAL (EQ (A f (V x)) (I 1)) PROOF (REFL)\nEND\n")),
            ("split_name_shadow", honest.replace(" c (INL", " x (INL")),
            ("split_name_wild", honest.replace(" c (INL", " _ (INL")),
            ("split_not_bool", honest.replace("(SPLIT (OP < (V x) (I 0))", "(SPLIT (OP + (V x) (I 0))")),
            ("split_unknown_var", honest.replace("(SPLIT (OP < (V x) (I 0))", "(SPLIT (OP < (V z) (I 0))")),
            ("split_div_zero", honest.replace("(SPLIT (OP < (V x) (I 0))", "(SPLIT (OP < (OP / (I 1) (V x)) (I 0))")),
            ("split_one_case", honest.replace(" (INR (REFL)))", ")")),
            ("split_prop", honest.replace("(SPLIT (OP < (V x) (I 0))", "(SPLIT (LT (V x) (I 0))")),
            ("unequal_eq", "RAMACERT 1\nTHM bad 2 PARAM x Int HYP h (EQ (V x) (I 0)) GOAL (FALSE) PROOF (UNEQUAL (VAR h) c (REFL) (REFL))\nEND\n"),
            ("unequal_one_side", "RAMACERT 1\nTHM bad 2 PARAM x Int HYP h (NOT (EQ (V x) (I 0))) GOAL (LT (V x) (I 0)) PROOF (UNEQUAL (VAR h) c (VAR c) (VAR c))\nEND\n"),
            ("unequal_bool", "RAMACERT 1\nTHM bad 2 PARAM x bool HYP h (NOT (EQ (V x) (B 1))) GOAL (TRUE) PROOF (UNEQUAL (VAR h) c (REFL) (REFL))\nEND\n"),
            ("unequal_shadow", "RAMACERT 1\nTHM bad 2 PARAM x Int HYP h (NOT (EQ (V x) (I 0))) GOAL (TRUE) PROOF (UNEQUAL (VAR h) x (REFL) (REFL))\nEND\n"),
            ("literal_wraps", "RAMACERT 1\nTFN f 0 i64 1 PARAM x i64 BODY (IF (OP < (OP + (I 9223372036854775807) (I 1)) (I 0)) (I 1) (V x))\nTHM bad 0 GOAL (EQ (A f (I64 0)) (I64 0)) PROOF (REFL)\nEND\n"),
            ("literal_let", "RAMACERT 1\nTFN f 0 i64 1 PARAM x i64 BODY (ELET k (I 9223372036854775807) (IF (OP < (OP + (V k) (I 1)) (I 0)) (I 1) (V x)))\nTHM bad 0 GOAL (EQ (A f (I64 0)) (I64 0)) PROOF (REFL)\nEND\n"),
            ("literal_neg", "RAMACERT 1\nTFN f 0 i64 1 PARAM x i64 BODY (IF (OP < (UNOP - (I -9223372036854775808)) (I 0)) (I 1) (V x))\nTHM bad 0 GOAL (EQ (A f (I64 0)) (I64 0)) PROOF (REFL)\nEND\n"),
            ("split_hyp", "RAMACERT 1\nTHM bad 1 PARAM x Int GOAL (LT (V x) (I 0)) PROOF (SPLIT (OP < (V x) (I 0)) c (VAR c) (VAR c))\nEND\n"),
        ]
        hp = os.path.join(td, "honest.ramacert")
        open(hp, "w").write(honest)
        rt = run([rc_bin, "--cert", hp], cwd=RAMA_DIR)
        assert rt.returncode == 0 and "proofs=1" in rt.stdout, f"rama_core rejects an honest SPLIT: {rt.stdout} {rt.stderr}"
        for tname, ttxt in tampers:
            assert ttxt.startswith("RAMACERT 1\n"), tname
            tp = os.path.join(td, f"tamper_{tname}.ramacert")
            open(tp, "w").write(ttxt)
            rt = run([rc_bin, "--cert", tp], cwd=RAMA_DIR)
            assert rt.returncode != 0, f"rama_core FAILED TO REJECT negative cert `{tname}`!"

        # Positive dependent-param, normalized idTy, 20-field match, PT_NOT reduction, and INT128_MIN-INT128_MIN replay checks on all 3 kernels
        r2_pos = os.path.join(td, "r2_pos.rama")
        f20 = ", ".join(f"a{i}: Int" for i in range(20))
        b20 = ", ".join(f"x{i}" for i in range(20))
        open(r2_pos, "w").write(
            'proof good_dep(A: Type0, x: A) : Exists(y: A, True) { exists(x, refl) }\n'
            'proof ok_dep_renamed(B: Type0, x: B) : Exists(y: B, True) { good_dep(B, x) }\n'
            'total fn idTy(A: Type0) -> Type0 { return A }\n'
            'inductive Inhab(T: Type0) : Prop { MkInhab(T: Type0, x: T) : Inhab(T) }\n'
            'proof ok_dep_idty(B: Type0, b: B) : Inhab(B) { MkInhab(idTy(B), b) }\n'
            f'inductive K20 {{ Mk20({f20}) }}\n'
            f'proof ok_match20(k: K20) : Eq(k, k) {{ match k {{ Mk20({b20}) => refl }} }}\n'
            'total fn flip_b(b: bool) -> bool { return !b }\n'
            'proof ok_flip_not() : Eq(flip_b(true), false) { refl }\n'
            'proof ok_i128_min_sub() : ((-9223372036854775807 - 1) * 4611686018427387904 * 4) - ((-9223372036854775807 - 1) * 4611686018427387904 * 4) <= 0 { omega }\n'
            'inductive R7Color { R7Red, R7Green, R7Blue }\n'
            'inductive R7Void {}\n'
            'total fn r7_is_red(c: R7Color) -> bool { match c { R7Red => true, _ => false } }\n'
            'total fn r7_typed_let(x: i64) -> i64 { let k: i64 = 10; return x + k }\n'
            'total fn r7_void(v: R7Void) -> Int { match v {} }\n'
            'proof ok_r7_wild() : Eq(r7_is_red(R7Blue), false) { refl }\n'
            'proof ok_r7_let() : Eq(r7_typed_let(5), 15) { refl }\n'
            'proof ok_r7_lam() : (x: i64) -> x == x { |x: i64| refl }\n'
            'proof ok_r8_lit_lam() : Eq(app(|x: i64| 5, 0), 5) { refl }\n'
            'proof ok_r8_happ_add0(f: Fn<Int, Int>, x: Int) : Eq(app(f, x) + 0, app(f, x)) { refl }\n'
            'proof ok_r8_happ_omega(f: Fn<Int, Int>, x: Int, h: app(f, x) >= 1) : app(f, x) + 1 >= 2 { omega }\n'
            'proof ok_r8_happ_ring(f: Fn<Int, Int>, x: Int) : Eq((app(f, x) + 1) * (app(f, x) - 1), app(f, x) * app(f, x) - 1) { ring }\n'
            'proof ok_r9_happ_bv(f: Fn<i64, i64>, x: i64) : Eq(app(f, x) & 0, 0) { bv_decide }\n'
        )
        label, comp = "stage1", s1_bin
        cp = os.path.join(td, f"r2_pos_{label}.ramacert")
        rr = run([comp, "prove", r2_pos, f"--emit-cert={cp}"], cwd=RAMA_DIR)
        assert rr.returncode == 0 and "14 theorem(s) proved" in rr.stdout, f"{label} r2_pos: {rr.stdout} {rr.stderr}"
        rv = run([rc_bin, "--cert", cp], cwd=RAMA_DIR)
        assert rv.returncode == 0 and "proofs=14 axioms=0 holes=0" in rv.stdout, f"{label} rama_core r2_pos: {rv.stdout} {rv.stderr}"

        # 45g. Anneal-style differential semantics oracle: prover WHNF total fn proofs MUST agree with compiled -O2 x86-64 execution
        diff_src = os.path.join(td, "diff_sem.rama")
        open(diff_src, "w").write(
            'inductive Nat { Z, S(n: Nat) }\n'
            'total fn nat_add(a: Nat, b: Nat) -> Nat {\n'
            '    match a { Z => b, S(k) => S(nat_add(k, b)) }\n'
            '}\n'
            'total fn nat_to_i64(n: Nat) -> i64 {\n'
            '    match n { Z => 0, S(k) => 1 + nat_to_i64(k) }\n'
            '}\n'
            'total fn safe_div(a: i64, b: i64) -> i64 {\n'
            '    if b > 0 { return a / b } else { return 0 }\n'
            '}\n'
            'total fn bit_mix(x: i64, y: i64) -> i64 {\n'
            '    return ((x ^ y) & 255) + ((x >> 2) | (y << 1))\n'
            '}\n'
            'proof whnf_nat() : Eq(nat_to_i64(nat_add(S(S(Z)), S(S(S(Z))))), 5) { refl }\n'
            'proof whnf_div() : Eq(safe_div(42, 6), 7) { refl }\n'
            'proof whnf_div0() : Eq(safe_div(42, 0), 0) { refl }\n'
            'proof whnf_mix() : Eq(bit_mix(100, 37), 156) { refl }\n'
            'fn main() -> i64 {\n'
            '    let r1 = nat_to_i64(nat_add(S(S(Z)), S(S(S(Z)))))\n'
            '    let r2 = safe_div(42, 6)\n'
            '    let r3 = safe_div(42, 0)\n'
            '    let r4 = bit_mix(100, 37)\n'
            '    println(f"DIFF|{r1}|{r2}|{r3}|{r4}")\n'
            '    return 0\n'
            '}\n'
        )
        label, comp = "stage1", s1_bin
        assert run([comp, "prove", diff_src], cwd=RAMA_DIR).returncode == 0
        dbin = os.path.join(td, f"diff_sem_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", diff_src, "-o", dbin], cwd=RAMA_DIR).returncode == 0
        dr = run([dbin], cwd=RAMA_DIR)
        assert dr.returncode == 0 and dr.stdout.strip() == "DIFF|5|7|0|156", f"{label} diff_sem: {dr.stdout} {dr.stderr}"
    ok("v0.61 Best-in-Class Prover Soundness (74 negative cases, 7 -O2 runtime checks, LIA/Ring/64-bit BV/Tier-3, 109-proof self-hosted QTT metatheory + independent rama_core + Anneal receipts + 30 cert replays + differential WHNF/-O2 oracle)")

    # 46. Milestone v0.62: Whole-Project Review P0 Regression & -O0 vs -O2 Differential Verification Suite
    with tempfile.TemporaryDirectory() as td:
        # 46a. Frontend/sema soundness negative checks (BCE shadowing/aliasing, move-self-assign, region escapes)
        label, comp = "stage1", s1_bin
        check_negative("m46_bce_shadow",
            '@checkfree fn bad(a: Vec, b: Vec) -> i64 { mut s = 0; for i in 0..a.len() { let a = b; s += a[i] }; return s }\nfn main() -> i64 { return 0 }',
            "checkfree_violation", compiler=comp)
        check_negative("m46_bce_alias_mut",
            '@checkfree fn bad(a: Vec) -> i64 { let c = a; mut s = 0; for i in 0..a.len() { vec_pop(c); s += a[i] }; return s }\nfn main() -> i64 { return 0 }',
            "checkfree_violation", compiler=comp)
        check_negative("m46_move_self_assign",
            'fn bad(own x: i64) -> i64 { mut y = move x; let z = move y; y = y; return z }\nfn main() -> i64 { return bad(1) }',
            "use_after_move", compiler=comp)
        check_negative("m46_move_compound_assign",
            'fn bad(own x: i64) -> i64 { mut y = move x; let z = move y; y += 1; return z }\nfn main() -> i64 { return bad(1) }',
            "use_after_move", compiler=comp)
        check_negative("m46_return_move_region",
            'trusted fn bad() -> ptr { region r { let p = ds_alloc(16); return move p } }\nfn main() -> i64 { return 0 }',
            "region_escape", compiler=comp)
        check_negative("m46_outer_assign_region",
            'trusted fn bad() -> ptr { mut out = alloc(8); region r { out = ds_alloc(16) }; return out }\nfn main() -> i64 { return 0 }',
            "region_escape", compiler=comp)
        check_negative("m46_region_alloc_escape",
            'fn bad() -> ptr { region r { let p = region_alloc(16); return p } }\nfn main() -> i64 { return 0 }',
            "region_escape", compiler=comp)
        # 46b. Positive match move-arm independence + pipeline lambda RHS + >32 call args + PDS/linalg/math fixes
        fe_pos = os.path.join(td, "m46_fe_pos.rama")
        open(fe_pos, "w").write(
            'use std/pds\n'
            'use std/linalg\n'
            'enum Side { Left, Right }\n'
            'fn take_own(own x: i64) -> i64 { return x + 1 }\n'
            'fn match_arms(s: Side, own v: i64) -> i64 {\n'
            '    return match s {\n'
            '        Left => take_own(move v),\n'
            '        Right => take_own(move v)\n'
            '    }\n'
            '}\n'
            'fn sum10(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> i64 { return a + b + c + d + e + f }\n'
            'fn main() -> i64 {\n'
            '    let ma = match_arms(Right, 41)\n'
            '    let pl = 10 |> (|x| x * 3 + 2)\n'
            '    // PMap collisions (203 & 322), overwrite len preservation, faithful -1 storage, has()\n'
            '    let ar = PdsArena.new(4096)\n'
            '    let m0 = PMap.empty(ar)\n'
            '    let m1 = m0.set(203, 111).set(322, 222)\n'
            '    let m2 = m1.set(203, -1)\n'
            '    assert_eq(m1.len, 2)\n'
            '    assert_eq(m2.len, 2)\n'
            '    assert_eq(m1.get_or(203, 0), 111)\n'
            '    assert_eq(m1.get_or(322, 0), 222)\n'
            '    assert_eq(m2.get_or(203, 999), -1)\n'
            '    assert_eq(m2.get_or(322, 999), 222)\n'
            '    assert(m2.has(203) && m2.has(322) && !m2.has(999))\n'
            '    println(f"FE46|{ma}|{pl}|{m2.len}|{m2.get_or(203, 999)}|{m2.get_or(322, 999)}")\n'
            '    return 0\n'
            '}\n'
        )
        # >32 call args parser parity check (check-only / syntax parity)
        args36 = ", ".join(f"a{i}: i64" for i in range(36))
        call36 = ", ".join(str(i) for i in range(36))
        p36 = os.path.join(td, "m46_args36.rama")
        open(p36, "w").write(f'fn f36({args36}) -> i64 {{ return a35 }}\nfn main() -> i64 {{ print_int(f36({call36})); return 0 }}\n')
        label, comp = "stage1", s1_bin
        assert run([comp, "check", "--allow-unformatted", p36], cwd=RAMA_DIR).returncode == 0, f"{label} args36 check failed"
        assert run([comp, "run", "--allow-unformatted", p36], cwd=RAMA_DIR).stdout == "35\n", f"{label} args36 dropped a value"
        b_fe = os.path.join(td, f"fe46_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", fe_pos, "-o", b_fe], cwd=RAMA_DIR).returncode == 0
        r_fe = run([b_fe], cwd=RAMA_DIR)
        assert r_fe.returncode == 0 and r_fe.stdout.strip() == "FE46|42|32|2|-1|222", f"{label} fe46: {r_fe.stdout} {r_fe.stderr}"

        # 46c. -O0 vs -O2 differential test suite covering TRE-add, shrink-wrap, AVX2 empty/neg, push-hoist early exit, nested partition
        diff_o = os.path.join(td, "m46_diff_opt.rama")
        open(diff_o, "w").write(
            'fn dbl_rec(n: i64) -> i64 {\n'
            '    if n <= 0 { return 1 }\n'
            '    let r = dbl_rec(n - 1)\n'
            '    return r + r\n'
            '}\n'
            'fn sw_store(a: Vec, flag: i64) -> i64 {\n'
            '    if flag == 0 { a[0] = 77; return 1 }\n'
            '    return dbl_rec(flag)\n'
            '}\n'
            'fn sw_mod3(a: i64, b: i64, c: i64) -> i64 {\n'
            '    if b == 0 { return (a % 7) + c }\n'
            '    return dbl_rec(b) + a + c\n'
            '}\n'
            'fn sw_sub(x_in: i64, y: i64) -> i64 {\n'
            '    mut x = x_in\n'
            '    if y > 0 { x = y - x; return x }\n'
            '    return dbl_rec(1) + x\n'
            '}\n'
            'fn avx_edge(v: Vec, end: i64, passes: i64) -> i64 {\n'
            '    mut acc = 10\n'
            '    for i in 0..end { acc += v[i] }\n'
            '    for p in 0..passes {\n'
            '        for i in 0..v.len() { acc += v[i] ^ p }\n'
            '    }\n'
            '    return acc\n'
            '}\n'
            'fn ph_break(n: i64) -> i64 {\n'
            '    let v = Vec.with_cap(n)\n'
            '    for i in 0..n {\n'
            '        v.push(i * 2)\n'
            '        if i == 3 { break }\n'
            '    }\n'
            '    return v.len() * 100 + v[3]\n'
            '}\n'
            'fn nested_part(a: Vec, pivot: i64) -> i64 {\n'
            '    mut i = 0\n'
            '    for outer in 0..2 {\n'
            '        for j in 0..a.len() {\n'
            '            if a[j] < pivot { a[i] <-> a[j]; i += 1 }\n'
            '        }\n'
            '        i = 0\n'
            '    }\n'
            '    return a[0] + a[1]\n'
            '}\n'
            'fn main() -> i64 {\n'
            '    let a = Vec.fill(4, 5)\n'
            '    let s1 = sw_store(a, 0)\n'
            '    let s2 = sw_mod3(25, 0, 100)\n'
            '    let s3 = sw_sub(3, 10)\n'
            '    let empty = Vec.with_cap(0)\n'
            '    let s4 = avx_edge(empty, -5, 0)\n'
            '    let s5 = avx_edge(empty, 0, -2)\n'
            '    let s6 = ph_break(10)\n'
            '    let pv = Vec.with_cap(4)\n'
            '    pv.push(9); pv.push(2); pv.push(8); pv.push(1)\n'
            '    let s7 = nested_part(pv, 5)\n'
            '    println(f"DIFFO|{dbl_rec(5)}|{s1}:{a[0]}|{s2}|{s3}|{s4}:{s5}|{s6}|{s7}")\n'
            '    return 0\n'
            '}\n'
        )
        expected_diffo = "DIFFO|32|1:77|104|7|10:10|406|3"
        label, comp = "stage1", s1_bin
        for opt in ["-O0", "-O2"]:
            bd = os.path.join(td, f"diffo_{label}_{opt[1:]}")
            assert run([comp, "build", opt, "--allow-unformatted", diff_o, "-o", bd], cwd=RAMA_DIR).returncode == 0
            rd = run([bd], cwd=RAMA_DIR)
            assert rd.returncode == 0 and rd.stdout.strip() == expected_diffo, f"{label} {opt} diffo: {rd.stdout} {rd.stderr}"
            # Verify PT_GNU_STACK (0x6474e551) with PF_R|PF_W (6, non-executable) on static ELF64!
            elf_b = open(bd, "rb").read()
            e_phnum = int.from_bytes(elf_b[56:58], "little")
            has_nx_stack = any(
                int.from_bytes(elf_b[64 + i * 56:68 + i * 56], "little") == 0x6474E551 and
                int.from_bytes(elf_b[68 + i * 56:72 + i * 56], "little") == 6
                for i in range(e_phnum)
            )
            assert has_nx_stack, f"{label} {opt} missing non-executable PT_GNU_STACK!"

        # 46d. Runtime -O2 OOB (exit 104), OOM/negative alloc (exit 105), PDS/linalg traps, & DCE div0 trap
        m46_traps = [
            ("licm_write_oob", 'fn bad(v: Vec, k: i64) { for _ in 0..2 { v[k] = 42 } }\nfn main() -> i64 { let v = Vec.fill(4, 0); bad(v, 99); return 0 }\n', 104),
            ("swap_oob", 'fn bad(a: Vec, i: i64, j: i64) { a[i] <-> a[j] }\nfn main() -> i64 { let v = Vec.fill(4, 1); bad(v, 0, 99); return 0 }\n', 104),
            ("avx2_oob", 'fn bad(v: Vec, n: i64) -> i64 { mut s = 0; for i in 0..n { s += v[i] }; return s }\nfn main() -> i64 { let v = Vec.fill(4, 1); return bad(v, 99) }\n', 104),
            ("part_oob", 'fn bad(a: Vec, hi: i64, p: i64) -> i64 { mut i = 0; for j in 0..hi { if a[j] < p { a[i] <-> a[j]; i += 1 } }; return i }\nfn main() -> i64 { let v = Vec.fill(4, 1); return bad(v, 99, 5) }\n', 104),
            ("alloc_neg", 'trusted fn main() -> i64 { let p = alloc(-16); return load64(p, 0) }\n', 105),
            ("pvec_4096_trap", 'use std/pds\nfn main() -> i64 { let ar = PdsArena.new(30000); mut v = PVec.empty(ar); for i in 0..4097 { v = v.push(i) }; return v.len }\n', -1),
            ("linalg_singular", 'use std/linalg\nfn main() -> i64 { let m = Mat.zeros(2, 2); let b = Vec<f64>.with_cap(2); b.push(1.0); b.push(2.0); let _ = m.solve_linear(b); return 0 }\n', -1),
            ("dce_div_zero", 'fn bad(z: i64) -> i64 { let _ = 1 / z; return 0 }\nfn main() -> i64 { return bad(0) }\n', -1),
        ]
        for tname, tsrc, want_rc in m46_traps:
            tp = os.path.join(td, f"trap_{tname}.rama")
            open(tp, "w").write(tsrc)
            label, comp = "stage1", s1_bin
            tb = os.path.join(td, f"trap_{tname}_{label}")
            assert run([comp, "build", "-O2", "--allow-unformatted", tp, "-o", tb], cwd=RAMA_DIR).returncode == 0
            tr = run([tb], cwd=RAMA_DIR)
            if want_rc > 0:
                assert tr.returncode == want_rc, f"{label} {tname}: expected exit {want_rc}, got {tr.returncode}"
            else:
                assert tr.returncode != 0, f"{label} {tname}: expected non-zero trap, got 0"

        # 46e. RISC-V 64-bit immediate exact simulation check + dynamic FFI incremental safety
        rv_imm_src = os.path.join(td, "m46_rv_imm.rama")
        rv_consts = [0x123456789ABCDEF0, 0x7FFFF800, -9223372036854775807 - 1, -1, 0x0000000080000000]
        open(rv_imm_src, "w").write(
            'fn c0() -> i64 { return 1311768467463790320 }\n'
            'fn c1() -> i64 { return 2147481600 }\n'
            'fn c2() -> i64 { return -9223372036854775807 - 1 }\n'
            'fn main() -> i64 { return c0() ^ c1() ^ c2() }\n'
        )
        label, comp = "stage1", s1_bin
        rvo = os.path.join(td, f"rv_imm_{label}.elf")
        assert run([comp, "build", "--target", "riscv64-linux", "--allow-unformatted", rv_imm_src, "-o", rvo], cwd=RAMA_DIR).returncode == 0
        # Verify NO ori instruction has sign bit (bit 31 = imm[11]) set in rv_mov_imm64 output!
        rv_bytes = open(rvo, "rb").read()
        text = rv_bytes[0x100:]
        for off in range(0, len(text) - 3, 4):
            w = int.from_bytes(text[off:off + 4], "little")
            if (w & 0x7F) == 0x13 and ((w >> 12) & 7) == 6: # ORI
                assert (w >> 31) == 0, f"{label} riscv64 emitted negative sign-extending ORI 0x{w:08x}!"

        # Dynamic FFI binary with --incremental must NOT corrupt on rebuild + must have NX PT_GNU_STACK
        ffi_inc = os.path.join(td, "m46_ffi_inc.rama")
        open(ffi_inc, "w").write('extern "libm.so.6" { fn fabs(x: f64) -> f64 }\ntrusted fn main() -> i64 needs { Ffi } { return if fabs(-42.0) == 42.0 { 0 } else { 1 } }\n')
        label, comp = "stage1", s1_bin
        fb = os.path.join(td, f"ffi_inc_{label}")
        assert run([comp, "build", "--incremental", "--allow-unformatted", ffi_inc, "-o", fb], cwd=RAMA_DIR).returncode == 0
        assert run([fb], cwd=RAMA_DIR).returncode == 0
        # Modify and rebuild incrementally: must stay valid & runnable!
        open(ffi_inc, "w").write('extern "libm.so.6" { fn fabs(x: f64) -> f64 }\ntrusted fn main() -> i64 needs { Ffi } { return if fabs(-99.0) == 99.0 { 0 } else { 1 } }\n')
        assert run([comp, "build", "--incremental", "--allow-unformatted", ffi_inc, "-o", fb], cwd=RAMA_DIR).returncode == 0
        assert run([fb], cwd=RAMA_DIR).returncode == 0
        d_b = open(fb, "rb").read()
        d_ph = int.from_bytes(d_b[56:58], "little")
        assert any(
            int.from_bytes(d_b[64 + i * 56:68 + i * 56], "little") == 0x6474E551 and
            int.from_bytes(d_b[68 + i * 56:72 + i * 56], "little") == 6
            for i in range(d_ph)
        ), f"{label} dynamic ELF64 missing NX PT_GNU_STACK!"

        # 46e. Declarative Vector Graphics DSL (ext/atelier@0.1.0): proofs, compile-time grammar errors, & positive rendering
        label, comp = "stage1", s1_bin
        rp_at2 = run([comp, "prove", "ext/atelier/0.1.0/ext.rama"], cwd=RAMA_DIR)
        assert rp_at2.returncode == 0 and "14 theorem(s) proved" in rp_at2.stdout and "0 axiom(s), 0 hole(s)" in rp_at2.stdout, f"{label} atelier@2.0.0 prove: {rp_at2.stdout} {rp_at2.stderr}"
        check_negative("m46_at2_bad_hex",
            'use ext/atelier@0.1.0\nfn main() -> i64 { let _ = atelier! { circle (0, 0) r 10 fill #ZZZ }; return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_at2_bad_opacity",
            'use ext/atelier@0.1.0\nfn main() -> i64 { let _ = atelier! { circle (0, 0) r 10 fill #112233@150% }; return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_at2_missing_deg",
            'use ext/atelier@0.1.0\nfn main() -> i64 { let _ = atelier! { arc (0, 0) r 20 from 0 to 90deg fill #112233 }; return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_at2_path_no_move",
            'use ext/atelier@0.1.0\nfn main() -> i64 { let _ = atelier! { path fill #112233 { -- (10, 10) -- cycle } }; return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_at2_imperative_push_rejected",
            'use ext/atelier@0.1.0\nfn main() -> i64 { let _ = atelier! { push(); pop() }; return 0 }',
            "dsl_error", compiler=comp)
        at2_pos = os.path.join(td, "m46_at2_pos.rama")
        open(at2_pos, "w").write(
            'use ext/atelier@0.1.0\n'
            'fn main() -> i64 {\n'
            '    let svg = atelier! {\n'
            '        canvas 200 x 100\n'
            '        paper #FAF6EE -> #E7DCCA\n'
            '        palette { ink = #141417, blue = #287BEC }\n'
            '        layer at (50, 50) rot 0deg {\n'
            '            circle (0, 0) r 20 fill blue@85% stroke ink 1.5\n'
            '            path fill ink { M (0, 0) -- (20, 0) .. (25, 10) (15, 20) .. (0, 20) -- cycle }\n'
            '            arc (0, 0) r 15 from -30deg to 120deg stroke ink 0.8\n'
            '        }\n'
            '    }\n'
            '    assert(str_contains(svg, "viewBox=\\"0 0 200 100\\""))\n'
            '    assert(str_contains(svg, "fill-opacity=\\"0.85\\""))\n'
            '    assert(str_contains(svg, "stroke-width=\\"1.5\\""))\n'
            '    assert(str_contains(svg, "C 75 60 65 70 50 70"))\n'
            '    println("AT2_OK")\n'
            '    return 0\n'
            '}\n'
        )
        label, comp = "stage1", s1_bin
        ab = os.path.join(td, f"at2_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", at2_pos, "-o", ab], cwd=RAMA_DIR).returncode == 0
        ra = run([ab], cwd=RAMA_DIR)
        assert ra.returncode == 0 and ra.stdout.strip() == "AT2_OK", f"{label} at2_pos: {ra.stdout} {ra.stderr}"

        # 46f. Verified Dataflow, Clojure-Reducers Parallelism & Event-Sourced Topology DSL (`ext/flow@0.1.0`)
        flow_pos = os.path.join(td, "m46_flow_pos.rama")
        open(flow_pos, "w").write(
            'use ext/flow@0.1.0\n'
            'flow! {\n'
            '    monoid add_m(id = 0) |a, b| = a + b\n'
            '    pipeline par_metrics(n: i64) par 4 -> (i64, i64, i64, i64) {\n'
            '        from i in 0..n\n'
            '        emit x in [i, i + 1]\n'
            '        where (x % 3) != 0\n'
            '        tee { -> reduce sum(x) -> reduce count() -> reduce min(x) -> reduce max(x) }\n'
            '    }\n'
            '    pipeline par_reducers(n: i64) par 4 chunk 256 -> (i64, i64, Vec<i64>) {\n'
            '        from i in 0..n\n'
            '        remove (i % 5) == 0\n'
            '        tee {\n'
            '            -> reduce fold(id = 0, |a, i| a + i * i, combine = |l, r| l + r)\n'
            '            -> reduce monoid(add_m, i)\n'
            '            -> foldcat(i * 3)\n'
            '        }\n'
            '    }\n'
            '    service Ledger {\n'
            '        depot orders(acct: i64, amt: i64)\n'
            '        depot refunds(acct: i64, amt: i64)\n'
            '        state revenue\n'
            '        state tx_count\n'
            '        state refund_tot\n'
            '        on orders |acct, amt| {\n'
            '            where amt > 0\n'
            '            tee { -> upsert revenue[acct] += amt -> upsert tx_count[acct] += 1 }\n'
            '        }\n'
            '        on refunds |acct, amt| { where amt > 0  upsert refund_tot[acct] += amt }\n'
            '        derive net(acct: i64) <- revenue, refund_tot = state(revenue, acct) - state(refund_tot, acct)\n'
            '        derive net_x2(acct: i64) <- net = view(net, acct) * 2\n'
            '    }\n'
            '}\n'
            'fn main() -> i64 {\n'
            '    let xs = [5, 10, 15, 20]\n'
            '    let (tot, hi_cnt, buckets, xored) = flow! {\n'
            '        from x in xs\n'
            '        emit y in [x, x * 2, x + 1]\n'
            '        where y > 10 && (y % 2) == 0\n'
            '        let b = y % 4\n'
            '        tee {\n'
            '            -> reduce sum(y)\n'
            '            -> where y > 20 -> reduce count()\n'
            '            -> group by b -> sum(y)\n'
            '            -> reduce xor(y)\n'
            '        }\n'
            '    }\n'
            '    assert_eq(tot, 126)\n'
            '    assert_eq(hi_cnt, 2)\n'
            '    assert_eq(fl_map_get(buckets, 0, -1), 96)\n'
            '    assert_eq(fl_map_get(buckets, 2, -1), 30)\n'
            '    assert_eq(xored, 38)\n'
            '    let (ps, pc, pmin, pmax) = par_metrics(50000)\n'
            '    mut ss = 0\n'
            '    mut sc = 0\n'
            '    for i in 0..50000 {\n'
            '        if (i % 3) != 0 { ss += i; sc += 1 }\n'
            '        if ((i + 1) % 3) != 0 { ss += i + 1; sc += 1 }\n'
            '    }\n'
            '    assert_eq(ps, ss); assert_eq(pc, sc); assert_eq(pmin, 1); assert_eq(pmax, 50000)\n'
            '    let (rsq, rmon, rcat) = par_reducers(2000)\n'
            '    mut ref_sq = 0; mut ref_m = 0; mut ref_k = 0\n'
            '    for i in 0..2000 {\n'
            '        if (i % 5) != 0 {\n'
            '            ref_sq += i * i; ref_m += i\n'
            '            assert_eq(rcat[ref_k], i * 3)\n'
            '            ref_k += 1\n'
            '        }\n'
            '    }\n'
            '    assert_eq(rsq, ref_sq); assert_eq(rmon, ref_m); assert_eq(rcat.len(), ref_k)\n'
            '    let fast_sc = flow! { from i in 0..1000000000  drop 3  take_while i < 100  take 5  reduce sum(i * i) }\n'
            '    assert_eq(fast_sc, 135)\n'
            '    let (t3, t5) = flow! { from i in 1..20  tee { -> take 3 -> reduce sum(i) -> take_while i < 6 -> reduce sum(i) } }\n'
            '    assert_eq(t3, 6); assert_eq(t5, 15)\n'
            '    let led = Ledger_new()\n'
            '    Ledger_append_orders(led, 1, 500)\n'
            '    Ledger_append_orders(led, 2, 200)\n'
            '    Ledger_append_orders(led, 1, 300)\n'
            '    Ledger_append_orders(led, 1, -99)\n'
            '    Ledger_append_refunds(led, 1, 150)\n'
            '    assert_eq(Ledger_orders_len(led), 4)\n'
            '    assert_eq(Ledger_net(led, 1), 650)\n'
            '    assert_eq(Ledger_net_x2(led, 1), 1300)\n'
            '    fl_map_set(led.st_revenue, 1, 999999)\n'
            '    Ledger_replay(led)\n'
            '    assert_eq(Ledger_revenue(led, 1), 800)\n'
            '    assert_eq(Ledger_net(led, 1), 650)\n'
            '    println(f"FLOW46|{tot}|{pc}|{Ledger_net_x2(led, 1)}|{fast_sc}|{ref_k}")\n'
            '    return 0\n'
            '}\n'
        )
        flow_bad_monoid = os.path.join(td, "m46_flow_bad_monoid.rama")
        open(flow_bad_monoid, "w").write('use ext/flow@0.1.0\nflow! { monoid bad_sub(id = 0) |a, b| = a - b }\nfn main() -> i64 { return 0 }\n')
        label, comp = "stage1", s1_bin
        rp_fl = run([comp, "prove", "ext/flow/0.1.0/ext.rama"], cwd=RAMA_DIR)
        assert rp_fl.returncode == 0 and "17 theorem(s) proved" in rp_fl.stdout and "0 axiom(s), 0 hole(s)" in rp_fl.stdout, f"{label} flow prove: {rp_fl.stdout} {rp_fl.stderr}"
        assert run([comp, "prove", flow_pos], cwd=RAMA_DIR).returncode == 0, f"{label} flow_pos prove failed"
        assert run([comp, "prove", flow_bad_monoid], cwd=RAMA_DIR).returncode != 0, f"{label} failed to reject non-associative monoid!"
        check_negative("m46_flow_par_collect",
            'use ext/flow@0.1.0\nflow! { pipeline b(n: i64) par 4 -> ptr { from i in 0..n collect(i) } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_flow_par_take",
            'use ext/flow@0.1.0\nflow! { pipeline b(n: i64) par 4 -> i64 { from i in 0..n take 5 reduce sum(i) } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_flow_par_drop",
            'use ext/flow@0.1.0\nflow! { pipeline b(n: i64) par 4 -> i64 { from i in 0..n drop 5 reduce sum(i) } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_flow_par_take_while",
            'use ext/flow@0.1.0\nflow! { pipeline b(n: i64) par 4 -> i64 { from i in 0..n take_while i < 10 reduce sum(i) } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_flow_par_seq_fold",
            'use ext/flow@0.1.0\nflow! { pipeline b(n: i64) par 4 -> i64 { from i in 0..n reduce fold(0, |a, i| a + i) } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_flow_single_writer",
            'use ext/flow@0.1.0\nflow! { service S { depot d1(k: i64, v: i64) depot d2(k: i64, v: i64) state st on d1 |k, v| { upsert st[k] += v } on d2 |k, v| { upsert st[k] += v } } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        check_negative("m46_flow_derive_cycle",
            'use ext/flow@0.1.0\nflow! { service S { depot d(k: i64) state s on d |k| { upsert s[k] += 1 } derive a(k: i64) <- b = view(b, k) derive b(k: i64) <- a = view(a, k) } }\nfn main() -> i64 { return 0 }',
            "dsl_error", compiler=comp)
        fb_fl = os.path.join(td, f"flow46_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", flow_pos, "-o", fb_fl], cwd=RAMA_DIR).returncode == 0
        rf_fl = run([fb_fl], cwd=RAMA_DIR)
        assert rf_fl.returncode == 0 and rf_fl.stdout.strip() == "FLOW46|126|66667|1300|135|1600", f"{label} flow46: {rf_fl.stdout} {rf_fl.stderr}"

        # 46g. Literate self-documenting extensions (`rama doc ext/*` for all versioned extensions) & ext/sql SQLite tutorials
        ext_specs = [
            "ext/flow", "ext/atelier",
            "ext/sql", "ext/sql@0.1.0", "ext/sqlite", "ext/postgres", "ext/json", "ext/xml", "ext/clj", "ext/ml",
        ]
        for esp in ext_specs:
            rd = run([s1_bin, "doc", esp], cwd=RAMA_DIR)
            assert rd.returncode == 0 and "## Examples" in rd.stdout and "```rama" in rd.stdout, f"rama doc {esp}: missing literate Examples block"
        # Runnable Database Access tutorial (`ext/sql@0.1.0` + in-memory SQLite) + compile-time type-error break-gate
        rdb_j = run([s1_bin, "run", "examples/tutorials/database_access/main.rama"], cwd=RAMA_DIR)
        assert rdb_j.returncode == 0 and "Cloud Hut" in rdb_j.stdout and "got the number 5" in rdb_j.stdout and "attempt found 0 huts" in rdb_j.stdout, rdb_j.stdout
        label, comp = "s1", s1_bin
        db_bin = os.path.join(td, f"tut_db_{label}")
        assert run([comp, "build", "-O2", "examples/tutorials/database_access/main.rama", "-o", db_bin], cwd=RAMA_DIR).returncode == 0
        rdb = run([db_bin], cwd=RAMA_DIR)
        assert rdb.returncode == 0 and rdb.stdout == rdb_j.stdout, f"{label} tut_db mismatch"
        for o in ("-O0", "-O2"):
            tx_bin = os.path.join(td, f"sql_tx_{label}{o}")
            rtx = run([comp, "build", o, "tests/test_sql_tx.rama", "-o", tx_bin], cwd=RAMA_DIR)
            assert rtx.returncode == 0, rtx.stderr
            rtx = run([tx_bin], cwd=RAMA_DIR)
            assert rtx.returncode == 0 and "sql tx ok" in rtx.stdout, rtx.stdout + rtx.stderr
        for o in ("-O0", "-O2"):
            nf_bin = os.path.join(td, f"named_fn_{label}{o}")
            rnf = run([comp, "build", o, "tests/test_named_fn_args.rama", "-o", nf_bin], cwd=RAMA_DIR)
            assert rnf.returncode == 0, rnf.stderr
            rnf = run([nf_bin], cwd=RAMA_DIR)
            assert rnf.returncode == 0 and "named fn args ok" in rnf.stdout, rnf.stdout + rnf.stderr
        for o in ("-O0", "-O2"):
            in_bin = os.path.join(td, f"intrinsics_{label}{o}")
            rin = run([comp, "build", o, "tests/test_intrinsics.rama", "-o", in_bin], cwd=RAMA_DIR)
            assert rin.returncode == 0, rin.stderr
            rin = run([in_bin], cwd=RAMA_DIR)
            assert rin.returncode == 0 and "intrinsics ok" in rin.stdout, rin.stdout + rin.stderr
        for o in ("-O0", "-O2"):
            pv_bin = os.path.join(td, f"packed_vec_{label}{o}")
            rpv = run([comp, "build", o, "tests/test_packed_vec.rama", "-o", pv_bin], cwd=RAMA_DIR)
            assert rpv.returncode == 0, rpv.stderr
            rpv = run([pv_bin], cwd=RAMA_DIR)
            assert rpv.returncode == 0 and "packed vec ok" in rpv.stdout, rpv.stdout + rpv.stderr
        sql3 = 'use ext/sqlite@0.1.0\n@sql.Table struct T { id: i64, n: str }\nfn bad(db: SqliteDb, who: str) -> i64 {\n    return %s\n}\nfn main() {}'
        for nm, blk, want in [
            ("type", "sql!(db) { DELETE FROM t WHERE id = $who:TEXT; }", "`id` is INT, and `$who:TEXT` is TEXT"),
            ("set_type", "sql!(db) { UPDATE t SET id = $who:TEXT; }", "`id` is INT, and `$who:TEXT` is TEXT"),
            ("set_column", "sql!(db) { UPDATE t SET nope = 1; }", "column `nope`"),
            ("begin", "sql!(db) { BEGIN; }", "with db.begin() as tx"),
            ("select_last", "sql!(db) { SELECT id FROM t; DELETE FROM t; }", "must be the last one"),
            ("no_db", "sql!() { DROP TABLE t; }", "need a database"),
            ("value_type", "sql! { SELECT nope FROM t; }", "column `nope`"),
        ]:
            check_negative(f"sql3_{nm}_{label}", sql3 % blk, want, compiler=comp)
        # `Vec<u8>` is the only spelling; `Bytes` names its implementation inside the prelude
        for broot in ("std", "stage1", "ext", "apps", "examples", "tests", "tools", "spec", "skills"):
            for bdir, _, bfiles in os.walk(os.path.join(RAMA_DIR, broot)):
                for bf in bfiles:
                    bpath = os.path.join(bdir, bf)
                    if not bf.endswith((".rama", ".md")) or bpath.endswith("std/prelude.rama"): continue
                    with open(bpath, encoding="utf-8") as bfh:
                        bhits = re.findall(r'(?<!")\bBytes\b(?!")', bfh.read())
                    assert not bhits, f"{bpath}: write Vec<u8> instead of Bytes"
        # Appendix C must list every primitive and annotation that the compilers accept
        book_src = open(os.path.join(RAMA_DIR, "apps/site/book_data.rama")).read()
        at_page = book_src[book_src.index("# Appendix C: Annotations and primitives"):]
        s1_src = open(os.path.join(RAMA_DIR, "stage1/sema.rama")).read()
        s1_fn = s1_src[s1_src.index("fn s1_sema_is_intrinsic_name"):].split("\n}\n")[0]
        at_names = re.findall(r'fnm == "#?(\w+)"', s1_fn)
        assert len(at_names) == 43, at_names
        attr_names = re.findall(r'if an == "(\w+)"', open(os.path.join(RAMA_DIR, "stage1/parse.rama")).read())
        assert len(attr_names) == 8, attr_names
        at_missing = [n for n in at_names + attr_names
                      if not re.search(rf"[@#]{n}\b", at_page) and not re.fullmatch(r"syscall[1-5]", n)]
        assert not at_missing, f"missing from Appendix C: {at_missing}"
        ok("ext/sqlite: sql!(db) blocks that run completely or not at all, UPDATE, transactions, drivers of other databases, and queries as values")
        # Runnable Web Service tutorial (`rama-web` + `ext/json@0.1.0`)
        wapi_bin = os.path.join(td, "tut_web_s1")
        assert run([s1_bin, "build", "-O2", "examples/tutorials/web_service/main.rama", "-o", wapi_bin], cwd=RAMA_DIR).returncode == 0
        with socket.socket() as ws:
            ws.bind(("127.0.0.1", 0))
            wport = ws.getsockname()[1]
        wsrv = subprocess.Popen([wapi_bin, "--port", str(wport)], cwd=RAMA_DIR,
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            for _ in range(40):
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{wport}/huts", timeout=1.0) as wr:
                        got = json.loads(wr.read().decode("utf-8"))
                        arr = got["huts"]
                        assert wr.status == 200 and got["count"] == len(arr) == 3 and arr[0]["name"] == "Falcon Hut"
                        break
                except Exception:
                    time.sleep(0.05)
            wreq = urllib.request.Request(f"http://127.0.0.1:{wport}/huts",
                data=json.dumps({"name": "Juniper Hut", "area": "High Moor", "price": 37.25}).encode("utf-8"),
                headers={"Content-Type": "application/json"}, method="POST")
            with urllib.request.urlopen(wreq, timeout=2.0) as wrp:
                wnew = json.loads(wrp.read().decode("utf-8"))
                assert wrp.status == 201 and wnew == {"id": 4, "name": "Juniper Hut", "area": "High Moor", "price": 37.25}
            for body, want in [('{"name":"a","area":"b","price":"x"}', 'price: expected a number, found "x"'),
                               ('{"name":"a","price":1}', "area: expected text, found nothing"), ("[1,", "line 1, column 4")]:
                try:
                    urllib.request.urlopen(f"http://127.0.0.1:{wport}/huts", data=body.encode(), timeout=2.0)
                    assert False, body
                except urllib.error.HTTPError as e:
                    assert e.code == 400 and want in json.loads(e.read())["error"], (body, want)
        finally:
            if wsrv.poll() is None:
                wsrv.terminate()
                wsrv.wait(timeout=3)

        # 46h. The Rama Programming Language Website, Tutorials & Book (`apps/site/site.rama` on `rama-web`)
        site_bin = os.path.join(td, "rama_site_s1")
        assert run([s1_bin, "build", "-O2", "apps/site/site.rama", "-o", os.path.join(td, "rama_site_s0")], cwd=RAMA_DIR).returncode == 0
        assert run([s1_bin, "build", "-O2", "apps/site/site.rama", "-o", site_bin], cwd=RAMA_DIR).returncode == 0
        assert run([site_bin, "--port", "abc"], cwd=RAMA_DIR).returncode == 2
        with socket.socket() as ss:
            ss.bind(("127.0.0.1", 0))
            site_port = ss.getsockname()[1]
        site_srv = subprocess.Popen([site_bin, "--port", str(site_port)], cwd=RAMA_DIR,
                                    stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            for _ in range(40):
                try:
                    with urllib.request.urlopen(f"http://127.0.0.1:{site_port}/health", timeout=1.0) as rh:
                        hj = json.loads(rh.read().decode("utf-8"))
                        assert rh.status == 200 and hj["status"] == "ok" and hj["framework"] == "rama-web"
                        break
                except Exception:
                    time.sleep(0.05)
            for sroute, sneedle in [
                ("/", "<title>The Rama Programming Language</title>"),
                ("/tutorials", "/tutorials/database-access"),
                ("/tutorials/getting-started", "Get started with Rama"),
                ("/tutorials/database-access", '<span class="tok-kw">WHERE</span> area = <span class="tok-attr">$area</span>'),
                ("/tutorials/web-service-rama-web", "POST /huts"),
                ("/tutorials/verified-dataflow", "foldcat"),
                ("/book/ch01-02-hello-world", "Hello, World!"),
                ("/book/ch05-02-tactics", "bv_decide"),
                ("/book/ch08-00-rama-web", "web.serve(server"),
                ("/extensions/flow", "data streams in one loop"),
                ("/extensions/atelier", "Declarative Vector Graphics"),
                ("/extensions/sql", "ext/sql@0.1.0"),
                ("/extensions/html", '<span class="tok-kw">&lt;li</span> <span class="tok-attr">class</span>=<span class="tok-str">&quot;nav-item&quot;</span>'),
                ("/extensions/haml", '<span class="tok-kw">%nav</span><span class="tok-attr">.menu</span>'),
                ("/extensions/clj", '(<span class="tok-kw">defn</span> <span class="tok-fn">square</span> [x]'),
                ("/extensions/pug", '<span class="tok-kw">each</span> it <span class="tok-kw">in</span>'),
                ("/extensions/sql@0.1.0", "ext/sql@0.1.0"),
                ("/extensions/atelier%400.1.0", "ext/atelier@0.1.0"),
                ("/spec", "The five pillars of Rama"),
                ("/print", "Complete Printable Edition"),
                ("/assets/book.css", "--sidebar-width"),
                ("/assets/book.js", "copy-btn"),
                ("/art/rama_wordmark.svg", "<svg xmlns="),
            ]:
                with urllib.request.urlopen(f"http://127.0.0.1:{site_port}{sroute}", timeout=2.0) as sr:
                    assert sr.status == 200 and sneedle in sr.read().decode("utf-8"), f"rama-site {sroute} missing {sneedle}"
                    assert "default-src" in sr.headers.get("Content-Security-Policy", "")
                hreq = urllib.request.Request(f"http://127.0.0.1:{site_port}{sroute}", method="HEAD")
                with urllib.request.urlopen(hreq, timeout=2.0) as hr:
                    assert hr.status == 200 and len(hr.read()) == 0, f"rama-site HEAD {sroute}"
            with urllib.request.urlopen(f"http://127.0.0.1:{site_port}/api/search?q=sqlite", timeout=2.0) as ssr:
                sres = json.loads(ssr.read().decode("utf-8"))
                surls = [it["url"] for it in sres["results"]]
                assert "/tutorials/database-access" in surls and "/extensions/sql" in surls, f"rama-site search: {sres}"
            for sbad in ["/book/missing-page", "/tutorials/missing", "/extensions/..%2F..%2Fstage0", "/assets/../../stage0/rama.h"]:
                got_404 = False
                try:
                    urllib.request.urlopen(f"http://127.0.0.1:{site_port}{sbad}", timeout=2.0)
                except urllib.error.HTTPError as e:
                    got_404 = (e.code == 404)
                assert got_404, f"rama-site failed to return 404 for {sbad}"
            # A second server on the same port must refuse to start instead of sharing requests
            dup = run([site_bin, "--port", str(site_port)], cwd=RAMA_DIR)
            assert dup.returncode == 1 and "another server" in dup.stderr, dup.stderr
            # Started from another folder, the site finds its files next to the program
            site_root = os.path.join(td, "site_root")
            os.makedirs(site_root)
            for entry in ("apps", "art", "ext", "spec", "std", "stage1", "tools"):
                os.symlink(os.path.join(RAMA_DIR, entry), os.path.join(site_root, entry))
            shutil.copy(site_bin, os.path.join(site_root, "rama-site"))
            away = run([os.path.join(site_root, "rama-site"), "--export", "away"], cwd=td)
            assert away.returncode == 0 and os.path.exists(os.path.join(td, "away/assets/book.js")), away.stderr
            lost = run([site_bin, "--export", "lost"], cwd=td)
            assert lost.returncode == 1 and "cannot find apps/site/assets" in lost.stderr, lost.stderr
        finally:
            if site_srv.poll() is None:
                site_srv.terminate()
                site_srv.wait(timeout=3)

        # 46i. Multi-threaded per-thread arenas, JIT arena unmap, fields of a `ptr`, & SysV FFI >6 GPR / >8 XMM
        mt_src = os.path.join(td, "m46i_mt.rama")
        with open(mt_src, "w") as f:
            f.write(f'''use std/sync

trusted fn worker(arg: i64) -> i64 {{
    let tid = load64(arg, 0)
    let out_ptr = load64(arg, 8)
    let tag = bss_get(42)
    let v: Vec<i64> = []
    mut sum = 0
    for i in 0..2000 {{
        let s = f"t{{tid}}_{{i}}"
        v.push(tid * 10000 + i + str_len(s))
        region {{
            let p = ds_alloc(64)
            store64(p, 0, tid + i)
            sum += load64(p, 0)
        }}
    }}
    mut vsum = 0
    for i in 0..v.len() {{ vsum += v[i] }}
    store64(out_ptr, tid * 8, vsum + sum + tag)
    return 0
}}

trusted fn main() -> i64 {{
    bss_set(42, 777)
    let results = alloc(8 * 8)
    let args = alloc(8 * 16)
    with Scope.new() as sc {{
        for t in 0..8 {{
            store64(args, t * 16, t)
            store64(args, t * 16 + 8, results)
            sc.spawn(worker, args + t * 16)
        }}
    }}
    mut ok_flag = 1
    for t in 0..8 {{
        mut ev = 0
        mut es = 0
        for i in 0..2000 {{
            ev += t * 10000 + i + str_len(f"t{{t}}_{{i}}")
            es += t + i
        }}
        if load64(results, t * 8) != ev + es + 777 {{ ok_flag = 0 }}
    }}
    println(f"MT_OK={{ok_flag}}")
    return if ok_flag == 1 {{ 0 }} else {{ 1 }}
}}
''')
        rmt_j = run([s1_bin, "run", mt_src], cwd=RAMA_DIR)
        assert rmt_j.returncode == 0 and "MT_OK=1" in rmt_j.stdout, f"m46i JIT mt: {rmt_j.stdout} {rmt_j.stderr}"
        c_ffi = os.path.join(td, "m46i_ffi.c")
        so_ffi = os.path.join(td, "libm46i_ffi.so")
        with open(c_ffi, "w") as f:
            f.write("""#include <stdint.h>
int64_t sum10_i64(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9) {
    return a0*1 + a1*2 + a2*3 + a3*4 + a4*5 + a5*6 + a6*7 + a7*8 + a8*9 + a9*10;
}
double sum10_f64(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9) {
    return a0*1.0 + a1*2.0 + a2*3.0 + a3*4.0 + a4*5.0 + a5*6.0 + a6*7.0 + a7*8.0 + a8*9.0 + a9*10.0;
}
int64_t mixed_19(int64_t g0, double f0, int64_t g1, double f1, int64_t g2, double f2, int64_t g3, double f3,
                 int64_t g4, double f4, int64_t g5, double f5, int64_t g6, double f6, int64_t g7, double f7,
                 double f8, int64_t g8, double f9) {
    double s = (double)(g0 + g1 + g2 + g3 + g4 + g5 + g6*10 + g7*100 + g8*1000)
             + f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8*10.0 + f9*100.0;
    return (int64_t)s;
}
""")
        assert run(["clang", "-shared", "-fPIC", "-O2", c_ffi, "-o", so_ffi], cwd=RAMA_DIR).returncode == 0
        ffi_src = os.path.join(td, "m46i_ffi.rama")
        with open(ffi_src, "w") as f:
            f.write(f'''extern "{so_ffi}" {{
    fn sum10_i64(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64, a8: i64, a9: i64) -> i64
    fn sum10_f64(a0: f64, a1: f64, a2: f64, a3: f64, a4: f64, a5: f64, a6: f64, a7: f64, a8: f64, a9: f64) -> f64
    fn mixed_19(g0: i64, f0: f64, g1: i64, f1: f64, g2: i64, f2: f64, g3: i64, f3: f64, g4: i64, f4: f64, g5: i64, f5: f64, g6: i64, f6: f64, g7: i64, f7: f64, f8: f64, g8: i64, f9: f64) -> i64
}}

trusted fn main() -> i64 needs {{ Ffi }} {{
    let si = sum10_i64(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
    let sf = sum10_f64(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0)
    let sm = mixed_19(1, 1.0, 2, 2.0, 3, 3.0, 4, 4.0, 5, 5.0, 6, 6.0, 7, 7.0, 8, 8.0, 9.0, 9, 10.0)
    println(f"FFI={{si}}|{{sf}}|{{sm}}")
    return 0
}}
''')
        rffi_j = run([s1_bin, "run", ffi_src], cwd=RAMA_DIR)
        assert rffi_j.returncode == 0 and "FFI=385|385.0|11017" in rffi_j.stdout, f"m46i JIT ffi: {rffi_j.stdout} {rffi_j.stderr}"
        amb_src = os.path.join(td, "m46i_amb.rama")
        with open(amb_src, "w") as f:
            f.write("""struct A { pad: i64, x: i64 }
struct B { x: i64, pad: i64 }
fn get_x(p: ptr) -> i64 { return p.x }
fn main() -> i64 { let a = A { pad: 1, x: 2 }; return get_x(a) }
""")
        label, comp = "s1", s1_bin
        mt_bin = os.path.join(td, f"m46i_mt_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", mt_src, "-o", mt_bin], cwd=RAMA_DIR).returncode == 0
        rmt = run([mt_bin], cwd=RAMA_DIR)
        assert rmt.returncode == 0 and "MT_OK=1" in rmt.stdout, f"{label} m46i mt: {rmt.stdout} {rmt.stderr}"
        ffi_bin = os.path.join(td, f"m46i_ffi_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", ffi_src, "-o", ffi_bin], cwd=RAMA_DIR).returncode == 0
        rffi = run([ffi_bin], cwd=RAMA_DIR)
        assert rffi.returncode == 0 and "FFI=385|385.0|11017" in rffi.stdout, f"{label} m46i ffi: {rffi.stdout} {rffi.stderr}"
        ramb = run([comp, "build", "--allow-unformatted", amb_src, "-o", os.path.join(td, f"m46i_amb_{label}")], cwd=RAMA_DIR)
        assert ramb.returncode != 0 and "`ptr` has no field `x`" in (ramb.stderr + ramb.stdout), f"{label} m46i amb: {ramb.stderr}"
    # 46j: ext/xml@0.1.0 + ext/html@0.1.0 (built on xml!) + std/encoding.rama + len(x) + static site export
    rsf_enc = run([s1_bin, "run", "tools/spec_fuzz.rama", "--", "--strict-lint", "std/encoding.rama", "ext/xml/0.1.0/ext.rama", "ext/html/0.1.0/ext.rama"], cwd=RAMA_DIR)
    assert rsf_enc.returncode == 0 and "100% killed" in rsf_enc.stdout, f"m46j spec_fuzz: {rsf_enc.stdout} {rsf_enc.stderr}"
    with tempfile.TemporaryDirectory(prefix="rama_m46j_") as td:
        for ext_f, min_thms in [("std/encoding.rama", 14), ("ext/xml/0.1.0/ext.rama", 10), ("ext/html/0.1.0/ext.rama", 14)]:
            label, comp = "s1", s1_bin
            rp = run([comp, "prove", ext_f], cwd=RAMA_DIR)
            assert rp.returncode == 0 and f"{min_thms} theorem(s) proved, 0 axiom(s), 0 hole(s)" in rp.stdout, f"{label} prove {ext_f}: {rp.stdout} {rp.stderr}"
        xh_src = os.path.join(td, "m46j_pos.rama")
        with open(xh_src, "w") as f:
            f.write(r'''use std/encoding
use ext/xml@0.1.0
use ext/html@0.1.0

@checkfree
fn sum_len(v: Vec) -> i64 {
    mut s = 0
    for i in 0..len(v) { s += v[i] }
    return s
}

fn wrap_js(s: str) -> str { return s }

fn main() -> i64 {
    let doc = xml! { <catalog><book id="1"><title>Rama</title></book></catalog> }
    let t = xml_query! { doc / book[0] / title }
    let xss = "<script>&\"'</script>"
    let xs = xml_str! { <item a={?true => "1"} b={?false => "2"}>{xss}</item> }
    let css = "body{color:red}"
    let out: Vec<u8> = []
    html_into!(out) { <li>{xss}</li> }
    let pg = html! {
        <!doctype html>
        <html lang="en">
            <head><meta charset="utf-8"><style>{!css}</style></head>
            <body><input type="checkbox" checked><ul>{!out.to_str()}</ul></body>
        </html>
    }
    let nums = [3, 4, 5]
    if len(t) != 4 || len(nums) != 3 || sum_len(nums) != 12 { return 5 }
    if hex_val('f') != 15 || hex_encode(Bytes.from_str("ab")) != "6162" { return 6 }
    if pct_decode(pct_encode("a b/c@1")) != "a b/c@1" || pct_decode("x%00y") != "" { return 7 }
    if base64_decode(base64_encode(Bytes.from_str("Rama!"))).to_str() != "Rama!" { return 8 }
    if !"HTTPS://x".starts_with_ci("https://") || "The Rama Book".find_ci("rama") != 4 || !"8080".is_uint() { return 9 }
    if t != "Rama" { return 1 }
    if xs != "<item a=\"1\">&lt;script&gt;&amp;&quot;&#39;&lt;/script&gt;</item>" { return 2 }
    if !str_contains(pg, "<style>body{color:red}</style>") { return 3 }
    if !str_contains(pg, "<ul><li>&lt;script&gt;&amp;&quot;&#39;&lt;/script&gt;</li></ul>") { return 4 }

    // URL scheme filter, raw script/style breakout neutralization, pre/multiline ws, char/raw/alias
    let bad_u = "javascript:alert(1)"
    let bad_d = "data:text/html,<x>"
    let u_html = html! { <a href={bad_u}>x</a> }
    let d_html = html! { <a href={bad_d}>y</a> }
    if u_html != "<a href=\"#\">x</a>" || d_html != "<a href=\"#\">y</a>" { return 10 }
    let evil_js = "a='</script><img src=x>'; <!--"
    let sc = html! { <script>{!evil_js}</script> }
    if sc.contains("</script><img") || sc.contains("<!--") { return 11 }
    let sc2 = html! { <script>{!wrap_js("</script>")}{!wrap_js(";x=1")}</script> }
    if sc2.contains("</script></script>") || !sc2.contains(";x=1") { return 12 }
    let pre = html! { <pre>{"a"}
{"b"}</pre> }
    if pre != "<pre>a\nb</pre>" { return 13 }
    let nm = "Rama"
    let ml = html! {
        <p>Hello {nm}
            world</p>
    }
    if ml != "<p>Hello Rama world</p>" { return 14 }
    let ch = '"'
    let cnd = html! { <span data-q={?ch == '"' => "yes"}>{r#"}"#}</span> }
    if cnd != "<span data-q=\"yes\">}</span>" { return 15 }
    let ab = "pre:".to_bytes()
    html_into!(ab) { <em>{ab.to_str()}</em> }
    if ab.to_str() != "pre:<em>pre:</em>" { return 16 }
    let svg_h = html! { <!DOCTYPE html><div><svg><path d="M0 0"/></svg></DIV> }
    if !svg_h.contains("<path d=\"M0 0\"/>") { return 17 }
    let av = "a&b\"c"
    let bs_v = "C:\\"
    let xdoc = xml! { <doc attr={av} path={bs_v}>{"1<2&3"}</doc> }
    if xml_query! { xdoc / @attr } != av || xml_query! { xdoc / @path } != bs_v || xml_query! { xdoc / text() } != "1<2&3" { return 18 }
    if x_render(xdoc).contains("&amp;amp;") { return 19 }
    println("XH_OK")
    return 0
}
''')
        neg_xh = [
            ("bad_html", 'use ext/html@0.1.0\nfn main() -> i64 { let _ = html! { <div><span></div></span> }; return 0 }\n'),
            ("void_close", 'use ext/html@0.1.0\nfn main() -> i64 { let _ = html! { <img src="a"></img> }; return 0 }\n'),
            ("dup_attr", 'use ext/html@0.1.0\nfn main() -> i64 { let _ = html! { <div id="a" id="b"></div> }; return 0 }\n'),
            ("xml_bool", 'use ext/xml@0.1.0\nfn main() -> i64 { let _ = xml_str! { <x checked/> }; return 0 }\n'),
            ("non_void_sc", 'use ext/html@0.1.0\nfn main() -> i64 { let _ = html! { <script src="a.js"/> }; return 0 }\n'),
            ("raw_close_sl", 'use ext/html@0.1.0\nfn main() -> i64 { let _ = html! { <script>var s = "</script/>";</script> }; return 0 }\n'),
            ("empty_raw_sp", 'use ext/html@0.1.0\nfn main() -> i64 { let _ = html! { <script>{!}</script> }; return 0 }\n'),
            ("xml_lt_attr", 'use ext/xml@0.1.0\nfn main() -> i64 { let _ = xml_str! { <a x="1<2"/> }; return 0 }\n'),
            ("xml_frag_dom", 'use ext/xml@0.1.0\nfn main() -> i64 { let _ = xml! { <><a/><b/></> }; return 0 }\n'),
        ]
        label, comp = "s1", s1_bin
        xh_bin = os.path.join(td, f"m46j_{label}")
        assert run([comp, "build", "-O2", "--allow-unformatted", xh_src, "-o", xh_bin], cwd=RAMA_DIR).returncode == 0
        rx = run([xh_bin], cwd=RAMA_DIR)
        assert rx.returncode == 0 and "XH_OK" in rx.stdout, f"{label} m46j pos: {rx.stdout} {rx.stderr}"
        for nname, nsrc in neg_xh:
            nf = os.path.join(td, f"{nname}.rama")
            with open(nf, "w") as f:
                f.write(nsrc)
            rn = run([comp, "check", "--allow-unformatted", nf], cwd=RAMA_DIR)
            assert rn.returncode != 0, f"{label} m46j neg {nname} unexpectedly passed"
        # Static website export via apps/site/site.rama (100% html! DSL)
        site_bin = os.path.join(td, "site_exp")
        site_dist = os.path.join(td, "dist")
        assert run([s1_bin, "build", "-O2", "apps/site/site.rama", "-o", site_bin], cwd=RAMA_DIR).returncode == 0
        assert run([site_bin, "--export", site_dist, "--base-path", "//evil.example"], cwd=RAMA_DIR).returncode == 2
        rexp = run([site_bin, "--export", site_dist, "--base-path", "/rama"], cwd=RAMA_DIR)
        assert rexp.returncode == 0 and "Exported" in rexp.stdout, f"m46j export: {rexp.stdout} {rexp.stderr}"
        for must_f in ["index.html", ".nojekyll", "404.html", "search-index.json", "llms.txt", "assets/book.css", "assets/book.js", "art/rama_wordmark.svg", "tutorials/database-access/index.html", "extensions/html/index.html", "extensions/xml/index.html", "print/index.html"]:
            assert os.path.isfile(os.path.join(site_dist, must_f)), f"m46j missing exported file {must_f}"
        answers = 0
        for folder, _, names in os.walk(site_dist):
            for page in names:
                if not page.endswith(".html"): continue
                with open(os.path.join(folder, page)) as f: text = f.read()
                answers += text.count('<details class="answer')
                assert not re.search(r"<summary>\s*</summary>", text), f"an empty answer in {folder}/{page}"
        assert answers >= 14, answers
        with open(os.path.join(site_dist, "index.html")) as f:
            idx_html = f.read()
        assert 'data-base-path="/rama"' in idx_html and 'data-static-site="1"' in idx_html and 'href="/rama/assets/book.css"' in idx_html
        with open(os.path.join(site_dist, "search-index.json")) as f:
            sidx = json.load(f)
        assert len(sidx) >= 40 and any(it["url"] == "/rama/extensions/html/" for it in sidx)
    ok("v0.62 Whole-Project P0 Hardening, Declarative Atelier 2.0, Clojure-Reducers Flow 1.0, Literate Docs, Rama Book Website, ext/xml@0.1.0 + ext/html@0.1.0 & MT/FFI Runtime Safety (sema BCE/move/region, PDS/linalg/math/cubical, -O0/-O2 differential IR/shrink-wrap/AVX2/OOB/OOM/DCE traps, RISC-V imm64, NX PT_GNU_STACK, FFI incremental + >6 GPR/>8 XMM stack args, per-thread TLS arenas + JIT unmap, fields of a `ptr`, ext/atelier@0.1.0, ext/flow@0.1.0, ext/sql@0.1.0, ext/xml@0.1.0, ext/html@0.1.0 + 15 literate extensions + apps/site static export)")

    print(f"=== ALL {passed} TESTS PASSED ===")

if __name__ == "__main__":
    main()
