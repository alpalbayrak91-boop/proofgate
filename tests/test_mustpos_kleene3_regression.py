#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Regression & Acceptance Suite for ProofGate MustPos Polarity-Aware Guard Calculus
and Kleene-3 Three-Way Decision Policy (CLEAN_GUARDED / UNDEF_DIV0_WARNING / BUG_DIVERGENT).

Standalone regression specification covering Lt(0,b), Le(1,b), Ne(0,b), strict `<`,
Icc bound injection, LEM/reflexivity under 1/0, real 1/0, K4, and K1 negative guards.
Compatible with `pytest` and `python3 -O -m unittest -v`
(zero bare `assert` statements).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import json
import sys
import unittest
from typing import Dict, List, Optional, Tuple


@dataclass(frozen=True)
class E:
    op: str
    args: tuple


def V(x: str) -> E: return E("var", (x,))
def C(n: int) -> E: return E("const", (n,))
def Add(a: E, b: E) -> E: return E("add", (a, b))
def Sub(a: E, b: E) -> E: return E("sub", (a, b))
def Mul(a: E, b: E) -> E: return E("mul", (a, b))
def Div(a: E, b: E) -> E: return E("div", (a, b))
def Le(a: E, b: E) -> E: return E("le", (a, b))
def Lt(a: E, b: E) -> E: return E("lt", (a, b))
def Ge(a: E, b: E) -> E: return E("ge", (a, b))
def Gt(a: E, b: E) -> E: return E("gt", (a, b))
def Eq(a: E, b: E) -> E: return E("eq", (a, b))
def Ne(a: E, b: E) -> E: return E("ne", (a, b))
def Dvd(a: E, b: E) -> E: return E("dvd", (a, b))
def And(a: E, b: E) -> E: return E("and", (a, b))
def Or(a: E, b: E) -> E: return E("or", (a, b))
def Not(a: E) -> E: return E("not", (a,))
def Imp(a: E, b: E) -> E: return E("imp", (a, b))
def BoolConst(b: bool) -> E: return E("bconst", (b,))


@dataclass(frozen=True)
class Stmt:
    case_id: str
    vars_: Tuple[str, ...]
    prem: E
    conc: E
    icc: Optional[Tuple[str, E, E]] = None  # (bound_var, lo, hi)
    desc: str = ""


def must_pos_draft(e: E) -> set[E]:
    if e.op == "and":
        return must_pos_draft(e.args[0]) | must_pos_draft(e.args[1])
    if e.op == "or":
        return must_pos_draft(e.args[0]) & must_pos_draft(e.args[1])
    if e.op in ("not", "imp"):
        return set()
    return {e}


def collect_hazards(e: E, subs: List[Tuple[E, E]], divs: List[Tuple[E, E]]) -> None:
    if e.op == "sub" and len(e.args) == 2:
        subs.append((e.args[0], e.args[1]))
    elif e.op == "div" and len(e.args) == 2:
        divs.append((e.args[0], e.args[1]))
    for a in e.args:
        if isinstance(a, E):
            collect_hazards(a, subs, divs)


def all_hazards_guarded_draft(stmt: Stmt) -> bool:
    """Baseline minimal MustPos all_hazards_guarded implementation."""
    pos = must_pos_draft(stmt.prem)
    subs: List[Tuple[E, E]] = []
    divs: List[Tuple[E, E]] = []
    collect_hazards(stmt.prem, subs, divs)
    collect_hazards(stmt.conc, subs, divs)
    if stmt.icc is not None:
        _, lo, hi = stmt.icc
        collect_hazards(lo, subs, divs)
        collect_hazards(hi, subs, divs)
    if not subs and not divs:
        return False
    for a_expr, b_expr in subs:
        if Le(b_expr, a_expr) not in pos and Ge(a_expr, b_expr) not in pos:
            return False
    for a_expr, b_expr in divs:
        pos_b = (
            Gt(b_expr, C(0)) in pos
            or Ge(b_expr, C(1)) in pos
            or Ne(b_expr, C(0)) in pos
        )
        if not (pos_b and Dvd(b_expr, a_expr) in pos):
            return False
    return True


def _is_le_implied(pos: set[E], b: E, a: E) -> bool:
    if b == a:
        return True
    if b.op == "const" and b.args[0] == 0:
        return True
    if a.op == "const" and b.op == "const" and b.args[0] <= a.args[0]:
        return True
    return any(
        atom in pos
        for atom in (
            Le(b, a), Ge(a, b),
            Lt(b, a), Gt(a, b),
            Eq(a, b), Eq(b, a),
        )
    )


def _is_pos_implied(pos: set[E], b: E) -> bool:
    if b.op == "const" and b.args[0] > 0:
        return True
    return any(
        atom in pos
        for atom in (
            Gt(b, C(0)), Lt(C(0), b),
            Ge(b, C(1)), Le(C(1), b),
            Ne(b, C(0)), Ne(C(0), b),
        )
    )


def all_hazards_guarded_extended(stmt: Stmt) -> bool:
    """Hardened acceptance reference: symmetric atoms + Icc non-emptiness & bound injection."""
    pos_outer = must_pos_draft(stmt.prem)
    subs_outer: List[Tuple[E, E]] = []
    divs_outer: List[Tuple[E, E]] = []
    collect_hazards(stmt.prem, subs_outer, divs_outer)

    if stmt.icc is not None:
        bvar, lo, hi = stmt.icc
        collect_hazards(lo, subs_outer, divs_outer)
        collect_hazards(hi, subs_outer, divs_outer)
        if not _is_le_implied(pos_outer, lo, hi):
            return False
        pos_body = pos_outer | {Le(lo, V(bvar)), Le(V(bvar), hi)}
    else:
        pos_body = pos_outer

    subs_body: List[Tuple[E, E]] = []
    divs_body: List[Tuple[E, E]] = []
    collect_hazards(stmt.conc, subs_body, divs_body)

    if stmt.icc is None and not subs_outer and not divs_outer and not subs_body and not divs_body:
        return False

    for a_expr, b_expr in subs_outer:
        if not _is_le_implied(pos_outer, b_expr, a_expr):
            return False
    for a_expr, b_expr in divs_outer:
        if not (_is_pos_implied(pos_outer, b_expr) and Dvd(b_expr, a_expr) in pos_outer):
            return False
    for a_expr, b_expr in subs_body:
        if not _is_le_implied(pos_body, b_expr, a_expr):
            return False
    for a_expr, b_expr in divs_body:
        if not (_is_pos_implied(pos_body, b_expr) and Dvd(b_expr, a_expr) in pos_body):
            return False
    return True


def eval_term_nat(e: E, env: Dict[str, int]) -> int:
    if e.op == "var": return env[e.args[0]]
    if e.op == "const": return e.args[0]
    a, b = eval_term_nat(e.args[0], env), eval_term_nat(e.args[1], env)
    if e.op == "add": return a + b
    if e.op == "sub": return max(0, a - b)
    if e.op == "mul": return a * b
    if e.op == "div": return (a // b) if b != 0 else 0
    raise ValueError(e.op)


def eval_form_nat(e: E, env: Dict[str, int]) -> bool:
    if e.op == "bconst": return e.args[0]
    if e.op == "not": return not eval_form_nat(e.args[0], env)
    if e.op == "and": return eval_form_nat(e.args[0], env) and eval_form_nat(e.args[1], env)
    if e.op == "or": return eval_form_nat(e.args[0], env) or eval_form_nat(e.args[1], env)
    if e.op == "imp": return (not eval_form_nat(e.args[0], env)) or eval_form_nat(e.args[1], env)
    a, b = eval_term_nat(e.args[0], env), eval_term_nat(e.args[1], env)
    if e.op == "le": return a <= b
    if e.op == "lt": return a < b
    if e.op == "ge": return a >= b
    if e.op == "gt": return a > b
    if e.op == "eq": return a == b
    if e.op == "ne": return a != b
    if e.op == "dvd": return (b == 0) if a == 0 else (b % a == 0)
    raise ValueError(e.op)


def eval_term_rat(e: E, env: Dict[str, int]) -> Fraction:
    if e.op == "var": return Fraction(env[e.args[0]])
    if e.op == "const": return Fraction(e.args[0])
    a, b = eval_term_rat(e.args[0], env), eval_term_rat(e.args[1], env)
    if e.op == "add": return a + b
    if e.op == "sub": return a - b
    if e.op == "mul": return a * b
    if e.op == "div": return (a / b) if b != 0 else Fraction(0)
    raise ValueError(e.op)


def eval_form_rat(e: E, env: Dict[str, int]) -> bool:
    if e.op == "bconst": return e.args[0]
    if e.op == "not": return not eval_form_rat(e.args[0], env)
    if e.op == "and": return eval_form_rat(e.args[0], env) and eval_form_rat(e.args[1], env)
    if e.op == "or": return eval_form_rat(e.args[0], env) or eval_form_rat(e.args[1], env)
    if e.op == "imp": return (not eval_form_rat(e.args[0], env)) or eval_form_rat(e.args[1], env)
    a, b = eval_term_rat(e.args[0], env), eval_term_rat(e.args[1], env)
    if e.op == "le": return a <= b
    if e.op == "lt": return a < b
    if e.op == "ge": return a >= b
    if e.op == "gt": return a > b
    if e.op == "eq": return a == b
    if e.op == "ne": return a != b
    if e.op == "dvd":
        if a == 0: return b == 0
        q = b / a
        return q.denominator == 1 and q >= 0
    raise ValueError(e.op)


def k3_not(x: str) -> str: return "U" if x == "U" else ("F" if x == "T" else "T")
def k3_and(x: str, y: str) -> str:
    if x == "F" or y == "F": return "F"
    if x == "T" and y == "T": return "T"
    return "U"
def k3_or(x: str, y: str) -> str:
    if x == "T" or y == "T": return "T"
    if x == "F" and y == "F": return "F"
    return "U"
def k3_imp(x: str, y: str) -> str: return k3_or(k3_not(x), y)


def eval_term_k3(e: E, env: Dict[str, int]) -> Optional[Fraction]:
    if e.op == "var": return Fraction(env[e.args[0]])
    if e.op == "const": return Fraction(e.args[0])
    a, b = eval_term_k3(e.args[0], env), eval_term_k3(e.args[1], env)
    if a is None or b is None: return None
    if e.op == "add": return a + b
    if e.op == "sub": return a - b
    if e.op == "mul": return a * b
    if e.op == "div": return (a / b) if b != 0 else None
    raise ValueError(e.op)


def eval_form_k3(e: E, env: Dict[str, int]) -> str:
    if e.op == "bconst": return "T" if e.args[0] else "F"
    if e.op == "not": return k3_not(eval_form_k3(e.args[0], env))
    if e.op == "and": return k3_and(eval_form_k3(e.args[0], env), eval_form_k3(e.args[1], env))
    if e.op == "or": return k3_or(eval_form_k3(e.args[0], env), eval_form_k3(e.args[1], env))
    if e.op == "imp": return k3_imp(eval_form_k3(e.args[0], env), eval_form_k3(e.args[1], env))
    a, b = eval_term_k3(e.args[0], env), eval_term_k3(e.args[1], env)
    if a is None or b is None: return "U"
    if e.op == "le": return "T" if a <= b else "F"
    if e.op == "lt": return "T" if a < b else "F"
    if e.op == "ge": return "T" if a >= b else "F"
    if e.op == "gt": return "T" if a > b else "F"
    if e.op == "eq": return "T" if a == b else "F"
    if e.op == "ne": return "T" if a != b else "F"
    if e.op == "dvd":
        if a == 0: return "T" if b == 0 else "F"
        q = b / a
        return "T" if (q.denominator == 1 and q >= 0) else "F"
    raise ValueError(e.op)


def eval_stmt_point(stmt: Stmt, env: Dict[str, int]) -> Tuple[bool, bool, str]:
    if stmt.icc is None:
        phi = Imp(stmt.prem, stmt.conc)
        return eval_form_nat(phi, env), eval_form_rat(phi, env), eval_form_k3(phi, env)

    bvar, lo, hi = stmt.icc
    p_nat = eval_form_nat(stmt.prem, env)
    p_rat = eval_form_rat(stmt.prem, env)
    p_k3 = eval_form_k3(stmt.prem, env)

    lo_nat, hi_nat = eval_term_nat(lo, env), eval_term_nat(hi, env)
    lo_rat, hi_rat = eval_term_rat(lo, env), eval_term_rat(hi, env)
    lo_k3, hi_k3 = eval_term_k3(lo, env), eval_term_k3(hi, env)

    nat_body = all(eval_form_nat(stmt.conc, {**env, bvar: x}) for x in range(lo_nat, hi_nat + 1))
    nat_val = (not p_nat) or nat_body

    if lo_rat > hi_rat:
        rat_body = False
    else:
        rat_body = all(eval_form_rat(stmt.conc, {**env, bvar: x}) for x in range(int(lo_rat), int(hi_rat) + 1))
    rat_val = (not p_rat) or rat_body

    if lo_k3 is None or hi_k3 is None:
        k3_body = "U"
    elif lo_k3 > hi_k3:
        k3_body = "F"
    else:
        acc = "T"
        for x in range(int(lo_k3), int(hi_k3) + 1):
            acc = k3_and(acc, eval_form_k3(stmt.conc, {**env, bvar: x}))
        k3_body = acc
    k3_val = k3_imp(p_k3, k3_body)
    return nat_val, rat_val, k3_val


def decide_three_way(stmt: Stmt, bound: int = 5) -> Dict[str, object]:
    draft_guarded = all_hazards_guarded_draft(stmt)
    extended_guarded = all_hazards_guarded_extended(stmt)

    hard_witness = None
    undef_witness = None
    for vals in itertools.product(range(bound), repeat=len(stmt.vars_)):
        env = dict(zip(stmt.vars_, vals))
        nv, rv, kv = eval_stmt_point(stmt, env)
        if nv != rv or (kv in ("T", "F") and (kv == "T") != nv):
            if hard_witness is None:
                hard_witness = {"env": env, "nat": nv, "rat": rv, "k3": kv}
                break
        elif kv == "U" and undef_witness is None:
            undef_witness = {"env": env, "nat": nv, "rat": rv, "k3": kv}

    if hard_witness is not None:
        verdict = "BUG_DIVERGENT"
    elif undef_witness is not None:
        verdict = "UNDEF_DIV0_WARNING"
    elif extended_guarded:
        verdict = "CLEAN_GUARDED"
    else:
        verdict = "CLEAN"

    return {
        "case_id": stmt.case_id,
        "desc": stmt.desc,
        "draft_mustpos_guarded": draft_guarded,
        "extended_mustpos_guarded": extended_guarded,
        "verdict_3way": verdict,
        "hard_witness": hard_witness,
        "undef_witness": undef_witness,
    }


def build_regression_cases() -> List[Tuple[Stmt, str, bool, bool]]:
    return [
        (
            Stmt("R01_LT_0_B", ("a", "b"),
                 And(Lt(C(0), V("b")), Dvd(V("b"), V("a"))),
                 Eq(Mul(Div(V("a"), V("b")), V("b")), V("a")),
                 desc="0 < b and b | a -> (a / b) * b = a  [Lt(0,b) symmetry]"),
            "CLEAN_GUARDED", False, True,
        ),
        (
            Stmt("R02_LE_1_B", ("a", "b"),
                 And(Le(C(1), V("b")), Dvd(V("b"), V("a"))),
                 Eq(Mul(Div(V("a"), V("b")), V("b")), V("a")),
                 desc="1 <= b and b | a -> (a / b) * b = a  [Le(1,b) symmetry]"),
            "CLEAN_GUARDED", False, True,
        ),
        (
            Stmt("R03_NE_0_B", ("a", "b"),
                 And(Ne(C(0), V("b")), Dvd(V("b"), V("a"))),
                 Eq(Mul(Div(V("a"), V("b")), V("b")), V("a")),
                 desc="0 != b and b | a -> (a / b) * b = a  [Ne(0,b) symmetry]"),
            "CLEAN_GUARDED", False, True,
        ),
        (
            Stmt("R04_STRICT_LT_SUB", ("a", "b"),
                 Lt(V("b"), V("a")),
                 Le(C(0), Sub(V("a"), V("b"))),
                 desc="b < a -> 0 <= a - b  [strict inequality implies <=]"),
            "CLEAN_GUARDED", False, True,
        ),
        (
            Stmt("R05_ICC_SAFE_BOUND_INJ", ("a", "b"),
                 Le(V("a"), V("b")),
                 Le(C(0), Sub(V("x"), V("a"))),
                 icc=("x", V("a"), V("b")),
                 desc="a <= b -> forall x in Icc a b, 0 <= x - a  [safe via a <= x]"),
            "CLEAN_GUARDED", False, True,
        ),
        (
            Stmt("R06_ICC_K3_BODY_BUG", ("a", "b"),
                 Le(V("a"), V("b")),
                 Le(C(0), Sub(V("a"), V("x"))),
                 icc=("x", V("a"), V("b")),
                 desc="a <= b -> forall x in Icc a b, 0 <= a - x  [K3 body C1 bug]"),
            "BUG_DIVERGENT", False, False,
        ),
        (
            Stmt("R07_ICC_UNGUARDED_EMPTY", ("a", "b"),
                 BoolConst(True),
                 BoolConst(False),
                 icc=("x", V("a"), V("b")),
                 desc="forall x in Icc a b, False  [C3a empty interval at (1,0)]"),
            "BUG_DIVERGENT", False, False,
        ),
        (
            Stmt("R08_K3_LEM_DIV0", ("n",),
                 BoolConst(True),
                 Or(Lt(Div(C(1), V("n")), C(1)), Not(Lt(Div(C(1), V("n")), C(1)))),
                 desc="(1/n < 1) or not(1/n < 1)  [classical LEM reaches 1/0 -> U]"),
            "UNDEF_DIV0_WARNING", False, False,
        ),
        (
            Stmt("R09_K3_REFL_DIV0", ("n",),
                 BoolConst(True),
                 Eq(Div(C(1), V("n")), Div(C(1), V("n"))),
                 desc="1/n = 1/n  [reflexivity reaches 1/0 -> U]"),
            "UNDEF_DIV0_WARNING", False, False,
        ),
        (
            Stmt("R10_REAL_DIV0_UNPROT_MUL", ("a", "b"),
                 BoolConst(True),
                 Eq(Mul(Div(V("a"), V("b")), V("b")), V("a")),
                 desc="(a / b) * b = a  [real C2 divergence at (1,2) in Exact_Rat + 1/0 at (0,0)]"),
            "BUG_DIVERGENT", False, False,
        ),
        (
            Stmt("R11_REAL_DIV0_ONE_OVER_ZERO", ("n",),
                 Eq(V("n"), C(0)),
                 Eq(Div(C(1), V("n")), C(0)),
                 desc="n = 0 -> 1 / n = 0  [pure totalization 1/0=0; Rat agrees, K3 warns U]"),
            "UNDEF_DIV0_WARNING", False, False,
        ),
        (
            Stmt("R12_K4_LT", ("n",),
                 Ne(V("n"), C(1)),
                 Lt(Div(C(1), V("n")), C(1)),
                 desc="n != 1 -> 1 / n < 1  [K4a: Rat agrees, K3 warns U at n=0]"),
            "UNDEF_DIV0_WARNING", False, False,
        ),
        (
            Stmt("R13_K4_NOT_GE", ("n",),
                 Ne(V("n"), C(1)),
                 Not(Ge(Div(C(1), V("n")), C(1))),
                 desc="n != 1 -> not(1 / n >= 1)  [K4b: symmetric with K4a under K3]"),
            "UNDEF_DIV0_WARNING", False, False,
        ),
        (
            Stmt("R14_K1_NEG_GUARD", ("a", "b"),
                 Not(Le(V("b"), V("a"))),
                 Le(C(0), Sub(V("a"), V("b"))),
                 desc="not(b <= a) -> 0 <= a - b  [K1 negative polarity must NOT guard]"),
            "BUG_DIVERGENT", False, False,
        ),
    ]


class TestMustPosKleene3Regression(unittest.TestCase):
    def test_all_14_regression_cases(self) -> None:
        for stmt, exp_verdict, exp_draft, exp_extended in build_regression_cases():
            res = decide_three_way(stmt, bound=5)
            with self.subTest(case_id=stmt.case_id):
                self.assertEqual(res["draft_mustpos_guarded"], exp_draft)
                self.assertEqual(res["extended_mustpos_guarded"], exp_extended)
                self.assertEqual(res["verdict_3way"], exp_verdict)

    def test_k4_symmetry_under_kleene3(self) -> None:
        cases = {s.case_id: s for s, _, _, _ in build_regression_cases()}
        r_lt = decide_three_way(cases["R12_K4_LT"], bound=5)
        r_nge = decide_three_way(cases["R13_K4_NOT_GE"], bound=5)
        self.assertEqual(r_lt["verdict_3way"], r_nge["verdict_3way"])
        self.assertEqual(r_lt["undef_witness"]["env"], {"n": 0})
        self.assertEqual(r_nge["undef_witness"]["env"], {"n": 0})

    def test_guarded_t1_soundness_zero_undef_and_zero_divergence(self) -> None:
        for stmt, _, _, exp_extended in build_regression_cases():
            if exp_extended:
                res = decide_three_way(stmt, bound=6)
                self.assertEqual(res["verdict_3way"], "CLEAN_GUARDED")
                self.assertIsNone(res["hard_witness"])
                self.assertIsNone(res["undef_witness"])


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--table":
        rows = [decide_three_way(s, bound=5) for s, _, _, _ in build_regression_cases()]
        print(json.dumps(rows, ensure_ascii=False, indent=2))
        raise SystemExit(0)
    unittest.main()
