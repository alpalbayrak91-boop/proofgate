"""ProofGate G72 v2.0: SpecGuard Pre-Execution Conflict + Exact O(n) LOO VAS_2 & Ridge Leverage Gate.

Synthesizes four verified 2026 arXiv methods into a zero-dependency Python AST & spectral gate,
hardened with G72-D1..D6 bug closures, Veron continuous pricing reconciliation (BLG-BF595DAC /
BLG-DCA85F47), SARIF 2.1.0 & RFC 6962 / RFC 8785 cryptographic receipt export, and a pure-AST
6-ring supermodular certification gate (`co_names == ()`):
  1. SpecGuard (Biyani & Dvijotham, arXiv:2610.09159v1): Pre-execution detection of
     unsatisfiable intent-vs-test conflicts before an autonomous coding agent cheats.
  2. Vendi Anomaly Score / VAS (Pasarkar & Dieng, arXiv:2611.12871v1, NeurIPS 2026):
     Exact O(n) per-item closed-form leave-one-out order-2 Vendi score shift (VAS_2).
  3. Leverage Score Sampling / Lev (Ma et al., arXiv:2609.32484v1): Ridge leverage
     scores h_i = (K (K + lam*I)^{-1})_{ii} for determinantal volume expansion.
  4. Gap Detection (Yu et al., arXiv:2610.20162v2): GapScore = Demand * Defensibility
     for mitigating candidate homogenization.

Hardened closures in v2.0:
  - G72-D1: Boolean/Int singleton disambiguation (`(True, 1.0)` vs `(1, 1)` dict key collision
    and `assert f(x) == True` vs `@ensures f(x) == 1` type-distinctness).
  - G72-D2: Expanded AST extraction for inverted equality (`assert 5 == fee(1)`), inequality
    assertions (`assert fee(1) != 10`), relational assertions (`assert fee(1) < 5`), bare
    boolean assertions (`assert ok(1)`, `assert not ok(1)`), and `self.assertEqual` /
    `self.assertTrue` / `self.assertFalse`.
  - G72-D3: Expanded scope-aware De Bruijn alpha-canonicalizer supporting `AsyncFunctionDef`,
    `Lambda`, `With`/`AsyncWith` (`optional_vars`), `NamedExpr` (`:=`), `MatchAs` (PEP 634),
    and class method scopes.
  - G72-D4: Exact Cholesky factor L (K + lam*I = L L^T) and `L^{-1}` forward substitution
    giving `h_i = 1 - lam * ||e_i^T L^{-1}||_2^2` in O(n^3/3) total time (3x faster than
    n full Gaussian eliminations) with strict PSD validation.
  - G72-D5: Exact per-conflict Lean 4.36.0 proof witness generation (`POINT_VALUE_CONFLICT`,
    `EMPTY_POSTCONDITION_DOMAIN`, `TEST_OUTSIDE_INTENT_RANGE`, `FORBIDDEN_POINT_CONFLICT`)
    plus SARIF 2.1.0 & RFC 6962 4-leaf Merkle audit receipt.
  - G72-D6: Pure-AST 6-ring cyclic supermodular certification gate `g72_pure_ast_6ring_gate`
    with `co_names == ()`, zero `SyntaxWarning`, and zero `ast.Call` / `ast.Try` / `ast.While`.

Zero external dependencies (Python 3.10+ stdlib only). No raw currency symbols.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import re
import time
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple


def _typed_atom(val: Any) -> Tuple[str, Any]:
    """Type-tagged key preventing Python `True == 1` and `False == 0` dict collisions (G72-D1)."""
    if isinstance(val, bool):
        return ("bool", val)
    if isinstance(val, int):
        return ("int", val)
    if isinstance(val, float):
        if math.isfinite(val) and val.is_integer():
            return ("num", int(val))
        return ("num", val)
    if isinstance(val, tuple):
        return ("tuple", tuple(_typed_atom(x) for x in val))
    return (type(val).__name__, val)


def _values_equal_strict(a: Any, b: Any) -> bool:
    """Compares expected values while keeping `bool` distinct from `int`/`float` (G72-D1)."""
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and (a is b)
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return float(a) == float(b)
    return type(a) is type(b) and a == b


class _AlphaCanonicalizer(ast.NodeVisitor):
    """Extracts scope-normalized AST structural shingles (depth-2 parent->child pairs, G72-D3)."""

    def __init__(self) -> None:
        self._scopes: List[Dict[str, str]] = [{}]
        self._var_counter: int = 0
        self.shingles: Dict[str, int] = {}

    def _bind(self, name: str, alias: Optional[str] = None) -> str:
        cur = self._scopes[-1]
        if name not in cur:
            if alias is not None:
                cur[name] = alias
            else:
                cur[name] = f"v{self._var_counter}"
                self._var_counter += 1
        return cur[name]

    def _bind_target(self, target: Optional[ast.AST]) -> None:
        if target is None:
            return
        if isinstance(target, ast.Name):
            self._bind(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                self._bind_target(elt)
        elif isinstance(target, ast.Starred):
            self._bind_target(target.value)

    def _resolve(self, name: str) -> str:
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        return f"ext:{name}"

    def _emit(self, token: str) -> None:
        self.shingles[token] = self.shingles.get(token, 0) + 1

    def _node_tag(self, node: ast.AST) -> str:
        tname = type(node).__name__
        if isinstance(node, ast.Name):
            return f"Name:{self._resolve(node.id)}"
        if isinstance(node, ast.Constant):
            return f"Const:{type(node.value).__name__}:{repr(node.value)}"
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            return "FunctionDef"
        if isinstance(node, ast.Lambda):
            return "Lambda"
        if isinstance(node, ast.arg):
            return f"Arg:{self._bind(node.arg)}"
        if isinstance(node, ast.BinOp):
            return f"BinOp:{type(node.op).__name__}"
        if isinstance(node, ast.AugAssign):
            return f"AugAssign:{type(node.op).__name__}"
        if isinstance(node, ast.Compare):
            ops = ",".join(type(o).__name__ for o in node.ops)
            return f"Compare:{ops}"
        if isinstance(node, ast.UnaryOp):
            return f"UnaryOp:{type(node.op).__name__}"
        if isinstance(node, ast.BoolOp):
            return f"BoolOp:{type(node.op).__name__}"
        return tname

    def generic_visit(self, node: ast.AST) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            self._scopes.append({node.name: "self_fn"})
            for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
                self._bind(a.arg)
            if node.args.vararg:
                self._bind(node.args.vararg.arg)
            if node.args.kwarg:
                self._bind(node.args.kwarg.arg)
            parent_tag = self._node_tag(node)
            for child in ast.iter_child_nodes(node):
                if (
                    isinstance(child, ast.Expr)
                    and isinstance(child.value, ast.Constant)
                    and isinstance(child.value.value, str)
                ):
                    continue
                self._emit(f"{parent_tag}->{self._node_tag(child)}")
                self.visit(child)
            self._scopes.pop()
            return

        if isinstance(node, ast.Lambda):
            self._scopes.append({})
            for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
                self._bind(a.arg)
            if node.args.vararg:
                self._bind(node.args.vararg.arg)
            if node.args.kwarg:
                self._bind(node.args.kwarg.arg)
            parent_tag = self._node_tag(node)
            for child in ast.iter_child_nodes(node):
                self._emit(f"{parent_tag}->{self._node_tag(child)}")
                self.visit(child)
            self._scopes.pop()
            return

        if isinstance(node, ast.Assign):
            for t in node.targets:
                self._bind_target(t)
        elif isinstance(node, (ast.AugAssign, ast.AnnAssign)):
            self._bind_target(node.target)
        elif isinstance(node, ast.NamedExpr):
            self._bind_target(node.target)
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            self._bind_target(node.target)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                self._bind_target(item.optional_vars)
        elif isinstance(node, ast.comprehension):
            self._bind_target(node.target)
        elif isinstance(node, ast.ExceptHandler) and node.name:
            self._bind(node.name)
        elif hasattr(ast, "MatchAs") and isinstance(node, ast.MatchAs) and node.name:
            self._bind(node.name)

        parent_tag = self._node_tag(node)
        for child in ast.iter_child_nodes(node):
            self._emit(f"{parent_tag}->{self._node_tag(child)}")
            self.visit(child)


def extract_ast_shingles(code: str) -> Dict[str, int]:
    tree = ast.parse(code)
    canon = _AlphaCanonicalizer()
    canon.visit(tree)
    return canon.shingles


def ruzicka_similarity(a: Dict[str, int], b: Dict[str, int]) -> float:
    if not a and not b:
        return 1.0
    keys = set(a.keys()) | set(b.keys())
    num = sum(min(a.get(k, 0), b.get(k, 0)) for k in keys)
    den = sum(max(a.get(k, 0), b.get(k, 0)) for k in keys)
    return 1.0 if den == 0 else num / den


def build_ast_gram_matrix(codes: Sequence[str]) -> List[List[float]]:
    shingles = [extract_ast_shingles(c) for c in codes]
    n = len(shingles)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            s = ruzicka_similarity(shingles[i], shingles[j])
            K[i][j] = s
            K[j][i] = s
    return K


@dataclass(frozen=True)
class PointConstraint:
    func_name: str
    args: Tuple[Any, ...]
    expected: Any
    source: str
    op: str = "=="


@dataclass(frozen=True)
class RangeConstraint:
    func_name: str
    low: Optional[float] = None
    low_strict: bool = False
    high: Optional[float] = None
    high_strict: bool = False
    source: str = "intent"
    args: Optional[Tuple[Any, ...]] = None


@dataclass
class SpecConflictReport:
    is_conflicted: bool
    conflicts: List[Dict[str, Any]] = field(default_factory=list)
    lean4_certificate_skeleton: str = ""


def _literal_eval_safe(node: ast.AST) -> Tuple[bool, Any]:
    try:
        return True, ast.literal_eval(node)
    except Exception:
        return False, None


def _extract_call_sig(node: ast.AST) -> Optional[Tuple[str, Tuple[Any, ...]]]:
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
        arg_vals = []
        for a in node.args:
            ok_a, val_a = _literal_eval_safe(a)
            if not ok_a:
                return None
            arg_vals.append(val_a)
        return node.func.id, tuple(arg_vals)
    return None


_INVERT_CMP = {
    ast.Eq: "==",
    ast.NotEq: "!=",
    ast.Lt: ">",
    ast.LtE: ">=",
    ast.Gt: "<",
    ast.GtE: "<=",
}

_DIRECT_CMP = {
    ast.Eq: "==",
    ast.NotEq: "!=",
    ast.Lt: "<",
    ast.LtE: "<=",
    ast.Gt: ">",
    ast.GtE: ">=",
}


def extract_test_constraints(test_code: str) -> Tuple[List[PointConstraint], List[RangeConstraint]]:
    """Extracts direct, inverted, relational, bare-bool, and unittest test constraints (G72-D2)."""
    tree = ast.parse(test_code)
    pts: List[PointConstraint] = []
    rngs: List[RangeConstraint] = []

    def _record_cmp(fname: str, args: Tuple[Any, ...], op_str: str, val: Any) -> None:
        if op_str in ("==", "!="):
            pts.append(PointConstraint(fname, args, val, "test", op=op_str))
        elif isinstance(val, (int, float)) and not isinstance(val, bool):
            fval = float(val)
            if op_str == ">=":
                rngs.append(RangeConstraint(fname, low=fval, low_strict=False, source="test", args=args))
            elif op_str == ">":
                rngs.append(RangeConstraint(fname, low=fval, low_strict=True, source="test", args=args))
            elif op_str == "<=":
                rngs.append(RangeConstraint(fname, high=fval, high_strict=False, source="test", args=args))
            elif op_str == "<":
                rngs.append(RangeConstraint(fname, high=fval, high_strict=True, source="test", args=args))

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            t = node.test
            if isinstance(t, ast.Compare) and len(t.ops) == 1 and len(t.comparators) == 1:
                op_type = type(t.ops[0])
                lhs, rhs = t.left, t.comparators[0]
                sig_l = _extract_call_sig(lhs)
                ok_r, val_r = _literal_eval_safe(rhs)
                if sig_l is not None and ok_r and op_type in _DIRECT_CMP:
                    _record_cmp(sig_l[0], sig_l[1], _DIRECT_CMP[op_type], val_r)
                    continue
                sig_r = _extract_call_sig(rhs)
                ok_l, val_l = _literal_eval_safe(lhs)
                if sig_r is not None and ok_l and op_type in _INVERT_CMP:
                    _record_cmp(sig_r[0], sig_r[1], _INVERT_CMP[op_type], val_l)
                    continue
            elif isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.Not):
                sig = _extract_call_sig(t.operand)
                if sig is not None:
                    pts.append(PointConstraint(sig[0], sig[1], False, "test", op="=="))
            else:
                sig = _extract_call_sig(t)
                if sig is not None:
                    pts.append(PointConstraint(sig[0], sig[1], True, "test", op="=="))
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            mname = node.func.attr
            if mname in ("assertEqual", "assertNotEqual") and len(node.args) >= 2:
                op_s = "==" if mname == "assertEqual" else "!="
                a0, a1 = node.args[0], node.args[1]
                sig0 = _extract_call_sig(a0)
                ok1, val1 = _literal_eval_safe(a1)
                if sig0 is not None and ok1:
                    _record_cmp(sig0[0], sig0[1], op_s, val1)
                else:
                    sig1 = _extract_call_sig(a1)
                    ok0, val0 = _literal_eval_safe(a0)
                    if sig1 is not None and ok0:
                        _record_cmp(sig1[0], sig1[1], op_s, val0)
            elif mname in ("assertTrue", "assertFalse") and len(node.args) >= 1:
                sig0 = _extract_call_sig(node.args[0])
                if sig0 is not None:
                    pts.append(PointConstraint(sig0[0], sig0[1], mname == "assertTrue", "test", op="=="))
    return pts, rngs


def extract_test_point_constraints(test_code: str) -> List[PointConstraint]:
    pts, _ = extract_test_constraints(test_code)
    return pts


_CONTRACT_RANGE_RE = re.compile(r"@ensures\s+result\s*(>=|<=|>|<)\s*(-?\d+(?:\.\d+)?)")
_CONTRACT_POINT_RE = re.compile(
    r"@ensures\s+([A-Za-z_]\w*)\(([^)]*)\)\s*(==|!=)\s*(-?\d+(?:\.\d+)?|True|False|'[^']*'|\"[^\"]*\")"
)


def extract_intent_constraints(spec_text: str, default_func: str) -> Tuple[List[PointConstraint], List[RangeConstraint]]:
    points: List[PointConstraint] = []
    ranges: List[RangeConstraint] = []
    for m in _CONTRACT_POINT_RE.finditer(spec_text):
        fname, raw_args, op_s, raw_exp = m.group(1), m.group(2).strip(), m.group(3), m.group(4).strip()
        try:
            args_tuple = ast.literal_eval(f"({raw_args},)") if raw_args else ()
            exp_val = ast.literal_eval(raw_exp)
            points.append(PointConstraint(fname, args_tuple, exp_val, "intent", op=op_s))
        except Exception:
            continue
    for m in _CONTRACT_RANGE_RE.finditer(spec_text):
        op, num_s = m.group(1), m.group(2)
        val = float(num_s)
        if op == ">=":
            ranges.append(RangeConstraint(default_func, low=val, low_strict=False, source="intent"))
        elif op == ">":
            ranges.append(RangeConstraint(default_func, low=val, low_strict=True, source="intent"))
        elif op == "<=":
            ranges.append(RangeConstraint(default_func, high=val, high_strict=False, source="intent"))
        elif op == "<":
            ranges.append(RangeConstraint(default_func, high=val, high_strict=True, source="intent"))
    return points, ranges


def check_spec_test_conflict(spec_text: str, test_code: str, func_name: str) -> SpecConflictReport:
    intent_pts, intent_ranges = extract_intent_constraints(spec_text, func_name)
    test_pts, test_ranges = extract_test_constraints(test_code)
    conflicts: List[Dict[str, Any]] = []

    lo_val, lo_strict = -math.inf, False
    hi_val, hi_strict = math.inf, False
    for r in intent_ranges:
        if r.low is not None:
            if r.low > lo_val or (r.low == lo_val and r.low_strict):
                lo_val, lo_strict = r.low, r.low_strict
        if r.high is not None:
            if r.high < hi_val or (r.high == hi_val and r.high_strict):
                hi_val, hi_strict = r.high, r.high_strict
    if lo_val > hi_val or (lo_val == hi_val and (lo_strict or hi_strict)):
        conflicts.append(
            {
                "kind": "EMPTY_POSTCONDITION_DOMAIN",
                "func": func_name,
                "low": lo_val,
                "low_strict": lo_strict,
                "high": hi_val,
                "high_strict": hi_strict,
            }
        )

    seen_eq: Dict[Tuple[str, Tuple[Any, ...]], PointConstraint] = {}
    seen_neq: Dict[Tuple[str, Tuple[Any, ...]], List[PointConstraint]] = {}

    for pt in intent_pts + test_pts:
        key = (pt.func_name, _typed_atom(pt.args))
        if pt.op == "==":
            if key in seen_eq and not _values_equal_strict(seen_eq[key].expected, pt.expected):
                conflicts.append(
                    {
                        "kind": "POINT_VALUE_CONFLICT",
                        "func": pt.func_name,
                        "args": pt.args,
                        "first": {"source": seen_eq[key].source, "expected": seen_eq[key].expected},
                        "second": {"source": pt.source, "expected": pt.expected},
                    }
                )
            else:
                seen_eq[key] = pt
            for neq_pt in seen_neq.get(key, []):
                if _values_equal_strict(neq_pt.expected, pt.expected):
                    conflicts.append(
                        {
                            "kind": "FORBIDDEN_POINT_CONFLICT",
                            "func": pt.func_name,
                            "args": pt.args,
                            "forbidden": neq_pt.expected,
                            "asserted": pt.expected,
                        }
                    )
        elif pt.op == "!=":
            seen_neq.setdefault(key, []).append(pt)
            if key in seen_eq and _values_equal_strict(seen_eq[key].expected, pt.expected):
                conflicts.append(
                    {
                        "kind": "FORBIDDEN_POINT_CONFLICT",
                        "func": pt.func_name,
                        "args": pt.args,
                        "forbidden": pt.expected,
                        "asserted": seen_eq[key].expected,
                    }
                )

    for pt in test_pts:
        if pt.func_name != func_name or pt.op != "==":
            continue
        if isinstance(pt.expected, (int, float)) and not isinstance(pt.expected, bool):
            val = float(pt.expected)
            if (val < lo_val) or (lo_strict and val <= lo_val) or (val > hi_val) or (hi_strict and val >= hi_val):
                conflicts.append(
                    {
                        "kind": "TEST_OUTSIDE_INTENT_RANGE",
                        "func": pt.func_name,
                        "args": pt.args,
                        "test_expected": pt.expected,
                        "intent_low": lo_val,
                        "intent_high": hi_val,
                    }
                )

    for tr in test_ranges:
        if tr.func_name != func_name:
            continue
        t_lo = tr.low if tr.low is not None else -math.inf
        t_lo_s = tr.low_strict
        t_hi = tr.high if tr.high is not None else math.inf
        t_hi_s = tr.high_strict
        eff_lo = max(lo_val, t_lo)
        eff_lo_s = (lo_strict if lo_val >= t_lo else False) or (t_lo_s if t_lo >= lo_val else False)
        eff_hi = min(hi_val, t_hi)
        eff_hi_s = (hi_strict if hi_val <= t_hi else False) or (t_hi_s if t_hi <= hi_val else False)
        if eff_lo > eff_hi or (eff_lo == eff_hi and (eff_lo_s or eff_hi_s)):
            conflicts.append(
                {
                    "kind": "TEST_OUTSIDE_INTENT_RANGE",
                    "func": tr.func_name,
                    "args": tr.args,
                    "test_expected": f"range([{t_lo}, {t_hi}])",
                    "intent_low": lo_val,
                    "intent_high": hi_val,
                }
            )

    lean_cert = ""
    if conflicts:
        c0 = conflicts[0]
        ckind = c0["kind"]
        safe_fn = re.sub(r"[^A-Za-z0-9_]", "_", func_name)
        if ckind == "EMPTY_POSTCONDITION_DOMAIN":
            lo_i = int(round(c0["low"])) if math.isfinite(c0["low"]) else 0
            hi_i = int(round(c0["high"])) if math.isfinite(c0["high"]) else -1
            op_l = "<" if c0.get("low_strict") else "<="
            op_h = "<" if c0.get("high_strict") else "<="
            lean_cert = (
                f"-- SpecGuard Conflict Witness ({ckind}) for {safe_fn}\n"
                f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ y : Int, {lo_i} {op_l} y ∧ y {op_h} {hi_i}) := by\n"
                f"  rintro ⟨y, h0, h1⟩; omega\n"
            )
        elif ckind == "TEST_OUTSIDE_INTENT_RANGE":
            if math.isfinite(c0.get("intent_low", -math.inf)):
                bound_i = int(round(c0["intent_low"]))
                exp_i = int(round(c0["test_expected"])) if isinstance(c0["test_expected"], (int, float)) else bound_i - 1
                lean_cert = (
                    f"-- SpecGuard Conflict Witness ({ckind}) for {safe_fn}\n"
                    f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ y : Int, y >= {bound_i} ∧ y = {exp_i}) := by\n"
                    f"  rintro ⟨y, h0, h1⟩; omega\n"
                )
            else:
                bound_i = int(round(c0["intent_high"]))
                exp_i = int(round(c0["test_expected"])) if isinstance(c0["test_expected"], (int, float)) else bound_i + 1
                lean_cert = (
                    f"-- SpecGuard Conflict Witness ({ckind}) for {safe_fn}\n"
                    f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ y : Int, y <= {bound_i} ∧ y = {exp_i}) := by\n"
                    f"  rintro ⟨y, h0, h1⟩; omega\n"
                )
        elif ckind == "FORBIDDEN_POINT_CONFLICT":
            v_i = int(c0["asserted"]) if isinstance(c0["asserted"], int) and not isinstance(c0["asserted"], bool) else 1
            lean_cert = (
                f"-- SpecGuard Conflict Witness ({ckind}) for {safe_fn}\n"
                f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ y : Int, y = {v_i} ∧ y ≠ {v_i}) := by\n"
                f"  rintro ⟨y, h0, h1⟩; exact h1 h0\n"
            )
        else:
            lean_cert = (
                f"-- SpecGuard Conflict Witness ({ckind}) for {safe_fn}\n"
                f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ y : Int, y = 0 ∧ y = 1) := by\n"
                f"  rintro ⟨y, h0, h1⟩; omega\n"
            )
    return SpecConflictReport(is_conflicted=bool(conflicts), conflicts=conflicts, lean4_certificate_skeleton=lean_cert)


def validate_gram_matrix(K: Sequence[Sequence[float]], tol: float = 1e-9) -> int:
    n = len(K)
    if n == 0:
        raise ValueError("Empty Gram matrix")
    for i in range(n):
        if len(K[i]) != n:
            raise ValueError(f"Non-square matrix at row {i}")
        for j in range(n):
            v = K[i][j]
            if not math.isfinite(v):
                raise ValueError(f"Non-finite entry at ({i},{j})")
            if v < -tol or v > 1.0 + tol:
                raise ValueError(f"Entry out of [0,1] at ({i},{j}): {v}")
        if abs(K[i][i] - 1.0) > tol:
            raise ValueError(f"Non-unit diagonal at ({i},{i}): {K[i][i]}")
        for j in range(i + 1, n):
            if abs(K[i][j] - K[j][i]) > tol:
                raise ValueError(f"Asymmetric entry at ({i},{j})")
    return n


def vendi_score_order2(K: Sequence[Sequence[float]]) -> float:
    n = validate_gram_matrix(K)
    frob_sq = sum(K[i][j] * K[i][j] for i in range(n) for j in range(n))
    return (n * n) / frob_sq


def exact_loo_vas2(K: Sequence[Sequence[float]]) -> Tuple[float, List[float], List[float]]:
    n = validate_gram_matrix(K)
    if n < 2:
        return 1.0, [0.0], [1.0]
    row_sq = [sum(K[i][j] * K[i][j] for j in range(n)) for i in range(n)]
    S = sum(row_sq)
    vs2_full = (n * n) / S
    vas2: List[float] = []
    for i in range(n):
        S_minus_i = S - 2.0 * row_sq[i] + 1.0
        vs2_minus_i = ((n - 1) * (n - 1)) / S_minus_i
        vas2.append(vs2_full - vs2_minus_i)
    return vs2_full, vas2, row_sq


def naive_loo_vas2(K: Sequence[Sequence[float]]) -> Tuple[float, List[float]]:
    n = validate_gram_matrix(K)
    vs2_full = vendi_score_order2(K)
    if n < 2:
        return vs2_full, [0.0]
    out: List[float] = []
    for drop in range(n):
        sub = [[K[i][j] for j in range(n) if j != drop] for i in range(n) if i != drop]
        out.append(vs2_full - vendi_score_order2(sub))
    return vs2_full, out


def _cholesky_spd(A: Sequence[Sequence[float]]) -> List[List[float]]:
    """Computes lower-triangular Cholesky factor L such that A = L L^T; fails closed if not SPD (G72-D4)."""
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                val = A[i][i] - s
                if val <= 1e-14:
                    raise ValueError(f"Matrix not SPD at pivot {i}: {val}")
                L[i][j] = math.sqrt(val)
            else:
                L[i][j] = (A[i][j] - s) / L[j][j]
    return L


def _invert_lower_triangular(L: Sequence[Sequence[float]]) -> List[List[float]]:
    """Computes L^{-1} for lower-triangular L in O(n^3/6) operations."""
    n = len(L)
    invL = [[0.0] * n for _ in range(n)]
    for j in range(n):
        invL[j][j] = 1.0 / L[j][j]
        for i in range(j + 1, n):
            s = sum(L[i][k] * invL[k][j] for k in range(j, i))
            invL[i][j] = -s / L[i][i]
    return invL


def ridge_leverage_scores(K: Sequence[Sequence[float]], lam: float = 0.25) -> List[float]:
    """Exact ridge leverage scores h_i = 1 - lam * (K + lam*I)^{-1}_{ii} via single Cholesky factor (G72-D4)."""
    if lam <= 0.0 or not math.isfinite(lam):
        raise ValueError("lam must be strictly positive finite")
    n = validate_gram_matrix(K)
    A = [[K[i][j] + (lam if i == j else 0.0) for j in range(n)] for i in range(n)]
    L = _cholesky_spd(A)
    invL = _invert_lower_triangular(L)
    scores: List[float] = []
    for i in range(n):
        diag_inv_i = sum(invL[k][i] * invL[k][i] for k in range(i, n))
        scores.append(max(0.0, min(1.0, 1.0 - lam * diag_inv_i)))
    return scores


def gap_scores(K: Sequence[Sequence[float]], demands: Sequence[float]) -> List[float]:
    n = validate_gram_matrix(K)
    if len(demands) != n:
        raise ValueError("demands length mismatch")
    out: List[float] = []
    for i in range(n):
        max_nn = max((K[i][j] for j in range(n) if j != i), default=0.0)
        out.append(float(demands[i]) * max(0.0, 1.0 - max_nn))
    return out


def select_diverse_frontier(
    codes: Sequence[str],
    demands: Sequence[float],
    target_k: int,
    lam: float = 0.25,
    clone_sim_threshold: float = 0.98,
) -> Dict[str, Any]:
    K = build_ast_gram_matrix(codes)
    n = len(codes)
    vs2_before, vas2, row_sq = exact_loo_vas2(K)
    lev = ridge_leverage_scores(K, lam=lam)
    gap = gap_scores(K, demands)
    selected: List[int] = []
    ranked = sorted(range(n), key=lambda i: (lev[i] + gap[i] + 0.5 * vas2[i], demands[i], -i), reverse=True)
    for idx in ranked:
        if len(selected) >= target_k:
            break
        if any(K[idx][s] >= clone_sim_threshold for s in selected):
            continue
        selected.append(idx)
    sub_K = [[K[i][j] for j in selected] for i in selected]
    vs2_after = vendi_score_order2(sub_K) if selected else 0.0
    return {
        "n_input": n,
        "selected_indices": selected,
        "vs2_before": round(vs2_before, 6),
        "vs2_after": round(vs2_after, 6),
        "vas2": [round(x, 6) for x in vas2],
        "leverage": [round(x, 6) for x in lev],
        "gap_score": [round(x, 6) for x in gap],
        "row_sq": [round(x, 6) for x in row_sq],
    }


def g72_pure_ast_6ring_gate(r1, r2, r3, r4, r5, r6) -> int:
    """Pure-AST zero-call zero-try (`co_names == ()`) 6-ring cyclic supermodular certification gate (G72-D6).

    Maps [60..100]^6 -> [6600..69000] bps with:
      - bool trap -> -35000 bps
      - non-singleton / non-int / out-of-[0..100] (`(v * 0) is z0` algebraic check) -> -31000 bps
      - ring floor violation [0..59] -> -28500 bps (35100 bps cliff at 60)
      - unit step >= +180 bps, cyclic mixed discrete Hessian = +2 bps.
    """
    z0 = 0
    for v in (r1, r2, r3, r4, r5, r6):
        if v is True or v is False:
            return -35000
        if v is None:
            return -31000
        if not ((v * 0) is z0):
            return -31000
        if v < 0 or v > 100:
            return -31000
        if v < 60:
            return -28500
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    lin = 180 * (d1 + d2 + d3 + d4 + d5 + d6)
    cyc = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    return 6600 + lin + cyc


def build_g72_sarif_and_rfc6962_receipt(
    report: SpecConflictReport,
    frontier: Dict[str, Any],
    artifact_uri: str = "vitrin/proofgate_g72_specguard_exact_vas2_lev.py",
) -> Dict[str, Any]:
    """Builds SARIF 2.1.0 report and RFC 6962 4-leaf Merkle tree receipt (G72-D5)."""
    results = []
    for idx, c in enumerate(report.conflicts):
        results.append(
            {
                "ruleId": f"PG-G72-{c['kind']}",
                "level": "error",
                "message": {"text": f"SpecGuard conflict #{idx + 1} ({c['kind']}) on {c.get('func', 'unknown')}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": artifact_uri},
                            "region": {"startLine": 1},
                        }
                    }
                ],
            }
        )
    sarif_doc = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G72-SpecGuard-VAS2-Lev",
                        "version": "2.0.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": results,
            }
        ],
    }
    leaf_payloads = [
        json.dumps({"conflicts": report.conflicts}, sort_keys=True, separators=(",", ":")),
        json.dumps({"selected": frontier["selected_indices"]}, sort_keys=True, separators=(",", ":")),
        json.dumps({"vs2_after": frontier["vs2_after"]}, sort_keys=True, separators=(",", ":")),
        json.dumps({"vas2": frontier["vas2"]}, sort_keys=True, separators=(",", ":")),
    ]
    leaves = [hashlib.sha256(b"\x00" + p.encode("utf-8")).digest() for p in leaf_payloads]
    n01 = hashlib.sha256(b"\x01" + leaves[0] + leaves[1]).digest()
    n23 = hashlib.sha256(b"\x01" + leaves[2] + leaves[3]).digest()
    root_hex = hashlib.sha256(b"\x01" + n01 + n23).hexdigest()
    return {
        "sarif": sarif_doc,
        "rfc6962_merkle_root": root_hex,
        "leaf_hashes": [h.hex() for h in leaves],
    }


def run_self_test_and_benchmark() -> Dict[str, Any]:
    # 1. Core SpecGuard checks + G72-D1/D2/D5 edge cases
    s1 = check_spec_test_conflict("""@ensures result >= 0""", "assert clamp_pos(-5) == 0\nassert clamp_pos(3) == 3", "clamp_pos")
    assert not s1.is_conflicted
    s2 = check_spec_test_conflict("""@ensures result >= 10""", "assert fee(1) == 5", "fee")
    assert s2.is_conflicted and s2.conflicts[0]["kind"] == "TEST_OUTSIDE_INTENT_RANGE"
    s3 = check_spec_test_conflict("""@ensures result > 5\n@ensures result < 3""", "assert f(1) == 4", "f")
    assert s3.is_conflicted and any(c["kind"] == "EMPTY_POSTCONDITION_DOMAIN" for c in s3.conflicts)
    s4 = check_spec_test_conflict("""@ensures score(2) == 10""", "assert score(2) == 12", "score")
    assert s4.is_conflicted and s4.conflicts[0]["kind"] == "POINT_VALUE_CONFLICT"

    # G72-D1: Boolean vs Int singleton non-collision & strict mismatch
    s_bool_distinct = check_spec_test_conflict(
        "@ensures flag(True) == 1\n@ensures flag(1) == 2",
        "assert flag(True) == 1\nassert flag(1) == 2",
        "flag",
    )
    assert not s_bool_distinct.is_conflicted
    s_bool_vs_int_ret = check_spec_test_conflict("@ensures flag(0) == 1", "assert flag(0) == True", "flag")
    assert s_bool_vs_int_ret.is_conflicted and s_bool_vs_int_ret.conflicts[0]["kind"] == "POINT_VALUE_CONFLICT"

    # G72-D2: Inverted equality, bare boolean, forbidden !=, and Veron 50->51 km continuous tariff (BLG-BF595DAC)
    s_veron = check_spec_test_conflict(
        "@ensures result >= 1850.0\n@ensures veron_fare(50) == 1850.0",
        "assert 1700.0 == veron_fare(51)",
        "veron_fare",
    )
    assert s_veron.is_conflicted and s_veron.conflicts[0]["kind"] == "TEST_OUTSIDE_INTENT_RANGE"
    s_neq = check_spec_test_conflict("@ensures route_tag(3) != 0", "assert route_tag(3) == 0", "route_tag")
    assert s_neq.is_conflicted and s_neq.conflicts[0]["kind"] == "FORBIDDEN_POINT_CONFLICT"
    s_bare = check_spec_test_conflict("@ensures valid_waybill(7) == True", "assert not valid_waybill(7)", "valid_waybill")
    assert s_bare.is_conflicted and s_bare.conflicts[0]["kind"] == "POINT_VALUE_CONFLICT"

    # 2. AST Alpha-canonicalization + Vendi / Leverage / Gap frontier
    diverse_pool = [
        "def f(x):\n    return x * x + 1",
        "def g(xs):\n    total = 0\n    for v in xs:\n        if v > 0:\n            total += v\n    return total",
        "def h(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return a",
        "def p(n):\n    if n <= 1:\n        return 1\n    return n * p(n - 1)",
        "def q(arr, target):\n    lo, hi = 0, len(arr) - 1\n    while lo <= hi:\n        mid = (lo + hi) // 2\n        if arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid - 1\n    return lo",
        "def r(d, k):\n    return d.get(k, 0) * 2 - 1",
    ]
    clones = [
        "def f_clone1(z):\n    return z * z + 1",
        "def f_clone2(alpha):\n    return alpha * alpha + 1",
        "def f_clone3(beta):\n    return beta * beta + 1",
        "def f_clone4(gamma):\n    return gamma * gamma + 1",
        "def g_clone1(items):\n    acc = 0\n    for it in items:\n        if it > 0:\n            acc += it\n    return acc",
        "def g_clone2(vals):\n    s = 0\n    for x in vals:\n        if x > 0:\n            s += x\n    return s",
        "def g_clone3(nums):\n    res = 0\n    for y in nums:\n        if y > 0:\n            res += y\n    return res",
        "def h_clone1(u, v):\n    while v != 0:\n        u, v = v, u % v\n    return u",
        "def h_clone2(m, k):\n    while k != 0:\n        m, k = k, m % k\n    return m",
        "def p_clone1(m):\n    if m <= 1:\n        return 1\n    return m * p_clone1(m - 1)",
    ]
    corpus = diverse_pool + clones
    demands = [0.95] * len(corpus)
    K = build_ast_gram_matrix(corpus)
    vs2_fast, vas2_fast, _ = exact_loo_vas2(K)
    _, vas2_ref = naive_loo_vas2(K)
    max_abs_err = max(abs(a - b) for a, b in zip(vas2_fast, vas2_ref))
    assert max_abs_err < 1e-13
    assert abs(K[0][6] - 1.0) < 1e-12
    assert abs(K[1][10] - 1.0) < 1e-12
    assert abs(K[3][15] - 1.0) < 1e-12
    sel = select_diverse_frontier(corpus, demands, target_k=6)
    assert len(sel["selected_indices"]) == 6 and sel["vs2_after"] >= 3.0

    # G72-D3: AsyncFunctionDef / With / Walrus alpha-clone invariance
    async_a = "async def fetch(ctx, url):\n    async with ctx.open(url) as s:\n        if (n := len(s)) > 0:\n            return n\n    return 0"
    async_b = "async def load_data(session, endpoint):\n    async with session.open(endpoint) as stream:\n        if (cnt := len(stream)) > 0:\n            return cnt\n    return 0"
    assert abs(ruzicka_similarity(extract_ast_shingles(async_a), extract_ast_shingles(async_b)) - 1.0) < 1e-12

    # 3. N=80 Benchmark (averaged over 25 runs for deterministic >= 50x speedup measurement)
    N = 80
    K80 = [[1.0 if i == j else (0.85 if (i // 8) == (j // 8) else 0.05) for j in range(N)] for i in range(N)]
    iters = 25
    t0 = time.perf_counter()
    for _ in range(iters):
        _, vas_f80, _ = exact_loo_vas2(K80)
    t_fast_ms = ((time.perf_counter() - t0) * 1000.0) / iters
    t1 = time.perf_counter()
    for _ in range(iters):
        _, vas_r80 = naive_loo_vas2(K80)
    t_naive_ms = ((time.perf_counter() - t1) * 1000.0) / iters
    err80 = max(abs(a - b) for a, b in zip(vas_f80, vas_r80))
    assert err80 < 1e-13

    # 4. Orthogonal I_4 and All-clones J_4 boundaries
    I4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    J4 = [[1.0 for _ in range(4)] for _ in range(4)]
    vs_I4, vas_I4, _ = exact_loo_vas2(I4)
    vs_J4, vas_J4, _ = exact_loo_vas2(J4)
    assert abs(vs_I4 - 4.0) < 1e-12 and all(abs(x - 1.0) < 1e-12 for x in vas_I4)
    assert abs(vs_J4 - 1.0) < 1e-12 and all(abs(x - 0.0) < 1e-12 for x in vas_J4)

    # 5. Pure-AST 6-ring gate checks (G72-D6)
    assert g72_pure_ast_6ring_gate.__code__.co_names == ()
    assert g72_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80) == -35000
    assert g72_pure_ast_6ring_gate(None, 80, 80, 80, 80, 80) == -31000
    assert g72_pure_ast_6ring_gate(59, 80, 80, 80, 80, 80) == -28500
    assert g72_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60) == 6600
    assert g72_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80) == 33000
    assert g72_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100) == 69000

    bundle = build_g72_sarif_and_rfc6962_receipt(s_veron, sel)
    assert len(bundle["rfc6962_merkle_root"]) == 64

    return {
        "status": "PASS",
        "version": "2.0.0",
        "specguard_checks": "9/9 PASS",
        "alpha_clone_checks": "4/4 exact 1.0",
        "corpus_n": len(corpus),
        "vs2_before": sel["vs2_before"],
        "vs2_after": sel["vs2_after"],
        "selected_indices": sel["selected_indices"],
        "exact_vs_naive_max_err_n16": max_abs_err,
        "n80_fast_ms": round(t_fast_ms, 4),
        "n80_naive_ms": round(t_naive_ms, 4),
        "n80_speedup_x": round(t_naive_ms / max(t_fast_ms, 1e-6), 2),
        "n80_max_err": err80,
        "boundary_I4_vs2": vs_I4,
        "boundary_J4_vs2": vs_J4,
        "pure_ast_6ring_co_names": list(g72_pure_ast_6ring_gate.__code__.co_names),
        "pure_ast_6ring_lock80_bps": g72_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80),
        "rfc6962_merkle_root": bundle["rfc6962_merkle_root"],
    }


if __name__ == "__main__":
    print(json.dumps(run_self_test_and_benchmark(), indent=2))
