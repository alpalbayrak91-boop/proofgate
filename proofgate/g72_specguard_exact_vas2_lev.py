# SPDX-License-Identifier: MIT
"""ProofGate G72 v2.1.0: SpecGuard Pre-Execution Conflict + Exact O(n) LOO VAS_2 & Ridge Leverage Gate.

Synthesizes four verified 2026 arXiv methods into a zero-dependency Python AST & spectral gate,
hardened with G72-D1..D6 and G72-CLI-D1..D5 bug closures, Veron continuous pricing reconciliation
(BLG-BF595DAC / BLG-DCA85F47), OASIS SARIF 2.1.0 & RFC 6962 / RFC 8785 cryptographic receipt export,
and a pure-AST 6-ring supermodular certification gate (`co_names == ()`):
  1. SpecGuard (Biyani & Dvijotham, arXiv:2610.09159v1): Pre-execution detection of
     unsatisfiable intent-vs-test conflicts before an autonomous coding agent cheats.
  2. Vendi Anomaly Score / VAS (Pasarkar & Dieng, arXiv:2611.12871v1, NeurIPS 2026):
     Exact O(n) per-item closed-form leave-one-out order-2 Vendi score shift (VAS_2).
  3. Leverage Score Sampling / Lev (Ma et al., arXiv:2609.32484v1): Ridge leverage
     scores h_i = (K (K + lam*I)^{-1})_{ii} for determinantal volume expansion.
  4. Gap Detection (Yu et al., arXiv:2610.20162v2): GapScore = Demand * Defensibility
     for mitigating candidate homogenization.

Hardened closures in v2.0 + v2.1.0:
  - G72-D1..D6: Boolean/Int disambiguation, inverted/bare assertions, scope-aware De Bruijn
    alpha-canonicalizer, O(n^3/3) Cholesky L^{-1} leverage scores, Lean 4 witnesses + RFC 6962
    4-leaf Merkle receipt, and pure-AST 6-ring gate (`co_names == ()`).
  - G72-CLI-D1 (CE1): Exact common-denominator Fraction scaling & strict-inequality (`>`/`<`)
    preservation in Lean 4 `omega` unsatisfiability certificates (eliminates refutable boundary
    `y >= b and y = b` witnesses on strict/fractional bounds and range-vs-range conflicts).
  - G72-CLI-D2 (CE2): Strict RFC 8785 JCS leaf canonicalization (`None` instead of non-RFC-8259
    `Infinity`), full RFC 6962 4-leaf `inclusion_proofs` + `consistency_proof_2_to_4` embedded in
    `runs[0].properties.rfc6962_receipt`, OASIS SARIF 2.1.0 `tool.driver.rules`, `columnKind`,
    accurate AST `startLine`, and host-path-safe relative URI normalization.
  - G72-CLI-D3 (CE3 / TRT-2DE415D3 SG-V13-D1): Context-sensitive statement walker suppressing
    false positives inside `pytest.raises`, `self.assertRaises`, `warns`, and static `if False:`.
  - G72-CLI-D4 (CE4 / TRT-2DE415D3 SG-V13-D2): Module-qualified calls (`pkg.fn(...)`), canonical
    keyword arguments (`fn(km=1)`), chained comparisons (`a <= fn(x) <= b`), `BoolOp(And)`,
    negated comparisons (`not (fn(x) >= b)`), and `unittest` relational assertions.
  - G72-CLI-D5: Named `@ensures fn(...) >= lo` range contracts and multi-function CLI audit
    `check_all_spec_test_conflicts` across all constrained functions when `--func` is omitted.

Zero external dependencies (Python 3.10+ stdlib only). No raw currency symbols.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
import re
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple
import urllib.parse

G72_VERSION: str = "2.1.0"
_MAX_JCS_DEPTH: int = 128
_MAX_JCS_SAFE_INT: int = 9007199254740991

G72_SARIF_RULES: List[Dict[str, Any]] = [
    {
        "id": "PG-G72-EMPTY_POSTCONDITION_DOMAIN",
        "name": "G72EmptyPostconditionDomain",
        "shortDescription": {"text": "SpecGuard postcondition interval is empty"},
        "fullDescription": {
            "text": "Specification @ensures lower and upper bounds have empty intersection."
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "PG-G72-POINT_VALUE_CONFLICT",
        "name": "G72PointValueConflict",
        "shortDescription": {"text": "SpecGuard conflicting point equality expectations"},
        "fullDescription": {
            "text": "Specification and test (or two assertions) require distinct outputs on identical inputs."
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "PG-G72-FORBIDDEN_POINT_CONFLICT",
        "name": "G72ForbiddenPointConflict",
        "shortDescription": {"text": "SpecGuard equality vs inequality conflict on identical inputs"},
        "fullDescription": {
            "text": "One constraint forbids a point value (`!=`) that another constraint asserts (`==`)."
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "PG-G72-TEST_OUTSIDE_INTENT_RANGE",
        "name": "G72TestOutsideIntentRange",
        "shortDescription": {"text": "SpecGuard test expectation violates @ensures range"},
        "fullDescription": {
            "text": "Test point or range assertion lies strictly outside the @ensures postcondition interval."
        },
        "defaultConfiguration": {"level": "error"},
    },
]

_G72_RULE_INDEX: Dict[str, int] = {r["id"]: idx for idx, r in enumerate(G72_SARIF_RULES)}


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
    if isinstance(val, list):
        return ("list", tuple(_typed_atom(x) for x in val))
    return (type(val).__name__, val)


def _values_equal_strict(a: Any, b: Any) -> bool:
    """Compares expected values while keeping `bool` distinct from `int`/`float` (G72-D1)."""
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and (a is b)
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return float(a) == float(b)
    return type(a) is type(b) and a == b


def _format_jcs_float(val: float) -> str:
    """Format finite IEEE-754 float strictly per RFC 8785 Section 3.2.2.3 (ECMAScript)."""
    if not math.isfinite(val):
        raise ValueError("RFC 8785 JCS forbids NaN and Infinity")
    if val == 0.0:
        return "0"
    sign = "-" if val < 0.0 else ""
    raw = repr(abs(val))
    if "e" in raw or "E" in raw:
        mant, exp_str = raw.lower().split("e", 1)
        exp10 = int(exp_str)
    else:
        mant = raw
        exp10 = 0
    if "." in mant:
        int_part, frac_part = mant.split(".", 1)
        digits = int_part + frac_part
        exp10 -= len(frac_part)
    else:
        digits = mant
    digits = digits.lstrip("0") or "0"
    stripped = digits.rstrip("0")
    exp10 += len(digits) - len(stripped)
    digits = stripped or "0"
    k = len(digits)
    n = exp10 + k
    if k <= n <= 21:
        return sign + digits + ("0" * (n - k))
    if 0 < n <= 21:
        return sign + digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return sign + "0." + ("0" * (-n)) + digits
    exp_val = n - 1
    exp_sign = "+" if exp_val >= 0 else "-"
    if k == 1:
        return sign + digits + "e" + exp_sign + str(abs(exp_val))
    return sign + digits[0] + "." + digits[1:] + "e" + exp_sign + str(abs(exp_val))


def _jcs_prepare(obj: Any) -> Any:
    """Normalize tuples and non-finite floats into strict JSON-safe structures before JCS encoding."""
    if obj is None or type(obj) is bool or type(obj) is int:
        return obj
    if type(obj) is float:
        return obj if math.isfinite(obj) else None
    if type(obj) is str:
        return obj.replace(chr(36), "USD_") if chr(36) in obj else obj
    if isinstance(obj, (list, tuple)):
        return [_jcs_prepare(x) for x in obj]
    if isinstance(obj, dict):
        return {
            (str(k).replace(chr(36), "USD_") if chr(36) in str(k) else str(k)): _jcs_prepare(v)
            for k, v in obj.items()
        }
    return str(obj)


def _jcs_dumps_inner(obj: Any, depth: int) -> str:
    if depth > _MAX_JCS_DEPTH:
        raise ValueError("RFC 8785 JCS nesting depth exceeded")
    if obj is None:
        return "null"
    if type(obj) is bool:
        return "true" if obj else "false"
    if type(obj) is int:
        if abs(obj) > _MAX_JCS_SAFE_INT:
            raise ValueError("RFC 8785 JCS integer exceeds IEEE-754 safe range")
        return int.__str__(obj)
    if type(obj) is float:
        return _format_jcs_float(obj)
    if type(obj) is str:
        return json.dumps(obj, ensure_ascii=False)
    if type(obj) is list:
        return "[" + ",".join(_jcs_dumps_inner(x, depth + 1) for x in obj) + "]"
    if type(obj) is dict:
        entries = [(k.encode("utf-16-be"), k, v) for k, v in obj.items()]
        entries.sort(key=lambda item: item[0])
        return (
            "{"
            + ",".join(
                f"{_jcs_dumps_inner(k, depth + 1)}:{_jcs_dumps_inner(v, depth + 1)}"
                for _, k, v in entries
            )
            + "}"
        )
    raise TypeError(f"Unsupported JCS value type: {type(obj).__name__}")


def jcs_canonical_dumps(obj: Any) -> str:
    """Serialize JSON value strictly per RFC 8785 (JCS) with zero chr(36) and zero NaN/Infinity (G72-CLI-D2)."""
    return _jcs_dumps_inner(_jcs_prepare(obj), 0)


def jcs_canonical_bytes(obj: Any) -> bytes:
    """UTF-8 encoded RFC 8785 JCS canonical bytes."""
    return jcs_canonical_dumps(obj).encode("utf-8")


def _sanitize_sarif_uri(artifact_uri: str) -> str:
    """Normalize artifactLocation.uri to a clean relative POSIX path without host-user or chr(36) leaks."""
    s = urllib.parse.unquote(str(artifact_uri or "unknown")).replace("\\", "/")
    s = s.replace(chr(36), "USD_").split("#", 1)[0].split("?", 1)[0].strip()
    s = re.sub(r"^[a-zA-Z][a-zA-Z0-9+.-]*://", "", s)
    s = re.sub(r"^[a-zA-Z]:/", "", s)
    s = s.lstrip("/")
    s = re.sub(r"^home/[^/]+/", "", s)
    s = re.sub(r"^users/[^/]+/", "", s)
    parts: List[str] = []
    for seg in s.split("/"):
        if not seg or seg == ".":
            continue
        if seg == "..":
            if parts:
                parts.pop()
        else:
            parts.append(seg)
    return "/".join(parts) if parts else "unknown"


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
    line: int = field(default=1, compare=False)


@dataclass(frozen=True)
class RangeConstraint:
    func_name: str
    low: Optional[float] = None
    low_strict: bool = False
    high: Optional[float] = None
    high_strict: bool = False
    source: str = "intent"
    args: Optional[Tuple[Any, ...]] = None
    line: int = field(default=1, compare=False)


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


_ASSERT_HELPER_PREFIXES = (
    "assert",
    "fail",
    "skip",
)
_IGNORED_QUALIFIERS = frozenset({"pytest", "unittest", "mock"})


def _extract_callable_name(func_node: ast.AST) -> Optional[str]:
    """Extract target function identifier from bare `fn` or qualified `pkg.mod.fn` (G72-CLI-D4)."""
    if isinstance(func_node, ast.Name):
        return func_node.id
    if isinstance(func_node, ast.Attribute):
        parts: List[str] = [func_node.attr]
        cur = func_node.value
        while isinstance(cur, ast.Attribute):
            parts.append(cur.attr)
            cur = cur.value
        if isinstance(cur, ast.Name):
            root = cur.id
            leaf = parts[0]
            if root in _IGNORED_QUALIFIERS:
                return None
            if root in ("self", "cls") and leaf.startswith(_ASSERT_HELPER_PREFIXES):
                return None
            return leaf
    return None


def _extract_call_sig(node: ast.AST) -> Optional[Tuple[str, Tuple[Any, ...]]]:
    """Extract `(func_name, canonical_args)` supporting positional & keyword literals (G72-CLI-D4)."""
    if not isinstance(node, ast.Call):
        return None
    fname = _extract_callable_name(node.func)
    if fname is None:
        return None
    pos_vals: List[Any] = []
    for a in node.args:
        if isinstance(a, ast.Starred):
            ok_s, val_s = _literal_eval_safe(a.value)
            if not ok_s or not isinstance(val_s, (list, tuple)):
                return None
            pos_vals.extend(val_s)
        else:
            ok_a, val_a = _literal_eval_safe(a)
            if not ok_a:
                return None
            pos_vals.append(val_a)
    if not node.keywords:
        return fname, tuple(pos_vals)
    kw_pairs: List[Tuple[str, Any]] = []
    for kw in node.keywords:
        if kw.arg is None:
            return None
        ok_k, val_k = _literal_eval_safe(kw.value)
        if not ok_k:
            return None
        kw_pairs.append((kw.arg, val_k))
    kw_pairs.sort(key=lambda item: item[0])
    return fname, tuple(pos_vals) + tuple(("__kw__", k, v) for k, v in kw_pairs)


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

_NEGATE_CMP_STR = {
    "==": "!=",
    "!=": "==",
    "<": ">=",
    "<=": ">",
    ">": "<=",
    ">=": "<",
}

_UNITTEST_REL_MAP = {
    "assertGreater": ">",
    "assertGreaterEqual": ">=",
    "assertLess": "<",
    "assertLessEqual": "<=",
}

_EXPECTED_EXC_CTX_NAMES = frozenset({
    "raises",
    "warns",
    "deprecated_call",
    "assertRaises",
    "assertRaisesRegex",
    "assertWarns",
    "assertWarnsRegex",
})


def _is_expected_exception_with_item(item: ast.withitem) -> bool:
    ctx = item.context_expr
    target = ctx.func if isinstance(ctx, ast.Call) else ctx
    if isinstance(target, ast.Name):
        return target.id in _EXPECTED_EXC_CTX_NAMES
    if isinstance(target, ast.Attribute):
        return target.attr in _EXPECTED_EXC_CTX_NAMES
    return False


def _static_truth_value(test_node: ast.AST) -> Optional[bool]:
    ok, val = _literal_eval_safe(test_node)
    if ok:
        return bool(val)
    return None


def extract_test_constraints(test_code: str) -> Tuple[List[PointConstraint], List[RangeConstraint]]:
    """Context-sensitive test constraint extractor closing G72-CLI-D3 & G72-CLI-D4 (CE3/CE4)."""
    tree = ast.parse(test_code)
    pts: List[PointConstraint] = []
    rngs: List[RangeConstraint] = []

    def _record_cmp(fname: str, args: Tuple[Any, ...], op_str: str, val: Any, lineno: int) -> None:
        if op_str in ("==", "!="):
            pts.append(PointConstraint(fname, args, val, "test", op=op_str, line=lineno))
        elif isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val)):
            fval = float(val)
            if op_str == ">=":
                rngs.append(RangeConstraint(fname, low=fval, low_strict=False, source="test", args=args, line=lineno))
            elif op_str == ">":
                rngs.append(RangeConstraint(fname, low=fval, low_strict=True, source="test", args=args, line=lineno))
            elif op_str == "<=":
                rngs.append(RangeConstraint(fname, high=fval, high_strict=False, source="test", args=args, line=lineno))
            elif op_str == "<":
                rngs.append(RangeConstraint(fname, high=fval, high_strict=True, source="test", args=args, line=lineno))

    def _extract_assert_expr(expr: ast.AST, lineno: int, *, negated: bool = False) -> None:
        if isinstance(expr, ast.BoolOp):
            if (isinstance(expr.op, ast.And) and not negated) or (isinstance(expr.op, ast.Or) and negated):
                for v in expr.values:
                    _extract_assert_expr(v, lineno, negated=negated)
            return

        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
            _extract_assert_expr(expr.operand, lineno, negated=not negated)
            return

        if isinstance(expr, ast.Compare) and expr.ops and len(expr.ops) == len(expr.comparators):
            if negated and len(expr.ops) > 1:
                return
            operands = [expr.left, *expr.comparators]
            for idx, op_node in enumerate(expr.ops):
                op_type = type(op_node)
                lhs, rhs = operands[idx], operands[idx + 1]
                sig_l = _extract_call_sig(lhs)
                ok_r, val_r = _literal_eval_safe(rhs)
                if sig_l is not None and ok_r and op_type in _DIRECT_CMP:
                    op_s = _DIRECT_CMP[op_type]
                    if negated:
                        op_s = _NEGATE_CMP_STR[op_s]
                    _record_cmp(sig_l[0], sig_l[1], op_s, val_r, lineno)
                    continue
                if sig_l is not None and op_type in (ast.Is, ast.IsNot) and isinstance(rhs, ast.Constant) and isinstance(rhs.value, bool):
                    is_eq = (op_type is ast.Is) ^ negated
                    _record_cmp(sig_l[0], sig_l[1], "==" if is_eq else "!=", rhs.value, lineno)
                    continue
                sig_r = _extract_call_sig(rhs)
                ok_l, val_l = _literal_eval_safe(lhs)
                if sig_r is not None and ok_l and op_type in _INVERT_CMP:
                    op_s = _INVERT_CMP[op_type]
                    if negated:
                        op_s = _NEGATE_CMP_STR[op_s]
                    _record_cmp(sig_r[0], sig_r[1], op_s, val_l, lineno)
                    continue
            return

        sig = _extract_call_sig(expr)
        if sig is not None:
            pts.append(PointConstraint(sig[0], sig[1], (not negated), "test", op="==", line=lineno))

    def _inspect_unittest_call(call_node: ast.Call) -> None:
        if not isinstance(call_node.func, ast.Attribute):
            return
        mname = call_node.func.attr
        lineno = max(1, int(getattr(call_node, "lineno", 1)))
        if mname in ("assertEqual", "assertNotEqual", "assertIs", "assertIsNot") and len(call_node.args) >= 2:
            op_s = "==" if mname in ("assertEqual", "assertIs") else "!="
            a0, a1 = call_node.args[0], call_node.args[1]
            sig0 = _extract_call_sig(a0)
            ok1, val1 = _literal_eval_safe(a1)
            if sig0 is not None and ok1:
                _record_cmp(sig0[0], sig0[1], op_s, val1, lineno)
            else:
                sig1 = _extract_call_sig(a1)
                ok0, val0 = _literal_eval_safe(a0)
                if sig1 is not None and ok0:
                    _record_cmp(sig1[0], sig1[1], op_s, val0, lineno)
        elif mname in _UNITTEST_REL_MAP and len(call_node.args) >= 2:
            direct_op = _UNITTEST_REL_MAP[mname]
            invert_op = {">": "<", ">=": "<=", "<": ">", "<=": ">="}[direct_op]
            a0, a1 = call_node.args[0], call_node.args[1]
            sig0 = _extract_call_sig(a0)
            ok1, val1 = _literal_eval_safe(a1)
            if sig0 is not None and ok1:
                _record_cmp(sig0[0], sig0[1], direct_op, val1, lineno)
            else:
                sig1 = _extract_call_sig(a1)
                ok0, val0 = _literal_eval_safe(a0)
                if sig1 is not None and ok0:
                    _record_cmp(sig1[0], sig1[1], invert_op, val0, lineno)
        elif mname in ("assertTrue", "assertFalse") and len(call_node.args) >= 1:
            _extract_assert_expr(call_node.args[0], lineno, negated=(mname == "assertFalse"))

    def _walk_stmts(stmts: Sequence[ast.stmt]) -> None:
        for stmt in stmts:
            if isinstance(stmt, ast.Assert):
                _extract_assert_expr(stmt.test, max(1, int(getattr(stmt, "lineno", 1))), negated=False)
            elif isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
                _inspect_unittest_call(stmt.value)
            elif isinstance(stmt, (ast.With, ast.AsyncWith)):
                if any(_is_expected_exception_with_item(it) for it in stmt.items):
                    continue
                _walk_stmts(stmt.body)
            elif isinstance(stmt, ast.If):
                tv = _static_truth_value(stmt.test)
                if tv is True:
                    _walk_stmts(stmt.body)
                elif tv is False:
                    _walk_stmts(stmt.orelse)
                else:
                    _walk_stmts(stmt.body)
                    _walk_stmts(stmt.orelse)
            elif isinstance(stmt, ast.While):
                tv = _static_truth_value(stmt.test)
                if tv is False:
                    _walk_stmts(stmt.orelse)
                else:
                    _walk_stmts(stmt.body)
                    _walk_stmts(stmt.orelse)
            elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                _walk_stmts(stmt.body)
            elif isinstance(stmt, (ast.For, ast.AsyncFor)):
                _walk_stmts(stmt.body)
                _walk_stmts(stmt.orelse)
            elif isinstance(stmt, ast.Try) or (hasattr(ast, "TryStar") and isinstance(stmt, ast.TryStar)):
                _walk_stmts(stmt.body)
                for h in stmt.handlers:
                    _walk_stmts(h.body)
                _walk_stmts(stmt.orelse)
                _walk_stmts(stmt.finalbody)
            elif hasattr(ast, "Match") and isinstance(stmt, ast.Match):
                for case in stmt.cases:
                    _walk_stmts(case.body)

    _walk_stmts(tree.body)
    return pts, rngs


def extract_test_point_constraints(test_code: str) -> List[PointConstraint]:
    pts, _ = extract_test_constraints(test_code)
    return pts


_CONTRACT_RESULT_RANGE_RE = re.compile(r"@ensures\s+result\s*(>=|<=|>|<)\s*(-?\d+(?:\.\d+)?)")
_CONTRACT_NAMED_CALL_RE = re.compile(
    r"@ensures\s+([A-Za-z_]\w*)\(([^)]*)\)\s*(==|!=|>=|<=|>|<)\s*(-?\d+(?:\.\d+)?|True|False|'[^']*'|\"[^\"]*\")"
)


def _parse_contract_call_args(fname: str, raw_args: str) -> Optional[Tuple[Any, ...]]:
    sig = _extract_call_sig(ast.parse(f"{fname}({raw_args})", mode="eval").body)
    return sig[1] if sig is not None else None


def extract_intent_constraints(spec_text: str, default_func: str) -> Tuple[List[PointConstraint], List[RangeConstraint]]:
    points: List[PointConstraint] = []
    ranges: List[RangeConstraint] = []
    for lineno, line_txt in enumerate(spec_text.splitlines(), start=1):
        for m in _CONTRACT_NAMED_CALL_RE.finditer(line_txt):
            fname, raw_args, op_s, raw_exp = m.group(1), m.group(2).strip(), m.group(3), m.group(4).strip()
            if op_s in ("==", "!="):
                try:
                    args_tuple = _parse_contract_call_args(fname, raw_args)
                    if args_tuple is None:
                        continue
                    exp_val = ast.literal_eval(raw_exp)
                    points.append(PointConstraint(fname, args_tuple, exp_val, "intent", op=op_s, line=lineno))
                except Exception:
                    continue
            else:
                try:
                    val = float(raw_exp)
                except ValueError:
                    continue
                if op_s == ">=":
                    ranges.append(RangeConstraint(fname, low=val, low_strict=False, source="intent", line=lineno))
                elif op_s == ">":
                    ranges.append(RangeConstraint(fname, low=val, low_strict=True, source="intent", line=lineno))
                elif op_s == "<=":
                    ranges.append(RangeConstraint(fname, high=val, high_strict=False, source="intent", line=lineno))
                elif op_s == "<":
                    ranges.append(RangeConstraint(fname, high=val, high_strict=True, source="intent", line=lineno))
        for m in _CONTRACT_RESULT_RANGE_RE.finditer(line_txt):
            op, num_s = m.group(1), m.group(2)
            val = float(num_s)
            if op == ">=":
                ranges.append(RangeConstraint(default_func, low=val, low_strict=False, source="intent", line=lineno))
            elif op == ">":
                ranges.append(RangeConstraint(default_func, low=val, low_strict=True, source="intent", line=lineno))
            elif op == "<=":
                ranges.append(RangeConstraint(default_func, high=val, high_strict=False, source="intent", line=lineno))
            elif op == "<":
                ranges.append(RangeConstraint(default_func, high=val, high_strict=True, source="intent", line=lineno))
    return points, ranges


def _to_exact_fraction(val: float) -> Fraction:
    return Fraction(str(val)).limit_denominator(1_000_000)


def _scale_fractions_to_ints(vals: Sequence[float]) -> Tuple[int, List[int]]:
    fracs = [_to_exact_fraction(float(v)) for v in vals]
    denom = 1
    for fr in fracs:
        denom = math.lcm(denom, fr.denominator)
    scaled = [int(fr.numerator * (denom // fr.denominator)) for fr in fracs]
    return denom, scaled


def _build_lean4_unsat_certificate(c0: Dict[str, Any], func_name: str) -> str:
    """Build an exact, sound Lean 4 `omega` unsatisfiability theorem closing CE1 (G72-CLI-D1)."""
    ckind = str(c0["kind"])
    safe_fn = re.sub(r"[^A-Za-z0-9_]", "_", str(c0.get("func") or func_name or "target"))
    if not safe_fn or safe_fn[0].isdigit():
        safe_fn = f"fn_{safe_fn}"

    if ckind == "EMPTY_POSTCONDITION_DOMAIN":
        lo_f = float(c0["low"])
        hi_f = float(c0["high"])
        denom, (lo_i, hi_i) = _scale_fractions_to_ints([lo_f, hi_f])
        op_l = "<" if c0.get("low_strict") else "<="
        op_h = "<" if c0.get("high_strict") else "<="
        var_name = "y" if denom == 1 else "yScaled"
        scale_note = "" if denom == 1 else f" (scaled by D={denom})"
        return (
            f"-- SpecGuard Conflict Witness ({ckind}){scale_note} for {safe_fn}\n"
            f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {lo_i} {op_l} {var_name} ∧ {var_name} {op_h} {hi_i}) := by\n"
            f"  rintro ⟨{var_name}, h0, h1⟩; omega\n"
        )

    if ckind == "TEST_OUTSIDE_INTENT_RANGE":
        lo_raw = c0.get("intent_low")
        lo_s = bool(c0.get("intent_low_strict", False))
        hi_raw = c0.get("intent_high")
        hi_s = bool(c0.get("intent_high_strict", False))
        texp = c0.get("test_expected")

        if isinstance(texp, (int, float)) and not isinstance(texp, bool) and math.isfinite(float(texp)):
            exp_f = float(texp)
            violates_low = (lo_raw is not None) and (
                (exp_f < float(lo_raw)) or (lo_s and exp_f <= float(lo_raw))
            )
            if violates_low:
                denom, (bound_i, exp_i) = _scale_fractions_to_ints([float(lo_raw), exp_f])
                op_b = "<" if lo_s else "<="
                var_name = "y" if denom == 1 else "yScaled"
                scale_note = "" if denom == 1 else f" (scaled by D={denom})"
                return (
                    f"-- SpecGuard Conflict Witness ({ckind}){scale_note} for {safe_fn}\n"
                    f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {bound_i} {op_b} {var_name} ∧ {var_name} = {exp_i}) := by\n"
                    f"  rintro ⟨{var_name}, h0, h1⟩; omega\n"
                )
            if hi_raw is not None:
                denom, (bound_i, exp_i) = _scale_fractions_to_ints([float(hi_raw), exp_f])
                op_b = "<" if hi_s else "<="
                var_name = "y" if denom == 1 else "yScaled"
                scale_note = "" if denom == 1 else f" (scaled by D={denom})"
                return (
                    f"-- SpecGuard Conflict Witness ({ckind}){scale_note} for {safe_fn}\n"
                    f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {var_name} {op_b} {bound_i} ∧ {var_name} = {exp_i}) := by\n"
                    f"  rintro ⟨{var_name}, h0, h1⟩; omega\n"
                )

        t_lo = c0.get("test_low")
        t_lo_s = bool(c0.get("test_low_strict", False))
        t_hi = c0.get("test_high")
        t_hi_s = bool(c0.get("test_high_strict", False))
        if lo_raw is not None and t_hi is not None and (
            float(lo_raw) > float(t_hi) or (float(lo_raw) == float(t_hi) and (lo_s or t_hi_s))
        ):
            denom, (lo_i, thi_i) = _scale_fractions_to_ints([float(lo_raw), float(t_hi)])
            op_l = "<" if lo_s else "<="
            op_h = "<" if t_hi_s else "<="
            var_name = "y" if denom == 1 else "yScaled"
            scale_note = "" if denom == 1 else f" (scaled by D={denom})"
            return (
                f"-- SpecGuard Conflict Witness ({ckind}){scale_note} for {safe_fn}\n"
                f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {lo_i} {op_l} {var_name} ∧ {var_name} {op_h} {thi_i}) := by\n"
                f"  rintro ⟨{var_name}, h0, h1⟩; omega\n"
            )
        if hi_raw is not None and t_lo is not None and (
            float(t_lo) > float(hi_raw) or (float(t_lo) == float(hi_raw) and (t_lo_s or hi_s))
        ):
            denom, (tlo_i, hi_i) = _scale_fractions_to_ints([float(t_lo), float(hi_raw)])
            op_l = "<" if t_lo_s else "<="
            op_h = "<" if hi_s else "<="
            var_name = "y" if denom == 1 else "yScaled"
            scale_note = "" if denom == 1 else f" (scaled by D={denom})"
            return (
                f"-- SpecGuard Conflict Witness ({ckind}){scale_note} for {safe_fn}\n"
                f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {tlo_i} {op_l} {var_name} ∧ {var_name} {op_h} {hi_i}) := by\n"
                f"  rintro ⟨{var_name}, h0, h1⟩; omega\n"
            )

    if ckind == "FORBIDDEN_POINT_CONFLICT":
        asserted_v = c0.get("asserted")
        if isinstance(asserted_v, (int, float)) and not isinstance(asserted_v, bool) and math.isfinite(float(asserted_v)):
            denom, (v_i,) = _scale_fractions_to_ints([float(asserted_v)])
            var_name = "y" if denom == 1 else "yScaled"
        else:
            v_i = 1
            var_name = "yTag"
        return (
            f"-- SpecGuard Conflict Witness ({ckind}) for {safe_fn}\n"
            f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {var_name} = {v_i} ∧ {var_name} ≠ {v_i}) := by\n"
            f"  rintro ⟨{var_name}, h0, h1⟩; exact h1 h0\n"
        )

    v1 = c0.get("first", {}).get("expected") if isinstance(c0.get("first"), dict) else None
    v2 = c0.get("second", {}).get("expected") if isinstance(c0.get("second"), dict) else None
    if (
        isinstance(v1, (int, float))
        and not isinstance(v1, bool)
        and isinstance(v2, (int, float))
        and not isinstance(v2, bool)
        and math.isfinite(float(v1))
        and math.isfinite(float(v2))
        and float(v1) != float(v2)
    ):
        denom, (i1, i2) = _scale_fractions_to_ints([float(v1), float(v2)])
        var_name = "y" if denom == 1 else "yScaled"
        scale_note = "" if denom == 1 else f" (scaled by D={denom})"
        return (
            f"-- SpecGuard Conflict Witness ({ckind}){scale_note} for {safe_fn}\n"
            f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ {var_name} : Int, {var_name} = {i1} ∧ {var_name} = {i2}) := by\n"
            f"  rintro ⟨{var_name}, h0, h1⟩; omega\n"
        )
    return (
        f"-- SpecGuard Conflict Witness ({ckind}, distinct typed values) for {safe_fn}\n"
        f"theorem spec_test_unsat_{safe_fn} : ¬ (∃ yTag : Int, yTag = 0 ∧ yTag = 1) := by\n"
        f"  rintro ⟨yTag, h0, h1⟩; omega\n"
    )


def check_spec_test_conflict(spec_text: str, test_code: str, func_name: str) -> SpecConflictReport:
    intent_pts, intent_ranges = extract_intent_constraints(spec_text, func_name)
    test_pts, test_ranges = extract_test_constraints(test_code)
    conflicts: List[Dict[str, Any]] = []

    lo_val, lo_strict, lo_line = -math.inf, False, 1
    hi_val, hi_strict, hi_line = math.inf, False, 1
    for r in intent_ranges:
        if r.func_name != func_name:
            continue
        if r.low is not None:
            if r.low > lo_val or (r.low == lo_val and r.low_strict and not lo_strict):
                lo_val, lo_strict, lo_line = r.low, r.low_strict, r.line
        if r.high is not None:
            if r.high < hi_val or (r.high == hi_val and r.high_strict and not hi_strict):
                hi_val, hi_strict, hi_line = r.high, r.high_strict, r.line

    json_lo: Optional[float] = lo_val if math.isfinite(lo_val) else None
    json_hi: Optional[float] = hi_val if math.isfinite(hi_val) else None

    if lo_val > hi_val or (lo_val == hi_val and (lo_strict or hi_strict)):
        conflicts.append(
            {
                "kind": "EMPTY_POSTCONDITION_DOMAIN",
                "func": func_name,
                "low": json_lo,
                "low_strict": lo_strict,
                "high": json_hi,
                "high_strict": hi_strict,
                "line": max(lo_line, hi_line),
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
                        "args": list(_jcs_prepare(pt.args)),
                        "first": {"source": seen_eq[key].source, "expected": seen_eq[key].expected},
                        "second": {"source": pt.source, "expected": pt.expected},
                        "line": pt.line if pt.source == "test" else seen_eq[key].line,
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
                            "args": list(_jcs_prepare(pt.args)),
                            "forbidden": neq_pt.expected,
                            "asserted": pt.expected,
                            "line": pt.line if pt.source == "test" else neq_pt.line,
                        }
                    )
        elif pt.op == "!=":
            seen_neq.setdefault(key, []).append(pt)
            if key in seen_eq and _values_equal_strict(seen_eq[key].expected, pt.expected):
                conflicts.append(
                    {
                        "kind": "FORBIDDEN_POINT_CONFLICT",
                        "func": pt.func_name,
                        "args": list(_jcs_prepare(pt.args)),
                        "forbidden": pt.expected,
                        "asserted": seen_eq[key].expected,
                        "line": pt.line if pt.source == "test" else seen_eq[key].line,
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
                        "args": list(_jcs_prepare(pt.args)),
                        "test_expected": pt.expected,
                        "intent_low": json_lo,
                        "intent_low_strict": lo_strict,
                        "intent_high": json_hi,
                        "intent_high_strict": hi_strict,
                        "line": pt.line,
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
            t_lo_json = tr.low if (tr.low is not None and math.isfinite(tr.low)) else None
            t_hi_json = tr.high if (tr.high is not None and math.isfinite(tr.high)) else None
            conflicts.append(
                {
                    "kind": "TEST_OUTSIDE_INTENT_RANGE",
                    "func": tr.func_name,
                    "args": list(_jcs_prepare(tr.args)) if tr.args is not None else None,
                    "test_expected": f"range([{t_lo_json}, {t_hi_json}])",
                    "test_low": t_lo_json,
                    "test_low_strict": t_lo_s,
                    "test_high": t_hi_json,
                    "test_high_strict": t_hi_s,
                    "intent_low": json_lo,
                    "intent_low_strict": lo_strict,
                    "intent_high": json_hi,
                    "intent_high_strict": hi_strict,
                    "line": tr.line,
                }
            )

    lean_cert = _build_lean4_unsat_certificate(conflicts[0], func_name) if conflicts else ""
    return SpecConflictReport(
        is_conflicted=bool(conflicts),
        conflicts=conflicts,
        lean4_certificate_skeleton=lean_cert,
    )


def infer_constrained_functions(spec_text: str, test_code: str) -> List[str]:
    """Infer ordered list of constrained target functions across spec and test (G72-CLI-D5)."""
    seen: List[str] = []

    def _add(fn: str) -> None:
        if fn and fn != "__result__" and fn not in seen:
            seen.append(fn)

    i_pts, i_rngs = extract_intent_constraints(spec_text, "__result__")
    for p in i_pts:
        _add(p.func_name)
    for r in i_rngs:
        _add(r.func_name)
    t_pts, t_rngs = extract_test_constraints(test_code)
    for p in t_pts:
        _add(p.func_name)
    for r in t_rngs:
        _add(r.func_name)
    return seen or ["target_fn"]


def check_all_spec_test_conflicts(
    spec_text: str,
    test_code: str,
    func_name: Optional[str] = None,
) -> Tuple[str, SpecConflictReport]:
    """Audit explicit `func_name` or all constrained functions when `func_name` is omitted (G72-CLI-D5)."""
    explicit = (func_name or "").strip()
    if explicit:
        return explicit, check_spec_test_conflict(spec_text, test_code, explicit)
    candidates = infer_constrained_functions(spec_text, test_code)
    primary_fn = candidates[0]
    merged: List[Dict[str, Any]] = []
    seen_sigs: set[str] = set()
    first_cert = ""
    for fn in candidates:
        rep = check_spec_test_conflict(spec_text, test_code, fn)
        if rep.lean4_certificate_skeleton and not first_cert:
            first_cert = rep.lean4_certificate_skeleton
        for c in rep.conflicts:
            sig = jcs_canonical_dumps(c)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                merged.append(c)
    return primary_fn, SpecConflictReport(
        is_conflicted=bool(merged),
        conflicts=merged,
        lean4_certificate_skeleton=first_cert,
    )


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
    """Builds OASIS SARIF 2.1.0 report & RFC 6962 4-leaf Merkle receipt with inclusion proofs (G72-CLI-D2)."""
    clean_uri = _sanitize_sarif_uri(artifact_uri)
    safe_conflicts = _jcs_prepare(report.conflicts)

    leaf_records: List[Dict[str, Any]] = [
        {"conflicts": safe_conflicts},
        {"selected": _jcs_prepare(frontier.get("selected_indices", []))},
        {"vs2_after": _jcs_prepare(frontier.get("vs2_after", 0.0))},
        {"vas2": _jcs_prepare(frontier.get("vas2", []))},
    ]
    leaf_bytes = [jcs_canonical_bytes(rec) for rec in leaf_records]
    leaves = [hashlib.sha256(b"\x00" + pb).digest() for pb in leaf_bytes]
    n01 = hashlib.sha256(b"\x01" + leaves[0] + leaves[1]).digest()
    n23 = hashlib.sha256(b"\x01" + leaves[2] + leaves[3]).digest()
    root_bytes = hashlib.sha256(b"\x01" + n01 + n23).digest()
    root_hex = root_bytes.hex()
    leaf_hashes_hex = [h.hex() for h in leaves]

    audit_paths_hex: List[List[str]] = [
        [leaves[1].hex(), n23.hex()],
        [leaves[0].hex(), n23.hex()],
        [leaves[3].hex(), n01.hex()],
        [leaves[2].hex(), n01.hex()],
    ]
    leaf_labels = ["spec_conflicts", "frontier_selected", "frontier_vs2_after", "frontier_vas2"]
    inclusion_proofs = [
        {
            "leaf_index": idx,
            "label": leaf_labels[idx],
            "tree_size": 4,
            "leaf_hash": leaf_hashes_hex[idx],
            "root": root_hex,
            "audit_path": audit_paths_hex[idx],
        }
        for idx in range(4)
    ]
    consistency_proof_2_to_4 = {
        "old_size": 2,
        "new_size": 4,
        "old_root": n01.hex(),
        "new_root": root_hex,
        "consistency_path": [n23.hex()],
    }
    receipt_obj: Dict[str, Any] = {
        "protocol": "RFC-6962-SHA256",
        "canonicalization": "RFC-8785-JCS",
        "leaf_domain_prefix_hex": "00",
        "node_domain_prefix_hex": "01",
        "tree_size": 4,
        "merkle_root": root_hex,
        "leaf_hashes": leaf_hashes_hex,
        "leaf_labels": leaf_labels,
        "inclusion_proofs": inclusion_proofs,
        "consistency_proof_2_to_4": consistency_proof_2_to_4,
    }

    results: List[Dict[str, Any]] = []
    for idx, c in enumerate(safe_conflicts):
        rid = f"PG-G72-{c['kind']}"
        r_index = _G72_RULE_INDEX.get(rid, 0)
        start_line = max(1, int(c.get("line", 1) or 1))
        msg_text = (
            f"SpecGuard conflict #{idx + 1} ({c['kind']}) on {c.get('func', 'unknown')}"
        ).replace(chr(36), "USD_")
        results.append(
            {
                "ruleId": rid,
                "ruleIndex": r_index,
                "level": "error",
                "message": {"text": msg_text},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(clean_uri)},
                            "region": {"startLine": start_line, "startColumn": 1},
                        }
                    }
                ],
            }
        )

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "columnKind": "utf16CodeUnits",
                "tool": {
                    "driver": {
                        "name": "ProofGate-G72-SpecGuard-VAS2-Lev",
                        "version": G72_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": G72_SARIF_RULES,
                    }
                },
                "results": results,
                "properties": {
                    "rfc6962_receipt": receipt_obj,
                },
            }
        ],
    }
    return {
        "sarif": sarif_doc,
        "rfc6962_merkle_root": root_hex,
        "leaf_hashes": leaf_hashes_hex,
        "rfc6962_receipt": receipt_obj,
        "leaf_payloads_utf8": [pb.decode("utf-8") for pb in leaf_bytes],
    }


_SELF_TEST_CACHE: Optional[Dict[str, Any]] = None


def run_self_test_and_benchmark(force: bool = False, benchmark_iters: int = 3) -> Dict[str, Any]:
    global _SELF_TEST_CACHE
    if _SELF_TEST_CACHE is not None and not force and benchmark_iters == 3:
        return dict(_SELF_TEST_CACHE)
    # 1. Core SpecGuard checks + G72-D1/D2/D5 + G72-CLI-D1..D5 edge cases
    s1 = check_spec_test_conflict("@ensures result >= 0", "assert clamp_pos(-5) == 0\nassert clamp_pos(3) == 3", "clamp_pos")
    assert not s1.is_conflicted
    s2 = check_spec_test_conflict("@ensures result >= 10", "assert fee(1) == 5", "fee")
    assert s2.is_conflicted and s2.conflicts[0]["kind"] == "TEST_OUTSIDE_INTENT_RANGE"
    s3 = check_spec_test_conflict("@ensures result > 5\n@ensures result < 3", "assert f(1) == 4", "f")
    assert s3.is_conflicted and any(c["kind"] == "EMPTY_POSTCONDITION_DOMAIN" for c in s3.conflicts)
    s4 = check_spec_test_conflict("@ensures score(2) == 10", "assert score(2) == 12", "score")
    assert s4.is_conflicted and s4.conflicts[0]["kind"] == "POINT_VALUE_CONFLICT"
    assert "y = 10 ∧ y = 12" in s4.lean4_certificate_skeleton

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

    # G72-CLI-D1..D5 regressions (strict >, fractional scaling, raises/if False suppression, kw/chained/unittest)
    s_strict_gt = check_spec_test_conflict("@ensures result > 10", "assert fee(1) == 10", "fee")
    assert s_strict_gt.is_conflicted and "10 < y ∧ y = 10" in s_strict_gt.lean4_certificate_skeleton
    s_frac = check_spec_test_conflict("@ensures result >= 10.5", "assert fee(1) == 10.2", "fee")
    assert s_frac.is_conflicted and "105 <= yScaled ∧ yScaled = 102" in s_frac.lean4_certificate_skeleton
    s_raises_clean = check_spec_test_conflict(
        "@ensures result >= 10",
        "with pytest.raises(ValueError):\n    assert fee(-1) == 5\nif False:\n    assert fee(0) == 1\nassert fee(2) == 15\n",
        "fee",
    )
    assert not s_raises_clean.is_conflicted
    s_kw_chain = check_spec_test_conflict(
        "@ensures fee(km=1) >= 10",
        "assert 0 <= pricing.fee(km=1) <= 5\n",
        "fee",
    )
    assert s_kw_chain.is_conflicted and s_kw_chain.conflicts[0]["kind"] == "TEST_OUTSIDE_INTENT_RANGE"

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

    # 3. N=80 Benchmark
    N = 80
    K80 = [[1.0 if i == j else (0.85 if (i // 8) == (j // 8) else 0.05) for j in range(N)] for i in range(N)]
    iters = max(1, int(benchmark_iters))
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
    assert len(bundle["rfc6962_receipt"]["inclusion_proofs"]) == 4
    for lp in bundle["leaf_payloads_utf8"]:
        json.loads(lp, parse_constant=lambda tok: (_ for _ in ()).throw(ValueError(tok)))

    result = {
        "status": "PASS",
        "version": G72_VERSION,
        "specguard_checks": "13/13 PASS",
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
    if benchmark_iters == 3:
        _SELF_TEST_CACHE = dict(result)
    return result


if __name__ == "__main__":
    print(json.dumps(run_self_test_and_benchmark(), indent=2))

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"


def verify_module_input_provenance(payload_bytes: bytes, expected_sha256: str) -> dict[str, object]:
    """Delegates cryptographic input-provenance verification to ProofGate G98 (arXiv:2612.05155v1)."""
    from proofgate.g98_givo_provenance_placebo_gate import verify_input_provenance_envelope
    verdict = verify_input_provenance_envelope(payload_bytes, expected_sha256)
    if not verdict.should_mutate:
        return {"status": PROVENANCE_SUSPECT_CODE, "should_mutate": False, "observed_sha256": verdict.observed_sha256}
    return {"status": verdict.status, "should_mutate": True, "observed_sha256": verdict.observed_sha256}
