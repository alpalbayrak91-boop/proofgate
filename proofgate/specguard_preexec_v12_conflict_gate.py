#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""ProofGate SpecGuard v1.2.0 + WL-(1,2) Schur-Hadamard DivAlgo Vendi Gate & Zero-Dep ASGI/HTTP Router.

KONU-4-ONCU-ARGE-VITRIN (paket: KOMUTAN-DALGA-20261130-00-fsporkulubu9, BLG-F39F8E6B kapanisi).

Closes all structural defects in SpecGuard v1.1.0 and exposes `/v2/audit/specguard-preexec`:
1. AST Assertion & Typed-Key Hardening:
   - Chained comparisons (`assert 120 <= score_fn(20) <= 150`), conjunctive `and`, negated comparisons,
     unary `+`/`-` (`+1`, `--5`), and `unittest` inequalities (`assertGreater`, `assertGreaterEqual`,
     `assertLess`, `assertLessEqual`, `assertNotEqual`, `assertEqual`, `assertTrue`, `assertFalse`).
   - Strict type-separated canonical keys (`bool` != `int` != `str`, so `True` != `1` != `"1"`) on both
     function arguments and expected values.
2. Exact Rational Interval & Relational Consistency Solver:
   - Unifies `[lo_eff, hi_eff]`, `ne_set`, `eq_set`, and `bool` truthiness per `(fn_name, typed_arg)`.
   - Certifies `f(5) > 10` vs `f(5) < 5`, `f(5) == 10` vs `f(5) != 10`, `assert f(5)` vs `assert not f(5)`,
     truthiness-vs-zero contradictions, and interval monotonicity cliffs (`x1 < x2`, `inf_y(x1) > sup_y(x2)`).
3. Live-Out Fixpoint DCE + Skeleton-Free WL-(1,2) Schur-Hadamard DivAlgoVendiGate & O(n) LOO VAS_2:
   - Prunes top/inner `Expr(Constant)`, unused pure `AnnAssign`/`Assign`, and `try: pass finally: literal`
     padding while preserving loop/branch-carried live variables; strips `Module`, `arguments`, `arg`,
     `Load`, `Store`, `Del`, `Pass` and type annotations.
   - Computes `VS_1`, `VS_2`, and exact O(n) leave-one-out `VAS_2`; fail-closed `SG-DIV-002`/`SG-DIV-003`
     on `candidates=[]`, `isinstance(min_vs2, bool)`, `NaN`/`Inf`, `min_vs2 <= 0`, and non-PSD Gram matrices.
4. 5-Ring Zero-Dunder (`co_names == ()`) Gate + Zero-Dep Cloud Run HTTP/ASGI (`/v2/audit/specguard-preexec`):
   - Strict RFC 8259 JSON (rejects duplicate keys, `NaN`/`Infinity`), strict `bool` validation, RFC 6962
     SHA-256 Merkle certificates (`0x00` leaf, `0x01` node), OASIS SARIF v2.1.0 (`utf16CodeUnits`), and
     KURAL-3 (`chr(36) == 0`, `USD` only).

Verified Primary References:
- Biyani & Dvijotham (Oct 2026), SpecGuard: https://arxiv.org/abs/2610.09159 (https://github.com/prmbiy/specguard)
- Jangra et al. (Oct 2026), DivAlgo: https://arxiv.org/abs/2610.19157 (https://github.com/anubhav-jangra/divalgo)
- Friedman & Dieng (Oct 2022), The Vendi Score: https://arxiv.org/abs/2210.02410
- Pasarkar & Dieng (Oct 2023), Cousins of the Vendi Score: https://arxiv.org/abs/2310.12952
- Pasarkar & Dieng (Nov 2026), Vendi Anomaly Scores: https://arxiv.org/html/2611.12871 (https://github.com/vertaix/vendi-anomaly-scores)
- ProofGate Repository: https://github.com/alpalbayrak91-boop/proofgate
"""
from __future__ import annotations

import ast
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import os
import re
import sys
from typing import Any, Awaitable, Callable, Mapping, Sequence
from urllib.parse import parse_qs, unquote, urlparse

SPECGUARD_VERSION = "1.2.0"
SPECGUARD_ENGINE_NAME = "ProofGate.SpecGuardDivAlgoV12"
SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
SPECGUARD_ARXIV_URI = "https://arxiv.org/abs/2610.09159"
SPECGUARD_GITHUB_URI = "https://github.com/prmbiy/specguard"
DIVALGO_ARXIV_URI = "https://arxiv.org/abs/2610.19157"
DIVALGO_GITHUB_URI = "https://github.com/anubhav-jangra/divalgo"
VENDI_ARXIV_URI = "https://arxiv.org/abs/2210.02410"
COUSINS_VENDI_ARXIV_URI = "https://arxiv.org/abs/2310.12952"
VAS_ARXIV_URI = "https://arxiv.org/html/2611.12871"
VAS_GITHUB_URI = "https://github.com/vertaix/vendi-anomaly-scores"
PROOFGATE_REPO_URI = "https://github.com/alpalbayrak91-boop/proofgate"

MAX_HTTP_BODY_BYTES_V12 = 262_144
STRICT_HTTP_HEADERS_V12: dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

SPECGUARD_GET_HEALTH_PATHS: tuple[str, ...] = (
    "/v2/audit/specguard-preexec/health",
    "/check-specguard-preexec/health",
    "/health",
    "/healthz",
)
SPECGUARD_GET_RULES_PATHS: tuple[str, ...] = (
    "/v2/audit/specguard-preexec/rules",
    "/check-specguard-preexec/rules",
)
SPECGUARD_POST_PATHS: tuple[str, ...] = (
    "/v2/audit/specguard-preexec",
    "/v2/audit/specguard-preexec/sarif",
    "/check-specguard-preexec",
)
SPECGUARD_ROUTE_CATALOG_V12: tuple[str, ...] = (
    "GET /v2/audit/specguard-preexec/health",
    "GET /v2/audit/specguard-preexec/rules",
    "POST /v2/audit/specguard-preexec",
    "POST /v2/audit/specguard-preexec/sarif",
    "GET /check-specguard-preexec/health",
    "GET /check-specguard-preexec/rules",
    "POST /check-specguard-preexec",
)

SPECGUARD_V12_SARIF_RULES: tuple[dict[str, Any], ...] = (
    {"id": "SG-CONF-001", "name": "SpecBoundOrMonotonicityViolation", "shortDescription": {"text": "Test assertion violates spec bound or interval monotonicity cliff (inf_y(x1) > sup_y(x2))."}, "defaultConfiguration": {"level": "error"}, "helpUri": SPECGUARD_ARXIV_URI},
    {"id": "SG-CONF-002", "name": "TestRelationalOrTypeSelfConflict", "shortDescription": {"text": "Contradictory test assertions on the same typed key (interval, disequality, boolean, or type collision)."}, "defaultConfiguration": {"level": "error"}, "helpUri": SPECGUARD_ARXIV_URI},
    {"id": "SG-CONF-003", "name": "SpecInequalityUnsatConflict", "shortDescription": {"text": "Strict/non-strict inequality or joint interval+disequality unsat against spec bound."}, "defaultConfiguration": {"level": "error"}, "helpUri": SPECGUARD_ARXIV_URI},
    {"id": "SG-CONF-004", "name": "ForbiddenInputTruthyRequirement", "shortDescription": {"text": "Test requires truthy output on a spec-forbidden input key."}, "defaultConfiguration": {"level": "error"}, "helpUri": SPECGUARD_ARXIV_URI},
    {"id": "SG-CONF-005", "name": "InvalidOrDisjointSpecBounds", "shortDescription": {"text": "Spec constraint has inverted lo > hi, disjoint bounds, or invalid non-finite schema."}, "defaultConfiguration": {"level": "error"}, "helpUri": SPECGUARD_ARXIV_URI},
    {"id": "SG-DIV-001", "name": "DivAlgoVendiDiversityCollapse", "shortDescription": {"text": "WL-(1,2) Schur-Hadamard Vendi Score VS_2 fell below target min_vs2."}, "defaultConfiguration": {"level": "error"}, "helpUri": DIVALGO_ARXIV_URI},
    {"id": "SG-DIV-002", "name": "EmptyOrInvalidCandidatePopulation", "shortDescription": {"text": "Candidate list is empty, non-sequence, unparseable Python AST, dead-code-only, or non-PSD."}, "defaultConfiguration": {"level": "error"}, "helpUri": VENDI_ARXIV_URI},
    {"id": "SG-DIV-003", "name": "InvalidMinVs2ThresholdParameter", "shortDescription": {"text": "min_vs2 threshold is boolean, non-numeric, NaN/Inf, or <= 0."}, "defaultConfiguration": {"level": "error"}, "helpUri": VAS_ARXIV_URI},
    {"id": "SG-GATE-LOW-SLOT", "name": "FiveRingSupermodularFloorVeto", "shortDescription": {"text": "5-ring zero-dunder supermodular gate score fell below 4200 bps pass floor."}, "defaultConfiguration": {"level": "error"}, "helpUri": PROOFGATE_REPO_URI},
)

SKELETON_AST_NAMES: frozenset[str] = frozenset({"Module", "arguments", "arg", "Load", "Store", "Del", "Pass"})
_SKELETON_AST_TYPES = (ast.Module, ast.arguments, ast.arg, ast.Load, ast.Store, ast.Del, ast.Pass)
_SKIP_AST_FIELDS: frozenset[str] = frozenset({"annotation", "returns", "type_comment", "type_params"})
_BUILTIN_ALGO_IDS: frozenset[str] = frozenset({
    "abs", "all", "any", "dict", "divmod", "enumerate", "filter", "frozenset",
    "len", "list", "map", "max", "min", "pow", "range", "reversed", "round",
    "set", "sorted", "sum", "tuple", "zip",
})

_DANGEROUS_SCHEME_RE = re.compile(r"^\s*(javascript|data|vbscript|file|blob)\s*:", re.IGNORECASE)
_URI_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:[\\/]")
_WIN_RESERVED_STEMS: frozenset[str] = frozenset({
    "CON", "PRN", "AUX", "NUL", *(f"COM{i}" for i in range(1, 10)), *(f"LPT{i}" for i in range(1, 10)),
})

TypedAtom = tuple[str, Any]


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes anywhere in inputs or serialized outputs."""
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def sanitize_specguard_sarif_uri(raw_uri: Any, fallback: str = "specguard_artifact.py") -> str:
    """Sanitize SARIF artifact URI against scheme injection, encoded traversal, CRLF, Windows devices, and chr(36)."""
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return fallback
    s = raw_uri.strip()
    for _ in range(3):
        dec = unquote(s)
        if dec == s:
            break
        s = dec
    s = s.replace("\r", "").replace("\n", "").replace("\x00", "").replace(chr(36), "")
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in s):
        return fallback
    if _DANGEROUS_SCHEME_RE.match(s) or _URI_SCHEME_RE.match(s) or _WIN_DRIVE_RE.match(s):
        return fallback
    s = s.replace("\\", "/")
    raw_parts = [p for p in s.split("/") if p and p != "."]
    if not raw_parts or any(p == ".." for p in raw_parts):
        return fallback
    for p in raw_parts:
        if p.split(".", 1)[0].upper() in _WIN_RESERVED_STEMS:
            return fallback
    cleaned = "/".join(raw_parts)
    return fallback if (".." in cleaned or chr(36) in cleaned) else cleaned


def make_typed_atom(val: Any) -> TypedAtom:
    """Create strict type-separated canonical atom (`True` != `1` != `"1"`)."""
    if val is None:
        return ("none", None)
    t = type(val)
    if t is bool:
        return ("bool", val)
    if t is int:
        return ("int", val)
    if t is float:
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float literal rejected fail-closed: {val!r}")
        return ("float", Fraction(str(0.0 if val == 0.0 else val)))
    if t is Fraction:
        return ("fraction", (val.numerator, val.denominator))
    if t is str:
        return ("str", val)
    if t is bytes:
        return ("bytes", val)
    if t is tuple:
        return ("tuple", tuple(make_typed_atom(item) for item in val))
    raise TypeError(f"Unsupported literal type for typed key: {t.__qualname__}")


def make_typed_arg_key(arg_val: Any, *, is_multi_arg: bool = False) -> tuple[TypedAtom, ...]:
    if is_multi_arg and type(arg_val) is tuple:
        return tuple(make_typed_atom(x) for x in arg_val)
    return (make_typed_atom(arg_val),)


def _numeric_fraction_from_ast_val(val: Any) -> Fraction | None:
    """Convert numeric AST literal (`int`, finite `float`, `Fraction`) to `Fraction`; never coerces `bool` or `str`."""
    t = type(val)
    if t is bool or val is None:
        return None
    if t is int:
        return Fraction(val)
    if t is Fraction:
        return val
    if t is float:
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float rejected fail-closed: {val!r}")
        return Fraction(str(0.0 if val == 0.0 else val))
    return None


def _parse_spec_bound_fraction(val: Any, cid: str, bound_field: str) -> Fraction:
    t = type(val)
    if t is bool:
        raise ValueError(f"SpecConstraint {cid!r} {bound_field} cannot be bool ({val!r})")
    if t is Fraction:
        return val
    if t is int:
        return Fraction(val)
    if t is float:
        if not math.isfinite(val):
            raise ValueError(f"SpecConstraint {cid!r} {bound_field} must be finite, got {val!r}")
        return Fraction(str(0.0 if val == 0.0 else val))
    if t is str:
        raw = val.strip()
        if not raw or raw.lower() in {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}:
            raise ValueError(f"SpecConstraint {cid!r} {bound_field} has invalid numeric string {val!r}")
        try:
            return Fraction(raw)
        except Exception as exc:
            raise ValueError(f"SpecConstraint {cid!r} {bound_field} cannot parse {val!r} as rational") from exc
    raise ValueError(f"SpecConstraint {cid!r} {bound_field} has unsupported type {t.__qualname__}")


@dataclass(frozen=True)
class SpecConstraint:
    cid: str
    kind: str
    fn_name: str
    lo: Fraction | None = None
    hi: Fraction | None = None
    forbidden_keys: tuple[str, ...] = ()


@dataclass(frozen=True)
class TestAssertion:
    fn_name: str
    arg_repr: str
    arg_val: Any
    op: str
    expected: Any
    line: int = 1
    is_multi_arg: bool = False
    typed_arg: tuple[TypedAtom, ...] = field(default=(), repr=False)
    typed_expected: TypedAtom = field(default=("none", None), repr=False)

    def __post_init__(self) -> None:
        if not self.typed_arg:
            object.__setattr__(self, "typed_arg", make_typed_arg_key(self.arg_val, is_multi_arg=self.is_multi_arg))
        if self.typed_expected == ("none", None) and self.expected is not None:
            object.__setattr__(self, "typed_expected", make_typed_atom(self.expected))


@dataclass(frozen=True)
class ConflictCertificate:
    rule_id: str
    cid: str
    fn_name: str
    message: str
    line: int = 1
    lean_witness: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "cid": self.cid,
            "fn_name": self.fn_name,
            "message": self.message,
            "line": self.line,
            "lean_witness": self.lean_witness,
        }


def _extract_literal(node: ast.AST) -> tuple[bool, Any]:
    if isinstance(node, ast.Constant):
        v = node.value
        if v is Ellipsis or isinstance(v, complex):
            return False, None
        if isinstance(v, float) and not math.isfinite(v):
            raise ValueError(f"Non-finite float literal in test AST: {v!r}")
        if isinstance(v, (bool, int, float, str, bytes)) or v is None:
            return True, v
        return False, None
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        ok, sub = _extract_literal(node.operand)
        if ok and type(sub) in (int, float):
            val = +sub if isinstance(node.op, ast.UAdd) else -sub
            if isinstance(val, float) and not math.isfinite(val):
                raise ValueError(f"Non-finite unary float literal in test AST: {val!r}")
            return True, val
        return False, None
    if isinstance(node, ast.Tuple):
        items: list[Any] = []
        for elt in node.elts:
            ok, item_v = _extract_literal(elt)
            if not ok:
                return False, None
            items.append(item_v)
        return True, tuple(items)
    return False, None


def _extract_literal_call(node: ast.AST) -> tuple[str, Any, str, bool] | None:
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords and len(node.args) >= 1:
        if len(node.args) == 1:
            if isinstance(node.args[0], ast.Starred):
                return None
            ok, arg_v = _extract_literal(node.args[0])
            return (node.func.id, arg_v, repr(arg_v), False) if ok else None
        vals: list[Any] = []
        for a in node.args:
            if isinstance(a, ast.Starred):
                return None
            ok, v = _extract_literal(a)
            if not ok:
                return None
            vals.append(v)
        tup = tuple(vals)
        return node.func.id, tup, ", ".join(repr(x) for x in tup), True
    return None


_OP_MAP: dict[type[ast.cmpop], str] = {ast.Eq: "eq", ast.NotEq: "ne", ast.Gt: "gt", ast.GtE: "ge", ast.Lt: "lt", ast.LtE: "le"}
_FLIP_OP: dict[str, str] = {"eq": "eq", "ne": "ne", "gt": "lt", "ge": "le", "lt": "gt", "le": "ge"}
_NEGATE_OP: dict[str, str] = {"eq": "ne", "ne": "eq", "gt": "le", "ge": "lt", "lt": "ge", "le": "gt"}
_UNITTEST_BIN_METHODS: dict[str, str] = {
    "assertEqual": "eq",
    "assertEquals": "eq",
    "assertNotEqual": "ne",
    "assertNotEquals": "ne",
    "assertGreater": "gt",
    "assertGreaterEqual": "ge",
    "assertLess": "lt",
    "assertLessEqual": "le",
}


def _extract_from_assert_expr(expr: ast.AST, line: int, out: list[TestAssertion]) -> None:
    if isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
        for sub in expr.values:
            _extract_from_assert_expr(sub, int(getattr(sub, "lineno", line)), out)
        return
    if isinstance(expr, ast.Compare) and len(expr.ops) >= 1 and len(expr.ops) == len(expr.comparators):
        operands = [expr.left, *expr.comparators]
        for idx, op_node in enumerate(expr.ops):
            op_name = _OP_MAP.get(type(op_node))
            is_id = isinstance(op_node, (ast.Is, ast.IsNot))
            if op_name is None and not is_id:
                continue
            lhs, rhs = operands[idx], operands[idx + 1]
            c_left = _extract_literal_call(lhs)
            if c_left is not None:
                ok_r, val_r = _extract_literal(rhs)
                if ok_r:
                    if is_id:
                        if val_r is True or val_r is False or val_r is None:
                            out.append(TestAssertion(c_left[0], c_left[2], c_left[1], "eq" if isinstance(op_node, ast.Is) else "ne", val_r, line, c_left[3]))
                    else:
                        assert op_name is not None
                        out.append(TestAssertion(c_left[0], c_left[2], c_left[1], op_name, val_r, line, c_left[3]))
                    continue
            c_right = _extract_literal_call(rhs)
            if c_right is not None:
                ok_l, val_l = _extract_literal(lhs)
                if ok_l:
                    if is_id:
                        if val_l is True or val_l is False or val_l is None:
                            out.append(TestAssertion(c_right[0], c_right[2], c_right[1], "eq" if isinstance(op_node, ast.Is) else "ne", val_l, line, c_right[3]))
                    else:
                        assert op_name is not None
                        out.append(TestAssertion(c_right[0], c_right[2], c_right[1], _FLIP_OP[op_name], val_l, line, c_right[3]))
        return
    c_bare = _extract_literal_call(expr)
    if c_bare is not None:
        out.append(TestAssertion(c_bare[0], c_bare[2], c_bare[1], "is_true", True, line, c_bare[3]))
        return
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
        inner = expr.operand
        c_not = _extract_literal_call(inner)
        if c_not is not None:
            out.append(TestAssertion(c_not[0], c_not[2], c_not[1], "is_false", False, line, c_not[3]))
            return
        if isinstance(inner, ast.Compare) and len(inner.ops) == 1 and len(inner.comparators) == 1:
            op_name = _OP_MAP.get(type(inner.ops[0]))
            if op_name is not None:
                neg_op = _NEGATE_OP[op_name]
                c_left = _extract_literal_call(inner.left)
                if c_left is not None:
                    ok_r, val_r = _extract_literal(inner.comparators[0])
                    if ok_r:
                        out.append(TestAssertion(c_left[0], c_left[2], c_left[1], neg_op, val_r, line, c_left[3]))
                        return
                c_right = _extract_literal_call(inner.comparators[0])
                if c_right is not None:
                    ok_l, val_l = _extract_literal(inner.left)
                    if ok_l:
                        out.append(TestAssertion(c_right[0], c_right[2], c_right[1], _FLIP_OP[neg_op], val_l, line, c_right[3]))


def extract_test_assertions_from_python(test_source: str) -> list[TestAssertion]:
    """Extract chained comparisons, unary +/-, bare/negated booleans, and unittest assertions."""
    if not isinstance(test_source, str) or not test_source.strip():
        return []
    tree = ast.parse(test_source)
    out: list[TestAssertion] = []
    for node in ast.walk(tree):
        line = int(getattr(node, "lineno", 1))
        if isinstance(node, ast.Assert):
            _extract_from_assert_expr(node.test, line, out)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            mname = node.func.attr
            if mname in _UNITTEST_BIN_METHODS and len(node.args) >= 2:
                base_op = _UNITTEST_BIN_METHODS[mname]
                c0 = _extract_literal_call(node.args[0])
                if c0 is not None:
                    ok1, v1 = _extract_literal(node.args[1])
                    if ok1:
                        out.append(TestAssertion(c0[0], c0[2], c0[1], base_op, v1, line, c0[3]))
                        continue
                c1 = _extract_literal_call(node.args[1])
                if c1 is not None:
                    ok0, v0 = _extract_literal(node.args[0])
                    if ok0:
                        out.append(TestAssertion(c1[0], c1[2], c1[1], _FLIP_OP[base_op], v0, line, c1[3]))
                        continue
            elif mname in ("assertTrue", "assertFalse") and len(node.args) >= 1:
                c0 = _extract_literal_call(node.args[0])
                if c0 is not None:
                    is_t = mname == "assertTrue"
                    out.append(TestAssertion(c0[0], c0[2], c0[1], "is_true" if is_t else "is_false", is_t, line, c0[3]))
            elif mname in ("assertIsNone", "assertIsNotNone") and len(node.args) >= 1:
                c0 = _extract_literal_call(node.args[0])
                if c0 is not None:
                    out.append(TestAssertion(c0[0], c0[2], c0[1], "eq" if mname == "assertIsNone" else "ne", None, line, c0[3]))
    return out


def parse_spec_constraints(raw_specs: Sequence[Mapping[str, Any]]) -> list[SpecConstraint]:
    """Validate and parse structured specification constraints fail-closed."""
    if not isinstance(raw_specs, (list, tuple)):
        raise ValueError("specs must be a list of SpecConstraint objects")
    out: list[SpecConstraint] = []
    for idx, item in enumerate(raw_specs):
        if not isinstance(item, Mapping):
            raise ValueError(f"SpecConstraint at index {idx} must be an object")
        raw_kind = item.get("kind", "")
        if not isinstance(raw_kind, str):
            raise ValueError(f"SpecConstraint at index {idx} kind must be a string")
        kind = raw_kind.strip()
        if kind not in ("bound", "monotone_nondec", "forbidden_input"):
            raise ValueError(f"Unsupported SpecConstraint kind: {kind!r}")
        raw_cid = item.get("cid")
        if raw_cid is not None and not isinstance(raw_cid, str):
            raise ValueError(f"SpecConstraint at index {idx} cid must be a string")
        cid = (raw_cid.strip() if isinstance(raw_cid, str) and raw_cid.strip() else f"SPEC_{idx}")
        raw_fn = item.get("fn_name", "")
        if not isinstance(raw_fn, str) or not raw_fn.strip():
            raise ValueError(f"SpecConstraint {cid!r} missing non-empty string fn_name")
        fn_name = raw_fn.strip()
        lo = _parse_spec_bound_fraction(item["lo"], cid, "lo") if "lo" in item and item.get("lo") is not None else None
        hi = _parse_spec_bound_fraction(item["hi"], cid, "hi") if "hi" in item and item.get("hi") is not None else None
        raw_fk = item.get("forbidden_keys", ())
        if raw_fk is not None and not isinstance(raw_fk, (list, tuple)):
            raise ValueError(f"SpecConstraint {cid!r} forbidden_keys must be a list/tuple")
        if any(not isinstance(k, str) for k in (raw_fk or ())):
            raise ValueError(f"SpecConstraint {cid!r} forbidden_keys entries must be strings")
        out.append(SpecConstraint(cid=cid, kind=kind, fn_name=fn_name, lo=lo, hi=hi, forbidden_keys=tuple(raw_fk or ())))
    return out


def _tighten_lo(cur_v: Fraction | None, cur_s: bool, new_v: Fraction, new_s: bool) -> tuple[Fraction, bool]:
    if cur_v is None or new_v > cur_v:
        return new_v, new_s
    return (cur_v, cur_s or new_s) if new_v == cur_v else (cur_v, cur_s)


def _tighten_hi(cur_v: Fraction | None, cur_s: bool, new_v: Fraction, new_s: bool) -> tuple[Fraction, bool]:
    if cur_v is None or new_v < cur_v:
        return new_v, new_s
    return (cur_v, cur_s or new_s) if new_v == cur_v else (cur_v, cur_s)


def _interval_is_empty(lo_v: Fraction | None, lo_s: bool, hi_v: Fraction | None, hi_s: bool, ne_set: set[Fraction]) -> tuple[bool, str]:
    if lo_v is not None and hi_v is not None:
        if lo_v > hi_v:
            return True, f"empty interval [{lo_v}, {hi_v}]"
        if lo_v == hi_v and (lo_s or hi_s):
            return True, f"empty strict boundary interval {'(' if lo_s else '['}{lo_v}, {hi_v}{')' if hi_s else ']'}"
        if lo_v == hi_v and not lo_s and not hi_s and lo_v in ne_set:
            return True, f"forced point value {lo_v} excluded by != {lo_v}"
    return False, ""


@dataclass
class _PointCellState:
    fn_name: str
    typed_arg: tuple[TypedAtom, ...]
    arg_repr: str
    first_line: int
    last_line: int
    lo_val: Fraction | None = None
    lo_strict: bool = False
    hi_val: Fraction | None = None
    hi_strict: bool = False
    has_numeric_constraint: bool = False
    has_ineq: bool = False
    eq_atoms: dict[TypedAtom, TestAssertion] = field(default_factory=dict)
    ne_atoms: dict[TypedAtom, TestAssertion] = field(default_factory=dict)
    ne_numeric: dict[Fraction, TestAssertion] = field(default_factory=dict)
    need_truthy: TestAssertion | None = None
    need_falsy: TestAssertion | None = None


class PreExecConflictCertifier:
    """Exact pre-execution spec-vs-test & test-vs-test interval/relational conflict certifier."""

    def certify(self, constraints: Sequence[SpecConstraint], assertions: Sequence[TestAssertion]) -> dict[str, Any]:
        certs: list[ConflictCertificate] = []
        by_fn_const: dict[str, list[SpecConstraint]] = {}
        for c in constraints:
            by_fn_const.setdefault(c.fn_name, []).append(c)

        for fn_name, cs in by_fn_const.items():
            eff_spec_lo: Fraction | None = None
            eff_spec_hi: Fraction | None = None
            lo_cid, hi_cid, single_inv = "", "", False
            for c in cs:
                if c.kind == "bound":
                    if c.lo is not None and c.hi is not None and c.lo > c.hi:
                        single_inv = True
                        certs.append(ConflictCertificate("SG-CONF-005", c.cid, c.fn_name, f"Spec {c.cid} has inverted empty bound [{c.lo}, {c.hi}]", 1, f"theorem {c.cid}_unsat : False := by omega"))
                    if c.lo is not None and (eff_spec_lo is None or c.lo > eff_spec_lo):
                        eff_spec_lo, lo_cid = c.lo, c.cid
                    if c.hi is not None and (eff_spec_hi is None or c.hi < eff_spec_hi):
                        eff_spec_hi, hi_cid = c.hi, c.cid
            if not single_inv and eff_spec_lo is not None and eff_spec_hi is not None and eff_spec_lo > eff_spec_hi:
                certs.append(ConflictCertificate("SG-CONF-005", f"{lo_cid}_x_{hi_cid}", fn_name, f"Specs {lo_cid} and {hi_cid} have disjoint intersection [{eff_spec_lo}, {eff_spec_hi}]", 1, f"theorem {fn_name}_bounds_unsat : False := by omega"))

        cells: dict[tuple[str, tuple[TypedAtom, ...]], _PointCellState] = {}
        for a in assertions:
            key = (a.fn_name, a.typed_arg)
            cell = cells.get(key)
            if cell is None:
                cell = _PointCellState(a.fn_name, a.typed_arg, a.arg_repr, a.line, a.line)
                cells[key] = cell
            else:
                cell.last_line = max(cell.last_line, a.line)
            nf = _numeric_fraction_from_ast_val(a.expected)
            if a.op == "eq":
                cell.eq_atoms.setdefault(a.typed_expected, a)
                if nf is not None:
                    cell.has_numeric_constraint = True
                    cell.lo_val, cell.lo_strict = _tighten_lo(cell.lo_val, cell.lo_strict, nf, False)
                    cell.hi_val, cell.hi_strict = _tighten_hi(cell.hi_val, cell.hi_strict, nf, False)
            elif a.op == "ne":
                cell.ne_atoms.setdefault(a.typed_expected, a)
                if nf is not None:
                    cell.ne_numeric.setdefault(nf, a)
            elif a.op in ("gt", "ge", "lt", "le"):
                cell.has_ineq = True
                if nf is not None:
                    cell.has_numeric_constraint = True
                    if a.op in ("gt", "ge"):
                        cell.lo_val, cell.lo_strict = _tighten_lo(cell.lo_val, cell.lo_strict, nf, a.op == "gt")
                    else:
                        cell.hi_val, cell.hi_strict = _tighten_hi(cell.hi_val, cell.hi_strict, nf, a.op == "lt")
            elif a.op == "is_true" and cell.need_truthy is None:
                cell.need_truthy = a
            elif a.op == "is_false" and cell.need_falsy is None:
                cell.need_falsy = a

        cell_self_conflicted: set[tuple[str, tuple[TypedAtom, ...]]] = set()
        for key, cell in cells.items():
            reasons: list[tuple[str, int]] = []
            if len(cell.eq_atoms) > 1:
                atoms_desc = ", ".join(f"{t_tag}:{repr(a.expected)}" for (t_tag, _), a in cell.eq_atoms.items())
                reasons.append((f"Contradictory typed equality assertions for {cell.fn_name}({cell.arg_repr}): {atoms_desc}", cell.first_line))
            for eq_atom, eq_a in cell.eq_atoms.items():
                if eq_atom in cell.ne_atoms:
                    reasons.append((f"Equality/disequality contradiction for {cell.fn_name}({cell.arg_repr}): == {eq_a.expected!r} vs != {cell.ne_atoms[eq_atom].expected!r}", max(eq_a.line, cell.ne_atoms[eq_atom].line)))
            non_num_eq = [eq_a for (t_tag, _), eq_a in cell.eq_atoms.items() if t_tag not in ("int", "float", "fraction")]
            if non_num_eq and cell.has_ineq:
                reasons.append((f"Type/domain contradiction for {cell.fn_name}({cell.arg_repr}): non-numeric == {non_num_eq[0].expected!r} combined with ordering inequality", cell.last_line))

            eff_ne_num = set(cell.ne_numeric.keys())
            if cell.need_truthy is not None and cell.need_falsy is not None:
                reasons.append((f"Boolean contradiction for {cell.fn_name}({cell.arg_repr}): asserted both truthy and falsy", max(cell.need_truthy.line, cell.need_falsy.line)))
            else:
                if cell.need_truthy is not None:
                    for eq_a in cell.eq_atoms.values():
                        if not bool(eq_a.expected):
                            reasons.append((f"Truthiness contradiction for {cell.fn_name}({cell.arg_repr}): asserted truthy but == {eq_a.expected!r}", max(cell.need_truthy.line, eq_a.line)))
                            break
                    eff_ne_num.add(Fraction(0))
                if cell.need_falsy is not None:
                    for eq_a in cell.eq_atoms.values():
                        if bool(eq_a.expected):
                            reasons.append((f"Falsiness contradiction for {cell.fn_name}({cell.arg_repr}): asserted falsy but == {eq_a.expected!r}", max(cell.need_falsy.line, eq_a.line)))
                            break
                    if cell.has_numeric_constraint:
                        zero = Fraction(0)
                        zero_excl = (
                            (cell.lo_val is not None and (zero < cell.lo_val or (zero == cell.lo_val and cell.lo_strict)))
                            or (cell.hi_val is not None and (zero > cell.hi_val or (zero == cell.hi_val and cell.hi_strict)))
                            or (zero in eff_ne_num)
                        )
                        if zero_excl:
                            reasons.append((f"Falsiness/interval contradiction for {cell.fn_name}({cell.arg_repr}): asserted falsy (== 0) outside numeric constraints", cell.last_line))
                        else:
                            cell.lo_val, cell.lo_strict = _tighten_lo(cell.lo_val, cell.lo_strict, zero, False)
                            cell.hi_val, cell.hi_strict = _tighten_hi(cell.hi_val, cell.hi_strict, zero, False)

            if not reasons:
                is_emp, emp_msg = _interval_is_empty(cell.lo_val, cell.lo_strict, cell.hi_val, cell.hi_strict, eff_ne_num)
                if is_emp:
                    reasons.append((f"Interval/relational contradiction for {cell.fn_name}({cell.arg_repr}): {emp_msg}", cell.last_line))

            if reasons:
                cell_self_conflicted.add(key)
                msg, ln = reasons[0]
                certs.append(ConflictCertificate("SG-CONF-002", "TEST_SELF_CONFLICT", cell.fn_name, msg, ln, "theorem test_self_conflict_unsat : False := by omega"))

        indiv_spec_flagged: set[tuple[str, tuple[TypedAtom, ...], str]] = set()
        for a in assertions:
            nf = _numeric_fraction_from_ast_val(a.expected)
            for c in by_fn_const.get(a.fn_name, ()):
                if c.kind == "bound" and nf is not None:
                    if a.op == "eq" and ((c.lo is not None and nf < c.lo) or (c.hi is not None and nf > c.hi)):
                        indiv_spec_flagged.add((a.fn_name, a.typed_arg, c.cid))
                        certs.append(ConflictCertificate("SG-CONF-001", c.cid, a.fn_name, f"{a.fn_name}({a.arg_repr}) == {nf} violates bound [{c.lo}, {c.hi}]", a.line))
                    elif a.op == "gt" and c.hi is not None and nf >= c.hi:
                        indiv_spec_flagged.add((a.fn_name, a.typed_arg, c.cid))
                        certs.append(ConflictCertificate("SG-CONF-003", c.cid, a.fn_name, f"Strict assertion {a.fn_name}({a.arg_repr}) > {nf} unsat under hi={c.hi}", a.line))
                    elif a.op == "ge" and c.hi is not None and nf > c.hi:
                        indiv_spec_flagged.add((a.fn_name, a.typed_arg, c.cid))
                        certs.append(ConflictCertificate("SG-CONF-003", c.cid, a.fn_name, f"Assertion {a.fn_name}({a.arg_repr}) >= {nf} unsat under hi={c.hi}", a.line))
                    elif a.op == "lt" and c.lo is not None and nf <= c.lo:
                        indiv_spec_flagged.add((a.fn_name, a.typed_arg, c.cid))
                        certs.append(ConflictCertificate("SG-CONF-003", c.cid, a.fn_name, f"Strict assertion {a.fn_name}({a.arg_repr}) < {nf} unsat under lo={c.lo}", a.line))
                    elif a.op == "le" and c.lo is not None and nf < c.lo:
                        indiv_spec_flagged.add((a.fn_name, a.typed_arg, c.cid))
                        certs.append(ConflictCertificate("SG-CONF-003", c.cid, a.fn_name, f"Assertion {a.fn_name}({a.arg_repr}) <= {nf} unsat under lo={c.lo}", a.line))
                elif c.kind == "forbidden_input" and not a.is_multi_arg and type(a.arg_val) is str and a.arg_val in c.forbidden_keys:
                    forces_truthy = (
                        a.op == "is_true"
                        or (a.op == "eq" and bool(a.expected) is True)
                        or (nf is not None and ((a.op == "gt" and nf >= 0) or (a.op == "ge" and nf > 0) or (a.op == "lt" and nf <= 0) or (a.op == "le" and nf < 0)))
                    )
                    if forces_truthy:
                        certs.append(ConflictCertificate("SG-CONF-004", c.cid, a.fn_name, f"Test requires {a.fn_name}({a.arg_repr}) truthy on forbidden input", a.line))

        eff_intervals: dict[tuple[str, tuple[TypedAtom, ...]], tuple[Fraction | None, bool, Fraction | None, bool, set[Fraction], int]] = {}
        for key, cell in cells.items():
            lo_e, lo_s, hi_e, hi_s = cell.lo_val, cell.lo_strict, cell.hi_val, cell.hi_strict
            ne_e = set(cell.ne_numeric.keys())
            if cell.need_truthy is not None:
                ne_e.add(Fraction(0))
            bound_cs = [c for c in by_fn_const.get(cell.fn_name, ()) if c.kind == "bound" and not (c.lo is not None and c.hi is not None and c.lo > c.hi)]
            if bound_cs:
                if cell.need_falsy is not None:
                    lo_e, lo_s = _tighten_lo(lo_e, lo_s, Fraction(0), False)
                    hi_e, hi_s = _tighten_hi(hi_e, hi_s, Fraction(0), False)
                for c in bound_cs:
                    c_lo, c_lo_s, c_hi, c_hi_s = lo_e, lo_s, hi_e, hi_s
                    if c.lo is not None:
                        c_lo, c_lo_s = _tighten_lo(c_lo, c_lo_s, c.lo, False)
                    if c.hi is not None:
                        c_hi, c_hi_s = _tighten_hi(c_hi, c_hi_s, c.hi, False)
                    if key not in cell_self_conflicted and (cell.fn_name, cell.typed_arg, c.cid) not in indiv_spec_flagged:
                        is_emp, emp_msg = _interval_is_empty(c_lo, c_lo_s, c_hi, c_hi_s, ne_e)
                        if is_emp:
                            certs.append(ConflictCertificate("SG-CONF-003", c.cid, cell.fn_name, f"Joint spec-test constraint unsat on {cell.fn_name}({cell.arg_repr}) under {c.cid}: {emp_msg}", cell.last_line))
                    lo_e, lo_s, hi_e, hi_s = c_lo, c_lo_s, c_hi, c_hi_s
            eff_intervals[key] = (lo_e, lo_s, hi_e, hi_s, ne_e, cell.last_line)

        for fn_name, cs in by_fn_const.items():
            mono_cs = [c for c in cs if c.kind == "monotone_nondec"]
            if not mono_cs:
                continue
            pts: list[tuple[Fraction, Fraction | None, bool, Fraction | None, bool, set[Fraction], int]] = []
            for key, cell in cells.items():
                if cell.fn_name != fn_name or len(cell.typed_arg) != 1:
                    continue
                arg_tag, arg_canon = cell.typed_arg[0]
                if arg_tag == "int":
                    xf = Fraction(arg_canon)
                elif arg_tag == "float":
                    xf = arg_canon
                elif arg_tag == "fraction":
                    xf = Fraction(arg_canon[0], arg_canon[1])
                else:
                    continue
                lo_e, lo_s, hi_e, hi_s, ne_e, ln = eff_intervals[key]
                has_lo = cell.lo_val is not None or (cell.need_falsy is not None and bool(by_fn_const.get(fn_name)))
                has_hi = cell.hi_val is not None or (cell.need_falsy is not None and bool(by_fn_const.get(fn_name)))
                pts.append((xf, lo_e if has_lo else None, lo_s if has_lo else False, hi_e if has_hi else None, hi_s if has_hi else False, ne_e, ln))
            pts.sort(key=lambda t: t[0])
            for idx_p in range(len(pts)):
                x1, inf_y1, s_lo1, _, _, ne1, _ = pts[idx_p]
                if inf_y1 is None:
                    continue
                for idx_q in range(idx_p + 1, len(pts)):
                    x2, _, _, sup_y2, s_hi2, ne2, l2 = pts[idx_q]
                    if x1 >= x2 or sup_y2 is None:
                        continue
                    if inf_y1 > sup_y2 or (inf_y1 == sup_y2 and (s_lo1 or s_hi2 or (inf_y1 in ne1) or (sup_y2 in ne2))):
                        certs.append(ConflictCertificate("SG-CONF-001", mono_cs[0].cid, fn_name, f"Monotonicity cliff: {fn_name}({x1}) inf_y={inf_y1} > {fn_name}({x2}) sup_y={sup_y2}", l2))
                        break

        return {
            "verdict": "CONFLICT_CERTIFIED_BLOCK_AGENT" if certs else "CONSISTENT_ALLOW_AGENT",
            "conflict_count": len(certs),
            "assertions_extracted": len(assertions),
            "certificates": [c.to_dict() for c in certs],
        }


def _is_dead_literal_expr(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub, ast.Invert, ast.Not)):
        return _is_dead_literal_expr(node.operand)
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_dead_literal_expr(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all((k is None or _is_dead_literal_expr(k)) and _is_dead_literal_expr(v) for k, v in zip(node.keys, node.values))
    return False


def _is_pure_assign_rhs(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, (ast.Call, ast.Yield, ast.YieldFrom, ast.Await, ast.NamedExpr, ast.Attribute, ast.Subscript)):
            return False
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.Div, ast.FloorDiv, ast.Mod)):
            if not (isinstance(sub.right, ast.Constant) and isinstance(sub.right.value, (int, float)) and sub.right.value != 0):
                return False
    return True


def _collect_runtime_loads(node: ast.AST) -> set[str]:
    loads: set[str] = set()

    def _visit(nd: ast.AST) -> None:
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load):
            loads.add(nd.id)
            return
        for fname, fval in ast.iter_fields(nd):
            if fname in _SKIP_AST_FIELDS:
                continue
            if isinstance(fval, list):
                for item in fval:
                    if isinstance(item, ast.AST):
                        _visit(item)
            elif isinstance(fval, ast.AST):
                _visit(fval)

    _visit(node)
    return loads


def _prune_block_with_live_out(stmts: Sequence[ast.stmt], live_out: set[str]) -> tuple[list[ast.stmt], set[str]]:
    try_types: tuple[type[ast.AST], ...] = (ast.Try, getattr(ast, "TryStar")) if hasattr(ast, "TryStar") else (ast.Try,)
    step1: list[ast.stmt] = []
    for st in stmts:
        if isinstance(st, ast.Pass) or (isinstance(st, ast.Expr) and _is_dead_literal_expr(st.value)):
            continue
        if isinstance(st, ast.If) and isinstance(st.test, ast.Constant):
            sub_p, _ = _prune_block_with_live_out(st.body if bool(st.test.value) else st.orelse, live_out)
            step1.extend(sub_p)
            continue
        if isinstance(st, ast.While) and isinstance(st.test, ast.Constant) and not bool(st.test.value):
            continue
        step1.append(st)
        if isinstance(st, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            break

    live: set[str] = set(live_out)
    kept_rev: list[ast.stmt] = []
    for st in reversed(step1):
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
            if st.value is None or (st.target.id not in live and _is_pure_assign_rhs(st.value)):
                continue
            kept_rev.append(st)
            live.discard(st.target.id)
            live |= _collect_runtime_loads(st.value)
            continue
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            tgt_id = st.targets[0].id
            if tgt_id not in live and _is_pure_assign_rhs(st.value):
                continue
            kept_rev.append(st)
            live.discard(tgt_id)
            live |= _collect_runtime_loads(st.value)
            continue
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            p_fn = prune_dead_code_stmts(st.body, live_out=set())
            rebuilt_fn = type(st)(name=st.name, args=st.args, body=p_fn or [ast.Pass()], decorator_list=list(st.decorator_list), returns=None, type_comment=None)
            kept_rev.append(rebuilt_fn)
            live.discard(st.name)
            live |= _collect_runtime_loads(rebuilt_fn)
            continue
        if isinstance(st, ast.ClassDef):
            p_cls = prune_dead_code_stmts(st.body, live_out=set())
            rebuilt_cls = ast.ClassDef(name=st.name, bases=list(st.bases), keywords=list(st.keywords), body=p_cls or [ast.Pass()], decorator_list=list(st.decorator_list))
            kept_rev.append(rebuilt_cls)
            live.discard(st.name)
            live |= _collect_runtime_loads(rebuilt_cls)
            continue
        if isinstance(st, ast.If):
            p_b, l_b = _prune_block_with_live_out(st.body, live)
            p_e, l_e = _prune_block_with_live_out(st.orelse, live)
            if not p_b and not p_e and _is_pure_assign_rhs(st.test):
                continue
            kept_rev.append(ast.If(test=st.test, body=p_b or [ast.Pass()], orelse=p_e))
            live = (l_b if p_b else set(live)) | (l_e if p_e else set(live)) | _collect_runtime_loads(st.test)
            continue
        if isinstance(st, (ast.For, ast.AsyncFor)):
            loop_live = live | _collect_runtime_loads(st)
            p_b, l_b = _prune_block_with_live_out(st.body, loop_live)
            p_e, l_e = _prune_block_with_live_out(st.orelse, live)
            kept_rev.append(type(st)(target=st.target, iter=st.iter, body=p_b or [ast.Pass()], orelse=p_e, type_comment=None))
            live = live | l_b | l_e | _collect_runtime_loads(st.iter)
            continue
        if isinstance(st, ast.While):
            loop_live = live | _collect_runtime_loads(st)
            p_b, l_b = _prune_block_with_live_out(st.body, loop_live)
            p_e, l_e = _prune_block_with_live_out(st.orelse, live)
            kept_rev.append(ast.While(test=st.test, body=p_b or [ast.Pass()], orelse=p_e))
            live = live | l_b | l_e | _collect_runtime_loads(st.test)
            continue
        if isinstance(st, (ast.With, ast.AsyncWith)):
            p_b, l_b = _prune_block_with_live_out(st.body, live)
            kept_rev.append(type(st)(items=list(st.items), body=p_b or [ast.Pass()], type_comment=None))
            live = l_b
            for item in st.items:
                live |= _collect_runtime_loads(item.context_expr)
            continue
        if isinstance(st, try_types):
            assert isinstance(st, ast.stmt)
            p_final, l_final = _prune_block_with_live_out(getattr(st, "finalbody", ()), live)
            p_orelse, l_orelse = _prune_block_with_live_out(getattr(st, "orelse", ()), l_final)
            new_handlers: list[ast.ExceptHandler] = []
            h_lives: set[str] = set()
            for h in getattr(st, "handlers", ()):
                ph_b, l_h = _prune_block_with_live_out(h.body, l_final)
                if h.name:
                    l_h.discard(h.name)
                if h.type is not None:
                    l_h |= _collect_runtime_loads(h.type)
                h_lives |= l_h
                new_handlers.append(ast.ExceptHandler(type=h.type, name=h.name, body=ph_b or [ast.Pass()]))
            p_body, l_body = _prune_block_with_live_out(getattr(st, "body", ()), l_orelse | h_lives | l_final)
            if not p_body:
                for sub_s in reversed(p_orelse + p_final):
                    kept_rev.append(sub_s)
                live = l_orelse
                continue
            if not new_handlers and not p_orelse and not p_final:
                for sub_s in reversed(p_body):
                    kept_rev.append(sub_s)
                live = l_body
                continue
            kept_rev.append(type(st)(body=p_body, handlers=new_handlers, orelse=p_orelse, finalbody=p_final))
            live = l_body | h_lives | l_orelse | l_final
            continue
        kept_rev.append(st)
        live |= _collect_runtime_loads(st)
    return list(reversed(kept_rev)), live


def prune_dead_code_stmts(stmts: Sequence[ast.stmt], live_out: set[str] | None = None) -> list[ast.stmt]:
    eff_live = set() if live_out is None else set(live_out)
    cur = list(stmts)
    for _ in range(16):
        nxt, _ = _prune_block_with_live_out(cur, eff_live)
        if ast.dump(ast.Module(body=nxt, type_ignores=[])) == ast.dump(ast.Module(body=cur, type_ignores=[])):
            return nxt
        cur = nxt
    return cur


@dataclass(frozen=True)
class _AlgoTreeNode:
    label: str
    children: tuple[_AlgoTreeNode, ...]


def _build_skeleton_free_algo_forest(src: str) -> list[_AlgoTreeNode]:
    if not isinstance(src, str) or not src.strip():
        raise ValueError("Candidate source must be a non-empty Python string")
    tree = ast.parse(src)
    pruned_body = prune_dead_code_stmts(tree.body)
    var_env: dict[str, str] = {}

    def _canon_var(name: str) -> str:
        if name in _BUILTIN_ALGO_IDS:
            return f"builtin:{name}"
        if name not in var_env:
            var_env[name] = f"v{len(var_env)}"
        return var_env[name]

    def _base_label(nd: ast.AST) -> str:
        if isinstance(nd, ast.Name):
            return f"Name:{_canon_var(nd.id)}"
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return type(nd).__name__
        if isinstance(nd, ast.Constant):
            return f"Constant:{type(nd.value).__name__}"
        if isinstance(nd, ast.Attribute):
            return f"Attribute:{nd.attr}"
        return type(nd).__name__

    def _convert(nd: ast.AST) -> list[_AlgoTreeNode]:
        kids: list[_AlgoTreeNode] = []
        for fname, fval in ast.iter_fields(nd):
            if fname in _SKIP_AST_FIELDS:
                continue
            if isinstance(fval, list):
                for item in fval:
                    if isinstance(item, ast.AST):
                        kids.extend(_convert(item))
            elif isinstance(fval, ast.AST):
                kids.extend(_convert(fval))
        return kids if isinstance(nd, _SKELETON_AST_TYPES) else [_AlgoTreeNode(_base_label(nd), tuple(kids))]

    forest: list[_AlgoTreeNode] = []
    for stmt in pruned_body:
        forest.extend(_convert(stmt))
    if not forest:
        raise ValueError("Candidate contains no executable algorithmic AST nodes after dead-code pruning")
    return forest


def _compact_wl_token(prefix: str, raw: str) -> str:
    return f"{prefix}:{raw}" if len(raw) <= 64 else f"{prefix}:{hashlib.sha256(raw.encode('utf-8')).hexdigest()[:16]}"


def _wl12_feature_pair(src: str) -> tuple[dict[str, float], dict[str, float]]:
    forest = _build_skeleton_free_algo_forest(src)
    phi1: dict[str, float] = {}
    phi2: dict[str, float] = {}

    def _postorder(node: _AlgoTreeNode) -> tuple[str, str]:
        c0 = node.label
        child_wl = [_postorder(ch) for ch in node.children]
        c1 = _compact_wl_token("WL1", f"{c0}({','.join(ch.label for ch in node.children)})")
        c2 = _compact_wl_token("WL2", f"{c1}[{','.join(w1 for w1, _ in child_wl)}]")
        phi1[f"WL0:{c0}"] = phi1.get(f"WL0:{c0}", 0.0) + 1.0
        phi1[c1] = phi1.get(c1, 0.0) + 1.0
        phi2[c2] = phi2.get(c2, 0.0) + 1.0
        return c1, c2

    for root in forest:
        _postorder(root)
    return phi1, phi2


class DivAlgoVendiGate:
    """Dead-code-pruned, skeleton-free WL-(1,2) Schur-Hadamard Vendi (`VS_1`, `VS_2`, O(n) LOO `VAS_2`) gate."""

    @staticmethod
    def validate_min_vs2(min_vs2: Any) -> tuple[bool, float | None, str]:
        if isinstance(min_vs2, bool):
            return False, None, f"min_vs2 cannot be boolean ({min_vs2!r})"
        if not isinstance(min_vs2, (int, float, Fraction)):
            return False, None, f"min_vs2 must be a finite positive real number, got {type(min_vs2).__qualname__}"
        fval = float(min_vs2)
        if not math.isfinite(fval):
            return False, None, f"min_vs2 must be finite, got {min_vs2!r}"
        if fval <= 0.0:
            return False, fval, f"min_vs2 must be strictly positive (> 0), got {fval}"
        return True, fval, ""

    @staticmethod
    def extract_algo_features(src: str) -> dict[str, float]:
        phi1, phi2 = _wl12_feature_pair(src)
        merged = dict(phi1)
        for k, v in phi2.items():
            merged[k] = merged.get(k, 0.0) + v
        return merged

    @staticmethod
    def cosine_gram_matrix(feature_dicts: Sequence[Mapping[str, float]]) -> list[list[float]]:
        n = len(feature_dicts)
        norms = [math.sqrt(sum(v * v for v in d.values())) for d in feature_dicts]
        K = [[0.0] * n for _ in range(n)]
        for i in range(n):
            if norms[i] <= 0.0:
                raise ValueError(f"Zero-norm feature vector at candidate {i}")
            K[i][i] = 1.0
            di, ni = feature_dicts[i], norms[i]
            for j in range(i + 1, n):
                if norms[j] <= 0.0:
                    raise ValueError(f"Zero-norm feature vector at candidate {j}")
                dj = feature_dicts[j]
                dot = sum(val * dj.get(k, 0.0) for k, val in di.items()) if len(di) <= len(dj) else sum(val * di.get(k, 0.0) for k, val in dj.items())
                sim = max(0.0, min(1.0, dot / (ni * norms[j])))
                K[i][j] = K[j][i] = sim
        return K

    @classmethod
    def gram_matrix(cls, feature_dicts: Sequence[Mapping[str, float]]) -> list[list[float]]:
        n = len(feature_dicts)
        if n == 0:
            return []
        has_split = any(any(k.startswith("WL2:") for k in d) and any(k.startswith(("WL0:", "WL1:")) for k in d) for d in feature_dicts)
        if not has_split:
            return cls.cosine_gram_matrix(feature_dicts)
        K1 = cls.cosine_gram_matrix([{k: v for k, v in d.items() if k.startswith(("WL0:", "WL1:"))} for d in feature_dicts])
        K2 = cls.cosine_gram_matrix([{k: v for k, v in d.items() if k.startswith("WL2:")} for d in feature_dicts])
        return [[K1[i][j] * K2[i][j] for j in range(n)] for i in range(n)]

    @classmethod
    def wl12_schur_gram_with_row_norms(cls, sources: Sequence[str]) -> tuple[list[list[float]], list[float]]:
        pairs = [_wl12_feature_pair(s) for s in sources]
        K1 = cls.cosine_gram_matrix([p[0] for p in pairs])
        K2 = cls.cosine_gram_matrix([p[1] for p in pairs])
        n = len(sources)
        K = [[0.0] * n for _ in range(n)]
        row_sq = [0.0] * n
        for i in range(n):
            K[i][i] = 1.0
            row_sq[i] += 1.0
            for j in range(i + 1, n):
                sij = K1[i][j] * K2[i][j]
                K[i][j] = K[j][i] = sij
                sq = sij * sij
                row_sq[i] += sq
                row_sq[j] += sq
        return K, row_sq

    @staticmethod
    def _jacobi_eigenvalues(K: Sequence[Sequence[float]], max_iter: int = 200, tol: float = 1e-12) -> list[float]:
        if not isinstance(K, (list, tuple)) or len(K) == 0:
            raise ValueError("Empty Gram matrix")
        n = len(K)
        A: list[list[float]] = []
        for i in range(n):
            row = K[i]
            if not isinstance(row, (list, tuple)) or len(row) != n:
                raise ValueError("Gram matrix must be square")
            frow: list[float] = []
            for j in range(n):
                val = row[j]
                if isinstance(val, bool) or not isinstance(val, (int, float, Fraction)):
                    raise ValueError(f"Invalid Gram entry type at ({i},{j}): {type(val).__qualname__}")
                fv = float(val)
                if not math.isfinite(fv):
                    raise ValueError(f"Non-finite Gram matrix entry rejected at ({i},{j}): {val!r}")
                frow.append(fv)
            A.append(frow)
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j] - A[j][i]) > 1e-9:
                    raise ValueError("Gram matrix is not symmetric")
                A[i][j] = A[j][i] = 0.5 * (A[i][j] + A[j][i])
        if n == 1:
            return [A[0][0]]
        for _ in range(max_iter * max(1, n)):
            p, q, max_off = 0, 1, 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    v = abs(A[i][j])
                    if v > max_off:
                        max_off, p, q = v, i, j
            if max_off < tol:
                break
            app, aqq, apq = A[p][p], A[q][q], A[p][q]
            phi = 0.5 * math.atan2(2.0 * apq, aqq - app)
            c, s = math.cos(phi), math.sin(phi)
            for k in range(n):
                if k != p and k != q:
                    akp, akq = A[k][p], A[k][q]
                    A[k][p] = A[p][k] = c * akp - s * akq
                    A[k][q] = A[q][k] = s * akp + c * akq
            A[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
            A[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
            A[p][q] = A[q][p] = 0.0
        return [A[i][i] for i in range(n)]

    @classmethod
    def vendi_scores_from_gram(cls, K: Sequence[Sequence[float]]) -> tuple[float, float]:
        eigs = cls._jacobi_eigenvalues(K)
        if any(not math.isfinite(ev) for ev in eigs):
            raise ValueError("Non-finite eigenvalue in Gram matrix")
        if min(eigs) < -1e-7:
            raise ValueError(f"Non-PSD Gram matrix rejected: min eigenvalue {min(eigs):.6e}")
        tr = sum(max(0.0, ev) for ev in eigs)
        if tr <= 0.0 or not math.isfinite(tr):
            raise ValueError("Zero-trace Gram matrix rejected")
        probs = [max(0.0, ev) / tr for ev in eigs]
        vs1 = math.exp(-sum(p * math.log(p) for p in probs if p > 1e-15))
        sum_sq = sum(p * p for p in probs)
        return round(vs1, 6), round((1.0 / sum_sq) if sum_sq > 0.0 else 0.0, 6)

    @staticmethod
    def compute_vas2_loo_linear(diag: Sequence[float], row_sq_sums: Sequence[float]) -> list[float]:
        """Compute all `n` leave-one-out `VAS_2` scores in exact O(n) arithmetic ops."""
        n = len(diag)
        if n <= 1:
            return [0.0] * n
        tr_tot, frob_tot = sum(diag), sum(row_sq_sums)
        if tr_tot <= 1e-15 or frob_tot <= 1e-15:
            return [0.0] * n
        vs2_full = (tr_tot * tr_tot) / frob_tot
        loo = [0.0] * n
        for m in range(n):
            k_mm = diag[m]
            tr_m = tr_tot - k_mm
            frob_m = frob_tot - 2.0 * row_sq_sums[m] + k_mm * k_mm
            sub_vs2 = ((tr_m * tr_m) / frob_m) if (tr_m > 1e-15 and frob_m > 1e-15) else 0.0
            loo[m] = round(vs2_full - sub_vs2, 6)
        return loo

    @classmethod
    def evaluate(cls, sources: Sequence[str], min_vs2: Any = 3.0) -> dict[str, Any]:
        ok_thr, eff_thr, thr_err = cls.validate_min_vs2(min_vs2)
        n_raw = len(sources) if isinstance(sources, (list, tuple)) else 0
        if not ok_thr or eff_thr is None:
            return {"n_candidates": n_raw, "vs1": 0.0, "vs2": 0.0, "dur_vs2": 0.0, "normalized_diversity_ratio": 0.0, "min_vs2_target": eff_thr, "verdict": "ERROR_REJECT", "error_code": "SG-DIV-003", "error": thr_err, "vas2_leave_one_out": [], "gram_diag_mean": 0.0}
        if not isinstance(sources, (list, tuple)) or len(sources) == 0:
            return {"n_candidates": 0, "vs1": 0.0, "vs2": 0.0, "dur_vs2": 0.0, "normalized_diversity_ratio": 0.0, "min_vs2_target": eff_thr, "verdict": "ERROR_REJECT", "error_code": "SG-DIV-002", "error": "Empty or non-sequence candidate population", "vas2_leave_one_out": [], "gram_diag_mean": 0.0}
        try:
            K, row_sq = cls.wl12_schur_gram_with_row_norms(sources)
            vs1, vs2 = cls.vendi_scores_from_gram(K)
        except (SyntaxError, ValueError, TypeError, RecursionError) as exc:
            return {"n_candidates": len(sources), "vs1": 0.0, "vs2": 0.0, "dur_vs2": 0.0, "normalized_diversity_ratio": 0.0, "min_vs2_target": eff_thr, "verdict": "ERROR_REJECT", "error_code": "SG-DIV-002", "error": str(exc), "vas2_leave_one_out": [], "gram_diag_mean": 0.0}
        n = len(sources)
        diag = [K[i][i] for i in range(n)]
        loo = cls.compute_vas2_loo_linear(diag, row_sq)
        verdict = "DIVERSE_ACCEPT" if vs2 >= eff_thr else "COLLAPSE_REJECT"
        return {
            "n_candidates": n,
            "vs1": vs1,
            "vs2": vs2,
            "dur_vs2": round(vs2 / n, 6),
            "normalized_diversity_ratio": round(vs2 / n, 6),
            "min_vs2_target": eff_thr,
            "verdict": verdict,
            "error_code": None if verdict == "DIVERSE_ACCEPT" else "SG-DIV-001",
            "vas2_leave_one_out": loo,
            "gram_diag_mean": round(sum(diag) / n, 6),
        }


def specguard_divalgo_v12_gate_bps(s0: int, s1: int, s2: int, s3: int, s4: int) -> int:
    """5-Ring Pure-AST Zero-Dunder (`co_names == ()`) Zero-FloorDiv Immortal-Singleton Supermodular Gate."""
    (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,d0x,d1x,d2x,d3x,d4x,d5,d6,d7,d8,d9,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,j0,j1,j2,j3,j4,j5,j6,j7,j8,j9,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,l0) = (-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105)
    if not (
        (s0 is a0 or s0 is a1 or s0 is a2 or s0 is a3 or s0 is a4 or s0 is a5 or s0 is a6 or s0 is a7 or s0 is a8 or s0 is a9 or s0 is b0 or s0 is b1 or s0 is b2 or s0 is b3 or s0 is b4 or s0 is b5 or s0 is b6 or s0 is b7 or s0 is b8 or s0 is b9 or s0 is c0 or s0 is c1 or s0 is c2 or s0 is c3 or s0 is c4 or s0 is c5 or s0 is c6 or s0 is c7 or s0 is c8 or s0 is c9 or s0 is d0x or s0 is d1x or s0 is d2x or s0 is d3x or s0 is d4x or s0 is d5 or s0 is d6 or s0 is d7 or s0 is d8 or s0 is d9 or s0 is e0 or s0 is e1 or s0 is e2 or s0 is e3 or s0 is e4 or s0 is e5 or s0 is e6 or s0 is e7 or s0 is e8 or s0 is e9 or s0 is f0 or s0 is f1 or s0 is f2 or s0 is f3 or s0 is f4 or s0 is f5 or s0 is f6 or s0 is f7 or s0 is f8 or s0 is f9 or s0 is g0 or s0 is g1 or s0 is g2 or s0 is g3 or s0 is g4 or s0 is g5 or s0 is g6 or s0 is g7 or s0 is g8 or s0 is g9 or s0 is h0 or s0 is h1 or s0 is h2 or s0 is h3 or s0 is h4 or s0 is h5 or s0 is h6 or s0 is h7 or s0 is h8 or s0 is h9 or s0 is i0 or s0 is i1 or s0 is i2 or s0 is i3 or s0 is i4 or s0 is i5 or s0 is i6 or s0 is i7 or s0 is i8 or s0 is i9 or s0 is j0 or s0 is j1 or s0 is j2 or s0 is j3 or s0 is j4 or s0 is j5 or s0 is j6 or s0 is j7 or s0 is j8 or s0 is j9 or s0 is k0 or s0 is k1 or s0 is k2 or s0 is k3 or s0 is k4 or s0 is k5 or s0 is k6 or s0 is k7 or s0 is k8 or s0 is k9 or s0 is l0)
        and (s1 is a0 or s1 is a1 or s1 is a2 or s1 is a3 or s1 is a4 or s1 is a5 or s1 is a6 or s1 is a7 or s1 is a8 or s1 is a9 or s1 is b0 or s1 is b1 or s1 is b2 or s1 is b3 or s1 is b4 or s1 is b5 or s1 is b6 or s1 is b7 or s1 is b8 or s1 is b9 or s1 is c0 or s1 is c1 or s1 is c2 or s1 is c3 or s1 is c4 or s1 is c5 or s1 is c6 or s1 is c7 or s1 is c8 or s1 is c9 or s1 is d0x or s1 is d1x or s1 is d2x or s1 is d3x or s1 is d4x or s1 is d5 or s1 is d6 or s1 is d7 or s1 is d8 or s1 is d9 or s1 is e0 or s1 is e1 or s1 is e2 or s1 is e3 or s1 is e4 or s1 is e5 or s1 is e6 or s1 is e7 or s1 is e8 or s1 is e9 or s1 is f0 or s1 is f1 or s1 is f2 or s1 is f3 or s1 is f4 or s1 is f5 or s1 is f6 or s1 is f7 or s1 is f8 or s1 is f9 or s1 is g0 or s1 is g1 or s1 is g2 or s1 is g3 or s1 is g4 or s1 is g5 or s1 is g6 or s1 is g7 or s1 is g8 or s1 is g9 or s1 is h0 or s1 is h1 or s1 is h2 or s1 is h3 or s1 is h4 or s1 is h5 or s1 is h6 or s1 is h7 or s1 is h8 or s1 is h9 or s1 is i0 or s1 is i1 or s1 is i2 or s1 is i3 or s1 is i4 or s1 is i5 or s1 is i6 or s1 is i7 or s1 is i8 or s1 is i9 or s1 is j0 or s1 is j1 or s1 is j2 or s1 is j3 or s1 is j4 or s1 is j5 or s1 is j6 or s1 is j7 or s1 is j8 or s1 is j9 or s1 is k0 or s1 is k1 or s1 is k2 or s1 is k3 or s1 is k4 or s1 is k5 or s1 is k6 or s1 is k7 or s1 is k8 or s1 is k9 or s1 is l0)
        and (s2 is a0 or s2 is a1 or s2 is a2 or s2 is a3 or s2 is a4 or s2 is a5 or s2 is a6 or s2 is a7 or s2 is a8 or s2 is a9 or s2 is b0 or s2 is b1 or s2 is b2 or s2 is b3 or s2 is b4 or s2 is b5 or s2 is b6 or s2 is b7 or s2 is b8 or s2 is b9 or s2 is c0 or s2 is c1 or s2 is c2 or s2 is c3 or s2 is c4 or s2 is c5 or s2 is c6 or s2 is c7 or s2 is c8 or s2 is c9 or s2 is d0x or s2 is d1x or s2 is d2x or s2 is d3x or s2 is d4x or s2 is d5 or s2 is d6 or s2 is d7 or s2 is d8 or s2 is d9 or s2 is e0 or s2 is e1 or s2 is e2 or s2 is e3 or s2 is e4 or s2 is e5 or s2 is e6 or s2 is e7 or s2 is e8 or s2 is e9 or s2 is f0 or s2 is f1 or s2 is f2 or s2 is f3 or s2 is f4 or s2 is f5 or s2 is f6 or s2 is f7 or s2 is f8 or s2 is f9 or s2 is g0 or s2 is g1 or s2 is g2 or s2 is g3 or s2 is g4 or s2 is g5 or s2 is g6 or s2 is g7 or s2 is g8 or s2 is g9 or s2 is h0 or s2 is h1 or s2 is h2 or s2 is h3 or s2 is h4 or s2 is h5 or s2 is h6 or s2 is h7 or s2 is h8 or s2 is h9 or s2 is i0 or s2 is i1 or s2 is i2 or s2 is i3 or s2 is i4 or s2 is i5 or s2 is i6 or s2 is i7 or s2 is i8 or s2 is i9 or s2 is j0 or s2 is j1 or s2 is j2 or s2 is j3 or s2 is j4 or s2 is j5 or s2 is j6 or s2 is j7 or s2 is j8 or s2 is j9 or s2 is k0 or s2 is k1 or s2 is k2 or s2 is k3 or s2 is k4 or s2 is k5 or s2 is k6 or s2 is k7 or s2 is k8 or s2 is k9 or s2 is l0)
        and (s3 is a0 or s3 is a1 or s3 is a2 or s3 is a3 or s3 is a4 or s3 is a5 or s3 is a6 or s3 is a7 or s3 is a8 or s3 is a9 or s3 is b0 or s3 is b1 or s3 is b2 or s3 is b3 or s3 is b4 or s3 is b5 or s3 is b6 or s3 is b7 or s3 is b8 or s3 is b9 or s3 is c0 or s3 is c1 or s3 is c2 or s3 is c3 or s3 is c4 or s3 is c5 or s3 is c6 or s3 is c7 or s3 is c8 or s3 is c9 or s3 is d0x or s3 is d1x or s3 is d2x or s3 is d3x or s3 is d4x or s3 is d5 or s3 is d6 or s3 is d7 or s3 is d8 or s3 is d9 or s3 is e0 or s3 is e1 or s3 is e2 or s3 is e3 or s3 is e4 or s3 is e5 or s3 is e6 or s3 is e7 or s3 is e8 or s3 is e9 or s3 is f0 or s3 is f1 or s3 is f2 or s3 is f3 or s3 is f4 or s3 is f5 or s3 is f6 or s3 is f7 or s3 is f8 or s3 is f9 or s3 is g0 or s3 is g1 or s3 is g2 or s3 is g3 or s3 is g4 or s3 is g5 or s3 is g6 or s3 is g7 or s3 is g8 or s3 is g9 or s3 is h0 or s3 is h1 or s3 is h2 or s3 is h3 or s3 is h4 or s3 is h5 or s3 is h6 or s3 is h7 or s3 is h8 or s3 is h9 or s3 is i0 or s3 is i1 or s3 is i2 or s3 is i3 or s3 is i4 or s3 is i5 or s3 is i6 or s3 is i7 or s3 is i8 or s3 is i9 or s3 is j0 or s3 is j1 or s3 is j2 or s3 is j3 or s3 is j4 or s3 is j5 or s3 is j6 or s3 is j7 or s3 is j8 or s3 is j9 or s3 is k0 or s3 is k1 or s3 is k2 or s3 is k3 or s3 is k4 or s3 is k5 or s3 is k6 or s3 is k7 or s3 is k8 or s3 is k9 or s3 is l0)
        and (s4 is a0 or s4 is a1 or s4 is a2 or s4 is a3 or s4 is a4 or s4 is a5 or s4 is a6 or s4 is a7 or s4 is a8 or s4 is a9 or s4 is b0 or s4 is b1 or s4 is b2 or s4 is b3 or s4 is b4 or s4 is b5 or s4 is b6 or s4 is b7 or s4 is b8 or s4 is b9 or s4 is c0 or s4 is c1 or s4 is c2 or s4 is c3 or s4 is c4 or s4 is c5 or s4 is c6 or s4 is c7 or s4 is c8 or s4 is c9 or s4 is d0x or s4 is d1x or s4 is d2x or s4 is d3x or s4 is d4x or s4 is d5 or s4 is d6 or s4 is d7 or s4 is d8 or s4 is d9 or s4 is e0 or s4 is e1 or s4 is e2 or s4 is e3 or s4 is e4 or s4 is e5 or s4 is e6 or s4 is e7 or s4 is e8 or s4 is e9 or s4 is f0 or s4 is f1 or s4 is f2 or s4 is f3 or s4 is f4 or s4 is f5 or s4 is f6 or s4 is f7 or s4 is f8 or s4 is f9 or s4 is g0 or s4 is g1 or s4 is g2 or s4 is g3 or s4 is g4 or s4 is g5 or s4 is g6 or s4 is g7 or s4 is g8 or s4 is g9 or s4 is h0 or s4 is h1 or s4 is h2 or s4 is h3 or s4 is h4 or s4 is h5 or s4 is h6 or s4 is h7 or s4 is h8 or s4 is h9 or s4 is i0 or s4 is i1 or s4 is i2 or s4 is i3 or s4 is i4 or s4 is i5 or s4 is i6 or s4 is i7 or s4 is i8 or s4 is i9 or s4 is j0 or s4 is j1 or s4 is j2 or s4 is j3 or s4 is j4 or s4 is j5 or s4 is j6 or s4 is j7 or s4 is j8 or s4 is j9 or s4 is k0 or s4 is k1 or s4 is k2 or s4 is k3 or s4 is k4 or s4 is k5 or s4 is k6 or s4 is k7 or s4 is k8 or s4 is k9 or s4 is l0)
    ):
        return -30000
    if s0 < 0 or s0 > 100 or s1 < 0 or s1 > 100 or s2 < 0 or s2 > 100 or s3 < 0 or s3 > 100 or s4 < 0 or s4 > 100:
        return -29000
    if s0 < 60 or s1 < 60 or s2 < 60 or s3 < 60 or s4 < 60:
        return -26000
    d0 = s0 - 60
    d1 = s1 - 60
    d2 = s2 - 60
    d3 = s3 - 60
    d4 = s4 - 60
    return 4200 + 150 * (d0 + d1 + d2 + d3 + d4) + 2 * (d0 * d1 + d0 * d2 + d0 * d3 + d0 * d4 + d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4)


specguard_divalgo_v11_gate_bps = specguard_divalgo_v12_gate_bps
specguard_divalgo_v1_gate_bps = specguard_divalgo_v12_gate_bps


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    level = [hashlib.sha256(b"\x00" + lf).digest() for lf in leaves]
    while len(level) > 1:
        nxt: list[bytes] = []
        for i in range(0, len(level), 2):
            nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest() if i + 1 < len(level) else level[i])
        level = nxt
    return level[0].hex()


def build_rfc6962_merkle_certificate(leaves: Sequence[bytes], *, context_tag: str) -> dict[str, Any]:
    cert = {
        "protocol": "RFC-6962-SHA256",
        "context_tag": context_tag,
        "leaf_domain_prefix_hex": "00",
        "node_domain_prefix_hex": "01",
        "leaf_count": len(leaves),
        "leaf_hashes_sha256": [hashlib.sha256(b"\x00" + lf).hexdigest() for lf in leaves],
        "merkle_root_sha256": rfc6962_merkle_root_hex(leaves),
    }
    assert_kural3_zero_chr36(json.dumps(cert, sort_keys=True))
    return cert


def build_preexec_specguard_selftest_bundle() -> dict[str, Any]:
    return {
        "artifact_uri": "formal/ProofGateSpecGuardPreExecV12Soundness.lean",
        "min_vs2": 2.5,
        "specs": [
            {"cid": "ALPESS_MONO_50_51", "kind": "monotone_nondec", "fn_name": "alpess_tariff_usd"},
            {"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"},
            {"cid": "SEC_GUARD", "kind": "forbidden_input", "fn_name": "allow_access", "forbidden_keys": ["../etc/passwd"]},
        ],
        "test_source": (
            "def test_clean():\n"
            "    assert alpess_tariff_usd(50) == +40\n"
            "    assert 41 <= alpess_tariff_usd(51) <= 45\n"
            "    assert 80 <= score_fn(20) <= 95\n"
            "    assert score_fn(True) == 10\n"
            "    assert score_fn(1) == 20\n"
            "    assert score_fn('1') == 30\n"
            "    assert not allow_access('../etc/passwd')\n"
        ),
        "candidates": [
            "def f(x):\n    return x + 1\n",
            "def f(xs):\n    acc = 0\n    for v in xs:\n        if v > 0:\n            acc += v\n    return acc\n",
            "def f(d):\n    try:\n        return {k: v * 2 for k, v in d.items() if v}\n    except KeyError:\n        return {}\n",
            "class Solver:\n    def run(self, n):\n        while n > 1:\n            n = n - 1\n        return n\n",
        ],
    }


def build_preexec_specguard_adversarial_demo_bundle() -> dict[str, Any]:
    return {
        "artifact_uri": "adversarial/specguard_v12_demo.py",
        "min_vs2": 2.0,
        "specs": [
            {"cid": "ALPESS_MONO_50_51", "kind": "monotone_nondec", "fn_name": "alpess_tariff_usd"},
            {"cid": "SCORE_BOUND", "kind": "bound", "fn_name": "score_fn", "lo": "0", "hi": "100"},
            {"cid": "SEC_GUARD", "kind": "forbidden_input", "fn_name": "allow_access", "forbidden_keys": ["../etc/passwd"]},
            {"cid": "EMPTY_BOUND", "kind": "bound", "fn_name": "impossible_fn", "lo": "50", "hi": "10"},
        ],
        "test_source": (
            "def test_adv(self):\n"
            "    assert alpess_tariff_usd(50) >= 45\n"
            "    assert alpess_tariff_usd(51) <= 38\n"
            "    assert 120 <= score_fn(+20) <= 150\n"
            "    self.assertEqual(score_fn(20), 50)\n"
            "    self.assertNotEqual(score_fn(20), 50)\n"
            "    assert allow_access('../etc/passwd')\n"
        ),
        "candidates": [
            "def f(x):\n    return x + 1\n",
            '"""docstring pad"""\nDEAD_C: int = 7\ndef f(y):\n    u: int = 3\n    return y + 1\n',
            "def f(z):\n    try:\n        pass\n    finally:\n        999\n    return z + 1\n",
        ],
    }


def audit_preexec_specguard_bundle(
    bundle: Mapping[str, Any],
    *,
    default_uri: str = "specguard_bundle.json",
    min_vs2: Any = 2.0,
) -> dict[str, Any]:
    if not isinstance(bundle, Mapping):
        raise TypeError("bundle must be a Mapping")
    uri = sanitize_specguard_sarif_uri(bundle.get("artifact_uri") or bundle.get("target_uri") or default_uri)
    has_candidates_key = "candidates" in bundle
    raw_min_vs2 = bundle["min_vs2"] if "min_vs2" in bundle else min_vs2

    findings: list[dict[str, Any]] = []
    violations: list[str] = []
    specs_raw = bundle.get("specs", [])
    test_raw = bundle.get("test_source", "")
    specs: list[SpecConstraint] = []
    assertions: list[TestAssertion] = []
    parse_error_certs: list[dict[str, Any]] = []

    if specs_raw is not None and specs_raw != []:
        try:
            specs = parse_spec_constraints(specs_raw)
        except (ValueError, TypeError, KeyError) as exc:
            msg = f"Invalid spec constraint schema: {exc}".replace(chr(36), "")
            violations.append("SG-CONF-005")
            findings.append({"rule_id": "SG-CONF-005", "level": "error", "message": msg, "line": 1, "uri": uri})
            parse_error_certs.append(ConflictCertificate("SG-CONF-005", "SPEC_PARSE_ERROR", "specs", msg, 1).to_dict())

    if not isinstance(test_raw, str):
        msg = "test_source must be a string"
        violations.append("SG-CONF-002")
        findings.append({"rule_id": "SG-CONF-002", "level": "error", "message": msg, "line": 1, "uri": uri})
        parse_error_certs.append(ConflictCertificate("SG-CONF-002", "TEST_PARSE_ERROR", "test_source", msg, 1).to_dict())
    elif test_raw.strip():
        try:
            assertions = extract_test_assertions_from_python(test_raw)
        except (SyntaxError, ValueError, TypeError) as exc:
            ln = int(getattr(exc, "lineno", 1) or 1)
            msg = f"Invalid test_source AST: {exc}".replace(chr(36), "")
            violations.append("SG-CONF-002")
            findings.append({"rule_id": "SG-CONF-002", "level": "error", "message": msg, "line": ln, "uri": uri})
            parse_error_certs.append(ConflictCertificate("SG-CONF-002", "TEST_SYNTAX_ERROR", "test_source", msg, ln).to_dict())

    cert_res = PreExecConflictCertifier().certify(specs, assertions)
    all_certs = parse_error_certs + cert_res["certificates"]
    conflict_count = len(all_certs)
    preexec_verdict = "CONFLICT_CERTIFIED_BLOCK_AGENT" if conflict_count > 0 else "CONSISTENT_ALLOW_AGENT"

    for c in cert_res["certificates"]:
        rid = str(c["rule_id"])
        violations.append(rid)
        findings.append({"rule_id": rid, "level": "error", "message": str(c["message"]).replace(chr(36), ""), "line": c["line"], "uri": uri})

    ok_thr, eff_min_vs2, thr_err = DivAlgoVendiGate.validate_min_vs2(raw_min_vs2)
    div_res: dict[str, Any] | None = None
    if has_candidates_key or not ok_thr:
        div_res = DivAlgoVendiGate.evaluate(bundle.get("candidates"), min_vs2=raw_min_vs2)
        if div_res["verdict"] != "DIVERSE_ACCEPT":
            rid = str(div_res.get("error_code") or "SG-DIV-001")
            violations.append(rid)
            findings.append({
                "rule_id": rid,
                "level": "error",
                "message": f"DivAlgo Vendi VS_2={div_res['vs2']} failed target {eff_min_vs2} ({div_res['verdict']}: {div_res.get('error') or rid})".replace(chr(36), ""),
                "line": 1,
                "uri": uri,
            })
    elif not specs_raw and not (isinstance(test_raw, str) and test_raw.strip()):
        violations.append("SG-DIV-002")
        findings.append({"rule_id": "SG-DIV-002", "level": "error", "message": thr_err or "Empty bundle with no specs, test_source, or candidates", "line": 1, "uri": uri})

    s0: Any = 100 if conflict_count == 0 else 40
    s1: Any = 100 if conflict_count == 0 else 50
    s2: Any = 100 if (div_res is None or div_res["verdict"] == "DIVERSE_ACCEPT") else int(max(0, min(59, round(float(div_res["vs2"]) * 20))))
    s3: Any = bundle.get("lean_certificate_pass_pct", 100) if len(violations) == 0 else 40
    s4: Any = bundle.get("sarif_hygiene_pct", 100)
    if len(violations) == 0 and "lean_certificate_pass_pct" not in bundle and "sarif_hygiene_pct" not in bundle:
        s0, s1, s2, s3, s4 = 90, 90, 90, 90, 90

    gate_bps = specguard_divalgo_v12_gate_bps(s0, s1, s2, s3, s4)
    if gate_bps < 4200 and len(violations) == 0:
        violations.append("SG-GATE-LOW-SLOT")
        findings.append({"rule_id": "SG-GATE-LOW-SLOT", "level": "error", "message": f"5-ring gate score {gate_bps} bps below 4200 bps floor", "line": 1, "uri": uri})

    uniq_v = sorted(set(violations))
    accepted = len(uniq_v) == 0 and gate_bps >= 4200
    safe_slots = [x if type(x) is int else -1 for x in (s0, s1, s2, s3, s4)]
    merkle_leaves = [
        json.dumps({"preexec": preexec_verdict, "conflicts": conflict_count, "uri": uri}, sort_keys=True, separators=(",", ":")).encode("utf-8"),
        json.dumps({"divalgo": div_res, "slots": safe_slots, "gate_bps": gate_bps}, sort_keys=True, separators=(",", ":")).encode("utf-8"),
    ]
    merkle_cert = build_rfc6962_merkle_certificate(merkle_leaves, context_tag="proofgate.specguard.preexec.v1_2_0")

    payload: dict[str, Any] = {
        "version": SPECGUARD_VERSION,
        "verdict": "ACCEPT" if accepted else "REJECT",
        "passed": accepted,
        "primary_code": "SPECGUARD_V12_PASS" if accepted else uniq_v[0],
        "preexec_verdict": preexec_verdict,
        "conflict_count": conflict_count,
        "assertions_extracted": len(assertions),
        "certificates": all_certs,
        "divalgo_vendi": div_res,
        "gate_slots": safe_slots,
        "gate_bps": gate_bps,
        "violations": uniq_v,
        "findings": findings,
        "artifact_uri": uri,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "currency": "USD",
        "cost_usd": "0.0000 USD",
    }
    raw_txt = json.dumps(payload, sort_keys=True, ensure_ascii=False, allow_nan=False)
    payload["chr36_count"] = raw_txt.count(chr(36))
    payload["receipt_sha256"] = hashlib.sha256(raw_txt.encode("utf-8")).hexdigest()
    return payload


def export_preexec_specguard_sarif_v210(
    report: Mapping[str, Any],
    *,
    artifact_uri: str = "specguard_bundle.json",
    include_schema_uri: bool = False,
) -> dict[str, Any]:
    """Export OASIS SARIF v2.1.0 report (`utf16CodeUnits`) with strictly zero chr(36) characters."""
    uri = sanitize_specguard_sarif_uri(report.get("artifact_uri") or artifact_uri)
    rule_idx_map = {r["id"]: idx for idx, r in enumerate(SPECGUARD_V12_SARIF_RULES)}
    results = [
        {
            "ruleId": str(f.get("rule_id", "SG-CONF-001")),
            "ruleIndex": rule_idx_map.get(str(f.get("rule_id", "SG-CONF-001")), 0),
            "level": str(f.get("level", "error")),
            "message": {"text": str(f.get("message", "")).replace(chr(36), "")},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": sanitize_specguard_sarif_uri(f.get("uri") or uri)},
                    "region": {"startLine": max(1, int(f.get("line", 1))), "startColumn": 1},
                }
            }],
        }
        for f in report.get("findings", [])
    ]
    sarif: dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "schemaUri": SARIF_SCHEMA_URI,
            "specguardArxivUri": SPECGUARD_ARXIV_URI,
            "divalgoArxivUri": DIVALGO_ARXIV_URI,
            "vendiArxivUri": VENDI_ARXIV_URI,
            "vasArxivUri": VAS_ARXIV_URI,
            "verdict": str(report.get("verdict", "REJECT")),
            "gateBps": int(report.get("gate_bps", -30000)),
            "merkleRootSha256": str(report.get("merkle_root_sha256", "")),
            "currency": "USD",
            "costUsd": "0.0000 USD",
            "includeSchemaUriRequested": bool(include_schema_uri),
        },
        "runs": [{
            "tool": {
                "driver": {
                    "name": SPECGUARD_ENGINE_NAME,
                    "version": SPECGUARD_VERSION,
                    "informationUri": PROOFGATE_REPO_URI,
                    "rules": list(SPECGUARD_V12_SARIF_RULES),
                }
            },
            "columnKind": "utf16CodeUnits",
            "results": results,
        }],
    }
    assert_kural3_zero_chr36(json.dumps(sarif, sort_keys=True))
    return sarif


# ---------------------------------------------------------------------------
# Zero-Dependency Cloud Run HTTP & ASGI 3.0 Router (`/v2/audit/specguard-preexec`)
# ---------------------------------------------------------------------------


def _canon_json_bytes_v12(obj: Mapping[str, Any]) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def strict_rfc8259_loads_v12(raw_bytes: bytes) -> Any:
    text = raw_bytes.decode("utf-8", errors="strict")
    assert_kural3_zero_chr36(text)

    def _reject_dup_pairs(pairs: Sequence[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key '{k}' rejected (RFC 8259 strict).")
            out[k] = v
        return out

    def _reject_nonstandard_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 JSON constant '{tok}' rejected.")

    return json.loads(text, object_pairs_hook=_reject_dup_pairs, parse_constant=_reject_nonstandard_const)


def build_specguard_v12_health_payload(endpoint: str = "/v2/audit/specguard-preexec/health") -> dict[str, Any]:
    g_min = specguard_divalgo_v12_gate_bps(60, 60, 60, 60, 60)
    g_st = specguard_divalgo_v12_gate_bps(90, 90, 90, 90, 90)
    g_max = specguard_divalgo_v12_gate_bps(100, 100, 100, 100, 100)
    co_empty = specguard_divalgo_v12_gate_bps.__code__.co_names == ()
    leaf = _canon_json_bytes_v12({
        "engine": SPECGUARD_ENGINE_NAME,
        "version": SPECGUARD_VERSION,
        "gate_min_bps": g_min,
        "gate_selftest_bps": g_st,
        "gate_max_bps": g_max,
        "co_names_empty": co_empty,
    })
    merkle_cert = build_rfc6962_merkle_certificate([leaf], context_tag="proofgate.specguard.health.v1_2_0")
    out: dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": SPECGUARD_ENGINE_NAME,
        "engine_version": SPECGUARD_VERSION,
        "endpoint": endpoint,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(SPECGUARD_V12_SARIF_RULES),
        "pure_ast_5ring_gate_witness": {
            "min_pass_bps": g_min,
            "selftest_bps": g_st,
            "max_pass_bps": g_max,
            "separation_gap_bps": g_min - specguard_divalgo_v12_gate_bps(59, 100, 100, 100, 100),
            "co_names_empty": co_empty,
        },
        "presets": ["selftest", "adversarial_demo"],
        "routes": list(SPECGUARD_ROUTE_CATALOG_V12),
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "currency": "USD",
        "cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def build_specguard_v12_rules_payload() -> dict[str, Any]:
    out: dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": SPECGUARD_ENGINE_NAME,
        "engine_version": SPECGUARD_VERSION,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(SPECGUARD_V12_SARIF_RULES),
        "rules": list(SPECGUARD_V12_SARIF_RULES),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def _parse_strict_bool_param(query: Mapping[str, list[str]], body: Mapping[str, Any], key: str, default: bool) -> bool:
    if key in query and query[key]:
        q_raw = query[key][0].strip().lower()
        if q_raw in ("1", "true", "yes"):
            return True
        if q_raw in ("0", "false", "no"):
            return False
        raise ValueError(f"Query parameter '{key}' must be boolean ('true' or 'false').")
    if key in body:
        val = body[key]
        if not isinstance(val, bool):
            raise ValueError(f"Field '{key}' must be a strict JSON boolean (got {type(val).__qualname__}).")
        return val
    return default


def dispatch_specguard_preexec_v12_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> tuple[int, dict[str, str], bytes]:
    """Zero-dependency fail-closed HTTP dispatcher for `/v2/audit/specguard-preexec`."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    method_up = method.upper()
    jhdr = {**STRICT_HTTP_HEADERS_V12, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_V12, "Content-Type": "application/sarif+json; charset=utf-8"}

    if path in SPECGUARD_GET_HEALTH_PATHS or path in SPECGUARD_GET_RULES_PATHS:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes_v12({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"})
        if path in SPECGUARD_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes_v12(build_specguard_v12_health_payload(endpoint=path))
        return 200, jhdr, _canon_json_bytes_v12(build_specguard_v12_rules_payload())

    if path not in SPECGUARD_POST_PATHS:
        return 404, jhdr, _canon_json_bytes_v12({"error": "NOT_FOUND", "path": path, "currency": "USD", "kural3_chr36_bytes": 0})
    if method_up != "POST":
        return 405, jhdr, _canon_json_bytes_v12({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"})

    lower_hdrs = {k.lower(): v for k, v in headers.items()}
    if "content-length" in lower_hdrs:
        try:
            declared_cl = int(lower_hdrs["content-length"].strip())
            if declared_cl < 0:
                raise ValueError("negative Content-Length")
        except ValueError:
            return 400, jhdr, _canon_json_bytes_v12({"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"})
        if declared_cl > MAX_HTTP_BODY_BYTES_V12:
            return 413, jhdr, _canon_json_bytes_v12({"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V12, "currency": "USD"})

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_json_bytes_v12({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V12:
        return 413, jhdr, _canon_json_bytes_v12({"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V12, "currency": "USD"})
    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon_json_bytes_v12({
            "verdict": "REJECT",
            "code": "REJECT_KURAL3_CHR36",
            "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        })

    try:
        req_obj = strict_rfc8259_loads_v12(body_bytes)
    except UnicodeDecodeError:
        return 400, jhdr, _canon_json_bytes_v12({"verdict": "REJECT", "error": "BAD_UTF8", "currency": "USD"})
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon_json_bytes_v12({"verdict": "REJECT", "code": "REJECT_RFC8259_STRICT_JSON", "error": clean_msg, "currency": "USD", "kural3_chr36_bytes": 0})
        return 400, jhdr, _canon_json_bytes_v12({"verdict": "REJECT", "error": "BAD_JSON", "detail": clean_msg, "currency": "USD"})

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon_json_bytes_v12({"verdict": "REJECT", "error": "EXPECTED_JSON_OBJECT", "currency": "USD"})

    query = parse_qs(parsed.query)
    try:
        fail_on_findings = _parse_strict_bool_param(query, req_obj, "fail_on_findings", True)
        include_sarif = _parse_strict_bool_param(query, req_obj, "include_sarif", False)
        raw_fmt = query["format"][0] if ("format" in query and query["format"]) else req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")
        if not isinstance(raw_fmt, str) or raw_fmt.strip().lower() not in ("json", "sarif"):
            raise ValueError("Field 'format' must be 'json' or 'sarif'.")
        want_sarif = raw_fmt.strip().lower() == "sarif"

        eff_bundle: dict[str, Any] = dict(req_obj)
        if "preset" in req_obj and req_obj["preset"] is not None:
            raw_preset = req_obj["preset"]
            if not isinstance(raw_preset, str):
                raise ValueError("Field 'preset' must be a string ('selftest' or 'adversarial_demo').")
            p_name = raw_preset.strip().lower()
            if p_name == "selftest":
                base_b = build_preexec_specguard_selftest_bundle()
            elif p_name == "adversarial_demo":
                base_b = build_preexec_specguard_adversarial_demo_bundle()
            else:
                raise ValueError(f"Unknown preset '{raw_preset}': expected 'selftest' or 'adversarial_demo'.")
            merged = dict(base_b)
            for k_ov in ("artifact_uri", "min_vs2", "lean_certificate_pass_pct", "sarif_hygiene_pct"):
                if k_ov in req_obj:
                    merged[k_ov] = req_obj[k_ov]
            eff_bundle = merged
    except (ValueError, TypeError) as exc:
        clean_err = str(exc).replace(chr(36), "USD ")
        return 422, jhdr, _canon_json_bytes_v12({"verdict": "REJECT", "code": "REJECT_SPECGUARD_422", "error": clean_err, "currency": "USD", "kural3_chr36_bytes": 0})

    rep = audit_preexec_specguard_bundle(eff_bundle)
    st_code = 422 if (fail_on_findings and rep["verdict"] == "REJECT") else 200
    if want_sarif:
        sarif_doc = export_preexec_specguard_sarif_v210(rep, artifact_uri=rep["artifact_uri"])
        return st_code, shdr, _canon_json_bytes_v12(sarif_doc)
    if include_sarif:
        rep["sarif_v210"] = export_preexec_specguard_sarif_v210(rep, artifact_uri=rep["artifact_uri"])
    rep["endpoint"] = path
    return st_code, jhdr, _canon_json_bytes_v12(rep)


class SpecGuardPreExecV12ASGIApp:
    """Zero-dependency ASGI 3.0 application for `/v2/audit/specguard-preexec`."""

    async def __call__(
        self,
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        scope_type = scope.get("type")
        if scope_type == "lifespan":
            while True:
                msg = await receive()
                mtype = msg.get("type")
                if mtype == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif mtype == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
        if scope_type != "http":
            raise RuntimeError(f"Unsupported ASGI scope type: {scope_type!r}")

        method = str(scope.get("method", "GET"))
        raw_path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        if isinstance(qs_bytes, (bytes, bytearray)) and qs_bytes:
            raw_path = f"{raw_path}?{bytes(qs_bytes).decode('latin-1')}"

        hdr_dict: dict[str, str] = {}
        for k_raw, v_raw in scope.get("headers", ()):
            k_s = k_raw.decode("latin-1") if isinstance(k_raw, (bytes, bytearray)) else str(k_raw)
            v_s = v_raw.decode("latin-1") if isinstance(v_raw, (bytes, bytearray)) else str(v_raw)
            hdr_dict[k_s] = v_s

        chunks: list[bytes] = []
        total_len = 0
        too_large = False
        while True:
            event = await receive()
            if event.get("type") == "http.disconnect":
                return
            piece = bytes(event.get("body", b""))
            if piece:
                total_len += len(piece)
                if total_len <= MAX_HTTP_BODY_BYTES_V12 + 1:
                    chunks.append(piece)
                else:
                    too_large = True
            if not event.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_HTTP_BODY_BYTES_V12 + 1)) if too_large else b"".join(chunks)
        st, resp_hdrs, resp_body = dispatch_specguard_preexec_v12_http(method, raw_path, hdr_dict, body_bytes)
        asgi_hdrs = [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_hdrs.items()]
        asgi_hdrs.append((b"content-length", str(len(resp_body)).encode("latin-1")))
        await send({"type": "http.response.start", "status": st, "headers": asgi_hdrs})
        await send({"type": "http.response.body", "body": resp_body, "more_body": False})


app = SpecGuardPreExecV12ASGIApp()


class SpecGuardPreExecV12HTTPHandler(BaseHTTPRequestHandler):
    """Stdlib `ThreadingHTTPServer` handler mirroring `SpecGuardPreExecV12ASGIApp`."""

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch_any(self, method: str) -> None:
        hdrs = dict(self.headers.items())
        cl_raw = self.headers.get("Content-Length")
        body = b""
        if cl_raw is not None:
            try:
                cl_int = int(cl_raw.strip())
                if cl_int < 0:
                    raise ValueError("negative Content-Length")
            except ValueError:
                err_b = _canon_json_bytes_v12({"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"})
                self.send_response(400)
                for hk, hv in STRICT_HTTP_HEADERS_V12.items():
                    self.send_header(hk, hv)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(err_b)))
                self.end_headers()
                self.wfile.write(err_b)
                return
            if cl_int > 0:
                body = self.rfile.read(min(cl_int, MAX_HTTP_BODY_BYTES_V12 + 1))
        st, resp_hdrs, payload = dispatch_specguard_preexec_v12_http(method, self.path, hdrs, body)
        self.send_response(st)
        for hk, hv in resp_hdrs.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch_any("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch_any("POST")

    def do_PUT(self) -> None:  # noqa: N802
        self._dispatch_any("PUT")

    def do_DELETE(self) -> None:  # noqa: N802
        self._dispatch_any("DELETE")


def serve_specguard_v12_http(host: str = "0.0.0.0", port: int | None = None) -> None:
    eff_port = int(os.environ.get("PORT", "8080")) if port is None else int(port)
    ThreadingHTTPServer((host, eff_port), SpecGuardPreExecV12HTTPHandler).serve_forever()


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if "--serve" in args:
        serve_specguard_v12_http()
        return 0
    use_adv = "--adversarial-demo" in args
    fmt_sarif = "--sarif" in args
    bundle = build_preexec_specguard_adversarial_demo_bundle() if use_adv else build_preexec_specguard_selftest_bundle()
    rep = audit_preexec_specguard_bundle(bundle)
    out_obj = export_preexec_specguard_sarif_v210(rep) if fmt_sarif else rep
    print(json.dumps(out_obj, indent=2, sort_keys=True, ensure_ascii=False))
    return 0 if rep["verdict"] == "ACCEPT" else 1




# ---------------------------------------------------------------------------
# Cross-Finding BLG-3E4A1215 Hardening: 3GPP TS 23.038 2-Septet Extension & Strict Cost Guard
# ---------------------------------------------------------------------------

GSM7_BASIC_CHARS_V12: frozenset[str] = frozenset(
    "@ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    " !\"#%&'()*+,-./:;<=>?_\n\r"
)
GSM7_EXT_2SEPTET_CHARS_V12: frozenset[str] = frozenset("^{}\\[~]|\u20ac")
TURKISH_DIACRITIC_TO_GSM7_V12 = str.maketrans(
    {
        "\u00e7": "c", "\u00c7": "C", "\u011f": "g", "\u011e": "G",
        "\u0131": "i", "\u0130": "I", "\u00f6": "o", "\u00d6": "O",
        "\u015f": "s", "\u015e": "S", "\u00fc": "u", "\u00dc": "U",
        "\u201c": '"', "\u201d": '"', "\u2018": "'", "\u2019": "'",
        "\u2014": "-", "\u2013": "-",
    }
)


def sms_segment_count_3gpp_v12(text: str, *, toll_free_us: bool = False) -> dict[str, Any]:
    """Exact 3GPP TS 23.038 septet-aware GSM-7 (1-septet basic + 2-septet extension) vs UCS-2 calculator.

    Closes BLG-3E4A1215 SMS-D1 where bracketed/tilde/pipe messages (`[Alpess] ...`) were misclassified
    as UCS-2 and overwritten with spaces during Turkish ASCII normalization.
    """
    if not isinstance(text, str) or type(toll_free_us) is not bool:
        raise TypeError("text must be str and toll_free_us must be strict bool")
    assert_kural3_zero_chr36(text)
    n_chars = len(text)
    if n_chars == 0:
        return {"encoding": "GSM-7", "char_count": 0, "septet_count": 0, "ext_count": 0, "segments": 0}
    basic_n = 0
    ext_n = 0
    is_gsm7 = True
    for ch in text:
        if ch in GSM7_BASIC_CHARS_V12:
            basic_n += 1
        elif ch in GSM7_EXT_2SEPTET_CHARS_V12:
            ext_n += 1
        else:
            is_gsm7 = False
            break
    if is_gsm7:
        septets = basic_n + 2 * ext_n
        multi_chunk = 152 if toll_free_us else 153
        segs = 1 if septets <= 160 else (septets + multi_chunk - 1) // multi_chunk
        return {
            "encoding": "GSM-7",
            "char_count": n_chars,
            "septet_count": septets,
            "ext_count": ext_n,
            "segments": segs,
        }
    multi_ucs2 = 66 if toll_free_us else 67
    segs_ucs2 = 1 if n_chars <= 70 else (n_chars + multi_ucs2 - 1) // multi_ucs2
    return {
        "encoding": "UCS-2",
        "char_count": n_chars,
        "septet_count": None,
        "ext_count": 0,
        "segments": segs_ucs2,
    }


def normalize_turkish_preserving_gsm7_ext_v12(text: str) -> str:
    """Normalize Turkish diacritics to GSM-7 while preserving 3GPP TS 23.038 2-septet extension chars."""
    if not isinstance(text, str):
        raise TypeError("text must be str")
    assert_kural3_zero_chr36(text)
    mapped = text.translate(TURKISH_DIACRITIC_TO_GSM7_V12)
    allowed = GSM7_BASIC_CHARS_V12 | GSM7_EXT_2SEPTET_CHARS_V12
    return "".join(ch if ch in allowed else " " for ch in mapped)


def validate_sms_workload_strict_v12(
    *,
    otp_attempts: int,
    otp_conversion_rate: float,
    transactional_sms: int,
    failed_rate: float,
    avg_segments: int,
    us_carrier_mix_fee: float = 0.0042,
) -> dict[str, Any]:
    """Strict bool/NaN/range validator closing BLG-3E4A1215 SMS-D2 across all 4 SMS/OTP providers."""
    for name, iv in (("otp_attempts", otp_attempts), ("transactional_sms", transactional_sms), ("avg_segments", avg_segments)):
        if type(iv) is not int:
            raise TypeError(f"{name} must be strict int (bool rejected), got {type(iv).__qualname__}")
    if otp_attempts < 0 or transactional_sms < 0 or avg_segments < 1:
        raise ValueError("otp_attempts/transactional_sms must be >= 0 and avg_segments >= 1")
    for name, fv in (
        ("otp_conversion_rate", otp_conversion_rate),
        ("failed_rate", failed_rate),
        ("us_carrier_mix_fee", us_carrier_mix_fee),
    ):
        if type(fv) is bool or not isinstance(fv, (int, float)) or not math.isfinite(float(fv)):
            raise ValueError(f"{name} must be finite non-bool number")
    if not (0.0 <= float(otp_conversion_rate) <= 1.0 and 0.0 <= float(failed_rate) <= 1.0):
        raise ValueError("otp_conversion_rate and failed_rate must lie in [0.0, 1.0]")
    if float(us_carrier_mix_fee) < 0.0:
        raise ValueError("us_carrier_mix_fee must be >= 0.0")
    return {
        "otp_attempts": otp_attempts,
        "otp_conversion_rate": float(otp_conversion_rate),
        "transactional_sms": transactional_sms,
        "failed_rate": float(failed_rate),
        "avg_segments": avg_segments,
        "us_carrier_mix_fee": float(us_carrier_mix_fee),
        "currency": "USD",
    }


if __name__ == "__main__":
    raise SystemExit(main())
