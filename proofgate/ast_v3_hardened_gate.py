# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Static Python AST Safety & CloakFEM v3.0 Hardened Gate.

Closes 6 live structural defects (PG-AST-V3-D1..D6) reproduced on proofgate/ast_gate.py (v2.1):
  - D1: Overflow-safe 3-state exact IntEval lattice (EXACT / OVERFLOW_POS / OVERFLOW_NEG / UNKNOWN)
        so literals > 10**15 never fail open as None in pow, lshift, range, or sequence repetition.
  - D2: Complete AST expression-slot work accounting across If.test, While.test/orelse, For.iter,
        FunctionDef/ClassDef decorators, defaults, bases, and nested comprehensions.
  - D3: Sound constant-truthy while detection covering non-empty container literals, chained
        comparisons (0 < 1 < 2), and overflowed integer constants.
  - D4: Scope-aware sequential constant propagation (inside functions/classes and across
        reassignments) with conservative branch/loop kill.
  - D5: Builtin aliasing (p = pow, r = range, ba = bytearray), 3-arg/kwarg pow(..., None),
        bytes/bytearray allocator bombs, and compound sequence repetition length inference.
  - D6: Dataflow-sound dead-parameter constant-oracle detection (strips dead Expr statements,
        unused local assignments, and constant-folded IfExp).

Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .trystar_contextvar_gate import TryStarContextVarAuditorV2

from .ast_gate import FORBIDDEN_BUILTINS, FORBIDDEN_MODULES, _has_own_loop_exit, _node_span

CLOAKFEM_AST_V3_VERSION: str = "3.0.0"
_DEFAULT_MAX_ABS: int = 10**15

_TRACKED_ALLOC_BUILTINS: frozenset[str] = frozenset({"pow", "range", "bytes", "bytearray"})


@dataclass(frozen=True)
class IntEval:
    """3-state overflow-preserving integer abstract domain (closes PG-AST-V3-D1)."""
    kind: str  # "EXACT" | "OVERFLOW_POS" | "OVERFLOW_NEG" | "UNKNOWN"
    value: Optional[int] = None

    @property
    def is_overflow(self) -> bool:
        return self.kind in ("OVERFLOW_POS", "OVERFLOW_NEG")

    @property
    def is_nonzero_known(self) -> Optional[bool]:
        if self.kind == "EXACT" and self.value is not None:
            return self.value != 0
        if self.is_overflow:
            return True
        return None


_UNKNOWN_INT = IntEval("UNKNOWN", None)
_OVERFLOW_POS = IntEval("OVERFLOW_POS", None)
_OVERFLOW_NEG = IntEval("OVERFLOW_NEG", None)


def _make_exact_or_overflow(val: int, max_abs: int = _DEFAULT_MAX_ABS) -> IntEval:
    if val > max_abs:
        return _OVERFLOW_POS
    if val < -max_abs:
        return _OVERFLOW_NEG
    return IntEval("EXACT", val)


@dataclass(frozen=True)
class ASTGateV3Result:
    verdict: str
    primary_code: str
    violations: List[str]
    findings: List[Dict[str, Any]] = field(default_factory=list)
    estimated_work: int = 0
    version: str = CLOAKFEM_AST_V3_VERSION

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _eval_int_v3(node: Optional[ast.AST], env: Mapping[str, IntEval], max_abs: int = _DEFAULT_MAX_ABS) -> IntEval:
    """Overflow-preserving static integer evaluator (closes PG-AST-V3-D1)."""
    if node is None:
        return _UNKNOWN_INT
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return _make_exact_or_overflow(node.value, max_abs)
    if isinstance(node, ast.Name):
        return env.get(node.id, _UNKNOWN_INT)
    if isinstance(node, ast.UnaryOp):
        sub = _eval_int_v3(node.operand, env, max_abs)
        if sub.kind == "UNKNOWN":
            return _UNKNOWN_INT
        if isinstance(node.op, ast.UAdd):
            return sub
        if isinstance(node.op, ast.USub):
            if sub.kind == "OVERFLOW_POS":
                return _OVERFLOW_NEG
            if sub.kind == "OVERFLOW_NEG":
                return _OVERFLOW_POS
            assert sub.value is not None
            return _make_exact_or_overflow(-sub.value, max_abs)
        return _UNKNOWN_INT
    if isinstance(node, ast.BinOp):
        lhs = _eval_int_v3(node.left, env, max_abs)
        rhs = _eval_int_v3(node.right, env, max_abs)
        if lhs.kind == "UNKNOWN" or rhs.kind == "UNKNOWN":
            return _UNKNOWN_INT
        if isinstance(node.op, ast.Add):
            if lhs.kind == "EXACT" and rhs.kind == "EXACT":
                assert lhs.value is not None and rhs.value is not None
                return _make_exact_or_overflow(lhs.value + rhs.value, max_abs)
            if lhs.kind == "OVERFLOW_POS" and rhs.kind != "OVERFLOW_NEG":
                return _OVERFLOW_POS
            if rhs.kind == "OVERFLOW_POS" and lhs.kind != "OVERFLOW_NEG":
                return _OVERFLOW_POS
            if lhs.kind == "OVERFLOW_NEG" and rhs.kind != "OVERFLOW_POS":
                return _OVERFLOW_NEG
            if rhs.kind == "OVERFLOW_NEG" and lhs.kind != "OVERFLOW_POS":
                return _OVERFLOW_NEG
            return _UNKNOWN_INT
        if isinstance(node.op, ast.Sub):
            if lhs.kind == "EXACT" and rhs.kind == "EXACT":
                assert lhs.value is not None and rhs.value is not None
                return _make_exact_or_overflow(lhs.value - rhs.value, max_abs)
            if lhs.kind == "OVERFLOW_POS" and rhs.kind != "OVERFLOW_POS":
                return _OVERFLOW_POS
            if lhs.kind == "OVERFLOW_NEG" and rhs.kind != "OVERFLOW_NEG":
                return _OVERFLOW_NEG
            return _UNKNOWN_INT
        if isinstance(node.op, ast.Mult):
            if lhs.kind == "EXACT" and lhs.value == 0:
                return IntEval("EXACT", 0)
            if rhs.kind == "EXACT" and rhs.value == 0:
                return IntEval("EXACT", 0)
            if lhs.kind == "EXACT" and rhs.kind == "EXACT":
                assert lhs.value is not None and rhs.value is not None
                return _make_exact_or_overflow(lhs.value * rhs.value, max_abs)
            l_pos = (lhs.kind == "OVERFLOW_POS") or (lhs.kind == "EXACT" and (lhs.value or 0) > 0)
            r_pos = (rhs.kind == "OVERFLOW_POS") or (rhs.kind == "EXACT" and (rhs.value or 0) > 0)
            return _OVERFLOW_POS if (l_pos == r_pos) else _OVERFLOW_NEG
        if isinstance(node.op, ast.FloorDiv):
            if lhs.kind == "EXACT" and rhs.kind == "EXACT" and rhs.value not in (None, 0):
                assert lhs.value is not None and rhs.value is not None
                return _make_exact_or_overflow(lhs.value // rhs.value, max_abs)
            return _UNKNOWN_INT
        if isinstance(node.op, ast.Pow):
            if lhs.kind == "EXACT" and rhs.kind == "EXACT":
                assert lhs.value is not None and rhs.value is not None
                if rhs.value < 0:
                    return _UNKNOWN_INT
                if rhs.value == 0:
                    return IntEval("EXACT", 1)
                if lhs.value in (0, 1):
                    return IntEval("EXACT", lhs.value)
                if lhs.value == -1:
                    return IntEval("EXACT", 1 if rhs.value % 2 == 0 else -1)
                if rhs.value > 64 or abs(lhs.value) > 10**6:
                    if lhs.value > 0 or rhs.value % 2 == 0:
                        return _OVERFLOW_POS
                    return _OVERFLOW_NEG
                return _make_exact_or_overflow(lhs.value ** rhs.value, max_abs)
            if rhs.kind == "OVERFLOW_POS":
                if lhs.kind == "EXACT" and lhs.value in (0, 1):
                    return IntEval("EXACT", lhs.value)
                if lhs.kind == "OVERFLOW_POS" or (lhs.kind == "EXACT" and (lhs.value or 0) >= 2):
                    return _OVERFLOW_POS
            return _UNKNOWN_INT
        if isinstance(node.op, ast.LShift):
            if lhs.kind == "EXACT" and rhs.kind == "EXACT":
                assert lhs.value is not None and rhs.value is not None
                if rhs.value < 0:
                    return _UNKNOWN_INT
                if lhs.value == 0:
                    return IntEval("EXACT", 0)
                if rhs.value > 60:
                    return _OVERFLOW_POS if lhs.value > 0 else _OVERFLOW_NEG
                return _make_exact_or_overflow(lhs.value << rhs.value, max_abs)
            if rhs.kind == "OVERFLOW_POS" and lhs.kind == "EXACT" and (lhs.value or 0) > 0:
                return _OVERFLOW_POS
            return _UNKNOWN_INT
    return _UNKNOWN_INT


def _compare_int_eval(op: ast.cmpop, lhs: IntEval, rhs: IntEval) -> Optional[bool]:
    if lhs.kind == "UNKNOWN" or rhs.kind == "UNKNOWN":
        return None
    if lhs.kind == "EXACT" and rhs.kind == "EXACT":
        assert lhs.value is not None and rhs.value is not None
        lv, rv = lhs.value, rhs.value
        if isinstance(op, ast.Eq):
            return lv == rv
        if isinstance(op, ast.NotEq):
            return lv != rv
        if isinstance(op, ast.Lt):
            return lv < rv
        if isinstance(op, ast.LtE):
            return lv <= rv
        if isinstance(op, ast.Gt):
            return lv > rv
        if isinstance(op, ast.GtE):
            return lv >= rv
        return None
    if lhs.kind == "OVERFLOW_POS" and rhs.kind in ("EXACT", "OVERFLOW_NEG"):
        if isinstance(op, (ast.Gt, ast.GtE, ast.NotEq)):
            return True
        if isinstance(op, (ast.Lt, ast.LtE, ast.Eq)):
            return False
    if lhs.kind == "OVERFLOW_NEG" and rhs.kind in ("EXACT", "OVERFLOW_POS"):
        if isinstance(op, (ast.Lt, ast.LtE, ast.NotEq)):
            return True
        if isinstance(op, (ast.Gt, ast.GtE, ast.Eq)):
            return False
    if rhs.kind == "OVERFLOW_POS" and lhs.kind in ("EXACT", "OVERFLOW_NEG"):
        if isinstance(op, (ast.Lt, ast.LtE, ast.NotEq)):
            return True
        if isinstance(op, (ast.Gt, ast.GtE, ast.Eq)):
            return False
    if rhs.kind == "OVERFLOW_NEG" and lhs.kind in ("EXACT", "OVERFLOW_POS"):
        if isinstance(op, (ast.Gt, ast.GtE, ast.NotEq)):
            return True
        if isinstance(op, (ast.Lt, ast.LtE, ast.Eq)):
            return False
    return None


def _eval_bool_v3(node: ast.AST, env: Mapping[str, IntEval]) -> Optional[bool]:
    """Sound constant-boolean evaluator covering containers, chained comparisons, and overflows (closes PG-AST-V3-D3)."""
    if isinstance(node, ast.Constant):
        return bool(node.value)
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        return len(node.elts) > 0
    if isinstance(node, ast.Dict):
        return len(node.keys) > 0
    iv = _eval_int_v3(node, env)
    nz = iv.is_nonzero_known
    if nz is not None:
        return nz
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        sub = _eval_bool_v3(node.operand, env)
        return (not sub) if sub is not None else None
    if isinstance(node, ast.BoolOp):
        if isinstance(node.op, ast.Or):
            all_known = True
            for val in node.values:
                b = _eval_bool_v3(val, env)
                if b is True:
                    return True
                if b is None:
                    all_known = False
            return False if all_known else None
        if isinstance(node.op, ast.And):
            all_known = True
            for val in node.values:
                b = _eval_bool_v3(val, env)
                if b is False:
                    return False
                if b is None:
                    all_known = False
            return True if all_known else None
    if isinstance(node, ast.Compare) and node.ops and len(node.ops) == len(node.comparators):
        left_eval = _eval_int_v3(node.left, env)
        all_true = True
        for op, comp in zip(node.ops, node.comparators):
            right_eval = _eval_int_v3(comp, env)
            res = _compare_int_eval(op, left_eval, right_eval)
            if res is False:
                return False
            if res is None:
                all_true = False
            left_eval = right_eval
        return True if all_true else None
    return None


def _infer_seq_min_len(node: ast.AST) -> Optional[int]:
    """Lower-bound sequence length inference for compound repetition bombs (closes PG-AST-V3-D5)."""
    if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes)):
        return max(1, len(node.value)) if len(node.value) > 0 else 0
    if isinstance(node, (ast.List, ast.Tuple)):
        return len(node.elts)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        ll = _infer_seq_min_len(node.left)
        rl = _infer_seq_min_len(node.right)
        if ll is not None and rl is not None:
            return ll + rl
        if ll is not None:
            return ll
        if rl is not None:
            return rl
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        if node.func.id in ("list", "tuple", "str", "bytes", "bytearray"):
            return 1
    if isinstance(node, ast.ListComp):
        return 1
    return None


def _collect_assigned_names(stmts: Sequence[ast.stmt]) -> Set[str]:
    assigned: Set[str] = set()
    for s in stmts:
        for node in ast.walk(s):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                assigned.add(node.id)
    return assigned


def _resolve_call_name(fn_node: ast.AST, aliases: Mapping[str, str]) -> str:
    if isinstance(fn_node, ast.Name):
        cur = fn_node.id
        seen: Set[str] = set()
        while cur in aliases and cur not in seen:
            seen.add(cur)
            cur = aliases[cur]
        return cur
    if isinstance(fn_node, ast.Attribute):
        return fn_node.attr
    return ""


def _is_const_folded_expr(expr: Optional[ast.AST], const_locals: Set[str], env: Mapping[str, IntEval]) -> bool:
    if expr is None:
        return False
    if isinstance(expr, ast.Constant):
        return True
    if isinstance(expr, ast.Name):
        return expr.id in const_locals
    if isinstance(expr, ast.IfExp):
        cond = _eval_bool_v3(expr.test, env)
        if cond is True:
            return _is_const_folded_expr(expr.body, const_locals, env)
        if cond is False:
            return _is_const_folded_expr(expr.orelse, const_locals, env)
        return _is_const_folded_expr(expr.body, const_locals, env) and _is_const_folded_expr(expr.orelse, const_locals, env)
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub, ast.Not, ast.Invert)):
        return _is_const_folded_expr(expr.operand, const_locals, env)
    if isinstance(expr, ast.BinOp):
        return _is_const_folded_expr(expr.left, const_locals, env) and _is_const_folded_expr(expr.right, const_locals, env)
    if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_const_folded_expr(e, const_locals, env) for e in expr.elts)
    if isinstance(expr, ast.Dict):
        return all(
            (k is not None and _is_const_folded_expr(k, const_locals, env))
            and _is_const_folded_expr(v, const_locals, env)
            for k, v in zip(expr.keys, expr.values)
        )
    return False


def _expr_has_call_or_mutation(expr: ast.AST) -> bool:
    for sub in ast.walk(expr):
        if isinstance(sub, (ast.Call, ast.Yield, ast.YieldFrom, ast.Await, ast.NamedExpr)):
            return True
    return False


def _is_dead_param_constant_oracle_v3(fn_node: ast.FunctionDef | ast.AsyncFunctionDef, env: Mapping[str, IntEval]) -> bool:
    """Dataflow-sound dead-argument constant-oracle detector (closes PG-AST-V3-D6)."""
    arg_objs = list(fn_node.args.posonlyargs) + list(fn_node.args.args) + list(fn_node.args.kwonlyargs)
    if fn_node.args.vararg is not None:
        arg_objs.append(fn_node.args.vararg)
    if fn_node.args.kwarg is not None:
        arg_objs.append(fn_node.args.kwarg)
    if len(arg_objs) < 2:
        return False

    body = list(fn_node.body)
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
        body = body[1:]
    body = [st for st in body if not isinstance(st, ast.Pass)]
    if not body:
        return False

    param_names = {a.arg for a in arg_objs}
    const_locals: Set[str] = set()
    tainted_locals: Set[str] = set(param_names)
    return_nodes: List[ast.Return] = []
    has_control_on_param = False

    def _uses_tainted(node: Optional[ast.AST]) -> bool:
        if node is None:
            return False
        for sub in ast.walk(node):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id in tainted_locals:
                return True
        return False

    for stmt in body:
        if isinstance(stmt, ast.Expr):
            if _expr_has_call_or_mutation(stmt.value):
                return False
            continue
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            tgt = stmt.targets[0].id
            if _expr_has_call_or_mutation(stmt.value):
                return False
            if _is_const_folded_expr(stmt.value, const_locals, env):
                const_locals.add(tgt)
                tainted_locals.discard(tgt)
            else:
                const_locals.discard(tgt)
                if _uses_tainted(stmt.value):
                    tainted_locals.add(tgt)
            continue
        if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
            tgt = stmt.target.id
            if _expr_has_call_or_mutation(stmt.value):
                return False
            if _is_const_folded_expr(stmt.value, const_locals, env):
                const_locals.add(tgt)
                tainted_locals.discard(tgt)
            else:
                const_locals.discard(tgt)
                if _uses_tainted(stmt.value):
                    tainted_locals.add(tgt)
            continue
        if isinstance(stmt, ast.Return):
            return_nodes.append(stmt)
            continue
        if isinstance(stmt, (ast.Raise, ast.Yield, ast.YieldFrom, ast.Global, ast.Nonlocal, ast.Delete)):
            return False
        if isinstance(stmt, (ast.If, ast.While, ast.For, ast.AsyncFor, ast.Try, ast.With, ast.AsyncWith)):
            if isinstance(stmt, (ast.If, ast.While)) and _uses_tainted(stmt.test):
                has_control_on_param = True
                return False
            return False
        return False

    if has_control_on_param or not return_nodes:
        return False
    return all(_is_const_folded_expr(r.value, const_locals, env) for r in return_nodes)


def check_python_source_v3(
    python_source: str,
    *,
    max_range_bound: int = 10_000,
    max_total_work: int = 1_000_000,
    max_pow_exp: int = 4_096,
    max_lshift: int = 4_096,
    max_seq_repeat: int = 100_000,
    check_trystar_contextvar: bool = True,
) -> ASTGateV3Result:
    """Audit Python source under CloakFEM v3.0 closing PG-AST-V3-D1..D6."""
    src = python_source or ""
    lines = src.splitlines()
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    def _add(code: str, message: str, node: Optional[ast.AST] = None, line_override: Optional[int] = None, extra: Optional[Mapping[str, Any]] = None) -> None:
        violations.append(code)
        if node is not None:
            span = _node_span(node, lines)
        else:
            ln = int(line_override or 1)
            span = {
                "line": ln,
                "col_offset_utf8": 0,
                "end_line": ln,
                "end_col_utf8": 0,
                "snippet": lines[ln - 1].strip() if 1 <= ln <= len(lines) else "",
            }
        rec: Dict[str, Any] = {"code": code, "message": message, **span}
        if extra:
            rec.update(extra)
        findings.append(rec)

    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        ln = int(exc.lineno or 1)
        col = max(0, int((exc.offset or 1) - 1))
        snippet = lines[ln - 1].strip() if 1 <= ln <= len(lines) else ""
        return ASTGateV3Result(
            verdict="REJECT",
            primary_code="REJECT_AST_SYNTAX_ERROR",
            violations=["REJECT_AST_SYNTAX_ERROR"],
            findings=[
                {
                    "code": "REJECT_AST_SYNTAX_ERROR",
                    "message": f"SyntaxError: {exc.msg}",
                    "line": ln,
                    "col_offset_utf8": col,
                    "end_line": ln,
                    "end_col_utf8": col + 1,
                    "snippet": snippet,
                }
            ],
            estimated_work=0,
        )

    def _iter_trips(iter_node: ast.AST, env: Mapping[str, IntEval], aliases: Mapping[str, str], *, emit_findings: bool = True) -> int:
        if isinstance(iter_node, ast.Call) and _resolve_call_name(iter_node.func, aliases) == "range":
            if iter_node.keywords:
                if emit_findings:
                    _add("REJECT_AST_UNANALYZABLE_RANGE", "range() does not accept keyword arguments", iter_node)
                return max_range_bound + 1
            args = iter_node.args
            if not (1 <= len(args) <= 3) or any(isinstance(a, ast.Starred) for a in args):
                if emit_findings:
                    _add("REJECT_AST_UNANALYZABLE_RANGE", f"Unanalyzable range() arity={len(args)}", iter_node)
                return max_range_bound + 1
            evals = [_eval_int_v3(a, env) for a in args]
            if any(ev.is_overflow for ev in evals):
                if emit_findings:
                    _add(
                        "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED",
                        "range() argument overflows exact bound (> 10**15)",
                        iter_node,
                    )
                return max_total_work + 1
            if any(ev.kind == "UNKNOWN" for ev in evals):
                for a in args:
                    if isinstance(a, ast.BinOp) and isinstance(a.op, (ast.Pow, ast.LShift)):
                        if emit_findings:
                            _add(
                                "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED",
                                "range() argument uses unbounded power/shift amplification",
                                iter_node,
                            )
                        return max_total_work + 1
                return min(256, max_range_bound)
            vals = [int(ev.value) for ev in evals if ev.value is not None]
            if len(vals) == 1:
                start, stop, step = 0, vals[0], 1
            elif len(vals) == 2:
                start, stop, step = vals[0], vals[1], 1
            else:
                start, stop, step = vals[0], vals[1], vals[2]
            if step == 0:
                if emit_findings:
                    _add("REJECT_AST_ZERO_RANGE_STEP", "range() step cannot be zero", iter_node)
                return max_total_work + 1
            if (step > 0 and stop <= start) or (step < 0 and stop >= start):
                return 0
            trips = (abs(stop - start) + abs(step) - 1) // abs(step)
            if trips > max_range_bound and emit_findings:
                _add(
                    "REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED",
                    f"range({start}, {stop}, {step}) trip count {trips} exceeds max_range_bound={max_range_bound}",
                    iter_node,
                )
            return trips
        if isinstance(iter_node, (ast.List, ast.Tuple, ast.Set)):
            return len(iter_node.elts)
        return 64

    def _audit_expr_nodes(expr: Optional[ast.AST], env: Mapping[str, IntEval], aliases: Mapping[str, str]) -> int:
        """Audit security invariants AND compute multiplicative expression work (closes D1, D2, D5)."""
        if expr is None:
            return 0

        if isinstance(expr, ast.Attribute):
            if expr.attr.startswith("__") and expr.attr.endswith("__"):
                _add("REJECT_AST_DUNDER_ESCAPE", f"Dunder attribute access rejected: {expr.attr}", expr)
        elif isinstance(expr, ast.Name):
            if expr.id in FORBIDDEN_BUILTINS and isinstance(expr.ctx, ast.Load):
                _add("REJECT_AST_FORBIDDEN_BUILTIN", f"Reference to restricted builtin: {expr.id}", expr)
        elif isinstance(expr, ast.Call):
            func_name = _resolve_call_name(expr.func, aliases)
            if func_name in FORBIDDEN_BUILTINS:
                _add("REJECT_AST_FORBIDDEN_BUILTIN", f"Call to restricted builtin: {func_name}", expr)
            if func_name == "range":
                _iter_trips(expr, env, aliases, emit_findings=True)
            elif func_name == "pow":
                exp_node = expr.args[1] if len(expr.args) >= 2 else next((kw.value for kw in expr.keywords if kw.arg == "exp"), None)
                mod_node = expr.args[2] if len(expr.args) >= 3 else next((kw.value for kw in expr.keywords if kw.arg == "mod"), None)
                has_non_none_mod = mod_node is not None and not (isinstance(mod_node, ast.Constant) and mod_node.value is None)
                if not has_non_none_mod:
                    if exp_node is not None and isinstance(exp_node, ast.BinOp) and isinstance(exp_node.op, (ast.Pow, ast.LShift)):
                        _add("REJECT_CLOAK_EXPONENTIAL_BOMB", "Nested exponential/shift tower inside pow() rejected", expr)
                    exp_ev = _eval_int_v3(exp_node, env)
                    if exp_ev.kind == "OVERFLOW_POS" or (exp_ev.kind == "EXACT" and (exp_ev.value or 0) > max_pow_exp):
                        _add(
                            "REJECT_CLOAK_EXPONENTIAL_BOMB",
                            f"pow() exponent ({exp_ev.kind}:{exp_ev.value}) exceeds max_pow_exp={max_pow_exp}",
                            expr,
                        )
            elif func_name in ("bytes", "bytearray"):
                size_node = expr.args[0] if expr.args else next((kw.value for kw in expr.keywords if kw.arg == "source"), None)
                size_ev = _eval_int_v3(size_node, env)
                if size_ev.kind == "OVERFLOW_POS" or (size_ev.kind == "EXACT" and (size_ev.value or 0) > max_seq_repeat):
                    _add(
                        "REJECT_CLOAK_MEMORY_REPEAT_BOMB",
                        f"{func_name}() allocation size ({size_ev.kind}:{size_ev.value}) exceeds max_seq_repeat={max_seq_repeat}",
                        expr,
                    )
        elif isinstance(expr, ast.BinOp):
            if isinstance(expr.op, ast.Pow):
                if isinstance(expr.right, ast.BinOp) and isinstance(expr.right.op, (ast.Pow, ast.LShift)):
                    _add("REJECT_CLOAK_EXPONENTIAL_BOMB", "Nested exponential/shift tower rejected", expr)
                exp_ev = _eval_int_v3(expr.right, env)
                if exp_ev.kind == "OVERFLOW_POS" or (exp_ev.kind == "EXACT" and (exp_ev.value or 0) > max_pow_exp):
                    _add(
                        "REJECT_CLOAK_EXPONENTIAL_BOMB",
                        f"Exponent ({exp_ev.kind}:{exp_ev.value}) exceeds max_pow_exp={max_pow_exp}",
                        expr,
                    )
            elif isinstance(expr.op, ast.LShift):
                sh_ev = _eval_int_v3(expr.right, env)
                if sh_ev.is_overflow or (sh_ev.kind == "EXACT" and ((sh_ev.value or 0) < 0 or (sh_ev.value or 0) > max_lshift)):
                    _add(
                        "REJECT_CLOAK_BITSHIFT_BOMB",
                        f"Left-shift ({sh_ev.kind}:{sh_ev.value}) outside [0, {max_lshift}]",
                        expr,
                    )
                elif sh_ev.kind == "UNKNOWN" and isinstance(expr.right, ast.BinOp):
                    _add("REJECT_CLOAK_BITSHIFT_BOMB", "Dynamic compound left-shift amplification rejected", expr)
            elif isinstance(expr.op, ast.Mult):
                for seq_side, mul_side in ((expr.left, expr.right), (expr.right, expr.left)):
                    seq_len = _infer_seq_min_len(seq_side)
                    if seq_len is not None and seq_len > 0:
                        rep_ev = _eval_int_v3(mul_side, env)
                        if rep_ev.kind == "OVERFLOW_POS" or (rep_ev.kind == "EXACT" and (rep_ev.value or 0) * seq_len > max_seq_repeat):
                            _add(
                                "REJECT_CLOAK_MEMORY_REPEAT_BOMB",
                                f"Sequence repetition size exceeds max_seq_repeat={max_seq_repeat}",
                                expr,
                            )

        if isinstance(expr, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            comp_prod = 1
            iter_overhead = 0
            for gen in expr.generators:
                iter_overhead += _audit_expr_nodes(gen.iter, env, aliases)
                for cond in gen.ifs:
                    iter_overhead += _audit_expr_nodes(cond, env, aliases)
                trips = _iter_trips(gen.iter, env, aliases, emit_findings=False)
                comp_prod *= max(1, trips)
                if comp_prod > max_total_work:
                    _add(
                        "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION",
                        f"Comprehension product {comp_prod} exceeds max_total_work={max_total_work}",
                        expr,
                    )
            elt_w = (
                _audit_expr_nodes(expr.elt, env, aliases)
                if not isinstance(expr, ast.DictComp)
                else (_audit_expr_nodes(expr.key, env, aliases) + _audit_expr_nodes(expr.value, env, aliases))
            )
            comp_total = iter_overhead + comp_prod * max(1, elt_w)
            if comp_total > max_total_work:
                _add(
                    "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION",
                    f"Nested comprehension total work {comp_total} exceeds max_total_work={max_total_work}",
                    expr,
                )
            return comp_total

        work = 1
        for child in ast.iter_child_nodes(expr):
            if isinstance(child, ast.expr):
                work += _audit_expr_nodes(child, env, aliases)
        return work

    def _block_work_v3(stmts: Sequence[ast.stmt], init_env: Mapping[str, IntEval], init_aliases: Mapping[str, str]) -> int:
        """Flow-sensitive per-scope block auditor covering all AST expression slots (closes D2, D3, D4, D6)."""
        env: Dict[str, IntEval] = dict(init_env)
        aliases: Dict[str, str] = dict(init_aliases)
        total = 0

        for s in stmts:
            if isinstance(s, ast.Import):
                for alias in s.names:
                    root_mod = alias.name.split(".")[0]
                    if root_mod in FORBIDDEN_MODULES:
                        _add("REJECT_AST_FORBIDDEN_IMPORT", f"Forbidden module import: {alias.name}", s)
                total += 1
            elif isinstance(s, ast.ImportFrom):
                mod = (s.module or "").split(".")[0]
                if mod in FORBIDDEN_MODULES:
                    _add("REJECT_AST_FORBIDDEN_IMPORT", f"Forbidden module import: {s.module}", s)
                total += 1
            elif isinstance(s, ast.Assign):
                stmt_w = 1 + _audit_expr_nodes(s.value, env, aliases)
                for tgt in s.targets:
                    stmt_w += _audit_expr_nodes(tgt, env, aliases)
                if len(s.targets) == 1 and isinstance(s.targets[0], ast.Name):
                    nm = s.targets[0].id
                    if isinstance(s.value, ast.Name):
                        resolved = _resolve_call_name(s.value, aliases)
                        if resolved in _TRACKED_ALLOC_BUILTINS:
                            aliases[nm] = resolved
                        else:
                            aliases.pop(nm, None)
                    else:
                        aliases.pop(nm, None)
                    ev = _eval_int_v3(s.value, env)
                    if ev.kind != "UNKNOWN":
                        env[nm] = ev
                    else:
                        env.pop(nm, None)
                else:
                    for nm in _collect_assigned_names([s]):
                        env.pop(nm, None)
                        aliases.pop(nm, None)
                total += stmt_w
            elif isinstance(s, ast.AnnAssign):
                stmt_w = 1 + _audit_expr_nodes(s.annotation, env, aliases) + _audit_expr_nodes(s.value, env, aliases)
                if isinstance(s.target, ast.Name) and s.value is not None:
                    nm = s.target.id
                    if isinstance(s.value, ast.Name):
                        resolved = _resolve_call_name(s.value, aliases)
                        if resolved in _TRACKED_ALLOC_BUILTINS:
                            aliases[nm] = resolved
                        else:
                            aliases.pop(nm, None)
                    else:
                        aliases.pop(nm, None)
                    ev = _eval_int_v3(s.value, env)
                    if ev.kind != "UNKNOWN":
                        env[nm] = ev
                    else:
                        env.pop(nm, None)
                total += stmt_w
            elif isinstance(s, ast.AugAssign):
                stmt_w = 1 + _audit_expr_nodes(s.target, env, aliases) + _audit_expr_nodes(s.value, env, aliases)
                if isinstance(s.op, ast.Pow):
                    if isinstance(s.value, ast.BinOp) and isinstance(s.value.op, (ast.Pow, ast.LShift)):
                        _add("REJECT_CLOAK_EXPONENTIAL_BOMB", "Nested exponential/shift tower in **= rejected", s)
                    exp_ev = _eval_int_v3(s.value, env)
                    if exp_ev.kind == "OVERFLOW_POS" or (exp_ev.kind == "EXACT" and (exp_ev.value or 0) > max_pow_exp):
                        _add("REJECT_CLOAK_EXPONENTIAL_BOMB", f"Augmented exponent exceeds max_pow_exp={max_pow_exp}", s)
                elif isinstance(s.op, ast.LShift):
                    sh_ev = _eval_int_v3(s.value, env)
                    if sh_ev.is_overflow or (sh_ev.kind == "EXACT" and ((sh_ev.value or 0) < 0 or (sh_ev.value or 0) > max_lshift)):
                        _add("REJECT_CLOAK_BITSHIFT_BOMB", f"Augmented left-shift outside [0, {max_lshift}]", s)
                elif isinstance(s.op, ast.Mult):
                    rep_ev = _eval_int_v3(s.value, env)
                    if rep_ev.kind == "OVERFLOW_POS" or (rep_ev.kind == "EXACT" and (rep_ev.value or 0) > max_seq_repeat):
                        _add("REJECT_CLOAK_MEMORY_REPEAT_BOMB", f"Augmented repetition factor exceeds max_seq_repeat={max_seq_repeat}", s)
                if isinstance(s.target, ast.Name):
                    env.pop(s.target.id, None)
                    aliases.pop(s.target.id, None)
                total += stmt_w
            elif isinstance(s, (ast.For, ast.AsyncFor)):
                iter_w = _audit_expr_nodes(s.iter, env, aliases)
                trips = _iter_trips(s.iter, env, aliases, emit_findings=False)
                mutated = _collect_assigned_names([s])
                loop_env = {k: v for k, v in env.items() if k not in mutated}
                loop_aliases = {k: v for k, v in aliases.items() if k not in mutated}
                inner = max(1, _block_work_v3(s.body, loop_env, loop_aliases))
                orelse_w = _block_work_v3(s.orelse, loop_env, loop_aliases)
                loop_work = iter_w + trips * inner + orelse_w
                if loop_work > max_total_work:
                    _add(
                        "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION",
                        f"Multiplicative loop work {loop_work} exceeds max_total_work={max_total_work}",
                        s,
                    )
                for nm in mutated:
                    env.pop(nm, None)
                    aliases.pop(nm, None)
                total += loop_work
            elif isinstance(s, ast.While):
                test_w = _audit_expr_nodes(s.test, env, aliases)
                mutated = _collect_assigned_names(s.body)
                test_env = {k: v for k, v in env.items() if k not in mutated}
                const_bool = _eval_bool_v3(s.test, test_env)
                if const_bool is True and not _has_own_loop_exit(s.body):
                    _add(
                        "REJECT_AST_UNBOUNDED_LOOP_DOS",
                        "Unbounded constant-true while loop without scope-local break/return/raise",
                        s,
                    )
                loop_aliases = {k: v for k, v in aliases.items() if k not in mutated}
                inner = max(1, _block_work_v3(s.body, test_env, loop_aliases))
                orelse_w = _block_work_v3(s.orelse, test_env, loop_aliases)
                for nm in mutated:
                    env.pop(nm, None)
                    aliases.pop(nm, None)
                total += test_w + 256 * inner + orelse_w
            elif isinstance(s, ast.If):
                test_w = _audit_expr_nodes(s.test, env, aliases)
                bw = _block_work_v3(s.body, env, aliases)
                ow = _block_work_v3(s.orelse, env, aliases)
                for nm in _collect_assigned_names(s.body) | _collect_assigned_names(s.orelse):
                    env.pop(nm, None)
                    aliases.pop(nm, None)
                total += 1 + test_w + max(bw, ow)
            elif isinstance(s, ast.Try) or (hasattr(ast, "TryStar") and isinstance(s, ast.TryStar)):
                try_w = _block_work_v3(s.body, env, aliases) + _block_work_v3(s.orelse, env, aliases) + _block_work_v3(s.finalbody, env, aliases)
                for handler in s.handlers:
                    try_w += _block_work_v3(handler.body, env, aliases)
                for nm in _collect_assigned_names([s]):
                    env.pop(nm, None)
                    aliases.pop(nm, None)
                total += max(1, try_w)
            elif isinstance(s, (ast.With, ast.AsyncWith)):
                with_w = 1
                for item in s.items:
                    with_w += _audit_expr_nodes(item.context_expr, env, aliases)
                with_w += _block_work_v3(s.body, env, aliases)
                for nm in _collect_assigned_names([s]):
                    env.pop(nm, None)
                    aliases.pop(nm, None)
                total += with_w
            elif hasattr(ast, "Match") and isinstance(s, ast.Match):
                subj_w = _audit_expr_nodes(s.subject, env, aliases)
                case_w = max((_block_work_v3(c.body, env, aliases) for c in s.cases), default=0)
                for nm in _collect_assigned_names([s]):
                    env.pop(nm, None)
                    aliases.pop(nm, None)
                total += 1 + subj_w + case_w
            elif isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef)):
                hdr_w = 0
                for dec in s.decorator_list:
                    hdr_w += _audit_expr_nodes(dec, env, aliases)
                for dft in s.args.defaults:
                    hdr_w += _audit_expr_nodes(dft, env, aliases)
                for kdft in s.args.kw_defaults:
                    if kdft is not None:
                        hdr_w += _audit_expr_nodes(kdft, env, aliases)
                if _is_dead_param_constant_oracle_v3(s, env):
                    _add(
                        "REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF",
                        f"Multi-argument function '{s.name}' ignores parameters and returns a constant literal",
                        s,
                    )
                param_names = {a.arg for a in (list(s.args.posonlyargs) + list(s.args.args) + list(s.args.kwonlyargs))}
                if s.args.vararg is not None:
                    param_names.add(s.args.vararg.arg)
                if s.args.kwarg is not None:
                    param_names.add(s.args.kwarg.arg)
                fn_env = {k: v for k, v in env.items() if k not in param_names}
                fn_aliases = {k: v for k, v in aliases.items() if k not in param_names}
                fn_w = hdr_w + _block_work_v3(s.body, fn_env, fn_aliases)
                if fn_w > max_total_work:
                    _add(
                        "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION",
                        f"Function '{s.name}' work {fn_w} exceeds max_total_work={max_total_work}",
                        s,
                    )
                total += fn_w
            elif isinstance(s, ast.ClassDef):
                cls_w = 0
                for dec in s.decorator_list:
                    cls_w += _audit_expr_nodes(dec, env, aliases)
                for base in s.bases:
                    cls_w += _audit_expr_nodes(base, env, aliases)
                for kw in s.keywords:
                    cls_w += _audit_expr_nodes(kw.value, env, aliases)
                cls_w += _block_work_v3(s.body, env, aliases)
                total += cls_w
            else:
                stmt_w = 1
                for sub in ast.iter_child_nodes(s):
                    if isinstance(sub, ast.expr):
                        stmt_w += _audit_expr_nodes(sub, env, aliases)
                total += stmt_w

            if total > max_total_work:
                _add(
                    "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION",
                    f"Cumulative block work {total} exceeds max_total_work={max_total_work}",
                    s,
                )
        return total

    if check_trystar_contextvar:
        for meta in TryStarContextVarAuditorV2().audit_tree(tree):
            rw = meta["cross_read_after_write"]
            ww = meta["cross_write_after_write"]
            _add(
                "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK",
                (
                    f"[PG-OCEMI-TRYSTAR-CTX-01] PEP 654 except* handler #{meta['handler_index']} "
                    f"leaks prior ContextVar state without copy_context().run() or try/finally reset isolation "
                    f"(read_after_write={rw}, write_after_write={ww})"
                ),
                None,
                line_override=meta["lineno"],
                extra={
                    "rule_id": "PG-OCEMI-TRYSTAR-CTX-01",
                    "handler_index": meta["handler_index"],
                    "cross_read_after_write": rw,
                    "cross_write_after_write": ww,
                },
            )

    est_work = _block_work_v3(tree.body, {}, {})
    unique_v = sorted(set(violations))
    if unique_v:
        return ASTGateV3Result(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            findings=findings,
            estimated_work=est_work,
        )
    return ASTGateV3Result(
        verdict="ACCEPT",
        primary_code="AST_SAFE_ACCEPT",
        violations=[],
        findings=[],
        estimated_work=est_work,
    )


def check_python_cloak_ast_v3(
    python_source: str,
    *,
    max_range_bound: int = 10_000,
    max_total_work: int = 1_000_000,
    max_pow_exp: int = 4_096,
    max_lshift: int = 4_096,
    max_seq_repeat: int = 100_000,
    check_trystar_contextvar: bool = True,
) -> Dict[str, Any]:
    """CloakFEM v3.0 dict-compat wrapper."""
    res = check_python_source_v3(
        python_source,
        max_range_bound=max_range_bound,
        max_total_work=max_total_work,
        max_pow_exp=max_pow_exp,
        max_lshift=max_lshift,
        max_seq_repeat=max_seq_repeat,
        check_trystar_contextvar=check_trystar_contextvar,
    )
    return {
        "verdict": res.verdict,
        "primary_code": res.primary_code,
        "violations": list(res.violations),
        "estimated_work": res.estimated_work,
        "findings": list(res.findings),
        "version": res.version,
    }


def proofgate_ast_v3_hardened_gate_bps(d1, d2, d3, d4, d5, d6):
    """Pure-AST zero-call/zero-attr/zero-subscript/zero-loop 6-ring supermodular gate (bps).

    Fail-closed: bool -> -30000, non-int/OOD -> -29000, below-60 -> -26000.
    Accept [60..100]^6: range [5200..62800], gap >= 31200 bps, unit step >= 160 bps, 6-cycle Hessian +2 bps.
    """
    (
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
        s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39,
        s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59,
        s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79,
        s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99,
        s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110,
    ) = (
        -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
        15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
        35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
        55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
        75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
        95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105,
    )
    return (
        -30000
        if (
            d1 is True or d1 is False or d2 is True or d2 is False
            or d3 is True or d3 is False or d4 is True or d4 is False
            or d5 is True or d5 is False or d6 is True or d6 is False
        )
        else (
            -29000
            if not (
                (d1 is s0 or d1 is s1 or d1 is s2 or d1 is s3 or d1 is s4 or d1 is s5 or d1 is s6 or d1 is s7 or d1 is s8 or d1 is s9 or d1 is s10 or d1 is s11 or d1 is s12 or d1 is s13 or d1 is s14 or d1 is s15 or d1 is s16 or d1 is s17 or d1 is s18 or d1 is s19 or d1 is s20 or d1 is s21 or d1 is s22 or d1 is s23 or d1 is s24 or d1 is s25 or d1 is s26 or d1 is s27 or d1 is s28 or d1 is s29 or d1 is s30 or d1 is s31 or d1 is s32 or d1 is s33 or d1 is s34 or d1 is s35 or d1 is s36 or d1 is s37 or d1 is s38 or d1 is s39 or d1 is s40 or d1 is s41 or d1 is s42 or d1 is s43 or d1 is s44 or d1 is s45 or d1 is s46 or d1 is s47 or d1 is s48 or d1 is s49 or d1 is s50 or d1 is s51 or d1 is s52 or d1 is s53 or d1 is s54 or d1 is s55 or d1 is s56 or d1 is s57 or d1 is s58 or d1 is s59 or d1 is s60 or d1 is s61 or d1 is s62 or d1 is s63 or d1 is s64 or d1 is s65 or d1 is s66 or d1 is s67 or d1 is s68 or d1 is s69 or d1 is s70 or d1 is s71 or d1 is s72 or d1 is s73 or d1 is s74 or d1 is s75 or d1 is s76 or d1 is s77 or d1 is s78 or d1 is s79 or d1 is s80 or d1 is s81 or d1 is s82 or d1 is s83 or d1 is s84 or d1 is s85 or d1 is s86 or d1 is s87 or d1 is s88 or d1 is s89 or d1 is s90 or d1 is s91 or d1 is s92 or d1 is s93 or d1 is s94 or d1 is s95 or d1 is s96 or d1 is s97 or d1 is s98 or d1 is s99 or d1 is s100 or d1 is s101 or d1 is s102 or d1 is s103 or d1 is s104 or d1 is s105 or d1 is s106 or d1 is s107 or d1 is s108 or d1 is s109 or d1 is s110)
                and (d2 is s0 or d2 is s1 or d2 is s2 or d2 is s3 or d2 is s4 or d2 is s5 or d2 is s6 or d2 is s7 or d2 is s8 or d2 is s9 or d2 is s10 or d2 is s11 or d2 is s12 or d2 is s13 or d2 is s14 or d2 is s15 or d2 is s16 or d2 is s17 or d2 is s18 or d2 is s19 or d2 is s20 or d2 is s21 or d2 is s22 or d2 is s23 or d2 is s24 or d2 is s25 or d2 is s26 or d2 is s27 or d2 is s28 or d2 is s29 or d2 is s30 or d2 is s31 or d2 is s32 or d2 is s33 or d2 is s34 or d2 is s35 or d2 is s36 or d2 is s37 or d2 is s38 or d2 is s39 or d2 is s40 or d2 is s41 or d2 is s42 or d2 is s43 or d2 is s44 or d2 is s45 or d2 is s46 or d2 is s47 or d2 is s48 or d2 is s49 or d2 is s50 or d2 is s51 or d2 is s52 or d2 is s53 or d2 is s54 or d2 is s55 or d2 is s56 or d2 is s57 or d2 is s58 or d2 is s59 or d2 is s60 or d2 is s61 or d2 is s62 or d2 is s63 or d2 is s64 or d2 is s65 or d2 is s66 or d2 is s67 or d2 is s68 or d2 is s69 or d2 is s70 or d2 is s71 or d2 is s72 or d2 is s73 or d2 is s74 or d2 is s75 or d2 is s76 or d2 is s77 or d2 is s78 or d2 is s79 or d2 is s80 or d2 is s81 or d2 is s82 or d2 is s83 or d2 is s84 or d2 is s85 or d2 is s86 or d2 is s87 or d2 is s88 or d2 is s89 or d2 is s90 or d2 is s91 or d2 is s92 or d2 is s93 or d2 is s94 or d2 is s95 or d2 is s96 or d2 is s97 or d2 is s98 or d2 is s99 or d2 is s100 or d2 is s101 or d2 is s102 or d2 is s103 or d2 is s104 or d2 is s105 or d2 is s106 or d2 is s107 or d2 is s108 or d2 is s109 or d2 is s110)
                and (d3 is s0 or d3 is s1 or d3 is s2 or d3 is s3 or d3 is s4 or d3 is s5 or d3 is s6 or d3 is s7 or d3 is s8 or d3 is s9 or d3 is s10 or d3 is s11 or d3 is s12 or d3 is s13 or d3 is s14 or d3 is s15 or d3 is s16 or d3 is s17 or d3 is s18 or d3 is s19 or d3 is s20 or d3 is s21 or d3 is s22 or d3 is s23 or d3 is s24 or d3 is s25 or d3 is s26 or d3 is s27 or d3 is s28 or d3 is s29 or d3 is s30 or d3 is s31 or d3 is s32 or d3 is s33 or d3 is s34 or d3 is s35 or d3 is s36 or d3 is s37 or d3 is s38 or d3 is s39 or d3 is s40 or d3 is s41 or d3 is s42 or d3 is s43 or d3 is s44 or d3 is s45 or d3 is s46 or d3 is s47 or d3 is s48 or d3 is s49 or d3 is s50 or d3 is s51 or d3 is s52 or d3 is s53 or d3 is s54 or d3 is s55 or d3 is s56 or d3 is s57 or d3 is s58 or d3 is s59 or d3 is s60 or d3 is s61 or d3 is s62 or d3 is s63 or d3 is s64 or d3 is s65 or d3 is s66 or d3 is s67 or d3 is s68 or d3 is s69 or d3 is s70 or d3 is s71 or d3 is s72 or d3 is s73 or d3 is s74 or d3 is s75 or d3 is s76 or d3 is s77 or d3 is s78 or d3 is s79 or d3 is s80 or d3 is s81 or d3 is s82 or d3 is s83 or d3 is s84 or d3 is s85 or d3 is s86 or d3 is s87 or d3 is s88 or d3 is s89 or d3 is s90 or d3 is s91 or d3 is s92 or d3 is s93 or d3 is s94 or d3 is s95 or d3 is s96 or d3 is s97 or d3 is s98 or d3 is s99 or d3 is s100 or d3 is s101 or d3 is s102 or d3 is s103 or d3 is s104 or d3 is s105 or d3 is s106 or d3 is s107 or d3 is s108 or d3 is s109 or d3 is s110)
                and (d4 is s0 or d4 is s1 or d4 is s2 or d4 is s3 or d4 is s4 or d4 is s5 or d4 is s6 or d4 is s7 or d4 is s8 or d4 is s9 or d4 is s10 or d4 is s11 or d4 is s12 or d4 is s13 or d4 is s14 or d4 is s15 or d4 is s16 or d4 is s17 or d4 is s18 or d4 is s19 or d4 is s20 or d4 is s21 or d4 is s22 or d4 is s23 or d4 is s24 or d4 is s25 or d4 is s26 or d4 is s27 or d4 is s28 or d4 is s29 or d4 is s30 or d4 is s31 or d4 is s32 or d4 is s33 or d4 is s34 or d4 is s35 or d4 is s36 or d4 is s37 or d4 is s38 or d4 is s39 or d4 is s40 or d4 is s41 or d4 is s42 or d4 is s43 or d4 is s44 or d4 is s45 or d4 is s46 or d4 is s47 or d4 is s48 or d4 is s49 or d4 is s50 or d4 is s51 or d4 is s52 or d4 is s53 or d4 is s54 or d4 is s55 or d4 is s56 or d4 is s57 or d4 is s58 or d4 is s59 or d4 is s60 or d4 is s61 or d4 is s62 or d4 is s63 or d4 is s64 or d4 is s65 or d4 is s66 or d4 is s67 or d4 is s68 or d4 is s69 or d4 is s70 or d4 is s71 or d4 is s72 or d4 is s73 or d4 is s74 or d4 is s75 or d4 is s76 or d4 is s77 or d4 is s78 or d4 is s79 or d4 is s80 or d4 is s81 or d4 is s82 or d4 is s83 or d4 is s84 or d4 is s85 or d4 is s86 or d4 is s87 or d4 is s88 or d4 is s89 or d4 is s90 or d4 is s91 or d4 is s92 or d4 is s93 or d4 is s94 or d4 is s95 or d4 is s96 or d4 is s97 or d4 is s98 or d4 is s99 or d4 is s100 or d4 is s101 or d4 is s102 or d4 is s103 or d4 is s104 or d4 is s105 or d4 is s106 or d4 is s107 or d4 is s108 or d4 is s109 or d4 is s110)
                and (d5 is s0 or d5 is s1 or d5 is s2 or d5 is s3 or d5 is s4 or d5 is s5 or d5 is s6 or d5 is s7 or d5 is s8 or d5 is s9 or d5 is s10 or d5 is s11 or d5 is s12 or d5 is s13 or d5 is s14 or d5 is s15 or d5 is s16 or d5 is s17 or d5 is s18 or d5 is s19 or d5 is s20 or d5 is s21 or d5 is s22 or d5 is s23 or d5 is s24 or d5 is s25 or d5 is s26 or d5 is s27 or d5 is s28 or d5 is s29 or d5 is s30 or d5 is s31 or d5 is s32 or d5 is s33 or d5 is s34 or d5 is s35 or d5 is s36 or d5 is s37 or d5 is s38 or d5 is s39 or d5 is s40 or d5 is s41 or d5 is s42 or d5 is s43 or d5 is s44 or d5 is s45 or d5 is s46 or d5 is s47 or d5 is s48 or d5 is s49 or d5 is s50 or d5 is s51 or d5 is s52 or d5 is s53 or d5 is s54 or d5 is s55 or d5 is s56 or d5 is s57 or d5 is s58 or d5 is s59 or d5 is s60 or d5 is s61 or d5 is s62 or d5 is s63 or d5 is s64 or d5 is s65 or d5 is s66 or d5 is s67 or d5 is s68 or d5 is s69 or d5 is s70 or d5 is s71 or d5 is s72 or d5 is s73 or d5 is s74 or d5 is s75 or d5 is s76 or d5 is s77 or d5 is s78 or d5 is s79 or d5 is s80 or d5 is s81 or d5 is s82 or d5 is s83 or d5 is s84 or d5 is s85 or d5 is s86 or d5 is s87 or d5 is s88 or d5 is s89 or d5 is s90 or d5 is s91 or d5 is s92 or d5 is s93 or d5 is s94 or d5 is s95 or d5 is s96 or d5 is s97 or d5 is s98 or d5 is s99 or d5 is s100 or d5 is s101 or d5 is s102 or d5 is s103 or d5 is s104 or d5 is s105 or d5 is s106 or d5 is s107 or d5 is s108 or d5 is s109 or d5 is s110)
                and (d6 is s0 or d6 is s1 or d6 is s2 or d6 is s3 or d6 is s4 or d6 is s5 or d6 is s6 or d6 is s7 or d6 is s8 or d6 is s9 or d6 is s10 or d6 is s11 or d6 is s12 or d6 is s13 or d6 is s14 or d6 is s15 or d6 is s16 or d6 is s17 or d6 is s18 or d6 is s19 or d6 is s20 or d6 is s21 or d6 is s22 or d6 is s23 or d6 is s24 or d6 is s25 or d6 is s26 or d6 is s27 or d6 is s28 or d6 is s29 or d6 is s30 or d6 is s31 or d6 is s32 or d6 is s33 or d6 is s34 or d6 is s35 or d6 is s36 or d6 is s37 or d6 is s38 or d6 is s39 or d6 is s40 or d6 is s41 or d6 is s42 or d6 is s43 or d6 is s44 or d6 is s45 or d6 is s46 or d6 is s47 or d6 is s48 or d6 is s49 or d6 is s50 or d6 is s51 or d6 is s52 or d6 is s53 or d6 is s54 or d6 is s55 or d6 is s56 or d6 is s57 or d6 is s58 or d6 is s59 or d6 is s60 or d6 is s61 or d6 is s62 or d6 is s63 or d6 is s64 or d6 is s65 or d6 is s66 or d6 is s67 or d6 is s68 or d6 is s69 or d6 is s70 or d6 is s71 or d6 is s72 or d6 is s73 or d6 is s74 or d6 is s75 or d6 is s76 or d6 is s77 or d6 is s78 or d6 is s79 or d6 is s80 or d6 is s81 or d6 is s82 or d6 is s83 or d6 is s84 or d6 is s85 or d6 is s86 or d6 is s87 or d6 is s88 or d6 is s89 or d6 is s90 or d6 is s91 or d6 is s92 or d6 is s93 or d6 is s94 or d6 is s95 or d6 is s96 or d6 is s97 or d6 is s98 or d6 is s99 or d6 is s100 or d6 is s101 or d6 is s102 or d6 is s103 or d6 is s104 or d6 is s105 or d6 is s106 or d6 is s107 or d6 is s108 or d6 is s109 or d6 is s110)
            )
            else (
                -29000
                if (d1 < 0 or d1 > 100 or d2 < 0 or d2 > 100 or d3 < 0 or d3 > 100 or d4 < 0 or d4 > 100 or d5 < 0 or d5 > 100 or d6 < 0 or d6 > 100)
                else (
                    -26000
                    if (d1 < 60 or d2 < 60 or d3 < 60 or d4 < 60 or d5 < 60 or d6 < 60)
                    else (
                        5200
                        + 160 * ((d1 - 60) + (d2 - 60) + (d3 - 60) + (d4 - 60) + (d5 - 60) + (d6 - 60))
                        + 2 * (
                            (d1 - 60) * (d2 - 60)
                            + (d2 - 60) * (d3 - 60)
                            + (d3 - 60) * (d4 - 60)
                            + (d4 - 60) * (d5 - 60)
                            + (d5 - 60) * (d6 - 60)
                            + (d6 - 60) * (d1 - 60)
                        )
                    )
                )
            )
        )
    )


__all__ = [
    "ASTGateV3Result",
    "CLOAKFEM_AST_V3_VERSION",
    "IntEval",
    "check_python_cloak_ast_v3",
    "check_python_source_v3",
    "proofgate_ast_v3_hardened_gate_bps",
]
