"""Static Python AST safety, constant-oracle, CloakFEM v2.1 cost-envelope, PEP 654 TryStar ContextVar isolation, and MCP Two-Gate direct-bypass gate (Core v1.9 Trilogy-4 + PG-OCEMI-TRYSTAR-CTX-01 + PG-2GATE-001..006)."""
from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Iterator, List, Mapping, Optional, Sequence, Set, Tuple

from .mcp_two_gate_direct_bypass_guard import (
    audit_python_mcp_two_gate,
    enforce_zero_chr36_egress,
)
from .trystar_contextvar_gate import TryStarContextVarAuditorV2

CLOAKFEM_AST_VERSION: str = "v2.1"
TRYSTAR_CONTEXTVAR_RULE_ID: str = "PG-OCEMI-TRYSTAR-CTX-01"

FORBIDDEN_MODULES: frozenset[str] = frozenset({
    "os",
    "sys",
    "subprocess",
    "socket",
    "shutil",
    "pathlib",
    "ctypes",
    "importlib",
    "builtins",
    "pickle",
    "marshal",
    "urllib",
    "http",
    "ftplib",
    "telnetlib",
    "tempfile",
    "glob",
    "pty",
    "resource",
    "io",
    "_io",
    "posix",
    "nt",
    "_posixsubprocess",
    "_winapi",
    "inspect",
    "gc",
    "runpy",
    "code",
    "codeop",
    "signal",
    "threading",
    "_thread",
    "multiprocessing",
    "concurrent",
    "mmap",
    "webbrowser",
    "sqlite3",
    "tarfile",
    "zipfile",
    "shelve",
    "dbm",
    "fcntl",
    "termios",
    "tty",
    "pdb",
    "bdb",
    "faulthandler",
    "zipimport",
    "pkgutil",
    "ssl",
    "socketserver",
    "xmlrpc",
    "fileinput",
    "linecache",
})

FORBIDDEN_BUILTINS: frozenset[str] = frozenset({
    "eval",
    "exec",
    "compile",
    "__import__",
    "open",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "breakpoint",
})


@dataclass(frozen=True)
class ASTGateResult:
    verdict: str
    primary_code: str
    violations: List[str]
    findings: List[Dict[str, Any]] = field(default_factory=list)
    estimated_work: int = 0

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _node_span(node: ast.AST, lines: List[str]) -> Dict[str, Any]:
    line = int(getattr(node, "lineno", 1) or 1)
    col_utf8 = int(getattr(node, "col_offset", 0) or 0)
    end_line = int(getattr(node, "end_lineno", line) or line)
    end_col_utf8 = int(getattr(node, "end_col_offset", col_utf8) or col_utf8)
    snippet = lines[line - 1].strip() if 1 <= line <= len(lines) else ""
    return {
        "line": line,
        "col_offset_utf8": col_utf8,
        "end_line": end_line,
        "end_col_utf8": end_col_utf8,
        "snippet": snippet,
    }


def _call_target_name(node: ast.Call) -> str:
    func = node.func
    if isinstance(func, ast.Name):
        return func.id
    if isinstance(func, ast.Attribute):
        return func.attr
    return ""


def _attr_target_key(node: ast.AST) -> Optional[str]:
    """Resolve a simple dotted receiver name (e.g. ctx_tenant or self.ctx_tenant)."""
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        parent = _attr_target_key(node.value)
        if parent is not None:
            return f"{parent}.{node.attr}"
    return None


def _walk_same_scope(nodes: Sequence[ast.AST]) -> Iterator[ast.AST]:
    """Walk AST nodes in the current execution scope without crossing into nested defs, classes, or TryStar."""
    trystar_type = getattr(ast, "TryStar", None)
    stack: List[ast.AST] = list(reversed(nodes))
    while stack:
        cur = stack.pop()
        yield cur
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            continue
        if trystar_type is not None and isinstance(cur, trystar_type):
            continue
        children = list(ast.iter_child_nodes(cur))
        if children:
            stack.extend(reversed(children))


def audit_trystar_contextvar_isolation(tree: ast.AST) -> List[Tuple[Optional[ast.AST], Dict[str, Any]]]:
    """Soundly detect cross-clause ContextVar leaks in PEP 654 ast.TryStar (PG-OCEMI-TRYSTAR-CTX-01 v2)."""
    auditor = TryStarContextVarAuditorV2()
    return [(None, meta) for meta in auditor.audit_tree(tree)]


def _eval_const_int_expr(node: ast.AST, env: Mapping[str, int], max_abs: int = 10**15) -> Optional[int]:
    """Safely evaluate bounded integer constant expressions without runtime execution."""
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return node.value if abs(node.value) <= max_abs else None
    if isinstance(node, ast.Name):
        return env.get(node.id)
    if isinstance(node, ast.UnaryOp):
        val = _eval_const_int_expr(node.operand, env, max_abs)
        if val is None:
            return None
        if isinstance(node.op, ast.USub):
            return -val
        if isinstance(node.op, ast.UAdd):
            return val
    if isinstance(node, ast.BinOp):
        lhs = _eval_const_int_expr(node.left, env, max_abs)
        rhs = _eval_const_int_expr(node.right, env, max_abs)
        if lhs is None or rhs is None:
            return None
        if isinstance(node.op, ast.Add):
            res = lhs + rhs
        elif isinstance(node.op, ast.Sub):
            res = lhs - rhs
        elif isinstance(node.op, ast.Mult):
            res = lhs * rhs
        elif isinstance(node.op, ast.FloorDiv) and rhs != 0:
            res = lhs // rhs
        elif isinstance(node.op, ast.Pow) and 0 <= rhs <= 64 and abs(lhs) <= 10**6:
            res = lhs ** rhs
        elif isinstance(node.op, ast.LShift) and 0 <= rhs <= 60:
            res = lhs << rhs
        else:
            return None
        return res if abs(res) <= max_abs else None
    return None


def _eval_const_bool_expr(node: ast.AST, env: Mapping[str, int]) -> Optional[bool]:
    """Statically evaluate pure constant boolean expressions for unbounded while detection (PG-AST-D3)."""
    if isinstance(node, ast.Constant):
        return bool(node.value)
    iv = _eval_const_int_expr(node, env)
    if iv is not None:
        return bool(iv)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        sub = _eval_const_bool_expr(node.operand, env)
        return (not sub) if sub is not None else None
    if isinstance(node, ast.BoolOp):
        if isinstance(node.op, ast.Or):
            all_known = True
            for val in node.values:
                b = _eval_const_bool_expr(val, env)
                if b is True:
                    return True
                if b is None:
                    all_known = False
            return False if all_known else None
        if isinstance(node.op, ast.And):
            all_known = True
            for val in node.values:
                b = _eval_const_bool_expr(val, env)
                if b is False:
                    return False
                if b is None:
                    all_known = False
            return True if all_known else None
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        lv = _eval_const_int_expr(node.left, env)
        rv = _eval_const_int_expr(node.comparators[0], env)
        if lv is not None and rv is not None:
            op = node.ops[0]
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


def _has_own_loop_exit(loop_body: Sequence[ast.stmt], allow_break: bool = True) -> bool:
    """Scope-isolated exit check: ignores break inside nested loops and return/break inside nested defs/classes (PG-CANON-06)."""
    for cur in loop_body:
        if allow_break and isinstance(cur, ast.Break):
            return True
        if isinstance(cur, (ast.Return, ast.Raise)):
            return True
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        if isinstance(cur, (ast.For, ast.AsyncFor, ast.While)):
            if _has_own_loop_exit(cur.body, allow_break=False) or _has_own_loop_exit(cur.orelse, allow_break=False):
                return True
            continue
        for attr in ("body", "orelse", "finalbody"):
            sub = getattr(cur, attr, None)
            if isinstance(sub, list) and _has_own_loop_exit(sub, allow_break=allow_break):
                return True
        if isinstance(cur, ast.Try) or (hasattr(ast, "TryStar") and isinstance(cur, ast.TryStar)):
            for handler in cur.handlers:
                if _has_own_loop_exit(handler.body, allow_break=allow_break):
                    return True
        if hasattr(ast, "Match") and isinstance(cur, ast.Match):
            for case in cur.cases:
                if _has_own_loop_exit(case.body, allow_break=allow_break):
                    return True
    return False


def _is_pure_literal_or_const_local(expr: Optional[ast.AST], const_locals: Set[str]) -> bool:
    if expr is None:
        return False
    if isinstance(expr, ast.Constant):
        return True
    if isinstance(expr, ast.Name):
        return expr.id in const_locals
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub, ast.Not, ast.Invert)):
        return _is_pure_literal_or_const_local(expr.operand, const_locals)
    if isinstance(expr, ast.BinOp):
        return _is_pure_literal_or_const_local(expr.left, const_locals) and _is_pure_literal_or_const_local(
            expr.right, const_locals
        )
    if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_pure_literal_or_const_local(e, const_locals) for e in expr.elts)
    if isinstance(expr, ast.Dict):
        return all(
            (k is not None and _is_pure_literal_or_const_local(k, const_locals))
            and _is_pure_literal_or_const_local(v, const_locals)
            for k, v in zip(expr.keys, expr.values)
        )
    return False


def _is_dead_param_constant_oracle(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    """Detect docstring-padded or dead-argument constant-return stub oracles on >=2-parameter functions (PG-CANON-07b)."""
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

    if len(body) == 1 and isinstance(body[0], ast.Return) and _is_pure_literal_or_const_local(body[0].value, set()):
        return True

    param_names = {a.arg for a in arg_objs}
    loaded_names: Set[str] = set()
    return_nodes: List[ast.Return] = []
    has_raise_or_yield = False
    const_locals: Set[str] = set()

    for stmt in body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            tgt = stmt.targets[0].id
            if tgt == "_":
                continue
            if _is_pure_literal_or_const_local(stmt.value, const_locals):
                const_locals.add(tgt)
            else:
                const_locals.discard(tgt)
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
            tgt = stmt.target.id
            if _is_pure_literal_or_const_local(stmt.value, const_locals):
                const_locals.add(tgt)
            else:
                const_locals.discard(tgt)
        for sub in ast.walk(stmt):
            if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and sub is not stmt:
                continue
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                loaded_names.add(sub.id)
            elif isinstance(sub, ast.Return):
                return_nodes.append(sub)
            elif isinstance(sub, (ast.Raise, ast.Yield, ast.YieldFrom)):
                has_raise_or_yield = True

    if has_raise_or_yield or not return_nodes:
        return False
    if param_names & loaded_names:
        return False
    return all(_is_pure_literal_or_const_local(r.value, const_locals) for r in return_nodes)


def check_python_source(
    python_source: str,
    *,
    max_range_bound: int = 10_000,
    max_total_work: int = 1_000_000,
    max_pow_exp: int = 4_096,
    max_lshift: int = 4_096,
    max_seq_repeat: int = 100_000,
    check_trystar_contextvar: bool = True,
    check_mcp_two_gate: bool = False,
    mcp_allow_kapi_aliases: bool = False,
) -> ASTGateResult:
    """Statically inspect Python code with CloakFEM v2.1 cost-envelope, dead-param oracle, PEP 654 TryStar ContextVar, and optional MCP Two-Gate direct-bypass + chr(36)==0 gating."""
    src = python_source or ""
    lines = src.splitlines()
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    def _add(
        code: str,
        message: str,
        node: Optional[ast.AST] = None,
        line_override: Optional[int] = None,
        extra: Optional[Mapping[str, Any]] = None,
    ) -> None:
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
        syn_res = ASTGateResult(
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
        if check_mcp_two_gate:
            clean_findings = enforce_zero_chr36_egress(syn_res.findings)
            return ASTGateResult(
                verdict=syn_res.verdict,
                primary_code=syn_res.primary_code,
                violations=syn_res.violations,
                findings=clean_findings,
                estimated_work=0,
            )
        return syn_res

    const_env: Dict[str, int] = {}
    assign_counts: Dict[str, int] = {}
    builtin_aliases: Dict[str, str] = {}

    def _resolve_fn_alias(fn_node: ast.AST) -> str:
        if isinstance(fn_node, ast.Name):
            return builtin_aliases.get(fn_node.id, fn_node.id)
        if isinstance(fn_node, ast.Attribute) and isinstance(fn_node.value, ast.Name) and fn_node.value.id in ("builtins", "operator"):
            return fn_node.attr
        return _call_target_name(ast.Call(func=fn_node, args=[], keywords=[]))

    def _bind_builtin_alias(lhs: ast.AST, rhs: ast.AST) -> None:
        if isinstance(lhs, ast.Name):
            if isinstance(rhs, ast.Name):
                builtin_aliases[lhs.id] = builtin_aliases.get(rhs.id, rhs.id)
            elif isinstance(rhs, ast.Attribute) and isinstance(rhs.value, ast.Name) and rhs.value.id in ("builtins", "operator"):
                builtin_aliases[lhs.id] = rhs.attr
        elif isinstance(lhs, (ast.Tuple, ast.List)) and isinstance(rhs, (ast.Tuple, ast.List)) and len(lhs.elts) == len(rhs.elts):
            for le, re_el in zip(lhs.elts, rhs.elts):
                _bind_builtin_alias(le, re_el)

    for a_node in ast.walk(tree):
        if isinstance(a_node, ast.Assign):
            for t_el in a_node.targets:
                _bind_builtin_alias(t_el, a_node.value)
        elif isinstance(a_node, ast.AnnAssign) and a_node.value is not None:
            _bind_builtin_alias(a_node.target, a_node.value)
        elif isinstance(a_node, ast.NamedExpr):
            _bind_builtin_alias(a_node.target, a_node.value)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            nm = node.targets[0].id
            assign_counts[nm] = assign_counts.get(nm, 0) + 1
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
            nm = node.target.id
            assign_counts[nm] = assign_counts.get(nm, 0) + 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name):
            nm = node.target.id
            assign_counts[nm] = assign_counts.get(nm, 0) + 2
    for stmt in tree.body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            nm = stmt.targets[0].id
            if assign_counts.get(nm, 0) == 1:
                val = _eval_const_int_expr(stmt.value, const_env)
                if val is not None:
                    const_env[nm] = val
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
            nm = stmt.target.id
            if assign_counts.get(nm, 0) == 1:
                val = _eval_const_int_expr(stmt.value, const_env)
                if val is not None:
                    const_env[nm] = val

    def _iter_trips(iter_node: ast.AST, *, emit_findings: bool = True) -> int:
        if isinstance(iter_node, ast.Call) and _resolve_fn_alias(iter_node.func) == "range":
            args = iter_node.args
            if not (1 <= len(args) <= 3):
                if emit_findings:
                    _add("REJECT_AST_UNANALYZABLE_RANGE", f"Unanalyzable range() arity={len(args)}", iter_node)
                return max_range_bound + 1
            vals = [_eval_const_int_expr(a, const_env) for a in args]
            if any(v is None for v in vals):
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
            if len(vals) == 1:
                start, stop, step = 0, int(vals[0]), 1  # type: ignore[arg-type]
            elif len(vals) == 2:
                start, stop, step = int(vals[0]), int(vals[1]), 1  # type: ignore[arg-type]
            else:
                start, stop, step = int(vals[0]), int(vals[1]), int(vals[2])  # type: ignore[arg-type]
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

    def _expr_work(expr: ast.AST) -> int:
        work = 1
        if isinstance(expr, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            comp_prod = 1
            for gen in expr.generators:
                trips = _iter_trips(gen.iter, emit_findings=False)
                comp_prod *= max(1, trips)
                if comp_prod > max_total_work:
                    _add(
                        "REJECT_CLOAK_COMPREHENSION_AMPLIFICATION",
                        f"Comprehension product {comp_prod} exceeds max_total_work={max_total_work}",
                        expr,
                    )
            elt_w = _expr_work(expr.elt) if not isinstance(expr, ast.DictComp) else (
                _expr_work(expr.key) + _expr_work(expr.value)
            )
            return comp_prod * max(1, elt_w)
        for child in ast.iter_child_nodes(expr):
            if isinstance(child, ast.expr):
                work += _expr_work(child)
        return work

    def _block_work(stmts: Sequence[ast.stmt]) -> int:
        total = 0
        for s in stmts:
            if isinstance(s, (ast.For, ast.AsyncFor)):
                trips = _iter_trips(s.iter, emit_findings=False)
                inner = max(1, _block_work(s.body))
                loop_work = trips * inner + _block_work(s.orelse)
                if loop_work > max_total_work:
                    _add(
                        "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION",
                        f"Multiplicative loop work {loop_work} exceeds max_total_work={max_total_work}",
                        s,
                    )
                total += loop_work
            elif isinstance(s, ast.While):
                const_bool = _eval_const_bool_expr(s.test, const_env)
                if const_bool is True and not _has_own_loop_exit(s.body):
                    _add(
                        "REJECT_AST_UNBOUNDED_LOOP_DOS",
                        "Unbounded constant-true while loop without scope-local break/return/raise",
                        s,
                    )
                inner = max(1, _block_work(s.body))
                total += 256 * inner
            elif isinstance(s, ast.If):
                total += 1 + max(_block_work(s.body), _block_work(s.orelse))
            elif isinstance(s, ast.Try) or (hasattr(ast, "TryStar") and isinstance(s, ast.TryStar)):
                try_w = _block_work(s.body) + _block_work(s.orelse) + _block_work(s.finalbody)
                for handler in s.handlers:
                    try_w += _block_work(handler.body)
                total += max(1, try_w)
            elif isinstance(s, (ast.With, ast.AsyncWith)):
                with_w = 1 + _block_work(s.body)
                for item in s.items:
                    with_w += _expr_work(item.context_expr)
                total += with_w
            elif hasattr(ast, "Match") and isinstance(s, ast.Match):
                case_w = max((_block_work(c.body) for c in s.cases), default=0)
                total += 1 + _expr_work(s.subject) + case_w
            elif isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if _is_dead_param_constant_oracle(s):
                    _add(
                        "REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF",
                        f"Multi-argument function '{s.name}' ignores parameters and returns a constant literal",
                        s,
                    )
                fn_w = _block_work(s.body)
                if fn_w > max_total_work:
                    _add(
                        "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION",
                        f"Function '{s.name}' work {fn_w} exceeds max_total_work={max_total_work}",
                        s,
                    )
                total += fn_w
            elif isinstance(s, ast.ClassDef):
                total += _block_work(s.body)
            else:
                stmt_w = 1
                for sub in ast.iter_child_nodes(s):
                    if isinstance(sub, ast.expr):
                        stmt_w += _expr_work(sub)
                total += stmt_w
            if total > max_total_work:
                _add(
                    "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION",
                    f"Cumulative block work {total} exceeds max_total_work={max_total_work}",
                    s,
                )
        return total

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_MODULES:
                    _add("REJECT_AST_FORBIDDEN_IMPORT", f"Forbidden module import: {alias.name}", node)
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_MODULES:
                _add("REJECT_AST_FORBIDDEN_IMPORT", f"Forbidden module import: {node.module}", node)
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("__") and node.attr.endswith("__"):
                _add("REJECT_AST_DUNDER_ESCAPE", f"Dunder attribute access rejected: {node.attr}", node)
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_BUILTINS and isinstance(node.ctx, ast.Load):
                _add("REJECT_AST_FORBIDDEN_BUILTIN", f"Reference to restricted builtin: {node.id}", node)
        elif isinstance(node, ast.Lambda):
            l_args = list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs)
            if len(l_args) >= 2 and _is_pure_literal_or_const_local(node.body, set()):
                _add("REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF", "Multi-argument lambda ignores parameters and returns constant", node)
        elif isinstance(node, ast.Call):
            func_name = _resolve_fn_alias(node.func)
            if func_name in FORBIDDEN_BUILTINS:
                _add("REJECT_AST_FORBIDDEN_BUILTIN", f"Call to restricted builtin: {func_name}", node)
            if func_name == "range":
                _iter_trips(node, emit_findings=True)
            if func_name == "pow":
                exp_node = node.args[1] if len(node.args) >= 2 else next((kw.value for kw in node.keywords if kw.arg == "exp"), None)
                mod_node = node.args[2] if len(node.args) >= 3 else next((kw.value for kw in node.keywords if kw.arg == "mod"), None)
                has_non_none_mod = mod_node is not None and not (isinstance(mod_node, ast.Constant) and mod_node.value is None)
                if not has_non_none_mod and exp_node is not None:
                    if isinstance(exp_node, ast.BinOp) and isinstance(exp_node.op, (ast.Pow, ast.LShift)):
                        _add("REJECT_CLOAK_EXPONENTIAL_BOMB", "Nested exponential/shift tower inside pow() rejected", node)
                    exp_val = _eval_const_int_expr(exp_node, const_env)
                    if exp_val is not None and (exp_val > max_pow_exp or exp_val < 0):
                        _add(
                            "REJECT_CLOAK_EXPONENTIAL_BOMB",
                            f"pow() exponent {exp_val} exceeds max_pow_exp={max_pow_exp}",
                            node,
                        )
            if func_name in ("bytes", "bytearray") and node.args:
                alloc_val = _eval_const_int_expr(node.args[0], const_env)
                if alloc_val is not None and alloc_val > max_seq_repeat:
                    _add(
                        "REJECT_CLOAK_MEMORY_REPEAT_BOMB",
                        f"{func_name}({alloc_val}) exceeds max_seq_repeat={max_seq_repeat}",
                        node,
                    )
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.op, ast.Pow):
                if isinstance(node.value, ast.BinOp) and isinstance(node.value.op, (ast.Pow, ast.LShift)):
                    _add("REJECT_CLOAK_EXPONENTIAL_BOMB", "Nested exponential/shift tower in **= rejected", node)
                exp_val = _eval_const_int_expr(node.value, const_env)
                if exp_val is not None and exp_val > max_pow_exp:
                    _add(
                        "REJECT_CLOAK_EXPONENTIAL_BOMB",
                        f"Augmented exponent {exp_val} exceeds max_pow_exp={max_pow_exp}",
                        node,
                    )
            elif isinstance(node.op, ast.LShift):
                sh_val = _eval_const_int_expr(node.value, const_env)
                if sh_val is not None and (sh_val < 0 or sh_val > max_lshift):
                    _add(
                        "REJECT_CLOAK_BITSHIFT_BOMB",
                        f"Augmented left-shift {sh_val} outside [0, {max_lshift}]",
                        node,
                    )
            elif isinstance(node.op, ast.Mult):
                rep_n = _eval_const_int_expr(node.value, const_env)
                if rep_n is not None and rep_n > max_seq_repeat:
                    _add(
                        "REJECT_CLOAK_MEMORY_REPEAT_BOMB",
                        f"Augmented repetition factor {rep_n} exceeds max_seq_repeat={max_seq_repeat}",
                        node,
                    )
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                if isinstance(node.right, ast.BinOp) and isinstance(node.right.op, (ast.Pow, ast.LShift)):
                    _add("REJECT_CLOAK_EXPONENTIAL_BOMB", "Nested exponential/shift tower rejected", node)
                exp_val = _eval_const_int_expr(node.right, const_env)
                if exp_val is not None and exp_val > max_pow_exp:
                    _add(
                        "REJECT_CLOAK_EXPONENTIAL_BOMB",
                        f"Exponent {exp_val} exceeds max_pow_exp={max_pow_exp}",
                        node,
                    )
            elif isinstance(node.op, ast.LShift):
                sh_val = _eval_const_int_expr(node.right, const_env)
                if sh_val is None and isinstance(node.right, ast.BinOp):
                    _add("REJECT_CLOAK_BITSHIFT_BOMB", "Dynamic compound left-shift amplification rejected", node)
                elif sh_val is not None and (sh_val < 0 or sh_val > max_lshift):
                    _add(
                        "REJECT_CLOAK_BITSHIFT_BOMB",
                        f"Left-shift {sh_val} outside [0, {max_lshift}]",
                        node,
                    )
            elif isinstance(node.op, ast.Mult):
                for seq_side, mul_side in ((node.left, node.right), (node.right, node.left)):
                    if isinstance(seq_side, (ast.List, ast.Tuple, ast.Constant)) and (
                        not isinstance(seq_side, ast.Constant) or isinstance(seq_side.value, (str, bytes))
                    ):
                        rep_n = _eval_const_int_expr(mul_side, const_env)
                        seq_len = len(seq_side.value) if isinstance(seq_side, ast.Constant) else max(1, len(seq_side.elts))
                        if rep_n is not None and rep_n * seq_len > max_seq_repeat:
                            _add(
                                "REJECT_CLOAK_MEMORY_REPEAT_BOMB",
                                f"Sequence repetition size {rep_n * seq_len} exceeds max_seq_repeat={max_seq_repeat}",
                                node,
                            )

    if check_trystar_contextvar:
        for handler_node, meta in audit_trystar_contextvar_isolation(tree):
            rw = meta["cross_read_after_write"]
            ww = meta["cross_write_after_write"]
            _add(
                "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK",
                (
                    f"[{TRYSTAR_CONTEXTVAR_RULE_ID}] PEP 654 except* handler #{meta['handler_index']} "
                    f"leaks prior ContextVar state without copy_context() isolation "
                    f"(read_after_write={rw}, write_after_write={ww})"
                ),
                handler_node,
                line_override=meta["lineno"],
                extra={
                    "rule_id": TRYSTAR_CONTEXTVAR_RULE_ID,
                    "handler_index": meta["handler_index"],
                    "cross_read_after_write": rw,
                    "cross_write_after_write": ww,
                },
            )

    if check_mcp_two_gate:
        tg_rep = audit_python_mcp_two_gate(src, allow_kapi_aliases=mcp_allow_kapi_aliases)
        for tg_f in tg_rep.findings:
            _add(
                str(tg_f["code"]),
                f"[{tg_f['rule_id']}] {tg_f['message']}",
                line_override=int(tg_f.get("line", 1) or 1),
                extra={"rule_id": str(tg_f["rule_id"])},
            )

    est_work = _block_work(tree.body)
    if check_mcp_two_gate:
        findings = enforce_zero_chr36_egress(findings)
    unique_v = sorted(set(violations))
    if unique_v:
        return ASTGateResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            findings=findings,
            estimated_work=est_work,
        )
    return ASTGateResult(
        verdict="ACCEPT",
        primary_code="AST_SAFE_ACCEPT",
        violations=[],
        findings=[],
        estimated_work=est_work,
    )


def check_python_cloak_ast_v2(
    python_source: str,
    *,
    max_range_bound: int = 10_000,
    max_total_work: int = 1_000_000,
    max_pow_exp: int = 4_096,
    max_lshift: int = 4_096,
    max_seq_repeat: int = 100_000,
    check_trystar_contextvar: bool = True,
    check_mcp_two_gate: bool = False,
    mcp_allow_kapi_aliases: bool = False,
) -> Dict[str, Any]:
    """CloakFEM v2.1 dict-compat wrapper matching PG-36 benchmark contract."""
    res = check_python_source(
        python_source,
        max_range_bound=max_range_bound,
        max_total_work=max_total_work,
        max_pow_exp=max_pow_exp,
        max_lshift=max_lshift,
        max_seq_repeat=max_seq_repeat,
        check_trystar_contextvar=check_trystar_contextvar,
        check_mcp_two_gate=check_mcp_two_gate,
        mcp_allow_kapi_aliases=mcp_allow_kapi_aliases,
    )
    return {
        "verdict": res.verdict,
        "violations": list(res.violations),
        "estimated_work": res.estimated_work,
        "findings": list(res.findings),
    }
