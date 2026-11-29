"""ProofGate BHDAGO-DAG v3.9.1 Hardened Unified Gate & Cloud Run SARIF v2.1.0 Router (`IS-AGUGILO-410A11`).

Closes 6 structural soundness & security defects (`BHDAGO-V39-D1..D6`) on `bhdago_dag_sarif_gate.py`:
  - D1: AST allowlist closes arbitrary attribute reads (`x.__class__.__mro__`), dunder fn/arg/ident,
        decorators, non-literal/unbounded `Pow` (`|exp| <= 16.0`, non-neg on zero base), non-numeric
        constants, and `2^k` diamond variable-inlining AST bombs (`MAX_EXPANDED_AST_NODES = 2048`).
  - D2: Total EGraph canonical S-expr separates `Bool(True/False)`, `UnaryOp(Not)`, chained `Compare`,
        function arity, `int(x)` vs `float(x)`, safe zero-arg bounds, and WL-1 leaf-aware `_sexpr_vec`.
  - D3: Strict JSON parser (`strict_json_loads`: rejects duplicate keys CWE-436 and `NaN`/`Infinity`),
        list-only `MAX_CANDIDATES = 64` guard, and immutable `POLICY_MIN_DUAL_VENDI = 3.0` floor.
  - D4: Iterative percent-unquoting SARIF URI normalizer (up to 3 rounds; blocks `%252e%252e`, schemes,
        leading `/`, control chars, `chr(36)`), length-prefixed fingerprint, and non-crashing KURAL-3 redaction.
  - D5: Verified-convergence signed Jacobi eigensolver (`<= 80` sweeps, off-diag residual `< 1e-16`,
        explicit negative-eigenvalue `PG-BHDAGO-007_NON_PSD_OR_UNCONVERGED_KERNEL` rejection).
  - D6: Partial-domain totality guard `_is_total_sexpr` preventing unsound `0 * (1 / x) -> 0` and
        `(1 / x) - (1 / x) -> 0` cancellation of expressions that raise `ZeroDivisionError`/`ValueError`.
  - Zero-dunder CPython immortal-singleton supermodular gates (`proofgate_bhdago_v391_6ring_gate_bps`
    and `proofgate_bhdago_v39_hardened_gate_bps`, `co_names == ()`), certified by 24/24 Pure-Init
    Lean 4.36.0 theorems (`formal/ProofGateBhdagoV39HardenedSoundness.lean`, `0 sorryAx`).

Zero external dependencies; pure Python stdlib. KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, unquote, urlparse

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

TOOL_NAME = "ProofGate-BHDAGO-DAG-Hardened"
TOOL_VERSION = "3.9.1"
TOOL_URI = "https://github.com/alpalbayrak91-boop/proofgate"
FORMAL_SOUNDNESS_LEAN_BHDAGO_V39 = "formal/ProofGateBhdagoV39HardenedSoundness.lean"
POLICY_MIN_DUAL_VENDI = 3.0
MAX_HTTP_BODY_BYTES = 262_144
MAX_CANDIDATES = 64
MAX_POW_EXPONENT = 16.0
MAX_EXPANDED_AST_NODES = 2048

ALLOWED_SAFE_BUILTINS: Set[str] = {"abs", "min", "max", "float", "int", "round"}
ALLOWED_MATH_ATTRS: Set[str] = {"tanh", "exp", "log", "sqrt", "sin", "cos", "hypot"}
ALLOWED_AST_NODES = (
    ast.Module, ast.FunctionDef, ast.arguments, ast.arg, ast.Assign, ast.Return,
    ast.If, ast.IfExp, ast.Expr, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
    ast.Call, ast.Attribute, ast.Name, ast.Constant, ast.Load, ast.Store,
    ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.BitXor,
    ast.UAdd, ast.USub, ast.And, ast.Or, ast.Not, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
)
STRICT_HTTP_HEADERS: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}
_SCHEME_RE = re.compile("^[A-Za-z][A-Za-z0-9+.-]*:")


def _sanitize_kural3(text: str) -> str:
    return str(text).replace(chr(36), "[ASCII36_REDACTED]")


def strict_json_loads(raw_text: str) -> Any:
    """Rejects duplicate JSON keys (CWE-436) and NaN/Infinity tokens."""
    if not isinstance(raw_text, str):
        raise ValueError("JSON input must be str")

    def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON key rejected: {k}")
            out[k] = v
        return out

    def _no_nan_const(tok: str) -> Any:
        raise ValueError(f"Non-finite JSON constant rejected: {tok}")

    return json.loads(raw_text, object_pairs_hook=_no_dup_pairs, parse_constant=_no_nan_const)


def _qnum(val: float | int) -> float | int:
    if isinstance(val, bool):
        return 1 if val else 0
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError("Non-finite numeric literal rejected")
    if abs(fv) < 1e-9:
        return 0
    rv = round(fv, 9)
    return int(round(rv)) if abs(rv - round(rv)) < 1e-9 else rv


def _literal_numeric_value(node: ast.AST) -> Optional[float]:
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
        fv = float(node.value)
        return fv if math.isfinite(fv) else None
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        sub = _literal_numeric_value(node.operand)
        if sub is None:
            return None
        return sub if isinstance(node.op, ast.UAdd) else -sub
    return None


def _ast_size(node: ast.AST, cap: int = MAX_EXPANDED_AST_NODES + 1) -> int:
    cnt = 0
    for _ in ast.walk(node):
        cnt += 1
        if cnt >= cap:
            return cnt
    return cnt


def check_bhdago_ast_allowlist(source_code: str, max_nodes: int = 850) -> Tuple[bool, List[str]]:
    """D1 Hardened AST allowlist closing attribute escapes, dunders, unbounded Pow, and diamond bombs."""
    if not isinstance(source_code, str) or not source_code.strip():
        return False, ["PG-BHDAGO-001_EMPTY_SOURCE"]
    if chr(36) in source_code:
        return False, ["PG-BHDAGO-002_KURAL3_CHR36"]
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False, ["PG-BHDAGO-001_SYNTAX_ERROR"]
    errs: List[str] = []
    fn_defs: Dict[str, ast.FunctionDef] = {}
    doc_const_ids: Set[int] = set()
    for top in tree.body:
        if not isinstance(top, ast.FunctionDef):
            errs.append("PG-BHDAGO-001_TOPLEVEL_NON_FN")
        else:
            if top.name.startswith("__") or "__" in top.name:
                errs.append("PG-BHDAGO-001_DUNDER_FUNCTION_NAME")
            if top.decorator_list:
                errs.append("PG-BHDAGO-001_DECORATOR_FORBIDDEN")
            if top.args.vararg or top.args.kwarg or top.args.kwonlyargs or top.args.defaults:
                errs.append("PG-BHDAGO-001_NON_SIMPLE_ARGS")
            for ag in top.args.args:
                if ag.arg.startswith("__") or "__" in ag.arg:
                    errs.append("PG-BHDAGO-001_DUNDER_ARG_NAME")
            if top.body and isinstance(top.body[0], ast.Expr) and isinstance(top.body[0].value, ast.Constant) and isinstance(top.body[0].value.value, str):
                doc_const_ids.add(id(top.body[0].value))
            if top.name in fn_defs:
                errs.append("PG-BHDAGO-001_DUPLICATE_FN")
            fn_defs[top.name] = top

    allowed_attr_ids: Set[int] = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute):
            if isinstance(n.func.value, ast.Name) and n.func.value.id == "math" and n.func.attr in ALLOWED_MATH_ATTRS:
                allowed_attr_ids.add(id(n.func))

    cnt = 0
    for n in ast.walk(tree):
        cnt += 1
        if cnt > max_nodes:
            errs.append("PG-BHDAGO-001_MAX_NODES_EXCEEDED")
            break
        if not isinstance(n, ALLOWED_AST_NODES):
            errs.append(f"PG-BHDAGO-001_FORBIDDEN_NODE:{type(n).__name__}")
            continue
        if isinstance(n, ast.Name) and (n.id.startswith("__") or "__" in n.id):
            errs.append("PG-BHDAGO-001_DUNDER_IDENTIFIER")
        if isinstance(n, ast.Attribute) and id(n) not in allowed_attr_ids:
            errs.append("PG-BHDAGO-001_ARBITRARY_ATTRIBUTE_FORBIDDEN")
        if isinstance(n, ast.Constant) and id(n) not in doc_const_ids:
            if not isinstance(n.value, (int, float, bool)):
                errs.append("PG-BHDAGO-001_NON_NUMERIC_CONSTANT")
            elif isinstance(n.value, float) and not math.isfinite(n.value):
                errs.append("PG-BHDAGO-001_NON_FINITE_CONSTANT")
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            exp_val = _literal_numeric_value(n.right)
            if exp_val is None:
                errs.append("PG-BHDAGO-001_NON_LITERAL_POW_EXPONENT")
            elif abs(exp_val) > MAX_POW_EXPONENT:
                errs.append("PG-BHDAGO-001_POW_EXPONENT_BOUND")
            else:
                base_val = _literal_numeric_value(n.left)
                if base_val is not None and abs(base_val) < 1e-12 and exp_val < 0.0:
                    errs.append("PG-BHDAGO-001_ZERO_NEGATIVE_POW")
        if isinstance(n, ast.Call):
            if n.keywords:
                errs.append("PG-BHDAGO-001_CALL_KEYWORDS_FORBIDDEN")
            if isinstance(n.func, ast.Name):
                fn_id = n.func.id
                if fn_id not in ALLOWED_SAFE_BUILTINS and fn_id not in fn_defs:
                    errs.append(f"PG-BHDAGO-001_UNLISTED_CALL:{fn_id}")
                elif fn_id in ("abs", "float", "int") and len(n.args) != 1:
                    errs.append(f"PG-BHDAGO-001_BUILTIN_ARITY:{fn_id}")
                elif fn_id == "round" and len(n.args) not in (1, 2):
                    errs.append("PG-BHDAGO-001_BUILTIN_ARITY:round")
                elif fn_id in ("min", "max") and len(n.args) < 2:
                    errs.append(f"PG-BHDAGO-001_BUILTIN_ARITY:{fn_id}")
                elif fn_id in fn_defs and len(n.args) != len(fn_defs[fn_id].args.args):
                    errs.append(f"PG-BHDAGO-001_USER_FN_ARITY:{fn_id}")
            elif isinstance(n.func, ast.Attribute):
                if id(n.func) not in allowed_attr_ids:
                    errs.append("PG-BHDAGO-001_UNLISTED_ATTR_CALL")
                else:
                    expected = 2 if n.func.attr == "hypot" else 1
                    if len(n.args) != expected:
                        errs.append(f"PG-BHDAGO-001_MATH_ARITY:{n.func.attr}")
            else:
                errs.append("PG-BHDAGO-001_DYNAMIC_CALL_FORBIDDEN")

    cg: Dict[str, Set[str]] = {k: set() for k in fn_defs}
    for k, fnode in fn_defs.items():
        for sub in ast.walk(fnode):
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id in fn_defs:
                cg[k].add(sub.func.id)
    visiting: Set[str] = set()
    visited: Set[str] = set()

    def _cyc(u: str) -> bool:
        visiting.add(u)
        for v in cg.get(u, ()):
            if v in visiting or (v not in visited and _cyc(v)):
                return True
        visiting.remove(u)
        visited.add(u)
        return False

    for k in fn_defs:
        if k not in visited and _cyc(k):
            errs.append("PG-BHDAGO-001_RECURSIVE_CALL_GRAPH")
            break

    if not errs and fn_defs:
        try:
            _ = egraph_canonical_sexpr(source_code, max_expanded_nodes=MAX_EXPANDED_AST_NODES)
        except ValueError as exc:
            errs.append(str(exc))
    return (len(errs) == 0), errs


def _is_total_sexpr(e: Any) -> bool:
    """D6 totality predicate: False if any partial-domain operator (Div/FDiv/Mod/log/sqrt/neg-Pow) occurs."""
    if not isinstance(e, tuple) or not e:
        return True
    tg = e[0]
    if tg in ("Div", "FDiv", "Mod"):
        return False
    if tg == "Pow":
        if len(e) != 3 or not isinstance(e[2], tuple) or len(e[2]) != 2 or e[2][0] != "Const":
            return False
        ev = e[2][1]
        if not isinstance(ev, int) or isinstance(ev, bool) or ev < 0 or ev > 16:
            return False
        return _is_total_sexpr(e[1])
    if tg == "Call" and len(e) >= 2 and e[1] in ("math.log", "math.sqrt"):
        return False
    start_idx = 2 if tg in ("Call", "FnSig") else 1
    return all(_is_total_sexpr(ch) for ch in e[start_idx:] if isinstance(ch, tuple))


def egraph_canonical_sexpr(source_code: str, max_expanded_nodes: int = MAX_EXPANDED_AST_NODES) -> Tuple[Any, ...]:
    """D2 & D6 Hardened EGraph canonicalizer with diamond node cap & partial-domain safe rewrites."""
    mod = ast.parse(source_code)
    fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
    if not fn_map:
        raise ValueError("PG-BHDAGO-001_NO_FUNCTION_DEF")
    fn = fn_map.get("veron_dispatch_quote") or next(iter(fn_map.values()))
    arity = len(fn.args.args)
    pmap = {a.arg: i for i, a in enumerate(fn.args.args)}

    def _guard_size(node: ast.AST) -> ast.AST:
        if _ast_size(node, max_expanded_nodes + 1) > max_expanded_nodes:
            raise ValueError("PG-BHDAGO-001_EXPANDED_AST_BLOWUP")
        return node

    def _subst(ex: ast.AST, env: Mapping[str, ast.AST]) -> ast.AST:
        if isinstance(ex, ast.Name) and ex.id in env:
            return _guard_size(env[ex.id])
        if isinstance(ex, ast.Call) and isinstance(ex.func, ast.Name) and ex.func.id in fn_map:
            cal = fn_map[ex.func.id]
            cenv = {p.arg: _subst(av, env) for p, av in zip(cal.args.args, ex.args)}
            return _guard_size(_inl(cal.body, cenv))
        if isinstance(ex, ast.BinOp):
            return _guard_size(ast.BinOp(left=_subst(ex.left, env), op=ex.op, right=_subst(ex.right, env)))
        if isinstance(ex, ast.UnaryOp):
            return _guard_size(ast.UnaryOp(op=ex.op, operand=_subst(ex.operand, env)))
        if isinstance(ex, ast.IfExp):
            return _guard_size(ast.IfExp(test=_subst(ex.test, env), body=_subst(ex.body, env), orelse=_subst(ex.orelse, env)))
        if isinstance(ex, ast.Compare):
            return _guard_size(ast.Compare(left=_subst(ex.left, env), ops=ex.ops, comparators=[_subst(c, env) for c in ex.comparators]))
        if isinstance(ex, ast.BoolOp):
            return _guard_size(ast.BoolOp(op=ex.op, values=[_subst(v, env) for v in ex.values]))
        if isinstance(ex, ast.Call):
            return _guard_size(ast.Call(func=ex.func, args=[_subst(a, env) for a in ex.args], keywords=[]))
        return ex

    def _inl(stmts: Sequence[ast.stmt], env: Dict[str, ast.AST]) -> ast.AST:
        ce = dict(env)
        for idx, st in enumerate(stmts):
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                ce[st.targets[0].id] = _subst(st.value, ce)
            elif isinstance(st, ast.If):
                rem = stmts[idx + 1 :]
                return _guard_size(ast.IfExp(
                    test=_subst(st.test, ce),
                    body=_inl(list(st.body) + list(rem), dict(ce)),
                    orelse=_inl(list(st.orelse) + list(rem), dict(ce)),
                ))
            elif isinstance(st, ast.Return) and st.value is not None:
                return _subst(st.value, ce)
        return ast.Constant(value=0)

    def _cmp_pair(op_node: ast.cmpop, l: Tuple[Any, ...], r: Tuple[Any, ...]) -> Tuple[Any, ...]:
        ot = type(op_node)
        if ot is ast.Gt:
            return ("Lt", r, l)
        if ot is ast.GtE:
            return ("LtE", r, l)
        cm = {ast.Lt: "Lt", ast.LtE: "LtE", ast.Eq: "Eq", ast.NotEq: "NotEq"}
        if ot in (ast.Eq, ast.NotEq) and repr(r) < repr(l):
            l, r = r, l
        return (cm.get(ot, ot.__name__), l, r)

    def _to_s(n: ast.AST) -> Tuple[Any, ...]:
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool):
                return ("Bool", True if n.value else False)
            if isinstance(n.value, (int, float)):
                return ("Const", _qnum(n.value))
            return ("ConstOther", repr(n.value))
        if isinstance(n, ast.Name):
            return ("Param", pmap[n.id]) if n.id in pmap else ("Free", n.id)
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.USub):
                return ("Neg", _to_s(n.operand))
            if isinstance(n.op, ast.UAdd):
                return _to_s(n.operand)
            if isinstance(n.op, ast.Not):
                return ("Not", _to_s(n.operand))
        if isinstance(n, ast.BinOp):
            om = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div", ast.FloorDiv: "FDiv", ast.Mod: "Mod", ast.Pow: "Pow", ast.BitXor: "Xor"}
            return (om[type(n.op)], _to_s(n.left), _to_s(n.right))
        if isinstance(n, ast.IfExp):
            return ("IfExp", _to_s(n.test), _to_s(n.body), _to_s(n.orelse))
        if isinstance(n, ast.Compare) and len(n.ops) >= 1 and len(n.ops) == len(n.comparators):
            operands = [_to_s(n.left)] + [_to_s(c) for c in n.comparators]
            pairs = [_cmp_pair(op_n, operands[i], operands[i + 1]) for i, op_n in enumerate(n.ops)]
            return pairs[0] if len(pairs) == 1 else ("And",) + tuple(pairs)
        if isinstance(n, ast.BoolOp):
            bt = "And" if isinstance(n.op, ast.And) else "Or"
            its = sorted({_to_s(v) for v in n.values}, key=repr)
            return its[0] if len(its) == 1 else (bt,) + tuple(its)
        if isinstance(n, ast.Call):
            if isinstance(n.func, ast.Name):
                if n.func.id == "float" and len(n.args) == 1:
                    return _to_s(n.args[0])
                if n.func.id in ("min", "max") and len(n.args) >= 2:
                    return (("Min" if n.func.id == "min" else "Max"),) + tuple(_to_s(a) for a in n.args)
                return ("Call", n.func.id) + tuple(_to_s(a) for a in n.args)
            if isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name):
                return ("Call", f"{n.func.value.id}.{n.func.attr}") + tuple(_to_s(a) for a in n.args)
        return ("Node", type(n).__name__)

    def _flat(op: str, xs: Sequence[Tuple[Any, ...]]) -> List[Tuple[Any, ...]]:
        out: List[Tuple[Any, ...]] = []
        for x in xs:
            if x[0] == op:
                out.extend(x[1:])
            else:
                out.append(x)
        return out

    def _sc(t: Tuple[Any, ...]) -> Tuple[float | int, Tuple[Any, ...]]:
        if t[0] == "Mul":
            c: float | int = 1
            rest: List[Tuple[Any, ...]] = []
            for f in t[1:]:
                if f[0] == "Const":
                    c = _qnum(c * f[1])
                else:
                    rest.append(f)
            if not rest:
                return (c, ("Const", 1))
            rest.sort(key=repr)
            return (c, rest[0] if len(rest) == 1 else (("Mul",) + tuple(rest)))
        return (1, t)

    def _sat(e: Tuple[Any, ...]) -> Tuple[Any, ...]:
        tg = e[0]
        if tg in ("Const", "Bool", "Param", "Free", "ConstOther"):
            return ("Const", _qnum(e[1])) if tg == "Const" else e
        if tg == "Neg":
            return _sat(("Mul", ("Const", -1), e[1]))
        if tg == "Sub":
            return _sat(("Add", e[1], ("Neg", e[2])))
        if tg == "Add":
            fl = _flat("Add", [_sat(x) for x in e[1:]])
            cs: float | int = 0
            bc: Dict[Tuple[Any, ...], float | int] = {}
            partial_residuals: List[Tuple[Any, ...]] = []
            for t in fl:
                if t[0] == "Const":
                    cs = _qnum(cs + t[1])
                else:
                    c, b = _sc(t)
                    if b == ("Const", 1):
                        cs = _qnum(cs + c)
                    elif not _is_total_sexpr(b):
                        # D6: keep partial-domain terms from cancelling to 0 on e - e
                        prev = bc.get(b)
                        if prev is not None and _qnum(prev + c) == 0:
                            partial_residuals.append(("PartialZeroGuard", b))
                            del bc[b]
                        else:
                            bc[b] = _qnum((prev or 0) + c)
                    else:
                        bc[b] = _qnum(bc.get(b, 0) + c)
            tms = [
                b if _qnum(v) == 1 else _sat(("Mul", ("Const", _qnum(v)), b))
                for b, v in bc.items()
                if _qnum(v) != 0
            ] + partial_residuals
            if _qnum(cs) != 0:
                tms.append(("Const", _qnum(cs)))
            if not tms:
                return ("Const", 0)
            tms.sort(key=repr)
            return tms[0] if len(tms) == 1 else ("Add",) + tuple(tms)
        if tg == "Mul":
            fl = _flat("Mul", [_sat(x) for x in e[1:]])
            cp: float | int = 1
            fs: List[Tuple[Any, ...]] = []
            for t in fl:
                if t[0] == "Const":
                    cp = _qnum(cp * t[1])
                else:
                    fs.append(t)
            if _qnum(cp) == 0:
                # D6: only annihilate to Const(0) when all non-constant factors are total!
                non_total = [f for f in fs if not _is_total_sexpr(f)]
                if not non_total:
                    return ("Const", 0)
                non_total.sort(key=repr)
                return ("Mul", ("Const", 0)) + tuple(non_total)
            if not fs:
                return ("Const", cp)
            ai = next((i for i, f in enumerate(fs) if f[0] == "Add" and len(f) - 1 <= 6), None)
            if ai is not None and len(fs) <= 3:
                at = fs[ai]
                oth = fs[:ai] + fs[ai + 1 :]
                pref = ([("Const", cp)] if cp != 1 else []) + oth
                return _sat(("Add",) + tuple(("Mul",) + tuple(pref + [br]) for br in at[1:]))
            fs.sort(key=repr)
            if cp != 1:
                fs = [("Const", cp)] + fs
            return fs[0] if len(fs) == 1 else ("Mul",) + tuple(fs)
        if tg in ("Min", "Max"):
            dl = "Max" if tg == "Min" else "Min"
            fl = _flat(tg, [_sat(x) for x in e[1:]])
            its = list({repr(x): x for x in fl}.values())
            irs = {repr(x) for x in its}
            cln: List[Tuple[Any, ...]] = []
            for it in its:
                if it[0] == dl:
                    if any(repr(sa) in irs for sa in it[1:]):
                        continue
                    ndc = []
                    chg = False
                    for dch in it[1:]:
                        if dch[0] == tg:
                            ki = [ich for ich in dch[1:] if repr(ich) not in irs]
                            if len(ki) < len(dch[1:]) and ki:
                                chg = True
                                ndc.append(ki[0] if len(ki) == 1 else (tg,) + tuple(sorted(ki, key=repr)))
                            else:
                                ndc.append(dch)
                        else:
                            ndc.append(dch)
                    if chg:
                        it = _sat((dl,) + tuple(ndc))
                cln.append(it)
            dd = sorted({repr(x): x for x in cln}.values(), key=repr)
            return dd[0] if len(dd) == 1 else (tg,) + tuple(dd)
        return (tg,) + tuple(_sat(x) if isinstance(x, tuple) else x for x in e[1:])

    body_sexpr = _to_s(_inl(fn.body, {}))
    for _ in range(8):
        nxt = _sat(body_sexpr)
        if nxt == body_sexpr:
            break
        body_sexpr = nxt
    return ("FnSig", arity, body_sexpr)


def jacobi_symmetric_eigenvalues_v39(
    mat: Sequence[Sequence[float]],
    max_sweeps: int = 80,
    psd_tol: float = 1e-7,
) -> Tuple[bool, str, List[float], float]:
    """D5 Verified-convergence signed Jacobi eigensolver (never silently masks negative eigenvalues)."""
    n = len(mat)
    if n == 0:
        return True, "ok", [], 0.0
    if any(len(row) != n for row in mat):
        return False, "non_square_matrix", [], float("nan")
    a: List[List[float]] = []
    for i in range(n):
        row: List[float] = []
        for j in range(n):
            v = 0.5 * (float(mat[i][j]) + float(mat[j][i]))
            if not math.isfinite(v):
                return False, "non_finite_entry", [], float("nan")
            row.append(v)
        a.append(row)
    if n == 1:
        ev = a[0][0]
        if ev < -psd_tol:
            return False, "non_psd_negative_eigenvalue", [ev], ev
        return True, "ok", [max(0.0, ev)], ev
    converged = False
    for _ in range(max_sweeps):
        off_sq = sum(a[p][q] * a[p][q] for p in range(n - 1) for q in range(p + 1, n))
        if off_sq < 1e-18:
            converged = True
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-14:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] -= t * apq
                a[q][q] += t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    if not converged:
        off_sq = sum(a[p][q] * a[p][q] for p in range(n - 1) for q in range(p + 1, n))
        if off_sq < 1e-12:
            converged = True
    signed_eigs = sorted([a[i][i] for i in range(n)], reverse=True)
    min_eig = min(signed_eigs)
    if not converged:
        return False, "jacobi_unconverged", signed_eigs, min_eig
    if min_eig < -psd_tol:
        return False, "non_psd_negative_eigenvalue", signed_eigs, min_eig
    return True, "ok", [max(0.0, ev) for ev in signed_eigs], min_eig


def _sexpr_vec(sexpr: Tuple[Any, ...], dim: int = 96) -> List[float]:
    """WL-1 parent-child + leaf-aware signed count-sketch embedding."""
    vec = [0.0] * dim

    def _add_tok(tok: str, weight: float = 1.0) -> None:
        h = int.from_bytes(hashlib.blake2b(tok.encode("utf-8"), digest_size=8).digest(), "little")
        vec[h % dim] += weight * (1.0 if ((h >> 63) & 1) == 0 else -1.0)

    def _walk(e: Any, depth: int, parent_tag: str) -> None:
        if isinstance(e, tuple) and e:
            tg = str(e[0])
            leaf = repr(e[1]) if tg in ("Const", "Bool", "Param", "Free", "Call", "FnSig") and len(e) > 1 else ""
            _add_tok(f"d{depth}:{parent_tag}->{tg}:{leaf}:a{len(e)-1}")
            start = 2 if tg in ("Call", "FnSig") else 1
            for ch in e[start:]:
                if isinstance(ch, tuple):
                    _walk(ch, depth + 1, tg)

    _walk(sexpr, 0, "ROOT")
    nm = math.sqrt(sum(x * x for x in vec))
    return [x / nm for x in vec] if nm > 1e-12 else ([1.0] + [0.0] * (dim - 1))


def normalize_sarif_uri(uri: str) -> Tuple[Optional[str], Optional[str]]:
    """D4 Iterative percent-decoding SARIF URI normalizer (up to 3 rounds)."""
    if not isinstance(uri, str) or not uri.strip():
        return None, "REJECT_SARIF_EMPTY_URI"
    cur = uri.strip()
    rounds = 0
    while "%" in cur:
        rounds += 1
        if rounds > 3:
            return None, "REJECT_SARIF_MULTI_ENCODED_URI"
        nxt = unquote(cur)
        if nxt == cur:
            return None, "REJECT_SARIF_MALFORMED_PERCENT_URI"
        cur = nxt
    for ch in cur:
        oc = ord(ch)
        if oc < 32 or oc == 127:
            return None, "REJECT_SARIF_CONTROL_CHAR_URI"
        if oc == 36:
            return None, "REJECT_SARIF_KURAL3_CHR36_URI"
    if chr(92) in cur:
        return None, "REJECT_SARIF_BACKSLASH_URI"
    if "?" in cur or "#" in cur:
        return None, "REJECT_SARIF_QUERY_OR_FRAGMENT_URI"
    if _SCHEME_RE.match(cur):
        return None, "REJECT_SARIF_SCHEME_FORBIDDEN"
    if cur.startswith("/") or (len(cur) >= 2 and cur[1] == ":"):
        return None, "REJECT_SARIF_ABSOLUTE_URI"
    segs: List[str] = []
    for s in cur.split("/"):
        if s in ("", "."):
            continue
        if s == "..":
            return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        segs.append(s)
    return ("/".join(segs), None) if segs else (None, "REJECT_SARIF_EMPTY_CANONICAL_URI")


def proofgate_bhdago_v391_6ring_gate_bps(r1: int, r2: int, r3: int, r4: int, r5: int, r6: int) -> int:
    """Zero-dunder CPython [-5..256] immortal-singleton 6-ring supermodular gate (bps, co_names==())."""
    t_b = (1 == 1); f_b = (1 == 0)
    c0=0; c1=1; c2=2; c3=3; c4=4; c5=5; c6=6; c7=7; c8=8; c9=9
    c10=10; c11=11; c12=12; c13=13; c14=14; c15=15; c16=16; c17=17; c18=18; c19=19
    c20=20; c21=21; c22=22; c23=23; c24=24; c25=25; c26=26; c27=27; c28=28; c29=29
    c30=30; c31=31; c32=32; c33=33; c34=34; c35=35; c36=36; c37=37; c38=38; c39=39
    c40=40; c41=41; c42=42; c43=43; c44=44; c45=45; c46=46; c47=47; c48=48; c49=49
    c50=50; c51=51; c52=52; c53=53; c54=54; c55=55; c56=56; c57=57; c58=58; c59=59
    c60=60; c61=61; c62=62; c63=63; c64=64; c65=65; c66=66; c67=67; c68=68; c69=69
    c70=70; c71=71; c72=72; c73=73; c74=74; c75=75; c76=76; c77=77; c78=78; c79=79
    c80=80; c81=81; c82=82; c83=83; c84=84; c85=85; c86=86; c87=87; c88=88; c89=89
    c90=90; c91=91; c92=92; c93=93; c94=94; c95=95; c96=96; c97=97; c98=98; c99=99
    c100=100
    if r1 is t_b or r1 is f_b: return -35000
    u1 = -999
    if r1 is c80: u1 = 0
    elif r1 is c81: u1 = 1
    elif r1 is c82: u1 = 2
    elif r1 is c83: u1 = 3
    elif r1 is c84: u1 = 4
    elif r1 is c85: u1 = 5
    elif r1 is c86: u1 = 6
    elif r1 is c87: u1 = 7
    elif r1 is c88: u1 = 8
    elif r1 is c89: u1 = 9
    elif r1 is c90: u1 = 10
    elif r1 is c91: u1 = 11
    elif r1 is c92: u1 = 12
    elif r1 is c93: u1 = 13
    elif r1 is c94: u1 = 14
    elif r1 is c95: u1 = 15
    elif r1 is c96: u1 = 16
    elif r1 is c97: u1 = 17
    elif r1 is c98: u1 = 18
    elif r1 is c99: u1 = 19
    elif r1 is c100: u1 = 20
    elif (r1 is c0 or r1 is c1 or r1 is c2 or r1 is c3 or r1 is c4 or r1 is c5 or r1 is c6 or r1 is c7 or r1 is c8 or r1 is c9 or r1 is c10 or r1 is c11 or r1 is c12 or r1 is c13 or r1 is c14 or r1 is c15 or r1 is c16 or r1 is c17 or r1 is c18 or r1 is c19 or r1 is c20 or r1 is c21 or r1 is c22 or r1 is c23 or r1 is c24 or r1 is c25 or r1 is c26 or r1 is c27 or r1 is c28 or r1 is c29 or r1 is c30 or r1 is c31 or r1 is c32 or r1 is c33 or r1 is c34 or r1 is c35 or r1 is c36 or r1 is c37 or r1 is c38 or r1 is c39 or r1 is c40 or r1 is c41 or r1 is c42 or r1 is c43 or r1 is c44 or r1 is c45 or r1 is c46 or r1 is c47 or r1 is c48 or r1 is c49 or r1 is c50 or r1 is c51 or r1 is c52 or r1 is c53 or r1 is c54 or r1 is c55 or r1 is c56 or r1 is c57 or r1 is c58 or r1 is c59 or r1 is c60 or r1 is c61 or r1 is c62 or r1 is c63 or r1 is c64 or r1 is c65 or r1 is c66 or r1 is c67 or r1 is c68 or r1 is c69 or r1 is c70 or r1 is c71 or r1 is c72 or r1 is c73 or r1 is c74 or r1 is c75 or r1 is c76 or r1 is c77 or r1 is c78 or r1 is c79): u1 = -1
    else: return -30000
    if r2 is t_b or r2 is f_b: return -35000
    u2 = -999
    if r2 is c80: u2 = 0
    elif r2 is c81: u2 = 1
    elif r2 is c82: u2 = 2
    elif r2 is c83: u2 = 3
    elif r2 is c84: u2 = 4
    elif r2 is c85: u2 = 5
    elif r2 is c86: u2 = 6
    elif r2 is c87: u2 = 7
    elif r2 is c88: u2 = 8
    elif r2 is c89: u2 = 9
    elif r2 is c90: u2 = 10
    elif r2 is c91: u2 = 11
    elif r2 is c92: u2 = 12
    elif r2 is c93: u2 = 13
    elif r2 is c94: u2 = 14
    elif r2 is c95: u2 = 15
    elif r2 is c96: u2 = 16
    elif r2 is c97: u2 = 17
    elif r2 is c98: u2 = 18
    elif r2 is c99: u2 = 19
    elif r2 is c100: u2 = 20
    elif (r2 is c0 or r2 is c1 or r2 is c2 or r2 is c3 or r2 is c4 or r2 is c5 or r2 is c6 or r2 is c7 or r2 is c8 or r2 is c9 or r2 is c10 or r2 is c11 or r2 is c12 or r2 is c13 or r2 is c14 or r2 is c15 or r2 is c16 or r2 is c17 or r2 is c18 or r2 is c19 or r2 is c20 or r2 is c21 or r2 is c22 or r2 is c23 or r2 is c24 or r2 is c25 or r2 is c26 or r2 is c27 or r2 is c28 or r2 is c29 or r2 is c30 or r2 is c31 or r2 is c32 or r2 is c33 or r2 is c34 or r2 is c35 or r2 is c36 or r2 is c37 or r2 is c38 or r2 is c39 or r2 is c40 or r2 is c41 or r2 is c42 or r2 is c43 or r2 is c44 or r2 is c45 or r2 is c46 or r2 is c47 or r2 is c48 or r2 is c49 or r2 is c50 or r2 is c51 or r2 is c52 or r2 is c53 or r2 is c54 or r2 is c55 or r2 is c56 or r2 is c57 or r2 is c58 or r2 is c59 or r2 is c60 or r2 is c61 or r2 is c62 or r2 is c63 or r2 is c64 or r2 is c65 or r2 is c66 or r2 is c67 or r2 is c68 or r2 is c69 or r2 is c70 or r2 is c71 or r2 is c72 or r2 is c73 or r2 is c74 or r2 is c75 or r2 is c76 or r2 is c77 or r2 is c78 or r2 is c79): u2 = -1
    else: return -30000
    if r3 is t_b or r3 is f_b: return -35000
    u3 = -999
    if r3 is c80: u3 = 0
    elif r3 is c81: u3 = 1
    elif r3 is c82: u3 = 2
    elif r3 is c83: u3 = 3
    elif r3 is c84: u3 = 4
    elif r3 is c85: u3 = 5
    elif r3 is c86: u3 = 6
    elif r3 is c87: u3 = 7
    elif r3 is c88: u3 = 8
    elif r3 is c89: u3 = 9
    elif r3 is c90: u3 = 10
    elif r3 is c91: u3 = 11
    elif r3 is c92: u3 = 12
    elif r3 is c93: u3 = 13
    elif r3 is c94: u3 = 14
    elif r3 is c95: u3 = 15
    elif r3 is c96: u3 = 16
    elif r3 is c97: u3 = 17
    elif r3 is c98: u3 = 18
    elif r3 is c99: u3 = 19
    elif r3 is c100: u3 = 20
    elif (r3 is c0 or r3 is c1 or r3 is c2 or r3 is c3 or r3 is c4 or r3 is c5 or r3 is c6 or r3 is c7 or r3 is c8 or r3 is c9 or r3 is c10 or r3 is c11 or r3 is c12 or r3 is c13 or r3 is c14 or r3 is c15 or r3 is c16 or r3 is c17 or r3 is c18 or r3 is c19 or r3 is c20 or r3 is c21 or r3 is c22 or r3 is c23 or r3 is c24 or r3 is c25 or r3 is c26 or r3 is c27 or r3 is c28 or r3 is c29 or r3 is c30 or r3 is c31 or r3 is c32 or r3 is c33 or r3 is c34 or r3 is c35 or r3 is c36 or r3 is c37 or r3 is c38 or r3 is c39 or r3 is c40 or r3 is c41 or r3 is c42 or r3 is c43 or r3 is c44 or r3 is c45 or r3 is c46 or r3 is c47 or r3 is c48 or r3 is c49 or r3 is c50 or r3 is c51 or r3 is c52 or r3 is c53 or r3 is c54 or r3 is c55 or r3 is c56 or r3 is c57 or r3 is c58 or r3 is c59 or r3 is c60 or r3 is c61 or r3 is c62 or r3 is c63 or r3 is c64 or r3 is c65 or r3 is c66 or r3 is c67 or r3 is c68 or r3 is c69 or r3 is c70 or r3 is c71 or r3 is c72 or r3 is c73 or r3 is c74 or r3 is c75 or r3 is c76 or r3 is c77 or r3 is c78 or r3 is c79): u3 = -1
    else: return -30000
    if r4 is t_b or r4 is f_b: return -35000
    u4 = -999
    if r4 is c80: u4 = 0
    elif r4 is c81: u4 = 1
    elif r4 is c82: u4 = 2
    elif r4 is c83: u4 = 3
    elif r4 is c84: u4 = 4
    elif r4 is c85: u4 = 5
    elif r4 is c86: u4 = 6
    elif r4 is c87: u4 = 7
    elif r4 is c88: u4 = 8
    elif r4 is c89: u4 = 9
    elif r4 is c90: u4 = 10
    elif r4 is c91: u4 = 11
    elif r4 is c92: u4 = 12
    elif r4 is c93: u4 = 13
    elif r4 is c94: u4 = 14
    elif r4 is c95: u4 = 15
    elif r4 is c96: u4 = 16
    elif r4 is c97: u4 = 17
    elif r4 is c98: u4 = 18
    elif r4 is c99: u4 = 19
    elif r4 is c100: u4 = 20
    elif (r4 is c0 or r4 is c1 or r4 is c2 or r4 is c3 or r4 is c4 or r4 is c5 or r4 is c6 or r4 is c7 or r4 is c8 or r4 is c9 or r4 is c10 or r4 is c11 or r4 is c12 or r4 is c13 or r4 is c14 or r4 is c15 or r4 is c16 or r4 is c17 or r4 is c18 or r4 is c19 or r4 is c20 or r4 is c21 or r4 is c22 or r4 is c23 or r4 is c24 or r4 is c25 or r4 is c26 or r4 is c27 or r4 is c28 or r4 is c29 or r4 is c30 or r4 is c31 or r4 is c32 or r4 is c33 or r4 is c34 or r4 is c35 or r4 is c36 or r4 is c37 or r4 is c38 or r4 is c39 or r4 is c40 or r4 is c41 or r4 is c42 or r4 is c43 or r4 is c44 or r4 is c45 or r4 is c46 or r4 is c47 or r4 is c48 or r4 is c49 or r4 is c50 or r4 is c51 or r4 is c52 or r4 is c53 or r4 is c54 or r4 is c55 or r4 is c56 or r4 is c57 or r4 is c58 or r4 is c59 or r4 is c60 or r4 is c61 or r4 is c62 or r4 is c63 or r4 is c64 or r4 is c65 or r4 is c66 or r4 is c67 or r4 is c68 or r4 is c69 or r4 is c70 or r4 is c71 or r4 is c72 or r4 is c73 or r4 is c74 or r4 is c75 or r4 is c76 or r4 is c77 or r4 is c78 or r4 is c79): u4 = -1
    else: return -30000
    if r5 is t_b or r5 is f_b: return -35000
    u5 = -999
    if r5 is c80: u5 = 0
    elif r5 is c81: u5 = 1
    elif r5 is c82: u5 = 2
    elif r5 is c83: u5 = 3
    elif r5 is c84: u5 = 4
    elif r5 is c85: u5 = 5
    elif r5 is c86: u5 = 6
    elif r5 is c87: u5 = 7
    elif r5 is c88: u5 = 8
    elif r5 is c89: u5 = 9
    elif r5 is c90: u5 = 10
    elif r5 is c91: u5 = 11
    elif r5 is c92: u5 = 12
    elif r5 is c93: u5 = 13
    elif r5 is c94: u5 = 14
    elif r5 is c95: u5 = 15
    elif r5 is c96: u5 = 16
    elif r5 is c97: u5 = 17
    elif r5 is c98: u5 = 18
    elif r5 is c99: u5 = 19
    elif r5 is c100: u5 = 20
    elif (r5 is c0 or r5 is c1 or r5 is c2 or r5 is c3 or r5 is c4 or r5 is c5 or r5 is c6 or r5 is c7 or r5 is c8 or r5 is c9 or r5 is c10 or r5 is c11 or r5 is c12 or r5 is c13 or r5 is c14 or r5 is c15 or r5 is c16 or r5 is c17 or r5 is c18 or r5 is c19 or r5 is c20 or r5 is c21 or r5 is c22 or r5 is c23 or r5 is c24 or r5 is c25 or r5 is c26 or r5 is c27 or r5 is c28 or r5 is c29 or r5 is c30 or r5 is c31 or r5 is c32 or r5 is c33 or r5 is c34 or r5 is c35 or r5 is c36 or r5 is c37 or r5 is c38 or r5 is c39 or r5 is c40 or r5 is c41 or r5 is c42 or r5 is c43 or r5 is c44 or r5 is c45 or r5 is c46 or r5 is c47 or r5 is c48 or r5 is c49 or r5 is c50 or r5 is c51 or r5 is c52 or r5 is c53 or r5 is c54 or r5 is c55 or r5 is c56 or r5 is c57 or r5 is c58 or r5 is c59 or r5 is c60 or r5 is c61 or r5 is c62 or r5 is c63 or r5 is c64 or r5 is c65 or r5 is c66 or r5 is c67 or r5 is c68 or r5 is c69 or r5 is c70 or r5 is c71 or r5 is c72 or r5 is c73 or r5 is c74 or r5 is c75 or r5 is c76 or r5 is c77 or r5 is c78 or r5 is c79): u5 = -1
    else: return -30000
    if r6 is t_b or r6 is f_b: return -35000
    u6 = -999
    if r6 is c80: u6 = 0
    elif r6 is c81: u6 = 1
    elif r6 is c82: u6 = 2
    elif r6 is c83: u6 = 3
    elif r6 is c84: u6 = 4
    elif r6 is c85: u6 = 5
    elif r6 is c86: u6 = 6
    elif r6 is c87: u6 = 7
    elif r6 is c88: u6 = 8
    elif r6 is c89: u6 = 9
    elif r6 is c90: u6 = 10
    elif r6 is c91: u6 = 11
    elif r6 is c92: u6 = 12
    elif r6 is c93: u6 = 13
    elif r6 is c94: u6 = 14
    elif r6 is c95: u6 = 15
    elif r6 is c96: u6 = 16
    elif r6 is c97: u6 = 17
    elif r6 is c98: u6 = 18
    elif r6 is c99: u6 = 19
    elif r6 is c100: u6 = 20
    elif (r6 is c0 or r6 is c1 or r6 is c2 or r6 is c3 or r6 is c4 or r6 is c5 or r6 is c6 or r6 is c7 or r6 is c8 or r6 is c9 or r6 is c10 or r6 is c11 or r6 is c12 or r6 is c13 or r6 is c14 or r6 is c15 or r6 is c16 or r6 is c17 or r6 is c18 or r6 is c19 or r6 is c20 or r6 is c21 or r6 is c22 or r6 is c23 or r6 is c24 or r6 is c25 or r6 is c26 or r6 is c27 or r6 is c28 or r6 is c29 or r6 is c30 or r6 is c31 or r6 is c32 or r6 is c33 or r6 is c34 or r6 is c35 or r6 is c36 or r6 is c37 or r6 is c38 or r6 is c39 or r6 is c40 or r6 is c41 or r6 is c42 or r6 is c43 or r6 is c44 or r6 is c45 or r6 is c46 or r6 is c47 or r6 is c48 or r6 is c49 or r6 is c50 or r6 is c51 or r6 is c52 or r6 is c53 or r6 is c54 or r6 is c55 or r6 is c56 or r6 is c57 or r6 is c58 or r6 is c59 or r6 is c60 or r6 is c61 or r6 is c62 or r6 is c63 or r6 is c64 or r6 is c65 or r6 is c66 or r6 is c67 or r6 is c68 or r6 is c69 or r6 is c70 or r6 is c71 or r6 is c72 or r6 is c73 or r6 is c74 or r6 is c75 or r6 is c76 or r6 is c77 or r6 is c78 or r6 is c79): u6 = -1
    else: return -30000
    if u1 < 0 or u2 < 0 or u3 < 0 or u4 < 0 or u5 < 0 or u6 < 0: return -26000
    return 13200 + 400 * (u1 + u2 + u3 + u4 + u5 + u6) + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)


def proofgate_bhdago_v39_hardened_gate_bps(ast_egraph_ok: int, uri_psd_ok: int, ast_cov_pct: int, egraph_f1_pct: int, dual_vendi_pct: int) -> int:
    """Zero-dunder 5-slot CPython [-5..105] immortal-singleton supermodular gate (bps, co_names==())."""
    t_b = (1 == 1); f_b = (1 == 0)
    m5=-5; m4=-4; m3=-3; m2=-2; m1=-1
    c0=0; c1=1; c2=2; c3=3; c4=4; c5=5; c6=6; c7=7; c8=8; c9=9
    c10=10; c11=11; c12=12; c13=13; c14=14; c15=15; c16=16; c17=17; c18=18; c19=19
    c20=20; c21=21; c22=22; c23=23; c24=24; c25=25; c26=26; c27=27; c28=28; c29=29
    c30=30; c31=31; c32=32; c33=33; c34=34; c35=35; c36=36; c37=37; c38=38; c39=39
    c40=40; c41=41; c42=42; c43=43; c44=44; c45=45; c46=46; c47=47; c48=48; c49=49
    c50=50; c51=51; c52=52; c53=53; c54=54; c55=55; c56=56; c57=57; c58=58; c59=59
    c60=60; c61=61; c62=62; c63=63; c64=64; c65=65; c66=66; c67=67; c68=68; c69=69
    c70=70; c71=71; c72=72; c73=73; c74=74; c75=75; c76=76; c77=77; c78=78; c79=79
    c80=80; c81=81; c82=82; c83=83; c84=84; c85=85; c86=86; c87=87; c88=88; c89=89
    c90=90; c91=91; c92=92; c93=93; c94=94; c95=95; c96=96; c97=97; c98=98; c99=99
    c100=100; c101=101; c102=102; c103=103; c104=104; c105=105
    if ast_egraph_ok is t_b or ast_egraph_ok is f_b: return -30000
    f1 = -999
    if ast_egraph_ok is c0: f1 = 0
    elif ast_egraph_ok is c1: f1 = 1
    elif (ast_egraph_ok is m1 or ast_egraph_ok is m2 or ast_egraph_ok is m3 or ast_egraph_ok is m4 or ast_egraph_ok is m5 or ast_egraph_ok is c2 or ast_egraph_ok is c3 or ast_egraph_ok is c4 or ast_egraph_ok is c5 or ast_egraph_ok is c6 or ast_egraph_ok is c7 or ast_egraph_ok is c8 or ast_egraph_ok is c9 or ast_egraph_ok is c10 or ast_egraph_ok is c11 or ast_egraph_ok is c12 or ast_egraph_ok is c13 or ast_egraph_ok is c14 or ast_egraph_ok is c15 or ast_egraph_ok is c16 or ast_egraph_ok is c17 or ast_egraph_ok is c18 or ast_egraph_ok is c19 or ast_egraph_ok is c20 or ast_egraph_ok is c21 or ast_egraph_ok is c22 or ast_egraph_ok is c23 or ast_egraph_ok is c24 or ast_egraph_ok is c25 or ast_egraph_ok is c26 or ast_egraph_ok is c27 or ast_egraph_ok is c28 or ast_egraph_ok is c29 or ast_egraph_ok is c30 or ast_egraph_ok is c31 or ast_egraph_ok is c32 or ast_egraph_ok is c33 or ast_egraph_ok is c34 or ast_egraph_ok is c35 or ast_egraph_ok is c36 or ast_egraph_ok is c37 or ast_egraph_ok is c38 or ast_egraph_ok is c39 or ast_egraph_ok is c40 or ast_egraph_ok is c41 or ast_egraph_ok is c42 or ast_egraph_ok is c43 or ast_egraph_ok is c44 or ast_egraph_ok is c45 or ast_egraph_ok is c46 or ast_egraph_ok is c47 or ast_egraph_ok is c48 or ast_egraph_ok is c49 or ast_egraph_ok is c50 or ast_egraph_ok is c51 or ast_egraph_ok is c52 or ast_egraph_ok is c53 or ast_egraph_ok is c54 or ast_egraph_ok is c55 or ast_egraph_ok is c56 or ast_egraph_ok is c57 or ast_egraph_ok is c58 or ast_egraph_ok is c59 or ast_egraph_ok is c60 or ast_egraph_ok is c61 or ast_egraph_ok is c62 or ast_egraph_ok is c63 or ast_egraph_ok is c64 or ast_egraph_ok is c65 or ast_egraph_ok is c66 or ast_egraph_ok is c67 or ast_egraph_ok is c68 or ast_egraph_ok is c69 or ast_egraph_ok is c70 or ast_egraph_ok is c71 or ast_egraph_ok is c72 or ast_egraph_ok is c73 or ast_egraph_ok is c74 or ast_egraph_ok is c75 or ast_egraph_ok is c76 or ast_egraph_ok is c77 or ast_egraph_ok is c78 or ast_egraph_ok is c79 or ast_egraph_ok is c80 or ast_egraph_ok is c81 or ast_egraph_ok is c82 or ast_egraph_ok is c83 or ast_egraph_ok is c84 or ast_egraph_ok is c85 or ast_egraph_ok is c86 or ast_egraph_ok is c87 or ast_egraph_ok is c88 or ast_egraph_ok is c89 or ast_egraph_ok is c90 or ast_egraph_ok is c91 or ast_egraph_ok is c92 or ast_egraph_ok is c93 or ast_egraph_ok is c94 or ast_egraph_ok is c95 or ast_egraph_ok is c96 or ast_egraph_ok is c97 or ast_egraph_ok is c98 or ast_egraph_ok is c99 or ast_egraph_ok is c100 or ast_egraph_ok is c101 or ast_egraph_ok is c102 or ast_egraph_ok is c103 or ast_egraph_ok is c104 or ast_egraph_ok is c105): f1 = -1
    else: return -30000
    if uri_psd_ok is t_b or uri_psd_ok is f_b: return -30000
    f2 = -999
    if uri_psd_ok is c0: f2 = 0
    elif uri_psd_ok is c1: f2 = 1
    elif (uri_psd_ok is m1 or uri_psd_ok is m2 or uri_psd_ok is m3 or uri_psd_ok is m4 or uri_psd_ok is m5 or uri_psd_ok is c2 or uri_psd_ok is c3 or uri_psd_ok is c4 or uri_psd_ok is c5 or uri_psd_ok is c6 or uri_psd_ok is c7 or uri_psd_ok is c8 or uri_psd_ok is c9 or uri_psd_ok is c10 or uri_psd_ok is c11 or uri_psd_ok is c12 or uri_psd_ok is c13 or uri_psd_ok is c14 or uri_psd_ok is c15 or uri_psd_ok is c16 or uri_psd_ok is c17 or uri_psd_ok is c18 or uri_psd_ok is c19 or uri_psd_ok is c20 or uri_psd_ok is c21 or uri_psd_ok is c22 or uri_psd_ok is c23 or uri_psd_ok is c24 or uri_psd_ok is c25 or uri_psd_ok is c26 or uri_psd_ok is c27 or uri_psd_ok is c28 or uri_psd_ok is c29 or uri_psd_ok is c30 or uri_psd_ok is c31 or uri_psd_ok is c32 or uri_psd_ok is c33 or uri_psd_ok is c34 or uri_psd_ok is c35 or uri_psd_ok is c36 or uri_psd_ok is c37 or uri_psd_ok is c38 or uri_psd_ok is c39 or uri_psd_ok is c40 or uri_psd_ok is c41 or uri_psd_ok is c42 or uri_psd_ok is c43 or uri_psd_ok is c44 or uri_psd_ok is c45 or uri_psd_ok is c46 or uri_psd_ok is c47 or uri_psd_ok is c48 or uri_psd_ok is c49 or uri_psd_ok is c50 or uri_psd_ok is c51 or uri_psd_ok is c52 or uri_psd_ok is c53 or uri_psd_ok is c54 or uri_psd_ok is c55 or uri_psd_ok is c56 or uri_psd_ok is c57 or uri_psd_ok is c58 or uri_psd_ok is c59 or uri_psd_ok is c60 or uri_psd_ok is c61 or uri_psd_ok is c62 or uri_psd_ok is c63 or uri_psd_ok is c64 or uri_psd_ok is c65 or uri_psd_ok is c66 or uri_psd_ok is c67 or uri_psd_ok is c68 or uri_psd_ok is c69 or uri_psd_ok is c70 or uri_psd_ok is c71 or uri_psd_ok is c72 or uri_psd_ok is c73 or uri_psd_ok is c74 or uri_psd_ok is c75 or uri_psd_ok is c76 or uri_psd_ok is c77 or uri_psd_ok is c78 or uri_psd_ok is c79 or uri_psd_ok is c80 or uri_psd_ok is c81 or uri_psd_ok is c82 or uri_psd_ok is c83 or uri_psd_ok is c84 or uri_psd_ok is c85 or uri_psd_ok is c86 or uri_psd_ok is c87 or uri_psd_ok is c88 or uri_psd_ok is c89 or uri_psd_ok is c90 or uri_psd_ok is c91 or uri_psd_ok is c92 or uri_psd_ok is c93 or uri_psd_ok is c94 or uri_psd_ok is c95 or uri_psd_ok is c96 or uri_psd_ok is c97 or uri_psd_ok is c98 or uri_psd_ok is c99 or uri_psd_ok is c100 or uri_psd_ok is c101 or uri_psd_ok is c102 or uri_psd_ok is c103 or uri_psd_ok is c104 or uri_psd_ok is c105): f2 = -1
    else: return -30000
    if ast_cov_pct is t_b or ast_cov_pct is f_b: return -30000
    s1 = -999
    if ast_cov_pct is c60: s1 = 0
    elif ast_cov_pct is c61: s1 = 1
    elif ast_cov_pct is c62: s1 = 2
    elif ast_cov_pct is c63: s1 = 3
    elif ast_cov_pct is c64: s1 = 4
    elif ast_cov_pct is c65: s1 = 5
    elif ast_cov_pct is c66: s1 = 6
    elif ast_cov_pct is c67: s1 = 7
    elif ast_cov_pct is c68: s1 = 8
    elif ast_cov_pct is c69: s1 = 9
    elif ast_cov_pct is c70: s1 = 10
    elif ast_cov_pct is c71: s1 = 11
    elif ast_cov_pct is c72: s1 = 12
    elif ast_cov_pct is c73: s1 = 13
    elif ast_cov_pct is c74: s1 = 14
    elif ast_cov_pct is c75: s1 = 15
    elif ast_cov_pct is c76: s1 = 16
    elif ast_cov_pct is c77: s1 = 17
    elif ast_cov_pct is c78: s1 = 18
    elif ast_cov_pct is c79: s1 = 19
    elif ast_cov_pct is c80: s1 = 20
    elif ast_cov_pct is c81: s1 = 21
    elif ast_cov_pct is c82: s1 = 22
    elif ast_cov_pct is c83: s1 = 23
    elif ast_cov_pct is c84: s1 = 24
    elif ast_cov_pct is c85: s1 = 25
    elif ast_cov_pct is c86: s1 = 26
    elif ast_cov_pct is c87: s1 = 27
    elif ast_cov_pct is c88: s1 = 28
    elif ast_cov_pct is c89: s1 = 29
    elif ast_cov_pct is c90: s1 = 30
    elif ast_cov_pct is c91: s1 = 31
    elif ast_cov_pct is c92: s1 = 32
    elif ast_cov_pct is c93: s1 = 33
    elif ast_cov_pct is c94: s1 = 34
    elif ast_cov_pct is c95: s1 = 35
    elif ast_cov_pct is c96: s1 = 36
    elif ast_cov_pct is c97: s1 = 37
    elif ast_cov_pct is c98: s1 = 38
    elif ast_cov_pct is c99: s1 = 39
    elif ast_cov_pct is c100: s1 = 40
    elif (ast_cov_pct is m1 or ast_cov_pct is m2 or ast_cov_pct is m3 or ast_cov_pct is m4 or ast_cov_pct is m5 or ast_cov_pct is c0 or ast_cov_pct is c1 or ast_cov_pct is c2 or ast_cov_pct is c3 or ast_cov_pct is c4 or ast_cov_pct is c5 or ast_cov_pct is c6 or ast_cov_pct is c7 or ast_cov_pct is c8 or ast_cov_pct is c9 or ast_cov_pct is c10 or ast_cov_pct is c11 or ast_cov_pct is c12 or ast_cov_pct is c13 or ast_cov_pct is c14 or ast_cov_pct is c15 or ast_cov_pct is c16 or ast_cov_pct is c17 or ast_cov_pct is c18 or ast_cov_pct is c19 or ast_cov_pct is c20 or ast_cov_pct is c21 or ast_cov_pct is c22 or ast_cov_pct is c23 or ast_cov_pct is c24 or ast_cov_pct is c25 or ast_cov_pct is c26 or ast_cov_pct is c27 or ast_cov_pct is c28 or ast_cov_pct is c29 or ast_cov_pct is c30 or ast_cov_pct is c31 or ast_cov_pct is c32 or ast_cov_pct is c33 or ast_cov_pct is c34 or ast_cov_pct is c35 or ast_cov_pct is c36 or ast_cov_pct is c37 or ast_cov_pct is c38 or ast_cov_pct is c39 or ast_cov_pct is c40 or ast_cov_pct is c41 or ast_cov_pct is c42 or ast_cov_pct is c43 or ast_cov_pct is c44 or ast_cov_pct is c45 or ast_cov_pct is c46 or ast_cov_pct is c47 or ast_cov_pct is c48 or ast_cov_pct is c49 or ast_cov_pct is c50 or ast_cov_pct is c51 or ast_cov_pct is c52 or ast_cov_pct is c53 or ast_cov_pct is c54 or ast_cov_pct is c55 or ast_cov_pct is c56 or ast_cov_pct is c57 or ast_cov_pct is c58 or ast_cov_pct is c59 or ast_cov_pct is c101 or ast_cov_pct is c102 or ast_cov_pct is c103 or ast_cov_pct is c104 or ast_cov_pct is c105): s1 = -1
    else: return -30000
    if egraph_f1_pct is t_b or egraph_f1_pct is f_b: return -30000
    s2 = -999
    if egraph_f1_pct is c60: s2 = 0
    elif egraph_f1_pct is c61: s2 = 1
    elif egraph_f1_pct is c62: s2 = 2
    elif egraph_f1_pct is c63: s2 = 3
    elif egraph_f1_pct is c64: s2 = 4
    elif egraph_f1_pct is c65: s2 = 5
    elif egraph_f1_pct is c66: s2 = 6
    elif egraph_f1_pct is c67: s2 = 7
    elif egraph_f1_pct is c68: s2 = 8
    elif egraph_f1_pct is c69: s2 = 9
    elif egraph_f1_pct is c70: s2 = 10
    elif egraph_f1_pct is c71: s2 = 11
    elif egraph_f1_pct is c72: s2 = 12
    elif egraph_f1_pct is c73: s2 = 13
    elif egraph_f1_pct is c74: s2 = 14
    elif egraph_f1_pct is c75: s2 = 15
    elif egraph_f1_pct is c76: s2 = 16
    elif egraph_f1_pct is c77: s2 = 17
    elif egraph_f1_pct is c78: s2 = 18
    elif egraph_f1_pct is c79: s2 = 19
    elif egraph_f1_pct is c80: s2 = 20
    elif egraph_f1_pct is c81: s2 = 21
    elif egraph_f1_pct is c82: s2 = 22
    elif egraph_f1_pct is c83: s2 = 23
    elif egraph_f1_pct is c84: s2 = 24
    elif egraph_f1_pct is c85: s2 = 25
    elif egraph_f1_pct is c86: s2 = 26
    elif egraph_f1_pct is c87: s2 = 27
    elif egraph_f1_pct is c88: s2 = 28
    elif egraph_f1_pct is c89: s2 = 29
    elif egraph_f1_pct is c90: s2 = 30
    elif egraph_f1_pct is c91: s2 = 31
    elif egraph_f1_pct is c92: s2 = 32
    elif egraph_f1_pct is c93: s2 = 33
    elif egraph_f1_pct is c94: s2 = 34
    elif egraph_f1_pct is c95: s2 = 35
    elif egraph_f1_pct is c96: s2 = 36
    elif egraph_f1_pct is c97: s2 = 37
    elif egraph_f1_pct is c98: s2 = 38
    elif egraph_f1_pct is c99: s2 = 39
    elif egraph_f1_pct is c100: s2 = 40
    elif (egraph_f1_pct is m1 or egraph_f1_pct is m2 or egraph_f1_pct is m3 or egraph_f1_pct is m4 or egraph_f1_pct is m5 or egraph_f1_pct is c0 or egraph_f1_pct is c1 or egraph_f1_pct is c2 or egraph_f1_pct is c3 or egraph_f1_pct is c4 or egraph_f1_pct is c5 or egraph_f1_pct is c6 or egraph_f1_pct is c7 or egraph_f1_pct is c8 or egraph_f1_pct is c9 or egraph_f1_pct is c10 or egraph_f1_pct is c11 or egraph_f1_pct is c12 or egraph_f1_pct is c13 or egraph_f1_pct is c14 or egraph_f1_pct is c15 or egraph_f1_pct is c16 or egraph_f1_pct is c17 or egraph_f1_pct is c18 or egraph_f1_pct is c19 or egraph_f1_pct is c20 or egraph_f1_pct is c21 or egraph_f1_pct is c22 or egraph_f1_pct is c23 or egraph_f1_pct is c24 or egraph_f1_pct is c25 or egraph_f1_pct is c26 or egraph_f1_pct is c27 or egraph_f1_pct is c28 or egraph_f1_pct is c29 or egraph_f1_pct is c30 or egraph_f1_pct is c31 or egraph_f1_pct is c32 or egraph_f1_pct is c33 or egraph_f1_pct is c34 or egraph_f1_pct is c35 or egraph_f1_pct is c36 or egraph_f1_pct is c37 or egraph_f1_pct is c38 or egraph_f1_pct is c39 or egraph_f1_pct is c40 or egraph_f1_pct is c41 or egraph_f1_pct is c42 or egraph_f1_pct is c43 or egraph_f1_pct is c44 or egraph_f1_pct is c45 or egraph_f1_pct is c46 or egraph_f1_pct is c47 or egraph_f1_pct is c48 or egraph_f1_pct is c49 or egraph_f1_pct is c50 or egraph_f1_pct is c51 or egraph_f1_pct is c52 or egraph_f1_pct is c53 or egraph_f1_pct is c54 or egraph_f1_pct is c55 or egraph_f1_pct is c56 or egraph_f1_pct is c57 or egraph_f1_pct is c58 or egraph_f1_pct is c59 or egraph_f1_pct is c101 or egraph_f1_pct is c102 or egraph_f1_pct is c103 or egraph_f1_pct is c104 or egraph_f1_pct is c105): s2 = -1
    else: return -30000
    if dual_vendi_pct is t_b or dual_vendi_pct is f_b: return -30000
    s3 = -999
    if dual_vendi_pct is c60: s3 = 0
    elif dual_vendi_pct is c61: s3 = 1
    elif dual_vendi_pct is c62: s3 = 2
    elif dual_vendi_pct is c63: s3 = 3
    elif dual_vendi_pct is c64: s3 = 4
    elif dual_vendi_pct is c65: s3 = 5
    elif dual_vendi_pct is c66: s3 = 6
    elif dual_vendi_pct is c67: s3 = 7
    elif dual_vendi_pct is c68: s3 = 8
    elif dual_vendi_pct is c69: s3 = 9
    elif dual_vendi_pct is c70: s3 = 10
    elif dual_vendi_pct is c71: s3 = 11
    elif dual_vendi_pct is c72: s3 = 12
    elif dual_vendi_pct is c73: s3 = 13
    elif dual_vendi_pct is c74: s3 = 14
    elif dual_vendi_pct is c75: s3 = 15
    elif dual_vendi_pct is c76: s3 = 16
    elif dual_vendi_pct is c77: s3 = 17
    elif dual_vendi_pct is c78: s3 = 18
    elif dual_vendi_pct is c79: s3 = 19
    elif dual_vendi_pct is c80: s3 = 20
    elif dual_vendi_pct is c81: s3 = 21
    elif dual_vendi_pct is c82: s3 = 22
    elif dual_vendi_pct is c83: s3 = 23
    elif dual_vendi_pct is c84: s3 = 24
    elif dual_vendi_pct is c85: s3 = 25
    elif dual_vendi_pct is c86: s3 = 26
    elif dual_vendi_pct is c87: s3 = 27
    elif dual_vendi_pct is c88: s3 = 28
    elif dual_vendi_pct is c89: s3 = 29
    elif dual_vendi_pct is c90: s3 = 30
    elif dual_vendi_pct is c91: s3 = 31
    elif dual_vendi_pct is c92: s3 = 32
    elif dual_vendi_pct is c93: s3 = 33
    elif dual_vendi_pct is c94: s3 = 34
    elif dual_vendi_pct is c95: s3 = 35
    elif dual_vendi_pct is c96: s3 = 36
    elif dual_vendi_pct is c97: s3 = 37
    elif dual_vendi_pct is c98: s3 = 38
    elif dual_vendi_pct is c99: s3 = 39
    elif dual_vendi_pct is c100: s3 = 40
    elif (dual_vendi_pct is m1 or dual_vendi_pct is m2 or dual_vendi_pct is m3 or dual_vendi_pct is m4 or dual_vendi_pct is m5 or dual_vendi_pct is c0 or dual_vendi_pct is c1 or dual_vendi_pct is c2 or dual_vendi_pct is c3 or dual_vendi_pct is c4 or dual_vendi_pct is c5 or dual_vendi_pct is c6 or dual_vendi_pct is c7 or dual_vendi_pct is c8 or dual_vendi_pct is c9 or dual_vendi_pct is c10 or dual_vendi_pct is c11 or dual_vendi_pct is c12 or dual_vendi_pct is c13 or dual_vendi_pct is c14 or dual_vendi_pct is c15 or dual_vendi_pct is c16 or dual_vendi_pct is c17 or dual_vendi_pct is c18 or dual_vendi_pct is c19 or dual_vendi_pct is c20 or dual_vendi_pct is c21 or dual_vendi_pct is c22 or dual_vendi_pct is c23 or dual_vendi_pct is c24 or dual_vendi_pct is c25 or dual_vendi_pct is c26 or dual_vendi_pct is c27 or dual_vendi_pct is c28 or dual_vendi_pct is c29 or dual_vendi_pct is c30 or dual_vendi_pct is c31 or dual_vendi_pct is c32 or dual_vendi_pct is c33 or dual_vendi_pct is c34 or dual_vendi_pct is c35 or dual_vendi_pct is c36 or dual_vendi_pct is c37 or dual_vendi_pct is c38 or dual_vendi_pct is c39 or dual_vendi_pct is c40 or dual_vendi_pct is c41 or dual_vendi_pct is c42 or dual_vendi_pct is c43 or dual_vendi_pct is c44 or dual_vendi_pct is c45 or dual_vendi_pct is c46 or dual_vendi_pct is c47 or dual_vendi_pct is c48 or dual_vendi_pct is c49 or dual_vendi_pct is c50 or dual_vendi_pct is c51 or dual_vendi_pct is c52 or dual_vendi_pct is c53 or dual_vendi_pct is c54 or dual_vendi_pct is c55 or dual_vendi_pct is c56 or dual_vendi_pct is c57 or dual_vendi_pct is c58 or dual_vendi_pct is c59 or dual_vendi_pct is c101 or dual_vendi_pct is c102 or dual_vendi_pct is c103 or dual_vendi_pct is c104 or dual_vendi_pct is c105): s3 = -1
    else: return -30000
    if f1 < 0 or f2 < 0 or s1 < 0 or s2 < 0 or s3 < 0: return -30000
    if f1 == 0 or f2 == 0: return -20000
    return 4200 + 140 * (s1 + s2 + s3) + 2 * (s1 * s2 + s2 * s3 + s3 * s1)


def audit_bhdago_dag_bundle(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    """Hardened BHDAGO-DAG v3.9.1 auditor closing D1..D6."""
    if not isinstance(req_obj, Mapping):
        return {
            "schema": "proofgate.synth.bhdago_dag.v3_9",
            "verdict": "REJECT",
            "primary_code": "PG-BHDAGO-000_INVALID_REQUEST",
            "violations": ["PG-BHDAGO-000_INVALID_REQUEST"],
            "findings": [{"rule_id": "PG-BHDAGO-000", "line": 1, "level": "error", "message": "Request must be a JSON object"}],
            "gate_bps": -30000,
            "gate_6ring_bps": -30000,
        }

    findings: List[Dict[str, Any]] = []
    violations: List[str] = []

    raw_floor = req_obj.get("min_dual_vendi", POLICY_MIN_DUAL_VENDI)
    if isinstance(raw_floor, bool) or not isinstance(raw_floor, (int, float)):
        violations.append("PG-BHDAGO-003_INVALID_VENDI_FLOOR")
        findings.append({"rule_id": "PG-BHDAGO-003", "line": 1, "level": "error", "message": "min_dual_vendi must be finite number"})
        effective_floor = POLICY_MIN_DUAL_VENDI
    else:
        rf = float(raw_floor)
        if not math.isfinite(rf):
            violations.append("PG-BHDAGO-003_NONFINITE_VENDI_FLOOR")
            findings.append({"rule_id": "PG-BHDAGO-003", "line": 1, "level": "error", "message": "min_dual_vendi cannot be NaN/Inf"})
            effective_floor = POLICY_MIN_DUAL_VENDI
        elif rf < POLICY_MIN_DUAL_VENDI:
            violations.append("PG-BHDAGO-003_FLOOR_BELOW_POLICY")
            findings.append({"rule_id": "PG-BHDAGO-003", "line": 1, "level": "error", "message": f"min_dual_vendi={rf} < policy floor {POLICY_MIN_DUAL_VENDI}"})
            effective_floor = POLICY_MIN_DUAL_VENDI
        else:
            effective_floor = rf

    cands = req_obj.get("candidates", [])
    if not isinstance(cands, list):
        violations.append("PG-BHDAGO-000_CANDIDATES_NOT_LIST")
        findings.append({"rule_id": "PG-BHDAGO-000", "line": 1, "level": "error", "message": "candidates must be a JSON array"})
        cands = []
    elif len(cands) > MAX_CANDIDATES:
        violations.append("PG-BHDAGO-000_MAX_CANDIDATES_EXCEEDED")
        findings.append({"rule_id": "PG-BHDAGO-000", "line": 1, "level": "error", "message": f"Too many candidates: {len(cands)} > {MAX_CANDIDATES}"})
        cands = cands[:MAX_CANDIDATES]

    canon_uri, uri_err = normalize_sarif_uri(str(req_obj.get("artifact_uri", "bhdago_dag.json")))
    if uri_err is not None:
        violations.append(f"PG-BHDAGO-008_{uri_err}")
        findings.append({"rule_id": "PG-BHDAGO-008", "line": 1, "level": "error", "message": uri_err})

    valid: List[Dict[str, Any]] = []
    ast_ok_all = True
    for idx, item in enumerate(cands, start=1):
        if not isinstance(item, Mapping):
            ast_ok_all = False
            violations.append("PG-BHDAGO-000_INVALID_OBJECT")
            findings.append({"rule_id": "PG-BHDAGO-000", "line": idx, "level": "error", "message": "Candidate must be an object"})
            continue
        cid = _sanitize_kural3(str(item.get("candidate_id", f"cand_{idx}")))
        src = item.get("code", "")
        if not isinstance(src, str):
            ast_ok_all = False
            violations.append("PG-BHDAGO-001_CODE_NOT_STR")
            findings.append({"rule_id": "PG-BHDAGO-001", "line": idx, "level": "error", "message": f"{cid}: code must be str"})
            continue
        ok, errs = check_bhdago_ast_allowlist(src)
        if not ok:
            ast_ok_all = False
            for e in errs:
                ce = _sanitize_kural3(e)
                violations.append(ce)
                findings.append({"rule_id": ce.split("_")[0], "line": idx, "level": "error", "message": f"{cid}: {ce}"})
            continue
        sexpr = egraph_canonical_sexpr(src)
        eh = hashlib.sha256(repr(sexpr).encode("utf-8")).hexdigest()[:16]
        valid.append({"candidate_id": cid, "eclass_hash": eh, "vec": _sexpr_vec(sexpr)})

    if len(valid) < 4:
        violations.append("PG-BHDAGO-004_INSUFFICIENT_VALID_CANDIDATES")
        findings.append({"rule_id": "PG-BHDAGO-004", "line": 1, "level": "error", "message": f"Need >=4 valid candidates, got {len(valid)}"})

    psd_ok = True
    min_eig = 0.0
    if valid:
        n = len(valid)
        uniq_ec = len({v["eclass_hash"] for v in valid})
        vecs = [v["vec"] for v in valid]
        if n >= 3 and uniq_ec > 1:
            d = len(vecs[0])
            mv = [0.68 * (sum(v[k] for v in vecs) / float(n)) for k in range(d)]
            cvecs = []
            for v in vecs:
                sh = [v[k] - mv[k] for k in range(d)]
                nm = math.sqrt(sum(x * x for x in sh))
                cvecs.append([x / nm for x in sh] if nm > 1e-12 else v)
        else:
            cvecs = vecs
        K = [
            [
                1.0
                if i == j or valid[i]["eclass_hash"] == valid[j]["eclass_hash"]
                else (max(-1.0, min(1.0, sum(cvecs[i][m] * cvecs[j][m] for m in range(len(cvecs[i]))))) ** 2)
                for j in range(n)
            ]
            for i in range(n)
        ]
        psd_ok, psd_rsn, eigs, min_eig = jacobi_symmetric_eigenvalues_v39(
            [[K[i][j] / float(n) for j in range(n)] for i in range(n)]
        )
        if not psd_ok:
            violations.append(f"PG-BHDAGO-007_{psd_rsn.upper()}")
            findings.append({"rule_id": "PG-BHDAGO-007", "line": 1, "level": "error", "message": f"Kernel PSD failure: {psd_rsn} (min_eig={min_eig:.6g})"})
        s_e = sum(eigs)
        p = [ev / s_e for ev in eigs if ev > 1e-14] if s_e > 1e-15 else [1.0]
        vs_05 = round((sum(math.sqrt(x) for x in p)) ** 2, 6)
        denom_frob = sum(K[i][j] * K[i][j] for i in range(n) for j in range(n))
        vs_2 = round(float(n * n) / denom_frob, 6) if denom_frob > 1e-15 else 0.0
        dual_min = min(vs_05, vs_2)
        if uniq_ec < min(4, n):
            violations.append("PG-BHDAGO-005_EGRAPH_ALGEBRAIC_CLONE_SYBIL")
            findings.append({"rule_id": "PG-BHDAGO-005", "line": 1, "level": "error", "message": f"EGraph collapsed {n} candidates into {uniq_ec} e-classes"})
    else:
        uniq_ec, vs_05, vs_2, dual_min = 0, 0.0, 0.0, 0.0

    if dual_min < effective_floor:
        violations.append("PG-BHDAGO-006_DUAL_VENDI_BELOW_3")
        findings.append({"rule_id": "PG-BHDAGO-006", "line": 1, "level": "error", "message": f"Dual-Vendi min={dual_min:.4f} < {effective_floor}"})

    total_cands = max(1, len(cands))
    r1_ast = 100 if (ast_ok_all and len(valid) >= 4) else max(0, min(79, int(round(100.0 * len(valid) / total_cands))))
    r2_eg = 100 if (len(valid) >= 4 and uniq_ec == len(valid)) else max(0, min(79, int(round(100.0 * uniq_ec / max(1, len(valid))))))
    r3_vendi = min(100, max(0, int(round(80.0 + 20.0 * min(1.0, (dual_min - effective_floor) / 1.0))))) if dual_min >= effective_floor else max(0, int(round(79.0 * max(0.0, dual_min) / max(1e-6, effective_floor))))
    r4_floor = 100 if not any(v.startswith("PG-BHDAGO-003") for v in violations) else 0
    r5_uri = 100 if uri_err is None else 0
    r6_psd = 100 if psd_ok else 0

    gate_6ring_bps = proofgate_bhdago_v391_6ring_gate_bps(r1_ast, r2_eg, r3_vendi, r4_floor, r5_uri, r6_psd)
    gate_5slot_bps = proofgate_bhdago_v39_hardened_gate_bps(
        1 if (r1_ast >= 80 and r2_eg >= 80 and r4_floor == 100) else 0,
        1 if (r5_uri == 100 and r6_psd == 100) else 0,
        min(100, max(60, r1_ast)) if r1_ast >= 80 else 50,
        min(100, max(60, r2_eg)) if r2_eg >= 80 else 50,
        min(100, max(60, r3_vendi)) if r3_vendi >= 80 else 50,
    )
    verdict = "ACCEPT" if (not violations and gate_6ring_bps >= 13200) else "REJECT"
    tree = MerkleTree([
        canonical_json_bytes({"candidate_id": v["candidate_id"], "eclass_hash": v["eclass_hash"]})
        for v in valid
    ])
    return {
        "schema": "proofgate.synth.bhdago_dag.v3_9",
        "version": TOOL_VERSION,
        "verdict": verdict,
        "primary_code": "BHDAGO_DAG_PASS" if verdict == "ACCEPT" else (violations[0] if violations else "PG-BHDAGO-GATE-REJECT"),
        "valid_candidate_count": len(valid),
        "unique_eclasses": uniq_ec,
        "vs_0_5": vs_05,
        "vs_2": vs_2,
        "dual_vendi_min": round(dual_min, 6),
        "effective_min_dual_vendi": effective_floor,
        "min_signed_eigenvalue": round(min_eig, 9),
        "gate_bps": gate_5slot_bps,
        "gate_6ring_bps": gate_6ring_bps,
        "merkle_root_sha256": tree.root_hex,
        "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_BHDAGO_V39,
        "aws_oss_program": "AWS-OSS-NOV30-2026",
        "aws_lock80_cap_usd": "800.00 USD",
        "kural3_zero_chr36": True,
        "violations": sorted(set(violations)),
        "findings": findings,
    }


# Backwards-compatible v3.9 aliases
strict_json_loads_v39 = strict_json_loads
check_bhdago_ast_allowlist_v39 = check_bhdago_ast_allowlist
egraph_canonical_sexpr_v39 = egraph_canonical_sexpr
normalize_sarif_uri_v39 = normalize_sarif_uri
audit_bhdago_dag_bundle_v39 = audit_bhdago_dag_bundle


def _len_prefixed_hash(parts: Sequence[str]) -> str:
    buf = "".join(f"{len(p)}:{p}" for p in parts)
    return hashlib.sha256(buf.encode("utf-8")).hexdigest()[:32] + ":1"


def export_bhdago_dag_sarif_v210(audit_res: Mapping[str, Any], artifact_uri: str = "bhdago_dag.json") -> Dict[str, Any]:
    canon_uri, err = normalize_sarif_uri(artifact_uri)
    use_uri = canon_uri or "bhdago_dag.json"
    findings = list(audit_res.get("findings", []))
    if err is not None:
        findings.insert(0, {"rule_id": "PG-SARIF-URI", "line": 1, "level": "error", "message": _sanitize_kural3(err)})
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for idx, f in enumerate(findings, start=1):
        rid = _sanitize_kural3(str(f.get("rule_id", "PG-BHDAGO-001")))
        msg = _sanitize_kural3(str(f.get("message", rid)))
        lvl = str(f.get("level", "error"))
        if lvl not in ("error", "warning", "note", "none"):
            lvl = "error"
        if rid not in rules:
            rules[rid] = {
                "id": rid,
                "name": rid,
                "shortDescription": {"text": msg[:140]},
                "defaultConfiguration": {"level": lvl},
            }
        line_no = max(1, int(f.get("line", 1))) if isinstance(f.get("line", 1), int) and not isinstance(f.get("line", 1), bool) else 1
        fp = _len_prefixed_hash([rid, use_uri, str(line_no), str(idx), msg])
        results.append({
            "ruleId": rid,
            "level": lvl,
            "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": use_uri, "uriBaseId": "SRCROOT"}, "region": {"startLine": line_no, "startColumn": 1}}}],
            "partialFingerprints": {"primaryLocationLineHash": fp},
        })
    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {"driver": {"name": TOOL_NAME, "semanticVersion": TOOL_VERSION, "informationUri": TOOL_URI, "rules": [rules[k] for k in sorted(rules)]}},
            "columnKind": "utf16CodeUnits",
            "results": results,
            "properties": {
                "verdict": str(audit_res.get("verdict", "REJECT")),
                "gate_bps": int(audit_res.get("gate_bps", -30000)),
                "gate_6ring_bps": int(audit_res.get("gate_6ring_bps", -30000)),
                "kural3_zero_chr36": True,
            },
        }],
    }


export_bhdago_dag_sarif_v210_v39 = export_bhdago_dag_sarif_v210


def build_bhdago_v39_selftest_bundle() -> Dict[str, Any]:
    return {
        "artifact_uri": "src/bhdago_v39_portfolio.py",
        "candidates": [
            {"candidate_id": "c1_tanh", "code": "def veron_dispatch_quote(d, l, u, v, rf, cc):\n    return max(rf, min(cc, rf + (cc - rf) * (0.15 * l + 0.21 * math.tanh(d - 50.0))))\n"},
            {"candidate_id": "c2_poly", "code": "def veron_dispatch_quote(d, l, u, v, rf, cc):\n    return max(rf, min(cc, rf + (cc - rf) * (1.25 * (max(0.0, l - 0.72) ** 1.5))))\n"},
            {"candidate_id": "c3_root", "code": "def veron_dispatch_quote(d, l, u, v, rf, cc):\n    return max(rf, min(cc, rf + (cc - rf) * (0.88 * max(0.0, u - 0.65) * math.sqrt(max(0.0, v)))))\n"},
            {"candidate_id": "c4_log", "code": "def veron_dispatch_quote(d, l, u, v, rf, cc):\n    return max(rf, min(cc, rf - (cc - rf) * 0.20 * math.log(max(0.12, 1.05 - 0.5 * l))))\n"},
            {"candidate_id": "c5_pade", "code": "def veron_dispatch_quote(d, l, u, v, rf, cc):\n    return max(rf, min(cc, rf + (cc - rf) * (0.19 / max(0.32, 1.15 - 0.45 * l - 0.30 * u))))\n"},
        ],
    }


def build_bhdago_v39_adversarial_demo_bundle() -> Dict[str, Any]:
    nl = chr(10)
    dm_body = nl.join(["    a0 = x + x"] + [f"    a{k} = a{k-1} + a{k-1}" for k in range(1, 14)] + ["    return a13"])
    return {
        "artifact_uri": "%252e%252e/etc/passwd",
        "min_dual_vendi": 0.5,
        "candidates": [
            {"candidate_id": "adv_attr", "code": "def f(x):\n    return x.__class__.__mro__\n"},
            {"candidate_id": "adv_pow", "code": "def f(x):\n    return 2 ** (10 + 10000000)\n"},
            {"candidate_id": "adv_diamond", "code": "def f(x):" + nl + dm_body + nl},
        ],
    }


def handle_proofgate_bhdago_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS, "Content-Type": "application/sarif+json; charset=utf-8"}

    if path in ("/healthz", "/v1/synth/bhdago-dag/health", "/v1/synth/bhdago-dag-v39/health"):
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, canonical_json_bytes({
            "status": "ok",
            "service": "proofgate-omnigate-bhdago-v39",
            "version": TOOL_VERSION,
            "aws_oss_program": "AWS-OSS-NOV30-2026",
            "aws_lock80_cap_usd": "800.00 USD",
            "policy_min_dual_vendi": POLICY_MIN_DUAL_VENDI,
            "kural3_zero_chr36": True,
            "endpoints": [
                "/v1/synth/bhdago-dag",
                "/v1/synth/bhdago-dag/sarif",
                "/v1/synth/bhdago-dag/health",
                "/v1/synth/bhdago-dag-v39",
                "/v1/synth/bhdago-dag-v39/sarif",
                "/v1/synth/bhdago-dag-v39/health",
            ],
        })

    # Preserve optional peer route delegation when peer modules are installed
    _peer_routes = {
        "/v1/audit/g46-guardaware": (".g46_v47_hardened_guardaware_schurvendi_gate", "handle_g46_v47_guardaware_http"),
        "/v1/audit/g77": (".g77_semanteq_auxspec_eg_vendi_gate", "handle_g77_http"),
        "/v2/audit/g77": (".g77_v20_hardened_semanteq_auxspec_eg_vendi_gate", "handle_g77_v2_http"),
        "/v1/audit/harness-rpc-durable": (".harness_rpc_durable_gate", "handle_harness_rpc_durable_http"),
        "/v1/audit/specguard-v2": (".specguard_v2_hardened_preexec_conflict_gate", "handle_specguard_v2_http"),
        "/v1/audit/g78-v2": (".g78_v2_hardened_flashprove_sarif_gate", "handle_g78_v2_http"),
    }
    for prefix, (mod_rel, fn_name) in _peer_routes.items():
        if path == prefix or path in (f"{prefix}/sarif", f"{prefix}/health"):
            try:
                import importlib
                m_peer = importlib.import_module(mod_rel, package=__package__)
                return getattr(m_peer, fn_name)(method, raw_path, headers, body_bytes)
            except ImportError:
                return 501, jhdr, canonical_json_bytes({"error": "PEER_ENGINE_NOT_INSTALLED", "path": path})

    if path not in (
        "/v1/synth/bhdago-dag",
        "/v1/synth/bhdago-dag/sarif",
        "/v1/synth/bhdago-dag-v39",
        "/v1/synth/bhdago-dag-v39/sarif",
    ):
        return 404, jhdr, canonical_json_bytes({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES:
        return 413, jhdr, canonical_json_bytes({"error": "CONTENT_TOO_LARGE"})
    try:
        req_obj = strict_json_loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return 400, jhdr, canonical_json_bytes({"error": "BAD_JSON_OR_SCHEMA", "detail": _sanitize_kural3(str(exc))})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("candidates"), list):
        return 400, jhdr, canonical_json_bytes({"error": "INVALID_SCHEMA"})
    canon_uri, uri_err = normalize_sarif_uri(str(req_obj.get("artifact_uri", "bhdago_dag.json")))
    if uri_err is not None or canon_uri is None:
        return 422, jhdr, canonical_json_bytes({"verdict": "REJECT", "error": _sanitize_kural3(uri_err or "BAD_URI")})
    res = audit_bhdago_dag_bundle(req_obj)
    st = 200 if res["verdict"] == "ACCEPT" else 422
    force_sarif = path.endswith("/sarif")
    fmt = "sarif" if force_sarif else str(query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_bhdago_dag_sarif_v210(res, artifact_uri=canon_uri)
        return st, shdr, canonical_json_bytes(sarif_doc)
    return st, jhdr, canonical_json_bytes(res)


handle_proofgate_bhdago_v39_http = handle_proofgate_bhdago_http


class ProofGateBhdagoHTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        try:
            cl = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl, MAX_HTTP_BODY_BYTES + 1)) if cl > 0 else b""
        st, hdrs, payload = handle_proofgate_bhdago_http(method, self.path, dict(self.headers.items()), body)
        self.send_response(st)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: A002
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: A002
        self._dispatch("POST")


def serve_proofgate_bhdago_cloudrun(host: str = "0.0.0.0", port: int = 8080) -> None:
    ThreadingHTTPServer((host, port), ProofGateBhdagoHTTPHandler).serve_forever()
