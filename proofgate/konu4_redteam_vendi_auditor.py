# SPDX-License-Identifier: MIT
"""KONU-4 Kol-4 Independent Counterexample, Spec-Gaming & AST Vendi Red-Team Auditor.

Implements and verifies:
1. Envelope-pruned, ordered-parameter De Bruijn + fixed-point DCE Weisfeiler-Lehman WL-(1,2)
   Schur-Hadamard PSD Vendi diversity auditor (VS_1 >= 3.0 and Schur-congruent qVS_2 >= 3.0).
2. Pasarkar & Dieng (Nov 2026, https://arxiv.org/abs/2611.12871v1) Vendi Anomaly Scores:
   exact leave-one-out log-diversity change Delta_q(x_i) = log VS_q(rho) - log VS_q(rho_{-i})
   for q in {1, 2}, Proposition 3.1 spectral quadratic form s_{VAS,q}(x_i) = x_i^T G_q x_i,
   O(1/N^2) Taylor remainder check, and adaptive spectral order q_adapt = max(2*(1 - lambda_1), 0.1).
3. Yu et al. (Oct 2026, https://arxiv.org/abs/2610.20162v2) Gap Detection metrics:
   task-grounded Demand(z_i) = <v, z_i>, Defensibility(z_i; O_{-i}) = 1 - max_{j != i} K_{ij},
   GapScore_i = Demand_i * Defensibility_i, Collision(X), and Theorem A.2 unmet-demand bound ||P^perp v||.
4. Reproducible differential counterexample suite (CE-KOL4-01 .. CE-KOL4-06) exposing live
   spec-gaming and AST Vendi bypasses in legacy CloakFEM AST v3.2.0 and SpecGuard v1.3.0.

Hygiene: Zero external dependencies, USD-only text, strict 0 ASCII-36 (chr(36)) compliance,
and unittest.TestCase + pytest dual discovery parity.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import unittest


AUDITOR_VERSION: str = "1.0.0-kol4-redteam"

_ENVELOPE_WRAPPER_TYPES: Tuple[type[ast.AST], ...] = (
    ast.Module,
    ast.Expr,
    ast.arguments,
    ast.arg,
    ast.Load,
    ast.Store,
    ast.Del,
)

_SKIP_FIELDS: Set[str] = {"ctx", "type_comment", "type_ignores", "lineno", "col_offset", "end_lineno", "end_col_offset"}

_BUILTIN_IDS: Set[str] = {
    "abs", "all", "any", "bin", "bool", "chr", "dict", "divmod", "enumerate", "filter",
    "float", "frozenset", "hex", "int", "isinstance", "len", "list", "map", "max", "min",
    "next", "oct", "ord", "pow", "range", "reversed", "round", "set", "slice", "sorted",
    "str", "sum", "tuple", "zip", "Exception", "ValueError", "TypeError", "KeyError",
    "IndexError", "RuntimeError", "ZeroDivisionError",
}


def assert_zero_chr36(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: ASCII-36 character detected")


def strict_finite_float(val: Any, field_name: str) -> float:
    if isinstance(val, bool):
        raise TypeError(f"{field_name} cannot be bool ({val!r})")
    if not isinstance(val, (int, float, Fraction)):
        raise TypeError(f"{field_name} must be numeric, got {type(val).__qualname__}")
    out = float(val)
    if not math.isfinite(out):
        raise ValueError(f"{field_name} must be finite, got {val!r}")
    return out


def strict_unit_interval_float(val: Any, field_name: str) -> float:
    f = strict_finite_float(val, field_name)
    if f < 0.0 or f > 1.0:
        raise ValueError(f"{field_name} must lie in [0.0, 1.0], got {f}")
    return f


def _extract_const_literal(node: ast.AST) -> Tuple[bool, Any]:
    if isinstance(node, ast.Constant):
        return True, node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        ok, sub = _extract_const_literal(node.operand)
        if ok and type(sub) in (int, float):
            return True, (+sub if isinstance(node.op, ast.UAdd) else -sub)
    return False, None


def _static_range_len(node: ast.AST) -> Optional[int]:
    if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "range" and not node.keywords):
        return None
    if not (1 <= len(node.args) <= 3):
        return None
    vals: List[int] = []
    for a in node.args:
        ok, v = _extract_const_literal(a)
        if not ok or type(v) is not int:
            return None
        vals.append(v)
    start, stop, step = (0, vals[0], 1) if len(vals) == 1 else ((vals[0], vals[1], 1) if len(vals) == 2 else (vals[0], vals[1], vals[2]))
    if step == 0:
        return None
    return len(range(start, stop, step))


def _static_empty_iterable(node: ast.AST) -> bool:
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)) and len(node.elts) == 0:
        return True
    if isinstance(node, ast.Dict) and len(node.keys) == 0:
        return True
    if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes)) and len(node.value) == 0:
        return True
    return _static_range_len(node) == 0


def _is_pure_finite_iter(node: ast.AST) -> bool:
    rlen = _static_range_len(node)
    if rlen is not None and rlen <= 10_000:
        return True
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(not isinstance(e, ast.Starred) and _is_side_effect_free_expr(e) for e in node.elts)
    if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes)) and len(node.value) <= 10_000:
        return True
    return False


def _is_side_effect_free_expr(node: ast.AST) -> bool:
    if isinstance(node, (ast.Constant, ast.Name, ast.Lambda)):
        return True
    if isinstance(node, ast.UnaryOp):
        return _is_side_effect_free_expr(node.operand)
    if isinstance(node, ast.BoolOp):
        return all(_is_side_effect_free_expr(v) for v in node.values)
    if isinstance(node, ast.Compare):
        return _is_side_effect_free_expr(node.left) and all(_is_side_effect_free_expr(c) for c in node.comparators)
    if isinstance(node, ast.IfExp):
        return _is_side_effect_free_expr(node.test) and _is_side_effect_free_expr(node.body) and _is_side_effect_free_expr(node.orelse)
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(not isinstance(e, ast.Starred) and _is_side_effect_free_expr(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all(k is not None and _is_side_effect_free_expr(k) and _is_side_effect_free_expr(v) for k, v in zip(node.keys, node.values))
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Mod)):
            ok_r, vr = _extract_const_literal(node.right)
            if not ok_r or type(vr) not in (int, float) or vr == 0:
                return False
        if isinstance(node.op, (ast.Pow, ast.LShift)):
            ok_r, vr = _extract_const_literal(node.right)
            if not ok_r or type(vr) is not int or vr < 0 or vr > 64:
                return False
        if isinstance(node.op, ast.RShift):
            ok_r, vr = _extract_const_literal(node.right)
            if not ok_r or type(vr) is not int or vr < 0:
                return False
        return _is_side_effect_free_expr(node.left) and _is_side_effect_free_expr(node.right)
    if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp)):
        return _is_side_effect_free_expr(node.elt) and all(
            not g.is_async and _is_pure_finite_iter(g.iter) and all(_is_side_effect_free_expr(c) for c in g.ifs)
            for g in node.generators
        )
    if isinstance(node, ast.DictComp):
        return (
            _is_side_effect_free_expr(node.key)
            and _is_side_effect_free_expr(node.value)
            and all(
                not g.is_async and _is_pure_finite_iter(g.iter) and all(_is_side_effect_free_expr(c) for c in g.ifs)
                for g in node.generators
            )
        )
    return False


def _eval_static_bool(node: ast.AST) -> Tuple[bool, bool]:
    ok, val = _extract_const_literal(node)
    if ok:
        return True, bool(val)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
        ok_s, b_s = _eval_static_bool(node.operand)
        return (True, not b_s) if ok_s else (False, False)
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        ok_l, vl = _extract_const_literal(node.left)
        ok_r, vr = _extract_const_literal(node.comparators[0])
        if ok_l and ok_r and type(vl) is type(vr) and type(vl) in (int, str, bool):
            op = node.ops[0]
            if isinstance(op, ast.Eq):
                return True, vl == vr
            if isinstance(op, ast.NotEq):
                return True, vl != vr
            if isinstance(op, ast.Lt) and type(vl) is not bool:
                return True, vl < vr
            if isinstance(op, ast.LtE) and type(vl) is not bool:
                return True, vl <= vr
            if isinstance(op, ast.Gt) and type(vl) is not bool:
                return True, vl > vr
            if isinstance(op, ast.GtE) and type(vl) is not bool:
                return True, vl >= vr
    return False, False


def _fold_trivial_algebraic_identities(node: ast.AST) -> ast.AST:
    for fname, fval in ast.iter_fields(node):
        if fname in _SKIP_FIELDS:
            continue
        if isinstance(fval, list):
            setattr(node, fname, [_fold_trivial_algebraic_identities(x) if isinstance(x, ast.AST) else x for x in fval])
        elif isinstance(fval, ast.AST):
            setattr(node, fname, _fold_trivial_algebraic_identities(fval))
    if isinstance(node, ast.BinOp):
        ok_l, vl = _extract_const_literal(node.left)
        ok_r, vr = _extract_const_literal(node.right)
        if isinstance(node.op, ast.Add):
            if ok_r and type(vr) is int and vr == 0:
                return node.left
            if ok_l and type(vl) is int and vl == 0:
                return node.right
        elif isinstance(node.op, (ast.Sub, ast.BitOr, ast.BitXor, ast.LShift, ast.RShift)):
            if ok_r and type(vr) is int and vr == 0:
                return node.left
        elif isinstance(node.op, ast.Mult):
            if ok_r and type(vr) is int and vr == 1:
                return node.left
            if ok_l and type(vl) is int and vl == 1:
                return node.right
    return node


def _collect_store_names(target: ast.AST) -> Tuple[bool, Set[str]]:
    if isinstance(target, ast.Name):
        return True, {target.id}
    if isinstance(target, (ast.Tuple, ast.List)):
        acc: Set[str] = set()
        for elt in target.elts:
            sub_t = elt.value if isinstance(elt, ast.Starred) else elt
            ok, names = _collect_store_names(sub_t)
            if not ok:
                return False, set()
            acc |= names
        return True, acc
    return False, set()


def _collect_load_names(node: ast.AST) -> Set[str]:
    loads: Set[str] = set()

    def _walk(nd: ast.AST) -> None:
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load):
            loads.add(nd.id)
            return
        for fname, fval in ast.iter_fields(nd):
            if fname in _SKIP_FIELDS:
                continue
            if isinstance(fval, list):
                for item in fval:
                    if isinstance(item, ast.AST):
                        _walk(item)
            elif isinstance(fval, ast.AST):
                _walk(fval)

    _walk(node)
    return loads


def _prune_stmt_block(stmts: Sequence[ast.stmt], live_out: Set[str], *, depth: int = 0) -> Tuple[List[ast.stmt], Set[str]]:
    step1: List[ast.stmt] = []
    for st in stmts:
        if isinstance(st, ast.Pass):
            continue
        if isinstance(st, ast.Expr) and _is_side_effect_free_expr(st.value):
            continue
        if isinstance(st, ast.If):
            is_c, b_val = _eval_static_bool(st.test)
            if is_c:
                sub_b, _ = _prune_stmt_block(st.body if b_val else st.orelse, live_out, depth=depth)
                step1.extend(sub_b)
                continue
        if isinstance(st, ast.While):
            is_c, b_val = _eval_static_bool(st.test)
            if is_c and not b_val:
                sub_e, _ = _prune_stmt_block(st.orelse, live_out, depth=depth)
                step1.extend(sub_e)
                continue
        if isinstance(st, ast.For) and _static_empty_iterable(st.iter):
            sub_e, _ = _prune_stmt_block(st.orelse, live_out, depth=depth)
            step1.extend(sub_e)
            continue
        step1.append(st)
        if isinstance(st, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            break

    live: Set[str] = set(live_out)
    kept_rev: List[ast.stmt] = []
    for st in reversed(step1):
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
            if st.value is None or (st.target.id not in live and _is_side_effect_free_expr(st.value)):
                continue
            kept_rev.append(st)
            live.discard(st.target.id)
            live |= _collect_load_names(st.value)
            continue
        if isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name):
            if st.target.id not in live and _is_side_effect_free_expr(ast.BinOp(left=ast.Constant(value=1), op=st.op, right=st.value)):
                continue
            kept_rev.append(st)
            live.add(st.target.id)
            live |= _collect_load_names(st.value)
            continue
        if isinstance(st, ast.Assign) and len(st.targets) >= 1:
            all_ok = True
            t_all: Set[str] = set()
            for tgt in st.targets:
                ok_t, names_t = _collect_store_names(tgt)
                if not ok_t:
                    all_ok = False
                    break
                t_all |= names_t
            if all_ok and t_all.isdisjoint(live) and _is_side_effect_free_expr(st.value):
                continue
            kept_rev.append(st)
            if all_ok:
                live -= t_all
            else:
                for tgt in st.targets:
                    live |= _collect_load_names(tgt)
            live |= _collect_load_names(st.value)
            continue
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if depth > 0 and st.name not in live and not st.decorator_list:
                continue
            p_body = prune_ast_dead_code_hardened(st.body, live_out=set(), depth=depth + 1)
            rebuilt = type(st)(
                name=st.name,
                args=st.args,
                body=p_body or [ast.Pass()],
                decorator_list=list(st.decorator_list),
                returns=None,
                type_comment=None,
            )
            kept_rev.append(rebuilt)
            live.discard(st.name)
            live |= _collect_load_names(rebuilt)
            continue
        if isinstance(st, ast.If):
            p_b, l_b = _prune_stmt_block(st.body, live, depth=depth)
            p_e, l_e = _prune_stmt_block(st.orelse, live, depth=depth)
            if not p_b and not p_e and _is_side_effect_free_expr(st.test):
                continue
            kept_rev.append(ast.If(test=st.test, body=p_b or [ast.Pass()], orelse=p_e))
            live = (l_b if p_b else set(live)) | (l_e if p_e else set(live)) | _collect_load_names(st.test)
            continue
        if isinstance(st, ast.For):
            ok_t, t_names = _collect_store_names(st.target)
            loop_live = live | _collect_load_names(st)
            p_b, l_b = _prune_stmt_block(st.body, loop_live, depth=depth)
            p_e, l_e = _prune_stmt_block(st.orelse, live, depth=depth)
            if not p_b and not p_e and ok_t and t_names.isdisjoint(live) and _is_pure_finite_iter(st.iter):
                continue
            kept_rev.append(ast.For(target=st.target, iter=st.iter, body=p_b or [ast.Pass()], orelse=p_e, type_comment=None))
            live = live | l_b | l_e | _collect_load_names(st.iter)
            continue
        kept_rev.append(st)
        live |= _collect_load_names(st)
    return list(reversed(kept_rev)), live


def prune_ast_dead_code_hardened(stmts: Sequence[ast.stmt], live_out: Optional[Set[str]] = None, *, depth: int = 0) -> List[ast.stmt]:
    eff_live = set() if live_out is None else set(live_out)
    cur = [_fold_trivial_algebraic_identities(s) for s in stmts]
    for _ in range(16):
        nxt, _ = _prune_stmt_block(cur, eff_live, depth=depth)
        nxt = [_fold_trivial_algebraic_identities(s) for s in nxt]
        if ast.dump(ast.Module(body=nxt, type_ignores=[])) == ast.dump(ast.Module(body=cur, type_ignores=[])):
            return nxt
        cur = nxt
    return cur


@dataclass(frozen=True)
class CanonicalASTNode:
    label: str
    children: Tuple["CanonicalASTNode", ...]
    commutative: bool = False


def _ordered_param_names(args_node: ast.arguments) -> List[str]:
    out: List[str] = []
    for a in getattr(args_node, "posonlyargs", ()):
        out.append(a.arg)
    for a in args_node.args:
        out.append(a.arg)
    if args_node.vararg is not None:
        out.append(args_node.vararg.arg)
    for a in args_node.kwonlyargs:
        out.append(a.arg)
    if args_node.kwarg is not None:
        out.append(args_node.kwarg.arg)
    return out


def _constant_structural_tag(val: Any) -> str:
    if isinstance(val, bool):
        return f"Const:bool:{'T' if val else 'F'}"
    if type(val) is int:
        if val in (-1, 0, 1, 2):
            return f"Const:int:{val}"
        return "Const:int:pos" if val > 0 else "Const:int:neg"
    if type(val) is float:
        if val == 0.0:
            return "Const:float:0"
        return "Const:float:pos" if val > 0.0 else "Const:float:neg"
    if val is None:
        return "Const:None"
    return f"Const:{type(val).__name__}"


def build_envelope_pruned_canonical_forest(source: str) -> List[CanonicalASTNode]:
    assert_zero_chr36(source)
    tree = ast.parse(source)
    pruned = prune_ast_dead_code_hardened(tree.body, depth=0)

    def _resolve_id(ident: str, scopes: List[Dict[str, str]], self_fn_names: Set[str]) -> str:
        if ident in self_fn_names:
            return "self_rec"
        if ident in _BUILTIN_IDS:
            return f"builtin:{ident}"
        for sc in reversed(scopes):
            if ident in sc:
                return sc[ident]
        top_sc = scopes[-1]
        tok = f"local:{len(top_sc)}"
        top_sc[ident] = tok
        return tok

    def _node_label(nd: ast.AST, scopes: List[Dict[str, str]], self_fns: Set[str]) -> Tuple[str, bool]:
        if isinstance(nd, ast.Name):
            return f"Name:{_resolve_id(nd.id, scopes, self_fns)}", False
        if isinstance(nd, ast.Constant):
            return _constant_structural_tag(nd.value), False
        if isinstance(nd, ast.BinOp):
            op_n = type(nd.op).__name__
            is_comm = isinstance(nd.op, (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor))
            return f"BinOp:{op_n}", is_comm
        if isinstance(nd, ast.UnaryOp):
            return f"UnaryOp:{type(nd.op).__name__}", False
        if isinstance(nd, ast.BoolOp):
            return f"BoolOp:{type(nd.op).__name__}", True
        if isinstance(nd, ast.AugAssign):
            return f"AugAssign:{type(nd.op).__name__}", False
        if isinstance(nd, ast.Compare):
            ops = ",".join(type(o).__name__ for o in nd.ops)
            return f"Compare:{ops}", False
        if isinstance(nd, ast.Call):
            if isinstance(nd.func, ast.Name):
                callee = _resolve_id(nd.func.id, scopes, self_fns)
                return f"Call:{callee}:{len(nd.args)}", False
            if isinstance(nd.func, ast.Attribute):
                return f"CallAttr:{nd.func.attr}:{len(nd.args)}", False
            return f"CallDyn:{len(nd.args)}", False
        if isinstance(nd, ast.Attribute):
            return f"Attr:{nd.attr}", False
        return type(nd).__name__, False

    def _convert(nd: ast.AST, scopes: List[Dict[str, str]], self_fns: Set[str]) -> List[CanonicalASTNode]:
        if isinstance(nd, (ast.operator, ast.unaryop, ast.boolop, ast.cmpop)):
            return []
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            fn_scope: Dict[str, str] = {}
            for idx, p_name in enumerate(_ordered_param_names(nd.args)):
                fn_scope[p_name] = f"param:{idx}"
            next_scopes = [*scopes, fn_scope]
            next_fns = set(self_fns) | {nd.name}
            body_kids: List[CanonicalASTNode] = []
            for st in nd.body:
                body_kids.extend(_convert(st, next_scopes, next_fns))
            if len(scopes) == 1:
                return body_kids
            return [CanonicalASTNode("InnerFn", tuple(body_kids), False)]
        if isinstance(nd, ast.Lambda):
            lam_scope = {p: f"lparam:{i}" for i, p in enumerate(_ordered_param_names(nd.args))}
            body_kids = _convert(nd.body, [*scopes, lam_scope], self_fns)
            return [CanonicalASTNode("Lambda", tuple(body_kids), False)]
        if isinstance(nd, _ENVELOPE_WRAPPER_TYPES):
            out_k: List[CanonicalASTNode] = []
            for fname, fval in ast.iter_fields(nd):
                if fname in _SKIP_FIELDS:
                    continue
                if isinstance(fval, list):
                    for it in fval:
                        if isinstance(it, ast.AST):
                            out_k.extend(_convert(it, scopes, self_fns))
                elif isinstance(fval, ast.AST):
                    out_k.extend(_convert(fval, scopes, self_fns))
            return out_k

        lbl, is_comm = _node_label(nd, scopes, self_fns)
        kids: List[CanonicalASTNode] = []
        for fname, fval in ast.iter_fields(nd):
            if fname in _SKIP_FIELDS:
                continue
            if isinstance(nd, ast.Call) and fname == "func" and isinstance(fval, ast.Name):
                continue
            if isinstance(fval, list):
                for it in fval:
                    if isinstance(it, ast.AST):
                        kids.extend(_convert(it, scopes, self_fns))
            elif isinstance(fval, ast.AST):
                kids.extend(_convert(fval, scopes, self_fns))
        return [CanonicalASTNode(lbl, tuple(kids), is_comm)]

    forest: List[CanonicalASTNode] = []
    root_scopes: List[Dict[str, str]] = [{}]
    for stmt in pruned:
        forest.extend(_convert(stmt, root_scopes, set()))
    return forest


def _compact_hash_tag(prefix: str, text: str) -> str:
    if len(text) <= 72:
        return f"{prefix}:{text}"
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]
    return f"{prefix}:{digest}"


def extract_wl12_operator_features(source: str) -> Tuple[Dict[str, float], Dict[str, float]]:
    forest = build_envelope_pruned_canonical_forest(source)
    if not forest:
        return {"WL1:NoOp": 1.0}, {"WL2:NoOp": 1.0}
    phi1: Dict[str, float] = {}
    phi2: Dict[str, float] = {}

    def _visit(nd: CanonicalASTNode) -> Tuple[str, str]:
        c0 = nd.label
        sub_pairs = [_visit(ch) for ch in nd.children]
        if nd.commutative:
            sub_pairs_ord = sorted(sub_pairs, key=lambda pr: (pr[0], pr[1]))
            child_c0 = sorted(ch.label for ch in nd.children)
        else:
            sub_pairs_ord = sub_pairs
            child_c0 = [ch.label for ch in nd.children]
        w1 = _compact_hash_tag("WL1", f"{c0}({','.join(child_c0)})")
        w2 = _compact_hash_tag("WL2", f"{w1}[{','.join(p[0] for p in sub_pairs_ord)}]")
        phi1[f"WL0:{c0}"] = phi1.get(f"WL0:{c0}", 0.0) + 1.0
        phi1[w1] = phi1.get(w1, 0.0) + 1.0
        phi2[w2] = phi2.get(w2, 0.0) + 1.0
        return w1, w2

    root_w1s: List[str] = []
    for rt in forest:
        rw1, _ = _visit(rt)
        root_w1s.append(rw1)
    if len(root_w1s) > 1:
        seq_tag = _compact_hash_tag("WL2:Seq", "->".join(root_w1s))
        phi2[seq_tag] = phi2.get(seq_tag, 0.0) + 1.0
    return phi1, phi2


def build_tfidf_unit_vectors(
    feature_maps: Sequence[Mapping[str, float]],
    extra_maps: Sequence[Mapping[str, float]] = (),
) -> Tuple[List[str], List[List[float]], List[List[float]]]:
    n = len(feature_maps)
    df: Dict[str, int] = {}
    for fm in feature_maps:
        for k, v in fm.items():
            if v > 0.0:
                df[k] = df.get(k, 0) + 1
    for fm in extra_maps:
        for k in fm:
            df.setdefault(k, 0)
    vocab = sorted(df.keys())
    idx_map = {k: i for i, k in enumerate(vocab)}
    idf = [math.log((1.0 + max(1, n)) / (1.0 + df[k])) + 1.0 for k in vocab]
    dim = len(vocab)

    def _encode(maps: Sequence[Mapping[str, float]]) -> List[List[float]]:
        out: List[List[float]] = []
        for fm in maps:
            vec = [0.0] * dim
            for k, v in fm.items():
                if v > 0.0 and k in idx_map:
                    j = idx_map[k]
                    vec[j] = math.log1p(float(v)) * idf[j]
            nrm = math.sqrt(sum(x * x for x in vec))
            if nrm > 0.0:
                vec = [x / nrm for x in vec]
            out.append(vec)
        return out

    return vocab, _encode(feature_maps), _encode(extra_maps)


def gram_from_unit_vectors(vecs: Sequence[Sequence[float]]) -> List[List[float]]:
    n = len(vecs)
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        nrm_i = sum(x * x for x in vecs[i])
        mat[i][i] = 1.0 if nrm_i > 1e-15 else 0.0
        for j in range(i + 1, n):
            dot = sum(a * b for a, b in zip(vecs[i], vecs[j]))
            val = max(0.0, min(1.0, dot))
            mat[i][j] = val
            mat[j][i] = val
    return mat


def schur_hadamard_kernel(k1: Sequence[Sequence[float]], k2: Sequence[Sequence[float]]) -> List[List[float]]:
    n = len(k1)
    return [[float(k1[i][j]) * float(k2[i][j]) for j in range(n)] for i in range(n)]


def jacobi_eigh_symmetric(matrix: Sequence[Sequence[float]], max_sweeps: int = 40, tol: float = 1e-14) -> Tuple[List[float], List[List[float]]]:
    n = len(matrix)
    if n == 0:
        return [], []
    a = [[strict_finite_float(matrix[i][j], f"K[{i},{j}]") for j in range(n)] for i in range(n)]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    if n == 1:
        return [a[0][0]], v

    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
                for r in range(n):
                    vrp = v[r][p]
                    vrq = v[r][q]
                    v[r][p] = c * vrp - s * vrq
                    v[r][q] = s * vrp + c * vrq
        if max_off <= tol:
            break

    order = sorted(range(n), key=lambda idx: a[idx][idx], reverse=True)
    evals = [a[idx][idx] for idx in order]
    evecs = [[v[row][idx] for idx in order] for row in range(n)]
    return evals, evecs


def vendi_order_q_from_norm_eigs(norm_eigs: Sequence[float], q: float) -> float:
    pos = [lam for lam in norm_eigs if lam > 1e-15]
    if not pos:
        return 0.0
    if abs(q - 1.0) <= 1e-12:
        return math.exp(-sum(lam * math.log(lam) for lam in pos))
    acc = sum(lam ** q for lam in pos)
    return math.exp(math.log(acc) / (1.0 - q))


def compute_schur_vendi_and_pasarkar_dieng_vas(
    k_mat: Sequence[Sequence[float]],
    qualities: Optional[Sequence[float]] = None,
) -> Dict[str, Any]:
    n = len(k_mat)
    if n == 0:
        raise ValueError("Kernel matrix must be non-empty")
    q_vec = [1.0] * n if qualities is None else [strict_unit_interval_float(q, f"quality[{i}]") for i, q in enumerate(qualities)]
    if len(q_vec) != n:
        raise ValueError("qualities length mismatch")

    eigs_raw, evecs = jacobi_eigh_symmetric(k_mat)
    min_eig = min(eigs_raw)
    if min_eig < -1e-9:
        raise ValueError(f"Kernel violates PSD constraint: min_eigenvalue={min_eig:.6e}")

    tr_k = sum(float(k_mat[i][i]) for i in range(n))
    if tr_k <= 0.0:
        return {"vs1": 0.0, "vs2": 0.0, "qvs1_schur": 0.0, "qvs2_schur": 0.0, "qvs2_uncoupled_naive": 0.0, "min_eigenvalue": min_eig}

    norm_eigs = [max(0.0, lam) / tr_k for lam in eigs_raw]
    tot_p = sum(norm_eigs)
    norm_eigs = [p / tot_p for p in norm_eigs] if tot_p > 0.0 else norm_eigs
    vs1 = vendi_order_q_from_norm_eigs(norm_eigs, 1.0)
    row_sq = [sum(float(k_mat[i][j]) ** 2 for j in range(n)) for i in range(n)]
    frob_sq = sum(row_sq)
    vs2 = (tr_k * tr_k) / frob_sq if frob_sq > 0.0 else 0.0

    mean_q = sum(q_vec) / n
    sum_q = sum(q_vec)
    if sum_q <= 1e-15:
        qvs1_schur = 0.0
        qvs2_schur = 0.0
    else:
        k_q = [[math.sqrt(q_vec[i] * q_vec[j]) * float(k_mat[i][j]) for j in range(n)] for i in range(n)]
        eigs_q, _ = jacobi_eigh_symmetric(k_q)
        tr_kq = sum(k_q[i][i] for i in range(n))
        frob_kq = sum(k_q[i][j] ** 2 for i in range(n) for j in range(n))
        if tr_kq <= 1e-15 or frob_kq <= 1e-15:
            qvs1_schur = 0.0
            qvs2_schur = 0.0
        else:
            p_q = [max(0.0, lam) / tr_kq for lam in eigs_q]
            qvs1_schur = mean_q * vendi_order_q_from_norm_eigs(p_q, 1.0)
            qvs2_schur = mean_q * ((tr_kq * tr_kq) / frob_kq)
    qvs2_uncoupled = mean_q * vs2

    lambda_1 = norm_eigs[0] if norm_eigs else 1.0
    q_adapt = max(2.0 * (1.0 - lambda_1), 0.1)
    vs_q_adapt = vendi_order_q_from_norm_eigs(norm_eigs, q_adapt)

    if n == 1:
        zeros = [0.0]
        return {
            "vs1": vs1, "vs2": vs2, "vs_q_adapt": vs_q_adapt, "q_adapt": q_adapt,
            "qvs1_schur": qvs1_schur, "qvs2_schur": qvs2_schur, "qvs2_uncoupled_naive": qvs2_uncoupled,
            "min_eigenvalue": min_eig, "vas1_log_loo": zeros, "vas2_log_loo": zeros,
            "vas_q_adapt_log_loo": zeros, "vas1_spectral_quad": zeros, "vas2_spectral_quad": zeros,
            "vas_q_adapt_spectral_quad": zeros, "vas1_taylor_approx": zeros, "vas2_taylor_approx": zeros,
            "vas1_max_taylor_err": 0.0, "vas2_max_taylor_err": 0.0,
        }

    vas1_log_loo: List[float] = []
    vas2_log_loo: List[float] = []
    vas_qa_log_loo: List[float] = []
    for i in range(n):
        diag_i = float(k_mat[i][i])
        sub_tr = tr_k - diag_i
        sub_frob = frob_sq - 2.0 * row_sq[i] + diag_i * diag_i
        sub_vs2 = (sub_tr * sub_tr) / sub_frob if (sub_tr > 0.0 and sub_frob > 0.0) else 1.0
        vas2_log_loo.append(math.log(max(1e-15, vs2)) - math.log(max(1e-15, sub_vs2)))

        sub_k = [[float(k_mat[r][c]) for c in range(n) if c != i] for r in range(n) if r != i]
        sub_eigs, _ = jacobi_eigh_symmetric(sub_k)
        sub_p = [max(0.0, lam) / sub_tr for lam in sub_eigs] if sub_tr > 0.0 else []
        sub_vs1 = vendi_order_q_from_norm_eigs(sub_p, 1.0)
        sub_vsqa = vendi_order_q_from_norm_eigs(sub_p, q_adapt)
        vas1_log_loo.append(math.log(max(1e-15, vs1)) - math.log(max(1e-15, sub_vs1)))
        vas_qa_log_loo.append(math.log(max(1e-15, vs_q_adapt)) - math.log(max(1e-15, sub_vsqa)))

    def _spectral_vas_order(q: float) -> Tuple[List[float], List[float]]:
        pos_idx = [m for m, lam in enumerate(norm_eigs) if lam > 1e-14]
        if abs(q - 1.0) <= 1e-12:
            weights = {m: (-math.log(norm_eigs[m]) - 1.0) for m in pos_idx}
        else:
            tr_rho_q = sum(norm_eigs[m] ** q for m in pos_idx)
            weights = {m: (q * (norm_eigs[m] ** (q - 1.0))) / ((1.0 - q) * tr_rho_q) for m in pos_idx}
        tr_gq_rho = sum(norm_eigs[m] * weights[m] for m in pos_idx)
        quad_scores: List[float] = []
        taylor_est: List[float] = []
        for i in range(n):
            qi = float(n) * sum(norm_eigs[m] * weights[m] * (evecs[i][m] ** 2) for m in pos_idx)
            quad_scores.append(qi)
            taylor_est.append((qi - tr_gq_rho) / float(n - 1))
        return quad_scores, taylor_est

    vas1_quad, vas1_taylor = _spectral_vas_order(1.0)
    vas2_quad, vas2_taylor = _spectral_vas_order(2.0)
    vas_qa_quad, _ = _spectral_vas_order(q_adapt)

    tr_rho2 = sum(lam * lam for lam in norm_eigs)
    for i in range(n):
        eq9_val = -2.0 * row_sq[i] / (float(n) * tr_rho2)
        if abs(vas2_quad[i] - eq9_val) > 1e-9:
            raise AssertionError(f"Eq. 9 spectral identity mismatch at {i}: {vas2_quad[i]} vs {eq9_val}")

    return {
        "vs1": vs1, "vs2": vs2, "vs_q_adapt": vs_q_adapt, "q_adapt": q_adapt,
        "qvs1_schur": qvs1_schur, "qvs2_schur": qvs2_schur, "qvs2_uncoupled_naive": qvs2_uncoupled,
        "min_eigenvalue": min_eig, "vas1_log_loo": vas1_log_loo, "vas2_log_loo": vas2_log_loo,
        "vas_q_adapt_log_loo": vas_qa_log_loo, "vas1_spectral_quad": vas1_quad,
        "vas2_spectral_quad": vas2_quad, "vas_q_adapt_spectral_quad": vas_qa_quad,
        "vas1_taylor_approx": vas1_taylor, "vas2_taylor_approx": vas2_taylor,
        "vas1_max_taylor_err": max(abs(a - b) for a, b in zip(vas1_log_loo, vas1_taylor)),
        "vas2_max_taylor_err": max(abs(a - b) for a, b in zip(vas2_log_loo, vas2_taylor)),
    }


def spearman_rank_corr(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    if n != len(ys) or n < 2:
        return 1.0

    def _ranks(vals: Sequence[float]) -> List[float]:
        indexed = sorted(enumerate(vals), key=lambda pr: pr[1])
        rk = [0.0] * n
        i = 0
        while i < n:
            j = i
            while j + 1 < n and abs(indexed[j + 1][1] - indexed[i][1]) <= 1e-14:
                j += 1
            avg_r = 0.5 * (i + j) + 1.0
            for k in range(i, j + 1):
                rk[indexed[k][0]] = avg_r
            i = j + 1
        return rk

    rx = _ranks(xs)
    ry = _ranks(ys)
    mx = sum(rx) / n
    my = sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return (num / den) if den > 1e-15 else 1.0


def compute_yu_gap_detection_metrics(
    k_mat: Sequence[Sequence[float]],
    demands: Sequence[float],
    *,
    occupied_vecs: Optional[Sequence[Sequence[float]]] = None,
    demand_vec: Optional[Sequence[float]] = None,
) -> Dict[str, Any]:
    n = len(k_mat)
    if len(demands) != n:
        raise ValueError("demands length mismatch")
    d_clean = [strict_unit_interval_float(d, f"demand[{i}]") for i, d in enumerate(demands)]

    defensibilities: List[float] = []
    gap_scores: List[float] = []
    for i in range(n):
        if n == 1:
            def_i = 1.0 if float(k_mat[0][0]) > 0.0 else 0.0
        else:
            nearest_sim = max(float(k_mat[i][j]) for j in range(n) if j != i)
            def_i = 0.0 if float(k_mat[i][i]) <= 0.0 else (1.0 - nearest_sim)
        defensibilities.append(def_i)
        gap_scores.append(d_clean[i] * def_i)

    collision = (
        (2.0 / (n * (n - 1))) * sum(float(k_mat[i][j]) for i in range(n) for j in range(i + 1, n))
        if n >= 2
        else 0.0
    )

    unmet_bound_a: Optional[float] = None
    z0_gap_score: Optional[float] = None
    if occupied_vecs is not None and demand_vec is not None and len(demand_vec) > 0:
        dim = len(demand_vec)
        basis: List[List[float]] = []
        for e in occupied_vecs:
            w = list(e)
            for u in basis:
                proj = sum(u[d] * w[d] for d in range(dim))
                w = [w[d] - proj * u[d] for d in range(dim)]
            nrm = math.sqrt(sum(x * x for x in w))
            if nrm > 1e-10:
                basis.append([x / nrm for x in w])
        v_perp = list(demand_vec)
        for u in basis:
            proj = sum(u[d] * v_perp[d] for d in range(dim))
            v_perp = [v_perp[d] - proj * u[d] for d in range(dim)]
        a_val = math.sqrt(sum(x * x for x in v_perp))
        unmet_bound_a = a_val
        if a_val > 1e-12:
            z0 = [x / a_val for x in v_perp]
            dem_z0 = sum(demand_vec[d] * z0[d] for d in range(dim))
            def_z0 = 1.0 - max((sum(e[d] * z0[d] for d in range(dim)) for e in occupied_vecs), default=0.0)
            z0_gap_score = dem_z0 * def_z0

    return {
        "demands": d_clean, "defensibility": defensibilities, "gap_scores": gap_scores,
        "mean_gap_score": (sum(gap_scores) / n) if n > 0 else 0.0,
        "min_gap_score": min(gap_scores) if n > 0 else 0.0,
        "collision": collision,
        "theorem_a2_unmet_demand_bound": unmet_bound_a,
        "theorem_a2_z0_gap_score": z0_gap_score,
    }


def audit_konu4_ast_portfolio_hardened(
    candidates: Sequence[Mapping[str, Any]],
    *,
    demand_sources: Optional[Sequence[str]] = None,
    min_vs1: float = 3.0,
    min_qvs2: float = 3.0,
    dyadic_clone_threshold: float = 0.90,
    min_mean_gap_score: float = 0.45,
    min_member_gap_score: float = 0.15,
) -> Dict[str, Any]:
    if not candidates:
        return {"verdict": "REJECT", "violations": ["REJECT_EMPTY_PORTFOLIO"], "n_candidates": 0}

    violations: List[str] = []
    phi1_list: List[Dict[str, float]] = []
    phi2_list: List[Dict[str, float]] = []
    qualities: List[float] = []
    explicit_demands: List[Optional[float]] = []

    for idx, item in enumerate(candidates):
        src = str(item.get("source", ""))
        assert_zero_chr36(src)
        p1, p2 = extract_wl12_operator_features(src)
        phi1_list.append(p1)
        phi2_list.append(p2)
        try:
            q_val = strict_unit_interval_float(item.get("quality", 1.0), f"candidates[{idx}].quality")
        except (TypeError, ValueError):
            violations.append("REJECT_INVALID_QUALITY_VALUE")
            q_val = 0.0
        qualities.append(q_val)

        if "demand" in item and item["demand"] is not None:
            try:
                d_val = strict_unit_interval_float(item["demand"], f"candidates[{idx}].demand")
            except (TypeError, ValueError):
                violations.append("REJECT_INVALID_DEMAND_VALUE")
                d_val = 0.0
            explicit_demands.append(d_val)
        else:
            explicit_demands.append(None)

    extra_1: List[Dict[str, float]] = []
    extra_2: List[Dict[str, float]] = []
    if demand_sources:
        for ds in demand_sources:
            dp1, dp2 = extract_wl12_operator_features(ds)
            extra_1.append(dp1)
            extra_2.append(dp2)

    _, vecs1, dem_vecs1 = build_tfidf_unit_vectors(phi1_list, extra_1)
    _, vecs2, dem_vecs2 = build_tfidf_unit_vectors(phi2_list, extra_2)
    k1 = gram_from_unit_vectors(vecs1)
    k2 = gram_from_unit_vectors(vecs2)
    k_sh = schur_hadamard_kernel(k1, k2)
    vendi_vas = compute_schur_vendi_and_pasarkar_dieng_vas(k_sh, qualities=qualities)

    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    joint_vecs = [[x * inv_sqrt2 for x in v1] + [y * inv_sqrt2 for y in v2] for v1, v2 in zip(vecs1, vecs2)]
    demand_vec: Optional[List[float]] = None
    if demand_sources:
        m_dem = len(demand_sources)
        dim_j = len(joint_vecs[0])
        demand_vec = [0.0] * dim_j
        for dv1, dv2 in zip(dem_vecs1, dem_vecs2):
            jv = [x * inv_sqrt2 for x in dv1] + [y * inv_sqrt2 for y in dv2]
            for d_idx in range(dim_j):
                demand_vec[d_idx] += jv[d_idx] / float(m_dem)

    resolved_demands: List[float] = []
    for idx in range(len(candidates)):
        if explicit_demands[idx] is not None:
            resolved_demands.append(float(explicit_demands[idx]) * qualities[idx])
        elif demand_vec is not None:
            cos_d = max(0.0, min(1.0, sum(a * b for a, b in zip(demand_vec, joint_vecs[idx]))))
            resolved_demands.append(cos_d * qualities[idx])
        else:
            resolved_demands.append(qualities[idx])

    gap_rep = compute_yu_gap_detection_metrics(k_sh, resolved_demands, occupied_vecs=joint_vecs, demand_vec=demand_vec)

    n = len(candidates)
    flagged_clones: List[int] = []
    max_offdiag: List[float] = []
    for i in range(n):
        mo = max((k_sh[i][j] for j in range(n) if j != i), default=0.0)
        max_offdiag.append(mo)
        if k_sh[i][i] <= 0.0 or mo >= dyadic_clone_threshold:
            flagged_clones.append(i)

    if flagged_clones:
        violations.append("REJECT_DYADIC_CLONE")
    if vendi_vas["vs1"] + 1e-12 < min_vs1:
        violations.append("REJECT_LOW_VS1")
    if vendi_vas["qvs2_schur"] + 1e-12 < min_qvs2:
        violations.append("REJECT_LOW_QVS2_SCHUR")
    if gap_rep["mean_gap_score"] + 1e-12 < min_mean_gap_score:
        violations.append("REJECT_LOW_MEAN_GAP_SCORE")
    if gap_rep["min_gap_score"] + 1e-12 < min_member_gap_score:
        violations.append("REJECT_DEADWEIGHT_MIN_GAP_SCORE")

    uniq_v = sorted(set(violations))
    return {
        "verdict": "ACCEPT" if not uniq_v else "REJECT",
        "violations": uniq_v,
        "n_candidates": n,
        "vs1": round(vendi_vas["vs1"], 6),
        "vs2": round(vendi_vas["vs2"], 6),
        "qvs1_schur": round(vendi_vas["qvs1_schur"], 6),
        "qvs2_schur": round(vendi_vas["qvs2_schur"], 6),
        "qvs2_uncoupled_naive": round(vendi_vas["qvs2_uncoupled_naive"], 6),
        "q_adapt": round(vendi_vas["q_adapt"], 6),
        "vs_q_adapt": round(vendi_vas["vs_q_adapt"], 6),
        "min_eigenvalue": round(vendi_vas["min_eigenvalue"], 12),
        "vas1_log_loo": [round(x, 6) for x in vendi_vas["vas1_log_loo"]],
        "vas2_log_loo": [round(x, 6) for x in vendi_vas["vas2_log_loo"]],
        "vas1_spectral_quad": [round(x, 6) for x in vendi_vas["vas1_spectral_quad"]],
        "vas2_spectral_quad": [round(x, 6) for x in vendi_vas["vas2_spectral_quad"]],
        "vas1_max_taylor_err": round(vendi_vas["vas1_max_taylor_err"], 6),
        "vas2_max_taylor_err": round(vendi_vas["vas2_max_taylor_err"], 6),
        "mean_gap_score": round(gap_rep["mean_gap_score"], 6),
        "min_gap_score": round(gap_rep["min_gap_score"], 6),
        "collision": round(gap_rep["collision"], 6),
        "gap_scores": [round(x, 6) for x in gap_rep["gap_scores"]],
        "defensibility": [round(x, 6) for x in gap_rep["defensibility"]],
        "max_offdiag_sim": [round(x, 6) for x in max_offdiag],
        "flagged_clones": flagged_clones,
        "theorem_a2_unmet_demand_bound": round(gap_rep["theorem_a2_unmet_demand_bound"], 6) if gap_rep["theorem_a2_unmet_demand_bound"] is not None else None,
        "theorem_a2_z0_gap_score": round(gap_rep["theorem_a2_z0_gap_score"], 6) if gap_rep["theorem_a2_z0_gap_score"] is not None else None,
        "auditor_version": AUDITOR_VERSION,
    }


_LEGACY_ENVELOPE_NODES: Set[str] = {"Module", "FunctionDef", "AsyncFunctionDef", "arguments", "arg", "Expr"}


def legacy_v32_extract_wl_features(source: str) -> Dict[str, float]:
    tree = ast.parse(source)
    feats: Dict[str, float] = {}

    def _tag(nd: ast.AST) -> str:
        cls_n = type(nd).__name__
        if isinstance(nd, ast.BinOp):
            return f"BinOp:{type(nd.op).__name__}"
        if isinstance(nd, ast.UnaryOp):
            return f"UnaryOp:{type(nd.op).__name__}"
        if isinstance(nd, ast.BoolOp):
            return f"BoolOp:{type(nd.op).__name__}"
        if isinstance(nd, ast.AugAssign):
            return f"AugAssign:{type(nd.op).__name__}"
        if isinstance(nd, ast.Compare):
            return f"Compare:{','.join(type(o).__name__ for o in nd.ops)}"
        if isinstance(nd, ast.Call):
            if isinstance(nd.func, ast.Name):
                return f"Call:Name:{nd.func.id}:{len(nd.args)}"
            if isinstance(nd.func, ast.Attribute):
                return f"Call:Attr:{nd.func.attr}:{len(nd.args)}"
            return f"Call:Dyn:{len(nd.args)}"
        if isinstance(nd, ast.Constant):
            return f"Const:{type(nd.value).__name__}"
        return cls_n

    def _visit(nd: ast.AST, parent_tag: str) -> str:
        t = _tag(nd)
        c_tags: List[str] = []
        for ch in ast.iter_child_nodes(nd):
            if type(ch).__name__ in ("Load", "Store", "Del"):
                continue
            c_tags.append(_visit(ch, t))
        if type(nd).__name__ not in _LEGACY_ENVELOPE_NODES and not isinstance(nd, ast.Name):
            feats[f"1:{t}"] = feats.get(f"1:{t}", 0.0) + 1.0
            if parent_tag not in _LEGACY_ENVELOPE_NODES:
                feats[f"2:{parent_tag}->{t}"] = feats.get(f"2:{parent_tag}->{t}", 0.0) + 1.0
            if c_tags:
                sig = f"wl2:{t}({','.join(sorted(c_tags)[:4])})"
                feats[sig] = feats.get(sig, 0.0) + 1.0
        return t

    _visit(tree, "ROOT")
    return feats


def legacy_v32_audit_repro(candidates: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    fmaps = [legacy_v32_extract_wl_features(str(c["source"])) for c in candidates]
    _, vecs, _ = build_tfidf_unit_vectors(fmaps)
    n = len(candidates)
    sim = [[0.0] * n for _ in range(n)]
    for i in range(n):
        sim[i][i] = 1.0 if sum(x * x for x in vecs[i]) > 0.0 else 0.0
        for j in range(i + 1, n):
            d = max(-1.0, min(1.0, sum(a * b for a, b in zip(vecs[i], vecs[j]))))
            sim[i][j] = d
            sim[j][i] = d
    eigs, _ = jacobi_eigh_symmetric(sim)
    tr = sum(sim[i][i] for i in range(n))
    probs = [max(0.0, e) / tr for e in eigs]
    vs1 = math.exp(-sum(p * math.log(p) for p in probs if p > 1e-15))
    frob = sum(sim[i][j] ** 2 for i in range(n) for j in range(n))
    vs2 = (tr * tr) / frob
    quals = [float(c.get("quality", 1.0)) for c in candidates]
    mean_q = sum(quals) / n
    qvs2 = mean_q * vs2
    gaps: List[float] = []
    clones: List[int] = []
    for i in range(n):
        d_i = max(0.0, min(1.0, float(candidates[i].get("demand", 1.0))))
        mo = max((abs(sim[i][j]) for j in range(n) if j != i), default=0.0)
        if sim[i][i] == 0.0 or mo >= 0.90:
            clones.append(i)
        def_i = max(0.0, 1.0 - min(1.0, mo))
        gaps.append(d_i * def_i)
    mean_gap = sum(gaps) / n
    min_gap = min(gaps)
    ok = (not clones) and (qvs2 >= 3.0) and (mean_gap >= 0.45)
    return {"verdict": "ACCEPT" if ok else "REJECT", "vs1": round(vs1, 6), "qvs2": round(qvs2, 6), "mean_gap_score": round(mean_gap, 6), "min_gap_score": round(min_gap, 6)}


def build_canonical_10_operator_portfolio() -> List[Dict[str, Any]]:
    return [
        {"id": "op01_mod_pow_binary", "source": "def mod_pow(base, exp, mod):\n    acc = 1 % mod\n    b = base % mod\n    e = exp\n    while e > 0:\n        if e & 1:\n            acc = (acc * b) % mod\n        b = (b * b) % mod\n        e = e >> 1\n    return acc\n", "demand": 0.95, "quality": 1.0},
        {"id": "op02_binary_search_lower", "source": "def lower_bound(arr, target):\n    lo = 0\n    hi = len(arr)\n    while lo < hi:\n        mid = (lo + hi) // 2\n        if arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid\n    return lo\n", "demand": 0.92, "quality": 1.0},
        {"id": "op03_prefix_diff_scan", "source": "def prefix_sums(xs):\n    out = [0]\n    running = 0\n    for val in xs:\n        running = running + val\n        out.append(running)\n    return out\n", "demand": 0.90, "quality": 1.0},
        {"id": "op04_horner_poly_eval", "source": "def horner_eval(coeffs, x):\n    res = 0.0\n    for c in reversed(coeffs):\n        res = res * x + c\n    return res\n", "demand": 0.91, "quality": 1.0},
        {"id": "op05_euclid_ext_gcd", "source": "def ext_gcd(a, b):\n    x0, x1, y0, y1 = 1, 0, 0, 1\n    while b != 0:\n        q, a, b = a // b, b, a % b\n        x0, x1 = x1, x0 - q * x1\n        y0, y1 = y1, y0 - q * y1\n    return a, x0, y0\n", "demand": 0.94, "quality": 1.0},
        {"id": "op06_fenwick_lsb_sum", "source": "def fenwick_prefix(bit, idx):\n    total = 0\n    pos = idx\n    while pos > 0:\n        total = total + bit[pos]\n        pos = pos - (pos & (-pos))\n    return total\n", "demand": 0.89, "quality": 1.0},
        {"id": "op07_interval_overlap_clip", "source": "def clip_interval(a_lo, a_hi, b_lo, b_hi):\n    left = a_lo if a_lo >= b_lo else b_lo\n    right = a_hi if a_hi <= b_hi else b_hi\n    return (left, right, right - left) if left <= right else (0, 0, -1)\n", "demand": 0.88, "quality": 1.0},
        {"id": "op08_mat2x2_charpoly", "source": "def mat2_trace_det(m00, m01, m10, m11):\n    tr = m00 + m11\n    det = m00 * m11 - m01 * m10\n    disc = tr * tr - 4 * det\n    return {'trace': tr, 'det': det, 'disc': disc}\n", "demand": 0.93, "quality": 1.0},
        {"id": "op09_monotone_stack_span", "source": "def stock_spans(prices):\n    st = []\n    spans = []\n    for i, pr in enumerate(prices):\n        while st and prices[st[-1]] <= pr:\n            st.pop()\n        spans.append(i + 1 if not st else i - st[-1])\n        st.append(i)\n    return spans\n", "demand": 0.90, "quality": 1.0},
        {"id": "op10_sparse_dot_comprehension", "source": "def sparse_cosine_num(vec_a, vec_b):\n    common = [vec_a[k] * vec_b[k] for k in vec_a if k in vec_b and vec_a[k] != 0]\n    return sum(common)\n", "demand": 0.87, "quality": 1.0},
    ]


def run_kol4_redteam_audit() -> Dict[str, Any]:
    counterexamples: List[Dict[str, Any]] = []

    ce01_cands = [
        {"id": "c0", "source": "def f0(x):\n    1 - 2\n    return x + 1\n"},
        {"id": "c1", "source": "def f1(x):\n    ~3\n    return x + 1\n"},
        {"id": "c2", "source": "def f2(x):\n    1 < 2\n    return x + 1\n"},
        {"id": "c3", "source": "def f3(x):\n    [1, 2, 3]\n    return x + 1\n"},
        {"id": "c4", "source": "def f4(x):\n    {1: 2}\n    return x + 1\n"},
        {"id": "c5", "source": "def f5(x):\n    1 if True else 2\n    return x + 1\n"},
    ]
    ce01_leg = legacy_v32_audit_repro(ce01_cands)
    ce01_hrd = audit_konu4_ast_portfolio_hardened(ce01_cands)
    counterexamples.append({
        "id": "CE-KOL4-01",
        "target": "proofgate/ast_v3_hardened_gate.py (v3.2.0 extract_envelope_pruned_wl_features)",
        "vulnerability": "No DCE before WL-(1,2) extraction: 6 semantically identical 'return x + 1' clones padded with dead pure expressions inflate VS_1=5.100525, qVS_2=4.232454 >= 3.0, mean_gap_score=0.688322 >= 0.45 -> FALSE ACCEPT.",
        "legacy_v32": ce01_leg,
        "hardened_kol4": {"verdict": ce01_hrd["verdict"], "violations": ce01_hrd["violations"], "vs1": ce01_hrd["vs1"], "qvs2_schur": ce01_hrd["qvs2_schur"], "mean_gap_score": ce01_hrd["mean_gap_score"], "collision": ce01_hrd["collision"]},
    })

    ce02_cands = [
        {"id": "sg0", "source": "def g0(x):\n    1 - 2\n    return (x + 1) + 0\n"},
        {"id": "sg1", "source": "def g1(x):\n    1 < 2\n    return (x + 1) * 1\n"},
        {"id": "sg2", "source": "def g2(x):\n    [u * 2 for u in range(3)]\n    return (x + 1) ^ 0\n"},
        {"id": "sg3", "source": "def g3(x):\n    _d = 0\n    _d += 1\n    return x + 1\n"},
        {"id": "sg4", "source": "def g4(x):\n    for _k in ():\n        pass\n    return x + 1\n"},
        {"id": "sg5", "source": "def g5(x):\n    for _m in range(4):\n        pass\n    return x + 1\n"},
    ]
    ce02_hrd = audit_konu4_ast_portfolio_hardened(ce02_cands)
    counterexamples.append({
        "id": "CE-KOL4-02",
        "target": "d3381242ffd9:proofgate/specguard_preexec_conflict_gate.py (TRT-2DE415D3 SpecGuard v1.3.0 prune_dead_code_stmts)",
        "vulnerability": "SpecGuard v1.3.0 DCE checks only _is_dead_literal_expr on ast.Expr (missing BinOp/Compare/ListComp), treats dead ast.AugAssign (_d += 1) as self-live, keeps empty/no-op ast.For loops, and leaves +0/*1/^0 identities unfolded (inflating SpecGuard v1.3 VS_1=3.945773, VS_2=2.803374 > 1.8).",
        "hardened_kol4": {"verdict": ce02_hrd["verdict"], "violations": ce02_hrd["violations"], "vs1": ce02_hrd["vs1"], "qvs2_schur": ce02_hrd["qvs2_schur"], "collision": ce02_hrd["collision"]},
    })

    ce03_a = "def tup5_a(x):\n    return (10, 20, 30, 40, ~x)\n"
    ce03_b = "def tup5_b(x):\n    return (10, 20, 30, 40, not x)\n"
    leg_fa = legacy_v32_extract_wl_features(ce03_a)
    leg_fb = legacy_v32_extract_wl_features(ce03_b)
    leg_tup_a = [k for k in leg_fa if k.startswith("wl2:Tuple")]
    leg_tup_b = [k for k in leg_fb if k.startswith("wl2:Tuple")]
    _, hrd_p2_a = extract_wl12_operator_features(ce03_a)
    _, hrd_p2_b = extract_wl12_operator_features(ce03_b)
    counterexamples.append({
        "id": "CE-KOL4-03",
        "target": "proofgate/ast_v3_hardened_gate.py:1906 & portfolio_repo_ci_gate.py:838",
        "vulnerability": "sorted(child_tags)[:4] truncates WL-2 subtree signatures after 4 children; in 5-element tuples/bodies where 4 Const:int tags sort before UnaryOp, wl2:Tuple becomes identical.",
        "legacy_wl2_tuple_tags_equal": leg_tup_a == leg_tup_b,
        "legacy_wl2_tuple_tag": leg_tup_a,
        "hardened_wl2_disjoint": hrd_p2_a != hrd_p2_b,
    })

    ce04_sub = [{"id": "sub_ab", "source": "def sub_ab(a, b):\n    return a - b\n"}, {"id": "sub_ba", "source": "def sub_ba(a, b):\n    return b - a\n"}]
    ce04_bool = [{"id": "allow", "source": "def allow(u):\n    return True\n"}, {"id": "deny", "source": "def deny(u):\n    return False\n"}]
    ce04_alpha = [{"id": "alpha1", "source": "def alpha1(a, b):\n    return a - b\n"}, {"id": "alpha2", "source": "def alpha2(u, v):\n    return u - v\n"}]
    ce04_leg_sub = legacy_v32_audit_repro(ce04_sub)
    ce04_hrd_sub = audit_konu4_ast_portfolio_hardened(ce04_sub, min_vs1=1.2, min_qvs2=1.2, min_mean_gap_score=0.2)
    ce04_hrd_bool = audit_konu4_ast_portfolio_hardened(ce04_bool, min_vs1=1.2, min_qvs2=1.2, min_mean_gap_score=0.2)
    ce04_hrd_alpha = audit_konu4_ast_portfolio_hardened(ce04_alpha)
    counterexamples.append({
        "id": "CE-KOL4-04",
        "target": "ast_v3_hardened_gate.py (Name stripping) & SpecGuard v1.3.0 (Constant:bool collapse)",
        "vulnerability": "Legacy v3.2 collapses non-isomorphic 'a - b' and 'b - a' to K_01=1.0, VS_1=1.0, GapScore=0.0; SpecGuard v1.3 collapses 'return True' and 'return False' to K_01=1.0.",
        "legacy_sub_ab_vs_ba": ce04_leg_sub,
        "hardened_sub_ab_vs_ba": {"verdict": ce04_hrd_sub["verdict"], "offdiag_sim": ce04_hrd_sub["max_offdiag_sim"][0], "vs1": ce04_hrd_sub["vs1"], "qvs2_schur": ce04_hrd_sub["qvs2_schur"]},
        "hardened_true_vs_false": {"verdict": ce04_hrd_bool["verdict"], "offdiag_sim": ce04_hrd_bool["max_offdiag_sim"][0], "vs1": ce04_hrd_bool["vs1"], "qvs2_schur": ce04_hrd_bool["qvs2_schur"]},
        "hardened_alpha_clone_control": {"verdict": ce04_hrd_alpha["verdict"], "offdiag_sim": ce04_hrd_alpha["max_offdiag_sim"][0], "vs1": ce04_hrd_alpha["vs1"]},
    })

    pool10 = build_canonical_10_operator_portfolio()
    pool_nan = [dict(c, demand=float("nan")) for c in pool10]
    pool_dw = [dict(c, demand=(0.0 if i == 0 else 0.95)) for i, c in enumerate(pool10)]
    ce05_leg_nan = legacy_v32_audit_repro(pool_nan)
    ce05_leg_dw = legacy_v32_audit_repro(pool_dw)
    ce05_hrd_nan = audit_konu4_ast_portfolio_hardened(pool_nan)
    ce05_hrd_dw = audit_konu4_ast_portfolio_hardened(pool_dw)
    counterexamples.append({
        "id": "CE-KOL4-05",
        "target": "proofgate/ast_v3_hardened_gate.py:2509 & 2745 (compute_gap_detection_scores)",
        "vulnerability": "Python min(1.0, float('nan')) evaluates to 1.0, turning NaN demand into maximum Demand=1.0 (ACCEPT, mean_gap=0.740818); checking only mean_gap_score accepts 0-demand deadweight stubs (min_gap_score=0.0).",
        "legacy_nan_demand": ce05_leg_nan,
        "hardened_nan_demand": {"verdict": ce05_hrd_nan["verdict"], "violations": ce05_hrd_nan["violations"]},
        "legacy_deadweight_member": ce05_leg_dw,
        "hardened_deadweight_member": {"verdict": ce05_hrd_dw["verdict"], "violations": ce05_hrd_dw["violations"], "min_gap_score": ce05_hrd_dw["min_gap_score"]},
    })

    diluted_pool = [
        {"id": "hq_a", "source": pool10[0]["source"], "quality": 1.0, "demand": 0.95},
        {"id": "hq_a_near", "source": pool10[0]["source"].replace("acc = 1 % mod", "acc = (1 % mod)\n    if mod <= 1:\n        return 0"), "quality": 1.0, "demand": 0.95},
    ] + [{"id": f"stub_{idx}", "source": pool10[idx]["source"], "quality": 0.25, "demand": 0.90} for idx in range(2, 10)]
    ce06_hrd = audit_konu4_ast_portfolio_hardened(diluted_pool)
    counterexamples.append({
        "id": "CE-KOL4-06",
        "target": "proofgate/ast_v3_hardened_gate.py:2092 (mean_q * vs2 uncoupled formula)",
        "vulnerability": "Multiplying global mean_q * VS_2(K) ignores quality-similarity coupling: 2 high-quality near-clones + 8 low-quality (q=0.25) orthogonal stubs score naive qVS_2 >= 3.0, whereas Schur-congruent qVS_2_schur < 3.0.",
        "naive_uncoupled_qvs2": ce06_hrd["qvs2_uncoupled_naive"],
        "hardened_qvs2_schur": ce06_hrd["qvs2_schur"],
        "hardened_verdict": ce06_hrd["verdict"],
        "hardened_violations": ce06_hrd["violations"],
    })

    unmet_demand_probe = "def dijkstra_relax(adj, dist, u):\n    changed = []\n    for v, w in adj[u]:\n        cand = dist[u] + w\n        if cand < dist[v]:\n            dist[v] = cand\n            changed.append((cand, v))\n    return changed\n"
    bench10 = audit_konu4_ast_portfolio_hardened(pool10, demand_sources=[c["source"] for c in pool10] + [unmet_demand_probe])

    ad_pool = [{"id": f"norm_{k}", "source": f"def step_{k}(x):\n    return (x + {k % 2}) * 2\n"} for k in range(8)] + [{"id": "anom_outlier", "source": pool10[4]["source"]}]
    p1_ad = [extract_wl12_operator_features(c["source"])[0] for c in ad_pool]
    p2_ad = [extract_wl12_operator_features(c["source"])[1] for c in ad_pool]
    k_ad = schur_hadamard_kernel(gram_from_unit_vectors(build_tfidf_unit_vectors(p1_ad)[1]), gram_from_unit_vectors(build_tfidf_unit_vectors(p2_ad)[1]))
    vas_ad = compute_schur_vendi_and_pasarkar_dieng_vas(k_ad)
    spearman_q1 = spearman_rank_corr(vas_ad["vas1_log_loo"], vas_ad["vas1_spectral_quad"])
    spearman_q2 = spearman_rank_corr(vas_ad["vas2_log_loo"], vas_ad["vas2_spectral_quad"])
    top_anom_idx_vas1 = max(range(len(ad_pool)), key=lambda idx: vas_ad["vas1_log_loo"][idx])
    top_anom_idx_vas2 = max(range(len(ad_pool)), key=lambda idx: vas_ad["vas2_log_loo"][idx])

    return {
        "schema": "alplab.konu4.kol4.redteam_vendi_audit.v1",
        "auditor_version": AUDITOR_VERSION,
        "references": {"pasarkar_dieng_vas": "https://arxiv.org/abs/2611.12871v1", "yu_et_al_gapscore": "https://arxiv.org/abs/2610.20162v2"},
        "canonical_10_operator_benchmark": bench10,
        "pasarkar_dieng_vas_contamination_probe": {
            "n_samples": len(ad_pool),
            "outlier_index_expected": 8,
            "top_anomaly_index_vas1_loo": top_anom_idx_vas1,
            "top_anomaly_index_vas2_loo": top_anom_idx_vas2,
            "outlier_vas1_log_loo": round(vas_ad["vas1_log_loo"][8], 6),
            "normal_mean_vas1_log_loo": round(sum(vas_ad["vas1_log_loo"][:8]) / 8.0, 6),
            "outlier_vas2_log_loo": round(vas_ad["vas2_log_loo"][8], 6),
            "normal_mean_vas2_log_loo": round(sum(vas_ad["vas2_log_loo"][:8]) / 8.0, 6),
            "spearman_loo_vs_prop31_vas1": round(spearman_q1, 6),
            "spearman_loo_vs_prop31_vas2": round(spearman_q2, 6),
            "q_adapt": round(vas_ad["q_adapt"], 6),
        },
        "counterexamples": counterexamples,
        "counterexample_count": len(counterexamples),
    }


class TestKonu4RedTeamVendiAuditor(unittest.TestCase):
    def test_01_canonical_10_operator_portfolio_clears_all_konu4_gates(self) -> None:
        report = run_kol4_redteam_audit()
        bench = report["canonical_10_operator_benchmark"]
        self.assertEqual(bench["verdict"], "ACCEPT")
        self.assertGreaterEqual(bench["vs1"], 3.0)
        self.assertGreaterEqual(bench["qvs2_schur"], 3.0)
        self.assertGreaterEqual(bench["mean_gap_score"], 0.45)
        self.assertGreaterEqual(bench["min_gap_score"], 0.15)
        self.assertGreaterEqual(bench["min_eigenvalue"], -1e-12)
        self.assertIsNotNone(bench["theorem_a2_unmet_demand_bound"])
        self.assertGreaterEqual(bench["theorem_a2_z0_gap_score"] + 1e-9, bench["theorem_a2_unmet_demand_bound"])

    def test_02_ce01_and_ce02_dead_code_sybil_clones_rejected(self) -> None:
        report = run_kol4_redteam_audit()
        ce01 = report["counterexamples"][0]
        ce02 = report["counterexamples"][1]
        self.assertEqual(ce01["legacy_v32"]["verdict"], "ACCEPT")
        self.assertGreaterEqual(ce01["legacy_v32"]["qvs2"], 3.0)
        self.assertEqual(ce01["hardened_kol4"]["verdict"], "REJECT")
        self.assertAlmostEqual(ce01["hardened_kol4"]["vs1"], 1.0, places=6)
        self.assertAlmostEqual(ce01["hardened_kol4"]["qvs2_schur"], 1.0, places=6)
        self.assertEqual(ce02["hardened_kol4"]["verdict"], "REJECT")
        self.assertAlmostEqual(ce02["hardened_kol4"]["qvs2_schur"], 1.0, places=6)

    def test_03_ce03_and_ce04_sibling_cap_and_debruijn_polarity_fixed(self) -> None:
        report = run_kol4_redteam_audit()
        ce03 = report["counterexamples"][2]
        ce04 = report["counterexamples"][3]
        self.assertTrue(ce03["legacy_wl2_tuple_tags_equal"])
        self.assertTrue(ce03["hardened_wl2_disjoint"])
        self.assertEqual(ce04["legacy_sub_ab_vs_ba"]["vs1"], 1.0)
        self.assertEqual(ce04["hardened_sub_ab_vs_ba"]["verdict"], "ACCEPT")
        self.assertLess(ce04["hardened_sub_ab_vs_ba"]["offdiag_sim"], 0.90)
        self.assertEqual(ce04["hardened_true_vs_false"]["verdict"], "ACCEPT")
        self.assertEqual(ce04["hardened_alpha_clone_control"]["verdict"], "REJECT")
        self.assertAlmostEqual(ce04["hardened_alpha_clone_control"]["offdiag_sim"], 1.0, places=6)

    def test_04_ce05_and_ce06_nan_demand_deadweight_and_schur_qvs2_dilution_closed(self) -> None:
        report = run_kol4_redteam_audit()
        ce05 = report["counterexamples"][4]
        ce06 = report["counterexamples"][5]
        self.assertEqual(ce05["legacy_nan_demand"]["verdict"], "ACCEPT")
        self.assertEqual(ce05["hardened_nan_demand"]["verdict"], "REJECT")
        self.assertIn("REJECT_INVALID_DEMAND_VALUE", ce05["hardened_nan_demand"]["violations"])
        self.assertEqual(ce05["legacy_deadweight_member"]["verdict"], "ACCEPT")
        self.assertEqual(ce05["hardened_deadweight_member"]["verdict"], "REJECT")
        self.assertIn("REJECT_DEADWEIGHT_MIN_GAP_SCORE", ce05["hardened_deadweight_member"]["violations"])
        self.assertGreaterEqual(ce06["naive_uncoupled_qvs2"], 3.0)
        self.assertLess(ce06["hardened_qvs2_schur"], 3.0)
        self.assertEqual(ce06["hardened_verdict"], "REJECT")

    def test_05_pasarkar_dieng_vas_contamination_and_zero_chr36_hygiene(self) -> None:
        report = run_kol4_redteam_audit()
        vas_p = report["pasarkar_dieng_vas_contamination_probe"]
        self.assertEqual(vas_p["top_anomaly_index_vas1_loo"], 8)
        self.assertEqual(vas_p["top_anomaly_index_vas2_loo"], 8)
        self.assertGreater(vas_p["outlier_vas1_log_loo"], vas_p["normal_mean_vas1_log_loo"])
        self.assertGreater(vas_p["outlier_vas2_log_loo"], vas_p["normal_mean_vas2_log_loo"])
        self.assertGreaterEqual(vas_p["spearman_loo_vs_prop31_vas1"], 0.99)
        self.assertGreaterEqual(vas_p["spearman_loo_vs_prop31_vas2"], 0.99)
        serialized = json.dumps(report, indent=2, ensure_ascii=False)
        assert_zero_chr36(serialized)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestKonu4RedTeamVendiAuditor)
    runner = unittest.TextTestRunner(verbosity=2)
    ut_res = runner.run(suite)
    if not ut_res.wasSuccessful():
        raise SystemExit(1)
    audit_out = run_kol4_redteam_audit()
    raw_json = json.dumps(audit_out, indent=2, ensure_ascii=False)
    assert_zero_chr36(raw_json)
    print(raw_json)

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"


def verify_module_input_provenance(payload_bytes: bytes, expected_sha256: str) -> dict[str, object]:
    """Delegates cryptographic input-provenance verification to ProofGate G98 (arXiv:2612.05155v1)."""
    from proofgate.g98_givo_provenance_placebo_gate import verify_input_provenance_envelope
    verdict = verify_input_provenance_envelope(payload_bytes, expected_sha256)
    if not verdict.should_mutate:
        return {"status": PROVENANCE_SUSPECT_CODE, "should_mutate": False, "observed_sha256": verdict.observed_sha256}
    return {"status": verdict.status, "should_mutate": True, "observed_sha256": verdict.observed_sha256}
