# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Core Lexical Closure-Cell Partitioner, Mine (2006) Closed-Octagon Frame-Suspension
Invalidation Barrier (ast.Yield, ast.YieldFrom, ast.Await, ast.AsyncFor, ast.AsyncWith),
ODeSSy Abductive Partial Post-Suspension Guard Simplifier, Closure-Pinned DSE, and
6,000-Trial Generator/Coroutine PBT Engine for IS-AFSPORK-28EF82 (v5.9.3).
Zero external dependencies; USD only (0 ASCII-36 bytes, KURAL-3).
"""
from __future__ import annotations

import ast
import asyncio
import copy
from dataclasses import dataclass
import random
import re
from typing import Any, Callable, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple, Union

if __package__:
    from ._v593_frame_suspension_gate import assert_kural3_zero_chr36_v593
    from .v591_ssa_forget_dnf_octagon_egglog import (
        DnfOctGuardSpecV591,
        DnfOctagonContextualEGraphSimplifierV591,
        PalomarOctagonDnfCertVerifierV591,
        SsaForgetCoherent2NOctagonCtxV591,
        _BOOL_TYPE_NAMES_V591,
        _CONTINUOUS_TYPE_NAMES_V591,
        _PURE_EGRAPH_CALL_BUILTINS_V591,
        _SAFE_BUILTINS_V591,
        _STRICT_INT_TYPE_NAMES_V591,
        _block_unconditionally_exits_v591,
        _collect_written_vars_v591,
        _extract_affine_int_expr_v591,
        _is_irrefutable_match_case_v591,
        _is_pure_ast_expr_v591,
        _is_total_dse_safe_expr_v591,
        is_octagon_unsat_py_test_v591,
        is_octagon_valid_py_test_v591,
        parse_py_test_to_disjuncts_v591,
    )
else:
    from alplab_vendi_ast_synth._v593_frame_suspension_gate import assert_kural3_zero_chr36_v593
    from alplab_vendi_ast_synth.v591_ssa_forget_dnf_octagon_egglog import (
        DnfOctGuardSpecV591,
        DnfOctagonContextualEGraphSimplifierV591,
        PalomarOctagonDnfCertVerifierV591,
        SsaForgetCoherent2NOctagonCtxV591,
        _BOOL_TYPE_NAMES_V591,
        _CONTINUOUS_TYPE_NAMES_V591,
        _PURE_EGRAPH_CALL_BUILTINS_V591,
        _SAFE_BUILTINS_V591,
        _STRICT_INT_TYPE_NAMES_V591,
        _block_unconditionally_exits_v591,
        _collect_written_vars_v591,
        _extract_affine_int_expr_v591,
        _is_irrefutable_match_case_v591,
        _is_pure_ast_expr_v591,
        _is_total_dse_safe_expr_v591,
        is_octagon_unsat_py_test_v591,
        is_octagon_valid_py_test_v591,
        parse_py_test_to_disjuncts_v591,
    )

AnyFuncDef = Union[ast.FunctionDef, ast.AsyncFunctionDef]


@dataclass(frozen=True)
class FrameLexicalPartitionV593:
    params: Tuple[str, ...]
    local_bound: FrozenSet[str]
    explicit_global: FrozenSet[str]
    implicit_global: FrozenSet[str]
    explicit_nonlocal: FrozenSet[str]
    free_enclosing: FrozenSet[str]
    cell_captured: FrozenSet[str]
    non_int_cell_writes: FrozenSet[str]
    imported_symbols: FrozenSet[str]

    @property
    def v_global(self) -> FrozenSet[str]:
        return self.explicit_global | self.implicit_global

    @property
    def v_nonlocal(self) -> FrozenSet[str]:
        return self.explicit_nonlocal | self.free_enclosing

    @property
    def v_shared(self) -> FrozenSet[str]:
        return self.v_global | self.v_nonlocal | self.cell_captured

    @property
    def v_private(self) -> FrozenSet[str]:
        return self.local_bound - self.v_shared


def _iter_same_frame_nodes_v593(roots: Sequence[ast.AST]) -> List[ast.AST]:
    out: List[ast.AST] = []
    stack: List[ast.AST] = list(reversed(roots))
    while stack:
        nd = stack.pop()
        out.append(nd)
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            hdr_nodes: List[ast.AST] = list(nd.decorator_list) + list(nd.args.defaults) + [
                d for d in nd.args.kw_defaults if d is not None
            ]
            stack.extend(reversed(hdr_nodes))
            continue
        if isinstance(nd, ast.Lambda):
            hdr_lam: List[ast.AST] = list(nd.args.defaults) + [d for d in nd.args.kw_defaults if d is not None]
            stack.extend(reversed(hdr_lam))
            continue
        if isinstance(nd, ast.ClassDef):
            hdr_cls: List[ast.AST] = list(nd.decorator_list) + list(nd.bases) + [kw.value for kw in nd.keywords]
            stack.extend(reversed(hdr_cls))
            continue
        stack.extend(reversed(list(ast.iter_child_nodes(nd))))
    return out


def _subtree_may_suspend_or_escape_v593(roots: Sequence[ast.AST]) -> bool:
    for nd in _iter_same_frame_nodes_v593(roots):
        if isinstance(nd, (ast.Yield, ast.YieldFrom, ast.Await, ast.AsyncFor, ast.AsyncWith)):
            return True
        if isinstance(nd, ast.Call):
            if not (
                isinstance(nd.func, ast.Name)
                and nd.func.id in _PURE_EGRAPH_CALL_BUILTINS_V591
                and not nd.keywords
                and not any(isinstance(a, ast.Starred) for a in nd.args)
            ):
                return True
    return False


def _expr_is_syntactic_int_literal_or_arith_v593(nd: ast.AST, known_ints: FrozenSet[str]) -> bool:
    if isinstance(nd, ast.Constant):
        return type(nd.value) is int
    if isinstance(nd, ast.Name):
        return nd.id in known_ints
    if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, (ast.UAdd, ast.USub)):
        return _expr_is_syntactic_int_literal_or_arith_v593(nd.operand, known_ints)
    if isinstance(nd, ast.BinOp) and isinstance(nd.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
        return _expr_is_syntactic_int_literal_or_arith_v593(nd.left, known_ints) and _expr_is_syntactic_int_literal_or_arith_v593(nd.right, known_ints)
    if isinstance(nd, ast.IfExp):
        return _expr_is_syntactic_int_literal_or_arith_v593(nd.body, known_ints) and _expr_is_syntactic_int_literal_or_arith_v593(nd.orelse, known_ints)
    if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
        if nd.func.id in ("int", "len"):
            return True
        if nd.func.id in ("max", "min", "abs") and not nd.keywords and len(nd.args) >= 1:
            return all(_expr_is_syntactic_int_literal_or_arith_v593(a, known_ints) for a in nd.args)
    return False


def _scan_direct_scope_bindings_v593(
    scope_node: Union[AnyFuncDef, ast.Lambda],
) -> Tuple[Tuple[str, ...], Set[str], Set[str], Set[str], Set[str], Set[str], List[Union[AnyFuncDef, ast.Lambda]]]:
    arg_objs = list(scope_node.args.posonlyargs) + list(scope_node.args.args) + list(scope_node.args.kwonlyargs)
    params_list = [a.arg for a in arg_objs]
    if scope_node.args.vararg is not None:
        params_list.append(scope_node.args.vararg.arg)
    if scope_node.args.kwarg is not None:
        params_list.append(scope_node.args.kwarg.arg)

    if isinstance(scope_node, ast.Lambda):
        body_roots: List[ast.AST] = [scope_node.body]
    else:
        body_roots = list(scope_node.body)

    explicit_global: Set[str] = set()
    explicit_nonlocal: Set[str] = set()
    local_stores: Set[str] = set()
    direct_loads: Set[str] = set()
    imported_syms: Set[str] = set()
    nested_scopes: List[Union[AnyFuncDef, ast.Lambda]] = []

    def _walk(nd: ast.AST, comp_bound: FrozenSet[str]) -> None:
        if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
            local_stores.add(nd.name)
            for dec in nd.decorator_list:
                _walk(dec, comp_bound)
            for df in list(nd.args.defaults) + [d for d in nd.args.kw_defaults if d is not None]:
                _walk(df, comp_bound)
            nested_scopes.append(nd)
            return
        if isinstance(nd, ast.Lambda):
            for df in list(nd.args.defaults) + [d for d in nd.args.kw_defaults if d is not None]:
                _walk(df, comp_bound)
            nested_scopes.append(nd)
            return
        if isinstance(nd, ast.ClassDef):
            local_stores.add(nd.name)
            for dec in nd.decorator_list:
                _walk(dec, comp_bound)
            for bs in nd.bases:
                _walk(bs, comp_bound)
            for kw in nd.keywords:
                _walk(kw.value, comp_bound)
            return
        if isinstance(nd, ast.Global):
            explicit_global.update(nd.names)
            return
        if isinstance(nd, ast.Nonlocal):
            explicit_nonlocal.update(nd.names)
            return
        if isinstance(nd, (ast.Import, ast.ImportFrom)):
            for al in nd.names:
                sym = al.asname if al.asname else al.name.split(".")[0]
                local_stores.add(sym)
                imported_syms.add(sym)
            return
        if isinstance(nd, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            cur_cb = set(comp_bound)
            for idx_g, gen in enumerate(nd.generators):
                _walk(gen.iter, frozenset(cur_cb) if idx_g > 0 else comp_bound)
                for sub_t in ast.walk(gen.target):
                    if isinstance(sub_t, ast.Name) and isinstance(sub_t.ctx, ast.Store):
                        cur_cb.add(sub_t.id)
                for if_e in gen.ifs:
                    _walk(if_e, frozenset(cur_cb))
            if hasattr(nd, "elt"):
                _walk(nd.elt, frozenset(cur_cb))
            else:
                _walk(nd.key, frozenset(cur_cb))
                _walk(nd.value, frozenset(cur_cb))
            return
        if isinstance(nd, ast.NamedExpr) and isinstance(nd.target, ast.Name):
            _walk(nd.value, comp_bound)
            local_stores.add(nd.target.id)
            return
        if isinstance(nd, ast.Name):
            if isinstance(nd.ctx, (ast.Store, ast.Del)):
                if nd.id not in comp_bound:
                    local_stores.add(nd.id)
            elif isinstance(nd.ctx, ast.Load):
                if nd.id not in comp_bound:
                    direct_loads.add(nd.id)
            return
        if isinstance(nd, ast.ExceptHandler) and nd.name:
            local_stores.add(nd.name)
        elif isinstance(nd, (ast.MatchAs, ast.MatchStar)) and nd.name:
            local_stores.add(nd.name)
        elif isinstance(nd, ast.MatchMapping) and nd.rest:
            local_stores.add(nd.rest)
        for ch in ast.iter_child_nodes(nd):
            _walk(ch, comp_bound)

    for r in body_roots:
        _walk(r, frozenset())

    return tuple(params_list), explicit_global, explicit_nonlocal, local_stores, direct_loads, imported_syms, nested_scopes


def _collect_nested_free_and_nonint_writes_v593(
    scope_node: Union[AnyFuncDef, ast.Lambda],
    outer_int_candidates: FrozenSet[str],
) -> Tuple[Set[str], Set[str]]:
    params, exp_glob, exp_nonloc, loc_stores, dir_loads, _, child_scopes = _scan_direct_scope_bindings_v593(scope_node)
    loc_bound = (set(params) | loc_stores) - exp_glob - exp_nonloc
    free_refs: Set[str] = set(exp_nonloc) | (dir_loads - loc_bound - exp_glob - set(_SAFE_BUILTINS_V591))
    non_int_writes: Set[str] = set()

    if not isinstance(scope_node, ast.Lambda):
        inner_int_params: Set[str] = set()
        all_args = list(scope_node.args.posonlyargs) + list(scope_node.args.args) + list(scope_node.args.kwonlyargs)
        for a in all_args:
            if a.annotation is not None:
                toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", ast.unparse(a.annotation)))
                if (toks & _STRICT_INT_TYPE_NAMES_V591) and not (toks & (_BOOL_TYPE_NAMES_V591 | _CONTINUOUS_TYPE_NAMES_V591)):
                    inner_int_params.add(a.arg)
        known_ints = (outer_int_candidates - exp_glob) | frozenset(inner_int_params)
        for nd in _iter_same_frame_nodes_v593(scope_node.body):
            if isinstance(nd, ast.Assign):
                for tgt in nd.targets:
                    if isinstance(tgt, ast.Name) and tgt.id in exp_nonlocal_or_free(tgt.id, exp_nonloc):
                        if not _expr_is_syntactic_int_literal_or_arith_v593(nd.value, known_ints):
                            non_int_writes.add(tgt.id)
                    else:
                        for sub in ast.walk(tgt):
                            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store) and sub.id in exp_nonloc:
                                non_int_writes.add(sub.id)
            elif isinstance(nd, ast.AugAssign) and isinstance(nd.target, ast.Name) and nd.target.id in exp_nonloc:
                if not (
                    isinstance(nd.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod))
                    and _expr_is_syntactic_int_literal_or_arith_v593(nd.value, known_ints)
                ):
                    non_int_writes.add(nd.target.id)
            elif isinstance(nd, ast.AnnAssign) and isinstance(nd.target, ast.Name) and nd.target.id in exp_nonloc:
                if nd.value is None or not _expr_is_syntactic_int_literal_or_arith_v593(nd.value, known_ints):
                    non_int_writes.add(nd.target.id)
            elif isinstance(nd, ast.NamedExpr) and isinstance(nd.target, ast.Name) and nd.target.id in exp_nonloc:
                if not _expr_is_syntactic_int_literal_or_arith_v593(nd.value, known_ints):
                    non_int_writes.add(nd.target.id)
            elif isinstance(nd, (ast.For, ast.AsyncFor)):
                for sub in ast.walk(nd.target):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store) and sub.id in exp_nonloc:
                        is_rng = isinstance(nd, ast.For) and isinstance(nd.iter, ast.Call) and isinstance(nd.iter.func, ast.Name) and nd.iter.func.id == "range"
                        if not is_rng or not isinstance(nd.target, ast.Name):
                            non_int_writes.add(sub.id)
            elif isinstance(nd, ast.withitem) and nd.optional_vars is not None:
                for sub in ast.walk(nd.optional_vars):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store) and sub.id in exp_nonloc:
                        non_int_writes.add(sub.id)
            elif isinstance(nd, ast.Delete):
                for sub in ast.walk(nd):
                    if isinstance(sub, ast.Name) and sub.id in exp_nonloc:
                        non_int_writes.add(sub.id)

    for ch_sc in child_scopes:
        ch_free, ch_ni = _collect_nested_free_and_nonint_writes_v593(ch_sc, outer_int_candidates - loc_bound)
        free_refs.update(ch_free - loc_bound - exp_glob)
        non_int_writes.update(ch_ni - loc_bound - exp_glob)

    return free_refs, non_int_writes


def exp_nonlocal_or_free(var_nm: str, exp_nonloc: Set[str]) -> Set[str]:
    return exp_nonloc


def analyze_lexical_frame_partition_v593(
    fn_node: AnyFuncDef,
    enclosing_bound: FrozenSet[str] = frozenset(),
    module_func_names: FrozenSet[str] = frozenset(),
) -> FrameLexicalPartitionV593:
    params, exp_glob, exp_nonloc, loc_stores, dir_loads, imp_syms, child_scopes = _scan_direct_scope_bindings_v593(fn_node)
    loc_bound = frozenset((set(params) | loc_stores) - exp_glob - exp_nonloc)
    unbound_loads = dir_loads - set(loc_bound) - exp_glob - exp_nonloc - set(_SAFE_BUILTINS_V591) - set(module_func_names)
    free_enc = frozenset(unbound_loads & set(enclosing_bound))
    imp_glob = frozenset(unbound_loads - set(enclosing_bound))

    nested_free_union: Set[str] = set()
    nested_non_int_writes: Set[str] = set()
    for ch_sc in child_scopes:
        cf, cni = _collect_nested_free_and_nonint_writes_v593(ch_sc, loc_bound)
        nested_free_union.update(cf)
        nested_non_int_writes.update(cni)

    imp_glob_nested = frozenset((nested_free_union - set(loc_bound) - set(enclosing_bound) - exp_glob - exp_nonloc - set(_SAFE_BUILTINS_V591) - set(module_func_names)))
    free_enc_nested = frozenset(nested_free_union & (set(enclosing_bound) - set(loc_bound)))
    cells = frozenset(loc_bound & nested_free_union)
    bad_cells = frozenset(cells & nested_non_int_writes)
    return FrameLexicalPartitionV593(
        params=params,
        local_bound=loc_bound,
        explicit_global=frozenset(exp_glob),
        implicit_global=imp_glob | imp_glob_nested,
        explicit_nonlocal=frozenset(exp_nonloc),
        free_enclosing=free_enc | free_enc_nested,
        cell_captured=cells,
        non_int_cell_writes=bad_cells,
        imported_symbols=frozenset(imp_syms),
    )


def infer_frame_suspension_certified_types_v593(
    fn_node: AnyFuncDef,
    partition: Optional[FrameLexicalPartitionV593] = None,
    enclosing_certified_ints: FrozenSet[str] = frozenset(),
) -> Tuple[FrozenSet[str], FrozenSet[str], FrozenSet[str]]:
    part = partition if partition is not None else analyze_lexical_frame_partition_v593(fn_node)
    continuous: Set[str] = set(part.v_global) | set(part.non_int_cell_writes) | set(part.imported_symbols)
    for nv in part.v_nonlocal:
        if nv not in enclosing_certified_ints:
            continuous.add(nv)
    bool_vars: Set[str] = set()
    explicit_int: Set[str] = set()

    all_arg_nodes = list(fn_node.args.posonlyargs) + list(fn_node.args.args) + list(fn_node.args.kwonlyargs)
    defaults_pad = [None] * (len(fn_node.args.posonlyargs) + len(fn_node.args.args) - len(fn_node.args.defaults)) + list(
        fn_node.args.defaults
    )
    kw_map = {a.arg: d for a, d in zip(fn_node.args.kwonlyargs, fn_node.args.kw_defaults)}
    pos_len = len(fn_node.args.posonlyargs) + len(fn_node.args.args)
    for idx, arg in enumerate(all_arg_nodes):
        nm = arg.arg
        if arg.annotation is not None:
            ann_tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", ast.unparse(arg.annotation)))
            if ann_tokens & _BOOL_TYPE_NAMES_V591:
                bool_vars.add(nm)
                continuous.add(nm)
            elif ann_tokens & _CONTINUOUS_TYPE_NAMES_V591:
                continuous.add(nm)
            elif ann_tokens & _STRICT_INT_TYPE_NAMES_V591:
                explicit_int.add(nm)
            else:
                continuous.add(nm)
        else:
            d_node = defaults_pad[idx] if idx < pos_len else kw_map.get(nm)
            if isinstance(d_node, ast.Constant) and type(d_node.value) is int:
                explicit_int.add(nm)
            elif isinstance(d_node, ast.Constant) and type(d_node.value) is bool:
                bool_vars.add(nm)
                continuous.add(nm)
            else:
                continuous.add(nm)
    if fn_node.args.vararg is not None:
        continuous.add(fn_node.args.vararg.arg)
    if fn_node.args.kwarg is not None:
        continuous.add(fn_node.args.kwarg.arg)

    tainted_non_int: Set[str] = set(continuous) | set(bool_vars)
    assign_rhs_by_var: Dict[str, List[ast.AST]] = {}
    range_int_targets: Set[str] = set()

    def _bind_rhs_pair(tgt_nd: ast.AST, val_nd: ast.AST) -> None:
        if isinstance(tgt_nd, ast.Name):
            assign_rhs_by_var.setdefault(tgt_nd.id, []).append(val_nd)
        elif isinstance(tgt_nd, (ast.Tuple, ast.List)):
            if (
                isinstance(val_nd, (ast.Tuple, ast.List))
                and len(tgt_nd.elts) == len(val_nd.elts)
                and not any(isinstance(x, ast.Starred) for x in tgt_nd.elts)
                and not any(isinstance(x, ast.Starred) for x in val_nd.elts)
            ):
                for te, ve in zip(tgt_nd.elts, val_nd.elts):
                    _bind_rhs_pair(te, ve)
            else:
                for sub in ast.walk(tgt_nd):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                        tainted_non_int.add(sub.id)

    for nd in _iter_same_frame_nodes_v593(fn_node.body):
        if isinstance(nd, ast.Assign):
            for t_el in nd.targets:
                _bind_rhs_pair(t_el, nd.value)
        elif isinstance(nd, ast.AugAssign) and isinstance(nd.target, ast.Name):
            tgt = nd.target.id
            if isinstance(nd.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
                assign_rhs_by_var.setdefault(tgt, []).append(
                    ast.BinOp(left=ast.Name(id=tgt, ctx=ast.Load()), op=nd.op, right=nd.value)
                )
            else:
                tainted_non_int.add(tgt)
        elif isinstance(nd, ast.NamedExpr) and isinstance(nd.target, ast.Name):
            assign_rhs_by_var.setdefault(nd.target.id, []).append(nd.value)
        elif isinstance(nd, ast.AnnAssign) and isinstance(nd.target, ast.Name):
            tgt = nd.target.id
            if nd.annotation is not None:
                ann_toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", ast.unparse(nd.annotation)))
                if ann_toks & _BOOL_TYPE_NAMES_V591:
                    bool_vars.add(tgt)
                    tainted_non_int.add(tgt)
                elif ann_toks & _CONTINUOUS_TYPE_NAMES_V591:
                    tainted_non_int.add(tgt)
                elif not (ann_toks & _STRICT_INT_TYPE_NAMES_V591):
                    tainted_non_int.add(tgt)
            if nd.value is not None:
                assign_rhs_by_var.setdefault(tgt, []).append(nd.value)
        elif isinstance(nd, ast.For):
            if isinstance(nd.target, ast.Name) and isinstance(nd.iter, ast.Call) and isinstance(nd.iter.func, ast.Name) and nd.iter.func.id == "range":
                range_int_targets.add(nd.target.id)
            else:
                for sub_f in ast.walk(nd.target):
                    if isinstance(sub_f, ast.Name) and isinstance(sub_f.ctx, ast.Store):
                        tainted_non_int.add(sub_f.id)
        elif isinstance(nd, ast.AsyncFor):
            for sub_af in ast.walk(nd.target):
                if isinstance(sub_af, ast.Name) and isinstance(sub_af.ctx, ast.Store):
                    tainted_non_int.add(sub_af.id)
        elif isinstance(nd, ast.comprehension):
            is_rng = (not nd.is_async) and isinstance(nd.iter, ast.Call) and isinstance(nd.iter.func, ast.Name) and nd.iter.func.id == "range"
            if isinstance(nd.target, ast.Name) and is_rng:
                range_int_targets.add(nd.target.id)
            else:
                for sub_t in ast.walk(nd.target):
                    if isinstance(sub_t, ast.Name) and isinstance(sub_t.ctx, ast.Store):
                        tainted_non_int.add(sub_t.id)
        elif isinstance(nd, ast.withitem) and nd.optional_vars is not None:
            for sub_w in ast.walk(nd.optional_vars):
                if isinstance(sub_w, ast.Name) and isinstance(sub_w.ctx, ast.Store):
                    tainted_non_int.add(sub_w.id)
        elif isinstance(nd, ast.ExceptHandler) and nd.name:
            tainted_non_int.add(nd.name)
        elif isinstance(nd, (ast.MatchAs, ast.MatchStar)) and nd.name:
            tainted_non_int.add(nd.name)
        elif isinstance(nd, ast.MatchMapping) and nd.rest:
            tainted_non_int.add(nd.rest)

    enc_surviving = {nv for nv in (part.v_nonlocal & set(enclosing_certified_ints)) if nv not in tainted_non_int}
    cand_int: Set[str] = (set(explicit_int) | set(assign_rhs_by_var.keys()) | set(range_int_targets) | enc_surviving) - tainted_non_int

    def _expr_strict_int_under(e_nd: ast.AST, active_ints: Set[str]) -> bool:
        if isinstance(e_nd, ast.Constant):
            return type(e_nd.value) is int
        if isinstance(e_nd, ast.Name):
            return (e_nd.id in active_ints) and (e_nd.id not in tainted_non_int)
        if isinstance(e_nd, ast.NamedExpr) and isinstance(e_nd.target, ast.Name):
            return (e_nd.target.id in active_ints) and _expr_strict_int_under(e_nd.value, active_ints)
        if isinstance(e_nd, ast.UnaryOp) and isinstance(e_nd.op, (ast.UAdd, ast.USub)):
            return _expr_strict_int_under(e_nd.operand, active_ints)
        if isinstance(e_nd, ast.BinOp) and isinstance(e_nd.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
            return _expr_strict_int_under(e_nd.left, active_ints) and _expr_strict_int_under(e_nd.right, active_ints)
        if isinstance(e_nd, ast.IfExp):
            return _expr_strict_int_under(e_nd.body, active_ints) and _expr_strict_int_under(e_nd.orelse, active_ints)
        if isinstance(e_nd, ast.Call) and isinstance(e_nd.func, ast.Name):
            if e_nd.func.id in ("int", "len"):
                return True
            if e_nd.func.id in ("max", "min", "abs") and not e_nd.keywords and len(e_nd.args) >= 1:
                return all(_expr_strict_int_under(a, active_ints) for a in e_nd.args)
        return False

    changed = True
    while changed:
        changed = False
        for tgt in list(cand_int):
            if tgt in tainted_non_int:
                cand_int.discard(tgt)
                changed = True
                continue
            rhs_list = assign_rhs_by_var.get(tgt, [])
            if rhs_list and not all(_expr_strict_int_under(rv, cand_int) for rv in rhs_list):
                cand_int.discard(tgt)
                tainted_non_int.add(tgt)
                changed = True

    return frozenset(cand_int - tainted_non_int - bool_vars), frozenset(bool_vars), frozenset(tainted_non_int)


def _odessy_abductive_simplify_guard_v593(
    test_node: ast.expr,
    int_vars: FrozenSet[str],
    continuous_vars: FrozenSet[str],
    ctx: SsaForgetCoherent2NOctagonCtxV591,
) -> Tuple[ast.expr, int]:
    if not _is_pure_ast_expr_v591(test_node, allow_safe_builtin_calls=False):
        return test_node, 0
    if isinstance(test_node, ast.BoolOp) and isinstance(test_node.op, ast.And):
        kept: List[ast.expr] = []
        pruned = 0
        for sub in test_node.values:
            sub_s, p_sub = _odessy_abductive_simplify_guard_v593(sub, int_vars, continuous_vars, ctx)
            pruned += p_sub
            if is_octagon_valid_py_test_v591(sub_s, int_vars=int_vars, continuous_vars=continuous_vars, ctx=ctx):
                pruned += 1
                continue
            kept.append(sub_s)
        if not kept:
            return ast.Constant(value=True), pruned
        if len(kept) == 1:
            return kept[0], pruned
        test_node.values = kept
        return test_node, pruned
    if isinstance(test_node, ast.BoolOp) and isinstance(test_node.op, ast.Or):
        kept_or: List[ast.expr] = []
        pruned_or = 0
        for sub in test_node.values:
            sub_s, p_sub = _odessy_abductive_simplify_guard_v593(sub, int_vars, continuous_vars, ctx)
            pruned_or += p_sub
            if is_octagon_unsat_py_test_v591(sub_s, int_vars=int_vars, continuous_vars=continuous_vars, ctx=ctx):
                pruned_or += 1
                continue
            kept_or.append(sub_s)
        if not kept_or:
            return ast.Constant(value=False), pruned_or
        if len(kept_or) == 1:
            return kept_or[0], pruned_or
        test_node.values = kept_or
        return test_node, pruned_or
    return test_node, 0


def _eliminate_dead_stores_block_v593(
    stmts: List[ast.stmt],
    live_after: Set[str],
    pinned_vars: FrozenSet[str] = frozenset(),
) -> Tuple[List[ast.stmt], Set[str]]:
    live = set(live_after) | set(pinned_vars)
    kept_rev: List[ast.stmt] = []
    for st in reversed(stmts):
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            tgt = st.targets[0].id
            dse_ok = (tgt not in pinned_vars) and (
                bool(getattr(st, "_dse_safe_v591", False)) or _is_total_dse_safe_expr_v591(st.value, None)
            )
            if tgt not in live and dse_ok:
                continue
            live.discard(tgt)
            if _subtree_may_suspend_or_escape_v593([st.value]):
                live |= set(pinned_vars)
            for sub in _iter_same_frame_nodes_v593([st.value]):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    live.add(sub.id)
                elif isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                    cf, _ = _collect_nested_free_and_nonint_writes_v593(sub, frozenset())
                    live |= cf
            kept_rev.append(st)
        elif isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name):
            if _subtree_may_suspend_or_escape_v593([st.value]):
                live |= set(pinned_vars)
            live.add(st.target.id)
            for sub in _iter_same_frame_nodes_v593([st.value]):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    live.add(sub.id)
            kept_rev.append(st)
        elif isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if st.name not in live and st.name not in pinned_vars and not st.decorator_list:
                continue
            live.discard(st.name)
            cf_fn, _ = _collect_nested_free_and_nonint_writes_v593(st, frozenset())
            live |= cf_fn
            for dec in st.decorator_list + list(st.args.defaults) + [d for d in st.args.kw_defaults if d is not None]:
                if _subtree_may_suspend_or_escape_v593([dec]):
                    live |= set(pinned_vars)
                for sub in _iter_same_frame_nodes_v593([dec]):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        live.add(sub.id)
            kept_rev.append(st)
        elif isinstance(st, ast.If):
            body_clean, live_b = _eliminate_dead_stores_block_v593(st.body, set(live), pinned_vars=pinned_vars)
            else_clean, live_e = _eliminate_dead_stores_block_v593(st.orelse, set(live), pinned_vars=pinned_vars)
            st.body = body_clean or [ast.Pass()]
            st.orelse = else_clean
            live = live_b | live_e
            if _subtree_may_suspend_or_escape_v593([st.test]):
                live |= set(pinned_vars)
            for sub in _iter_same_frame_nodes_v593([st.test]):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    live.add(sub.id)
            kept_rev.append(st)
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
            loop_live = set(live) | (set(pinned_vars) if isinstance(st, ast.AsyncFor) else set())
            for _ in range(8):
                _, body_in = _eliminate_dead_stores_block_v593(st.body, set(loop_live), pinned_vars=pinned_vars)
                hdr_nodes = [st.iter] if isinstance(st, (ast.For, ast.AsyncFor)) else [st.test]
                hdr_loads = {
                    sub.id for hn in hdr_nodes for sub in _iter_same_frame_nodes_v593([hn])
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)
                }
                nxt_live = loop_live | body_in | hdr_loads
                if nxt_live == loop_live:
                    break
                loop_live = nxt_live
            body_clean, body_in = _eliminate_dead_stores_block_v593(st.body, set(loop_live), pinned_vars=pinned_vars)
            else_clean, else_in = _eliminate_dead_stores_block_v593(st.orelse, set(live), pinned_vars=pinned_vars)
            st.body = body_clean or [ast.Pass()]
            st.orelse = else_clean
            if isinstance(st, (ast.For, ast.AsyncFor)):
                for sub in ast.walk(st.target):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store) and sub.id not in pinned_vars:
                        body_in.discard(sub.id)
                if isinstance(st, ast.AsyncFor) or _subtree_may_suspend_or_escape_v593([st.iter]):
                    body_in |= set(pinned_vars)
                for sub in _iter_same_frame_nodes_v593([st.iter]):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        body_in.add(sub.id)
            else:
                if _subtree_may_suspend_or_escape_v593([st.test]):
                    body_in |= set(pinned_vars)
                for sub in _iter_same_frame_nodes_v593([st.test]):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                        body_in.add(sub.id)
            live = live | body_in | else_in
            kept_rev.append(st)
        elif isinstance(st, ast.Pass):
            continue
        else:
            if isinstance(st, (ast.Return, ast.Raise)) or _subtree_may_suspend_or_escape_v593([st]):
                live |= set(pinned_vars)
            for sub in _iter_same_frame_nodes_v593([st]):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    live.add(sub.id)
                elif isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                    cf_s, _ = _collect_nested_free_and_nonint_writes_v593(sub, frozenset())
                    live |= cf_s
            kept_rev.append(st)
    return list(reversed(kept_rev)), live
