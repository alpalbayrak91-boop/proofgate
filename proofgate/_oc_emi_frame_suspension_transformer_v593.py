# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Frame-Suspension Hardened OC-EMI AST Canonicalizer (v5.9.3 / IS-AFSPORK-28EF82)
and 6,000-Trial Generator + Coroutine Property-Based Testing Engine.
Zero external dependencies; USD only (0 ASCII-36 bytes, KURAL-3).
"""
from __future__ import annotations

import ast
import asyncio
import copy
import random
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple, Union

if __package__:
    from ._oc_emi_frame_suspension_core_v593 import (
        AnyFuncDef,
        FrameLexicalPartitionV593,
        _eliminate_dead_stores_block_v593,
        _odessy_abductive_simplify_guard_v593,
        _scan_direct_scope_bindings_v593,
        _subtree_may_suspend_or_escape_v593,
        analyze_lexical_frame_partition_v593,
        infer_frame_suspension_certified_types_v593,
    )
    from ._v593_frame_suspension_gate import assert_kural3_zero_chr36_v593
    from .v591_ssa_forget_dnf_octagon_egglog import (
        DnfOctGuardSpecV591,
        DnfOctagonContextualEGraphSimplifierV591,
        PalomarOctagonDnfCertVerifierV591,
        SsaForgetCoherent2NOctagonCtxV591,
        _PURE_EGRAPH_CALL_BUILTINS_V591,
        _SAFE_BUILTINS_V591,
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
    from alplab_vendi_ast_synth._oc_emi_frame_suspension_core_v593 import (
        AnyFuncDef,
        FrameLexicalPartitionV593,
        _eliminate_dead_stores_block_v593,
        _odessy_abductive_simplify_guard_v593,
        _scan_direct_scope_bindings_v593,
        _subtree_may_suspend_or_escape_v593,
        analyze_lexical_frame_partition_v593,
        infer_frame_suspension_certified_types_v593,
    )
    from alplab_vendi_ast_synth._v593_frame_suspension_gate import assert_kural3_zero_chr36_v593
    from alplab_vendi_ast_synth.v591_ssa_forget_dnf_octagon_egglog import (
        DnfOctGuardSpecV591,
        DnfOctagonContextualEGraphSimplifierV591,
        PalomarOctagonDnfCertVerifierV591,
        SsaForgetCoherent2NOctagonCtxV591,
        _PURE_EGRAPH_CALL_BUILTINS_V591,
        _SAFE_BUILTINS_V591,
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


class FrameSuspensionHardenedOcEmiTransformerV593(ast.NodeTransformer):
    def __init__(
        self,
        use_egraph_rewrite: bool = True,
        inherited_types: Optional[Dict[str, Tuple[FrozenSet[str], FrozenSet[str], FrozenSet[str]]]] = None,
    ) -> None:
        self.var_map: Dict[str, str] = {}
        self.counter = 0
        self.int_vars: FrozenSet[str] = frozenset()
        self.bool_vars: FrozenSet[str] = frozenset()
        self.continuous_vars: FrozenSet[str] = frozenset()
        self._raw_certified_ints: FrozenSet[str] = frozenset()
        self._enclosing_raw_bound: FrozenSet[str] = frozenset()
        self._canon_shared_vars: FrozenSet[str] = frozenset()
        self._preserved_globals: FrozenSet[str] = frozenset()
        self._module_func_map: Dict[str, str] = {}
        self.ctx = SsaForgetCoherent2NOctagonCtxV591()
        self.use_egraph_rewrite = use_egraph_rewrite
        self.inherited_types = inherited_types if inherited_types is not None else {}
        self.exported_canon_types: Dict[str, Tuple[FrozenSet[str], FrozenSet[str], FrozenSet[str]]] = {}
        self.egraph_rewrites_applied = 0
        self.pruned_dead_branches = 0
        self.abductive_conjuncts_pruned = 0
        self.suspension_barriers_applied = 0
        self._func_depth = 0
        self._lambda_serial = 0

    def _canon_name(self, raw: str) -> str:
        if raw in _SAFE_BUILTINS_V591 or raw in self._preserved_globals:
            return raw
        if raw in self.var_map:
            return self.var_map[raw]
        if raw in self._module_func_map:
            return self._module_func_map[raw]
        self.var_map[raw] = f"v{self.counter}"
        self.counter += 1
        return self.var_map[raw]

    def _fire_suspension_barrier(self) -> None:
        self.suspension_barriers_applied += 1
        if self._canon_shared_vars:
            self.ctx = self.ctx.forget_vars(self._canon_shared_vars)

    def _is_certified_int_expr(self, node: ast.AST) -> bool:
        if isinstance(node, ast.Constant):
            return type(node.value) is int
        if isinstance(node, ast.Name):
            return (node.id in self.int_vars) and (node.id not in self.bool_vars) and (node.id not in self.continuous_vars)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            return self._is_certified_int_expr(node.operand)
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
            return self._is_certified_int_expr(node.left) and self._is_certified_int_expr(node.right)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("max", "min", "abs", "int", "len"):
            return all(self._is_certified_int_expr(a) for a in node.args)
        return False

    def _try_egraph_simplify_expr(self, expr_node: ast.expr) -> ast.expr:
        if not self.use_egraph_rewrite or not _is_pure_ast_expr_v591(expr_node, allow_safe_builtin_calls=True):
            return expr_node
        lifted = DnfOctagonContextualEGraphSimplifierV591.lift_py_expr_to_term(expr_node, self.int_vars)
        if lifted is None:
            return expr_node
        opt_t, cert, _ = DnfOctagonContextualEGraphSimplifierV591.optimize(lifted, ctx=self.ctx, max_epochs=4)
        assert PalomarOctagonDnfCertVerifierV591.verify_cert(self.ctx, cert) == (lifted, opt_t)
        if opt_t != lifted and opt_t.ast_cost() <= lifted.ast_cost():
            self.egraph_rewrites_applied += 1
            return DnfOctagonContextualEGraphSimplifierV591.lower_term_to_py_expr(opt_t)
        return expr_node

    def _visit_stmt_sequence(self, stmts: Sequence[ast.stmt]) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for st in stmts:
            vs = self.visit(st)
            if isinstance(vs, list):
                for item in vs:
                    out.append(item)
                    if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                        return out
            elif vs is not None:
                out.append(vs)
                if isinstance(vs, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                    return out
        return out

    def visit_Module(self, node: ast.Module) -> Any:
        top_funcs = [st for st in node.body if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef))]
        self._module_func_map = {}
        if len(top_funcs) == 1:
            self._module_func_map[top_funcs[0].name] = "fn_canon"
        elif len(top_funcs) >= 2:
            for idx, fn_st in enumerate(top_funcs[:-1]):
                self._module_func_map[fn_st.name] = f"fn_helper_{idx}"
            self._module_func_map[top_funcs[-1].name] = "fn_canon"
        node.body = [self.visit(st) for st in node.body]
        return node

    def _bind_ordered_local_names(self, fn_node: AnyFuncDef, part: FrameLexicalPartitionV593, prefix: str) -> None:
        idx_box = [0]

        def _alloc(nm: str) -> str:
            if nm in self.var_map:
                return self.var_map[nm]
            if prefix == "v":
                cname = f"v{self.counter}"
                self.counter += 1
            else:
                cname = f"{prefix}{idx_box[0]}"
                idx_box[0] += 1
            self.var_map[nm] = cname
            return cname

        for arg in list(fn_node.args.posonlyargs) + list(fn_node.args.args) + list(fn_node.args.kwonlyargs):
            arg.arg = _alloc(arg.arg)
            arg.annotation = None
        if fn_node.args.vararg is not None:
            fn_node.args.vararg.arg = _alloc(fn_node.args.vararg.arg)
            fn_node.args.vararg.annotation = None
        if fn_node.args.kwarg is not None:
            fn_node.args.kwarg.arg = _alloc(fn_node.args.kwarg.arg)
            fn_node.args.kwarg.annotation = None

        def _scan_order(nd: ast.AST) -> None:
            if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if nd.name in part.local_bound and nd.name not in part.imported_symbols and nd.name not in _SAFE_BUILTINS_V591:
                    _alloc(nd.name)
                for dec in nd.decorator_list:
                    _scan_order(dec)
                if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    for df in list(nd.args.defaults) + [x for x in nd.args.kw_defaults if x is not None]:
                        _scan_order(df)
                return
            if isinstance(nd, ast.Lambda):
                for df in list(nd.args.defaults) + [x for x in nd.args.kw_defaults if x is not None]:
                    _scan_order(df)
                return
            if isinstance(nd, ast.Name) and nd.id in part.local_bound and nd.id not in part.imported_symbols and nd.id not in _SAFE_BUILTINS_V591:
                _alloc(nd.id)
            elif isinstance(nd, ast.ExceptHandler) and nd.name and nd.name in part.local_bound:
                _alloc(nd.name)
            elif isinstance(nd, (ast.MatchAs, ast.MatchStar)) and nd.name and nd.name in part.local_bound:
                _alloc(nd.name)
            elif isinstance(nd, ast.MatchMapping) and nd.rest and nd.rest in part.local_bound:
                _alloc(nd.rest)
            for ch in ast.iter_child_nodes(nd):
                _scan_order(ch)

        for st in fn_node.body:
            _scan_order(st)

    def _visit_any_func_def(self, node: AnyFuncDef) -> Any:
        saved_state = (
            dict(self.var_map),
            self.counter,
            self.int_vars,
            self.bool_vars,
            self.continuous_vars,
            self._raw_certified_ints,
            self._enclosing_raw_bound,
            self._canon_shared_vars,
            self._preserved_globals,
            self.ctx,
        )
        part = analyze_lexical_frame_partition_v593(
            node,
            enclosing_bound=self._enclosing_raw_bound,
            module_func_names=frozenset(self._module_func_map.keys()),
        )
        if self._func_depth > 0:
            outer_fn_name = self._canon_name(node.name) if node.name not in _SAFE_BUILTINS_V591 else node.name
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            node.args.defaults = [self.visit(d) for d in node.args.defaults]
            node.args.kw_defaults = [self.visit(d) if d is not None else None for d in node.args.kw_defaults]
            raw_int, raw_bool, raw_cont = infer_frame_suspension_certified_types_v593(
                node, partition=part, enclosing_certified_ints=self._raw_certified_ints
            )
            child_map: Dict[str, str] = {}
            for k_enc, v_enc in self.var_map.items():
                if k_enc not in part.local_bound and k_enc not in part.v_global:
                    child_map[k_enc] = v_enc
            for g_nm in part.v_global | part.imported_symbols:
                child_map[g_nm] = g_nm
            self.var_map = child_map
            self._preserved_globals = self._preserved_globals | part.v_global | part.imported_symbols
            self._bind_ordered_local_names(node, part, prefix=f"lv{self._func_depth}_")
            canon_fn_name = outer_fn_name
        else:
            canon_fn_name = self._module_func_map.get(node.name, "fn_canon")
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            node.args.defaults = [self.visit(d) for d in node.args.defaults]
            node.args.kw_defaults = [self.visit(d) if d is not None else None for d in node.args.kw_defaults]
            raw_int, raw_bool, raw_cont = infer_frame_suspension_certified_types_v593(
                node, partition=part, enclosing_certified_ints=frozenset()
            )
            self.var_map = {g_nm: g_nm for g_nm in (part.v_global | part.imported_symbols)}
            self.counter = 0
            self._preserved_globals = part.v_global | part.imported_symbols
            self._bind_ordered_local_names(node, part, prefix="v")

        def _map_set(s: FrozenSet[str]) -> FrozenSet[str]:
            return frozenset(self.var_map.get(v, v) for v in s if (v in self.var_map or v in self._preserved_globals))

        if self._func_depth == 0 and canon_fn_name in self.inherited_types:
            inh_int, inh_bool, inh_cont = self.inherited_types[canon_fn_name]
            self.int_vars = (inh_int | _map_set(raw_int)) - _map_set(part.v_global | part.non_int_cell_writes | raw_cont) - inh_cont - inh_bool
            self.bool_vars = inh_bool | _map_set(raw_bool)
            self.continuous_vars = inh_cont | _map_set(raw_cont | part.v_global | part.non_int_cell_writes)
        else:
            self.int_vars = _map_set(raw_int)
            self.bool_vars = _map_set(raw_bool)
            self.continuous_vars = _map_set(raw_cont)
        if self._func_depth == 0:
            self.exported_canon_types[canon_fn_name] = (self.int_vars, self.bool_vars, self.continuous_vars)

        self._raw_certified_ints = frozenset(
            k for k in (part.local_bound | part.v_nonlocal) if self.var_map.get(k, k) in self.int_vars
        )
        self._enclosing_raw_bound = (self._enclosing_raw_bound | part.local_bound) - part.v_global
        self._canon_shared_vars = frozenset(self.var_map.get(v, v) for v in part.v_shared)
        self.ctx = SsaForgetCoherent2NOctagonCtxV591(int_vars=self.int_vars, continuous_vars=self.continuous_vars)
        self._func_depth += 1
        try:
            node.name = canon_fn_name
            node.returns = None
            body_in = list(node.body)
            if body_in and isinstance(body_in[0], ast.Expr) and isinstance(body_in[0].value, ast.Constant) and isinstance(body_in[0].value.value, str):
                body_in = body_in[1:]
            visited_body = self._visit_stmt_sequence(body_in)
            cleaned_body, _ = _eliminate_dead_stores_block_v593(
                visited_body, set(), pinned_vars=self._canon_shared_vars
            )
            node.body = cleaned_body or [ast.Pass()]
        finally:
            self._func_depth -= 1
            if self._func_depth > 0:
                (
                    self.var_map,
                    self.counter,
                    self.int_vars,
                    self.bool_vars,
                    self.continuous_vars,
                    self._raw_certified_ints,
                    self._enclosing_raw_bound,
                    self._canon_shared_vars,
                    self._preserved_globals,
                    self.ctx,
                ) = saved_state
            else:
                self._enclosing_raw_bound = frozenset()
        return node

    visit_FunctionDef = _visit_any_func_def
    visit_AsyncFunctionDef = _visit_any_func_def

    def visit_Lambda(self, node: ast.Lambda) -> Any:
        node.args.defaults = [self.visit(d) for d in node.args.defaults]
        node.args.kw_defaults = [self.visit(d) if d is not None else None for d in node.args.kw_defaults]
        saved = (dict(self.var_map), self.ctx, self.int_vars, self.continuous_vars)
        lam_id = self._lambda_serial
        self._lambda_serial += 1
        lam_map = dict(self.var_map)
        lam_tainted: Set[str] = set()
        all_l_args = list(node.args.posonlyargs) + list(node.args.args) + list(node.args.kwonlyargs)
        for idx, a in enumerate(all_l_args):
            cname = f"lam{lam_id}_{idx}"
            lam_map[a.arg] = cname
            a.arg = cname
            lam_tainted.add(cname)
        if node.args.vararg is not None:
            cname_v = f"lam{lam_id}_va"
            lam_map[node.args.vararg.arg] = cname_v
            node.args.vararg.arg = cname_v
            lam_tainted.add(cname_v)
        if node.args.kwarg is not None:
            cname_k = f"lam{lam_id}_kw"
            lam_map[node.args.kwarg.arg] = cname_k
            node.args.kwarg.arg = cname_k
            lam_tainted.add(cname_k)
        self.var_map = lam_map
        self.int_vars = self.int_vars - frozenset(lam_tainted)
        self.continuous_vars = self.continuous_vars | frozenset(lam_tainted)
        self.ctx = SsaForgetCoherent2NOctagonCtxV591(int_vars=self.int_vars, continuous_vars=self.continuous_vars)
        try:
            node.body = self.visit(node.body)
        finally:
            self.var_map, self.ctx, self.int_vars, self.continuous_vars = saved
        return node

    def visit_Global(self, node: ast.Global) -> Any:
        return node

    def visit_Nonlocal(self, node: ast.Nonlocal) -> Any:
        node.names = [self.var_map.get(nm, nm) for nm in node.names]
        return node

    def visit_Yield(self, node: ast.Yield) -> Any:
        if node.value is not None:
            w_y = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.value]))
            node.value = self._try_egraph_simplify_expr(self.visit(node.value))
            if w_y:
                self.ctx = self.ctx.forget_vars(w_y)
        self._fire_suspension_barrier()
        return node

    def visit_YieldFrom(self, node: ast.YieldFrom) -> Any:
        w_yf = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.value]))
        node.value = self._try_egraph_simplify_expr(self.visit(node.value))
        if w_yf:
            self.ctx = self.ctx.forget_vars(w_yf)
        self._fire_suspension_barrier()
        return node

    def visit_Await(self, node: ast.Await) -> Any:
        w_aw = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.value]))
        node.value = self._try_egraph_simplify_expr(self.visit(node.value))
        if w_aw:
            self.ctx = self.ctx.forget_vars(w_aw)
        self._fire_suspension_barrier()
        return node

    def visit_Call(self, node: ast.Call) -> Any:
        node.func = self.visit(node.func)
        node.args = [self.visit(a) for a in node.args]
        for kw in node.keywords:
            kw.value = self.visit(kw.value)
        is_pure_builtin = (
            isinstance(node.func, ast.Name)
            and node.func.id in _PURE_EGRAPH_CALL_BUILTINS_V591
            and not node.keywords
            and not any(isinstance(a, ast.Starred) for a in node.args)
        )
        if not is_pure_builtin and self._canon_shared_vars:
            self.ctx = self.ctx.forget_vars(self._canon_shared_vars)
        return self._try_egraph_simplify_expr(node)

    def visit_NamedExpr(self, node: ast.NamedExpr) -> Any:
        node.value = self._try_egraph_simplify_expr(self.visit(node.value))
        node.target = self.visit(node.target)
        if isinstance(node.target, ast.Name):
            self.ctx = self.ctx.forget_vars(frozenset({node.target.id}))
        return node

    def visit_AnnAssign(self, node: ast.AnnAssign) -> Any:
        return None if node.value is None else self.visit(ast.Assign(targets=[node.target], value=node.value))

    def visit_Expr(self, node: ast.Expr) -> Any:
        if isinstance(node.value, ast.NamedExpr):
            return self.visit(ast.Assign(targets=[copy.deepcopy(node.value.target)], value=node.value.value))
        node.value = self.visit(node.value)
        return node

    def visit_Return(self, node: ast.Return) -> Any:
        if node.value is not None:
            w_ret = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.value]))
            node.value = self._try_egraph_simplify_expr(self.visit(node.value))
            if w_ret:
                self.ctx = self.ctx.forget_vars(w_ret)
        return node

    def visit_Assign(self, node: ast.Assign) -> Any:
        pre_val_ctx = self.ctx
        raw_susp = _subtree_may_suspend_or_escape_v593([node.value])
        w_val = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.value]))
        val = self._try_egraph_simplify_expr(self.visit(node.value))
        if w_val or raw_susp:
            extra = w_val | (self._canon_shared_vars if raw_susp else frozenset())
            pre_val_ctx = pre_val_ctx.forget_vars(extra)
            self.ctx = self.ctx.forget_vars(w_val) if w_val else self.ctx
        node.targets = [self.visit(t) for t in node.targets]
        node.value = val
        node._dse_safe_v591 = (not w_val) and (not raw_susp) and _is_total_dse_safe_expr_v591(val, pre_val_ctx)
        if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            tgt = node.targets[0].id
            aff = _extract_affine_int_expr_v591(val) if self._is_certified_int_expr(val) else None
            self.ctx = self.ctx.assign_affine_expr(tgt, aff)
        else:
            self.ctx = self.ctx.forget_vars(_collect_written_vars_v591(node.targets))
        return node

    def visit_AugAssign(self, node: ast.AugAssign) -> Any:
        node.target = self.visit(node.target)
        node.value = self._try_egraph_simplify_expr(self.visit(node.value))
        if isinstance(node.target, ast.Name):
            tgt = node.target.id
            if isinstance(node.op, (ast.Add, ast.Sub)) and isinstance(node.value, ast.Constant) and type(node.value.value) is int and tgt in self.int_vars:
                delta = int(node.value.value) if isinstance(node.op, ast.Add) else -int(node.value.value)
                self.ctx = self.ctx.apply_invertible_shift(tgt, delta)
            else:
                self.ctx = self.ctx.forget_vars(frozenset({tgt}))
        return node

    def _visit_for_common(self, node: Union[ast.For, ast.AsyncFor], is_async_loop: bool) -> Any:
        loop_susp = is_async_loop or _subtree_may_suspend_or_escape_v593([node.iter] + list(node.body) + list(node.orelse))
        canon_mutated = frozenset(
            self.var_map.get(v, v) for v in _collect_written_vars_v591([node.target, node.iter] + list(node.body) + list(node.orelse))
        ) | (self._canon_shared_vars if loop_susp else frozenset())
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        if is_async_loop:
            self._fire_suspension_barrier()
        self.ctx = self.ctx.forget_vars(canon_mutated)
        saved_loop_ctx = self.ctx
        node.body = self._visit_stmt_sequence(node.body) or [ast.Pass()]
        self.ctx = saved_loop_ctx
        node.orelse = self._visit_stmt_sequence(node.orelse)
        self.ctx = saved_loop_ctx.forget_vars(canon_mutated)
        return node

    def visit_For(self, node: ast.For) -> Any:
        return self._visit_for_common(node, is_async_loop=False)

    def visit_AsyncFor(self, node: ast.AsyncFor) -> Any:
        return self._visit_for_common(node, is_async_loop=True)

    def visit_While(self, node: ast.While) -> Any:
        loop_susp = _subtree_may_suspend_or_escape_v593([node.test] + list(node.body) + list(node.orelse))
        canon_mutated = frozenset(
            self.var_map.get(v, v) for v in _collect_written_vars_v591([node.test] + list(node.body) + list(node.orelse))
        ) | (self._canon_shared_vars if loop_susp else frozenset())
        self.ctx = self.ctx.forget_vars(canon_mutated)
        node.test = self.visit(node.test)
        self.ctx = self.ctx.forget_vars(canon_mutated)
        saved_loop_ctx = self.ctx
        node.body = self._visit_stmt_sequence(node.body) or [ast.Pass()]
        self.ctx = saved_loop_ctx
        node.orelse = self._visit_stmt_sequence(node.orelse)
        self.ctx = saved_loop_ctx.forget_vars(canon_mutated)
        return node

    def visit_If(self, node: ast.If) -> Any:
        test_susp = _subtree_may_suspend_or_escape_v593([node.test])
        body_susp = _subtree_may_suspend_or_escape_v593(node.body)
        else_susp = _subtree_may_suspend_or_escape_v593(node.orelse)
        canon_test_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.test])) | (
            self._canon_shared_vars if test_susp else frozenset()
        )
        canon_body_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591(node.body)) | (
            self._canon_shared_vars if body_susp else frozenset()
        )
        canon_else_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591(node.orelse)) | (
            self._canon_shared_vars if else_susp else frozenset()
        )
        pre_test_ctx = self.ctx
        node.test = self.visit(node.test)
        if canon_test_w:
            self.ctx = pre_test_ctx.forget_vars(canon_test_w)
        if not canon_test_w and is_octagon_unsat_py_test_v591(node.test, int_vars=self.int_vars, continuous_vars=self.continuous_vars, ctx=self.ctx):
            self.pruned_dead_branches += 1
            out_else = self._visit_stmt_sequence(node.orelse)
            return out_else if out_else else None
        if not canon_test_w and is_octagon_valid_py_test_v591(node.test, int_vars=self.int_vars, continuous_vars=self.continuous_vars, ctx=self.ctx):
            self.pruned_dead_branches += 1
            out_then = self._visit_stmt_sequence(node.body)
            return out_then if out_then else None
        if not canon_test_w:
            simp_test, n_abd = _odessy_abductive_simplify_guard_v593(node.test, self.int_vars, self.continuous_vars, self.ctx)
            if n_abd > 0:
                node.test = simp_test
                self.abductive_conjuncts_pruned += n_abd

        entry_ctx = self.ctx
        dnf = None if canon_test_w else parse_py_test_to_disjuncts_v591(node.test)
        ctx_then, ctx_else = (
            PalomarOctagonDnfCertVerifierV591.branch_contexts_for_dnf(entry_ctx, DnfOctGuardSpecV591.from_dnf_list(dnf))
            if dnf is not None else (entry_ctx, entry_ctx)
        )
        self.ctx = ctx_then if not ctx_then.is_unsat() else entry_ctx
        body_out = self._visit_stmt_sequence(node.body)
        body_exit_ctx = self.ctx
        then_exits = _block_unconditionally_exits_v591(body_out)

        self.ctx = ctx_else if not ctx_else.is_unsat() else entry_ctx
        else_out = self._visit_stmt_sequence(node.orelse)
        else_exit_ctx = self.ctx
        else_exits = _block_unconditionally_exits_v591(else_out)

        if then_exits and not else_exits:
            self.ctx = else_exit_ctx if node.orelse else (ctx_else if not ctx_else.is_unsat() else entry_ctx)
        elif else_exits and node.orelse and not then_exits:
            self.ctx = body_exit_ctx if not body_exit_ctx.is_unsat() else entry_ctx.forget_vars(canon_body_w | canon_test_w)
        elif not then_exits and not else_exits:
            fallthrough_else_ctx = else_exit_ctx if node.orelse else (ctx_else if not ctx_else.is_unsat() else entry_ctx)
            self.ctx = SsaForgetCoherent2NOctagonCtxV591.join_contexts(
                (body_exit_ctx, fallthrough_else_ctx),
                fallback=entry_ctx.forget_vars(canon_body_w | canon_else_w | canon_test_w),
            )
        else:
            self.ctx = entry_ctx.forget_vars(canon_body_w | canon_else_w | canon_test_w)
        node.body = body_out or [ast.Pass()]
        node.orelse = else_out
        return node

    def visit_Delete(self, node: ast.Delete) -> Any:
        w_del = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591(node.targets))
        node.targets = [self.visit(t) for t in node.targets]
        if w_del:
            self.ctx = self.ctx.forget_vars(w_del)
        return node

    def _visit_with_common(self, node: Union[ast.With, ast.AsyncWith], is_async_with: bool) -> Any:
        body_susp = is_async_with or _subtree_may_suspend_or_escape_v593(node.body)
        canon_body_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591(node.body)) | (
            self._canon_shared_vars if body_susp else frozenset()
        )
        for item in node.items:
            w_ctx_e = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([item.context_expr]))
            item.context_expr = self.visit(item.context_expr)
            if w_ctx_e:
                self.ctx = self.ctx.forget_vars(w_ctx_e)
            if is_async_with:
                self._fire_suspension_barrier()
            elif self._canon_shared_vars:
                self.ctx = self.ctx.forget_vars(self._canon_shared_vars)
            if item.optional_vars is not None:
                w_opt = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([item.optional_vars]))
                item.optional_vars = self.visit(item.optional_vars)
                self.ctx = self.ctx.forget_vars(w_opt | frozenset(_collect_written_vars_v591([item.optional_vars])))
        pre_body_ctx = self.ctx
        body_out = self._visit_stmt_sequence(node.body)
        post_body_ctx = self.ctx
        node.body = body_out or [ast.Pass()]
        if is_async_with:
            self._fire_suspension_barrier()
            post_body_ctx = post_body_ctx.forget_vars(self._canon_shared_vars)
        elif self._canon_shared_vars:
            post_body_ctx = post_body_ctx.forget_vars(self._canon_shared_vars)
        if _block_unconditionally_exits_v591(node.body):
            self.ctx = pre_body_ctx.forget_vars(canon_body_w)
        else:
            self.ctx = post_body_ctx if not post_body_ctx.is_unsat() else pre_body_ctx.forget_vars(canon_body_w)
        return node

    def visit_With(self, node: ast.With) -> Any:
        return self._visit_with_common(node, is_async_with=False)

    def visit_AsyncWith(self, node: ast.AsyncWith) -> Any:
        return self._visit_with_common(node, is_async_with=True)

    def visit_Try(self, node: ast.Try) -> Any:
        entry_ctx = self.ctx
        body_susp = _subtree_may_suspend_or_escape_v593(node.body)
        all_susp = _subtree_may_suspend_or_escape_v593(list(node.body) + list(node.handlers) + list(node.orelse) + list(node.finalbody))
        canon_body_only_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591(node.body)) | (
            self._canon_shared_vars if body_susp else frozenset()
        )
        canon_all_try_w = frozenset(
            self.var_map.get(v, v)
            for v in _collect_written_vars_v591(list(node.body) + list(node.handlers) + list(node.orelse) + list(node.finalbody))
        ) | (self._canon_shared_vars if all_susp else frozenset())
        handler_base_ctx = entry_ctx.forget_vars(canon_body_only_w)
        self.ctx = entry_ctx
        body_out = self._visit_stmt_sequence(node.body)
        post_try_body_ctx = self.ctx
        node.body = body_out or [ast.Pass()]

        surviving_ctxs: List[SsaForgetCoherent2NOctagonCtxV591] = []
        for h in node.handlers:
            self.ctx = handler_base_ctx
            if h.type is not None:
                h.type = self.visit(h.type)
            if h.name is not None:
                h.name = self._canon_name(h.name)
                self.ctx = handler_base_ctx.forget_vars(frozenset({h.name}))
            h_body = self._visit_stmt_sequence(h.body)
            h_exit_ctx = self.ctx
            h.body = h_body or [ast.Pass()]
            if not _block_unconditionally_exits_v591(h.body):
                surviving_ctxs.append(h_exit_ctx)

        self.ctx = post_try_body_ctx
        orelse_out = self._visit_stmt_sequence(node.orelse)
        normal_exit_ctx = self.ctx
        node.orelse = orelse_out
        normal_exits = _block_unconditionally_exits_v591(node.body) or _block_unconditionally_exits_v591(node.orelse)
        if not normal_exits:
            surviving_ctxs.append(normal_exit_ctx)

        joined_try_ctx = SsaForgetCoherent2NOctagonCtxV591.join_contexts(
            surviving_ctxs,
            fallback=entry_ctx.forget_vars(canon_all_try_w),
        )
        if node.finalbody:
            final_susp = _subtree_may_suspend_or_escape_v593(node.finalbody)
            canon_final_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591(node.finalbody)) | (
                self._canon_shared_vars if final_susp else frozenset()
            )
            self.ctx = entry_ctx.forget_vars(canon_all_try_w)
            final_out = self._visit_stmt_sequence(node.finalbody)
            final_exit_ctx = self.ctx
            node.finalbody = final_out or [ast.Pass()]
            if canon_final_w:
                self.ctx = joined_try_ctx.forget_vars(canon_final_w) if final_susp else (
                    final_exit_ctx if not final_exit_ctx.is_unsat() else joined_try_ctx.forget_vars(canon_final_w)
                )
            else:
                self.ctx = joined_try_ctx
        else:
            self.ctx = joined_try_ctx
        return node

    if hasattr(ast, "TryStar"):
        visit_TryStar = visit_Try

    def visit_MatchAs(self, node: ast.MatchAs) -> Any:
        if node.pattern is not None:
            node.pattern = self.visit(node.pattern)
        if node.name is not None:
            node.name = self._canon_name(node.name)
        return node

    def visit_MatchStar(self, node: ast.MatchStar) -> Any:
        if node.name is not None:
            node.name = self._canon_name(node.name)
        return node

    def visit_MatchMapping(self, node: ast.MatchMapping) -> Any:
        node.keys = [self.visit(k) for k in node.keys]
        node.patterns = [self.visit(p) for p in node.patterns]
        if node.rest is not None:
            node.rest = self._canon_name(node.rest)
        return node

    def visit_Match(self, node: ast.Match) -> Any:
        subj_susp = _subtree_may_suspend_or_escape_v593([node.subject])
        w_subj = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.subject])) | (
            self._canon_shared_vars if subj_susp else frozenset()
        )
        pre_subj_ctx = self.ctx
        node.subject = self.visit(node.subject)
        if w_subj:
            self.ctx = pre_subj_ctx.forget_vars(w_subj)
        entry_ctx = self.ctx
        cases_susp = any(
            _subtree_may_suspend_or_escape_v593(([c.guard] if c.guard is not None else []) + list(c.body))
            for c in node.cases
        )
        all_cases_w = frozenset(
            self.var_map.get(v, v)
            for c in node.cases
            for v in _collect_written_vars_v591([c.pattern] + ([c.guard] if c.guard is not None else []) + list(c.body))
        ) | (self._canon_shared_vars if cases_susp else frozenset())
        surviving_case_ctxs: List[SsaForgetCoherent2NOctagonCtxV591] = []
        has_irrefutable = False
        for mc in node.cases:
            raw_pat_w = _collect_written_vars_v591([mc.pattern])
            mc.pattern = self.visit(mc.pattern)
            canon_pat_w = frozenset(self.var_map.get(v, v) for v in raw_pat_w) | _collect_written_vars_v591([mc.pattern])
            case_ctx = entry_ctx.forget_vars(canon_pat_w)
            if mc.guard is not None:
                grd_susp = _subtree_may_suspend_or_escape_v593([mc.guard])
                w_grd = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([mc.guard])) | (
                    self._canon_shared_vars if grd_susp else frozenset()
                )
                self.ctx = case_ctx
                mc.guard = self.visit(mc.guard)
                if w_grd:
                    case_ctx = case_ctx.forget_vars(w_grd)
                else:
                    g_dnf = parse_py_test_to_disjuncts_v591(mc.guard)
                    if g_dnf is not None:
                        narrowed_t, _ = PalomarOctagonDnfCertVerifierV591.branch_contexts_for_dnf(
                            case_ctx, DnfOctGuardSpecV591.from_dnf_list(g_dnf)
                        )
                        if not narrowed_t.is_unsat():
                            case_ctx = narrowed_t
            elif _is_irrefutable_match_case_v591(mc):
                has_irrefutable = True
            self.ctx = case_ctx
            mc_body = self._visit_stmt_sequence(mc.body)
            mc_exit_ctx = self.ctx
            mc.body = mc_body or [ast.Pass()]
            if not _block_unconditionally_exits_v591(mc.body):
                surviving_case_ctxs.append(mc_exit_ctx)
        if not has_irrefutable:
            surviving_case_ctxs.append(entry_ctx)
        self.ctx = SsaForgetCoherent2NOctagonCtxV591.join_contexts(
            surviving_case_ctxs,
            fallback=entry_ctx.forget_vars(all_cases_w),
        )
        return node

    def visit_IfExp(self, node: ast.IfExp) -> Any:
        test_susp = _subtree_may_suspend_or_escape_v593([node.test])
        branch_susp = _subtree_may_suspend_or_escape_v593([node.body, node.orelse])
        canon_test_w = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.test])) | (
            self._canon_shared_vars if test_susp else frozenset()
        )
        pre_test_ctx = self.ctx
        node.test = self.visit(node.test)
        if canon_test_w:
            self.ctx = pre_test_ctx.forget_vars(canon_test_w)
        if not canon_test_w and is_octagon_unsat_py_test_v591(node.test, int_vars=self.int_vars, continuous_vars=self.continuous_vars, ctx=self.ctx):
            self.pruned_dead_branches += 1
            return self._try_egraph_simplify_expr(self.visit(node.orelse))
        if not canon_test_w and is_octagon_valid_py_test_v591(node.test, int_vars=self.int_vars, continuous_vars=self.continuous_vars, ctx=self.ctx):
            self.pruned_dead_branches += 1
            return self._try_egraph_simplify_expr(self.visit(node.body))
        saved_ctx = self.ctx
        dnf = None if canon_test_w else parse_py_test_to_disjuncts_v591(node.test)
        ctx_t, ctx_e = (
            PalomarOctagonDnfCertVerifierV591.branch_contexts_for_dnf(saved_ctx, DnfOctGuardSpecV591.from_dnf_list(dnf))
            if dnf is not None else (saved_ctx, saved_ctx)
        )
        self.ctx = ctx_t if not ctx_t.is_unsat() else saved_ctx
        node.body = self._try_egraph_simplify_expr(self.visit(node.body))
        self.ctx = ctx_e if not ctx_e.is_unsat() else saved_ctx
        node.orelse = self._try_egraph_simplify_expr(self.visit(node.orelse))
        w_branches = frozenset(self.var_map.get(v, v) for v in _collect_written_vars_v591([node.body, node.orelse])) | (
            self._canon_shared_vars if branch_susp else frozenset()
        )
        extra_f = canon_test_w | w_branches
        self.ctx = saved_ctx.forget_vars(extra_f) if extra_f else saved_ctx
        return self._try_egraph_simplify_expr(node)

    def _visit_comp_scoped(self, node: Any) -> Any:
        saved_ctx = self.ctx
        is_lazy_genexp = isinstance(node, ast.GeneratorExp)
        comp_susp = _subtree_may_suspend_or_escape_v593([node]) or any(gen.is_async for gen in node.generators)
        walrus_w = frozenset(
            self.var_map.get(sub.target.id, sub.target.id)
            for sub in ast.walk(node)
            if isinstance(sub, ast.NamedExpr) and isinstance(sub.target, ast.Name)
        )
        lazy_base_ctx = (
            SsaForgetCoherent2NOctagonCtxV591(int_vars=self.int_vars, continuous_vars=self.continuous_vars)
            if is_lazy_genexp else saved_ctx
        )
        comp_targets: Set[str] = set()
        for idx_g, gen in enumerate(node.generators):
            if idx_g == 0:
                self.ctx = saved_ctx
                gen.iter = self.visit(gen.iter)
                if gen.is_async:
                    self._fire_suspension_barrier()
                    saved_ctx = self.ctx
            else:
                self.ctx = lazy_base_ctx.forget_vars(frozenset(comp_targets) | walrus_w | (self._canon_shared_vars if comp_susp else frozenset()))
                gen.iter = self.visit(gen.iter)
            raw_gt = [s.id for s in ast.walk(gen.target) if isinstance(s, ast.Name) and isinstance(s.ctx, ast.Store)]
            gen.target = self.visit(gen.target)
            for v in raw_gt:
                comp_targets.add(self.var_map.get(v, v))
            for s in ast.walk(gen.target):
                if isinstance(s, ast.Name) and isinstance(s.ctx, ast.Store):
                    comp_targets.add(s.id)
            self.ctx = lazy_base_ctx.forget_vars(frozenset(comp_targets) | walrus_w | (self._canon_shared_vars if comp_susp else frozenset()))
            gen.ifs = [self.visit(if_e) for if_e in gen.ifs]
        self.ctx = lazy_base_ctx.forget_vars(frozenset(comp_targets) | walrus_w | (self._canon_shared_vars if comp_susp else frozenset()))
        if hasattr(node, "elt"):
            node.elt = self.visit(node.elt)
        else:
            node.key = self.visit(node.key)
            node.value = self.visit(node.value)
        post_forget = walrus_w | ((self._canon_shared_vars if comp_susp else frozenset()) if not is_lazy_genexp else frozenset())
        self.ctx = saved_ctx.forget_vars(post_forget) if post_forget else saved_ctx
        return node

    visit_ListComp = _visit_comp_scoped
    visit_SetComp = _visit_comp_scoped
    visit_GeneratorExp = _visit_comp_scoped
    visit_DictComp = _visit_comp_scoped

    def visit_BinOp(self, node: ast.BinOp) -> Any:
        left = self.visit(node.left)
        right = self.visit(node.right)
        if isinstance(node.op, (ast.Add, ast.Sub)) and isinstance(right, ast.Constant) and type(right.value) is int and right.value == 0 and self._is_certified_int_expr(left):
            return left
        if isinstance(node.op, ast.Add) and isinstance(left, ast.Constant) and type(left.value) is int and left.value == 0 and self._is_certified_int_expr(right):
            return right
        if isinstance(node.op, ast.Mult) and isinstance(right, ast.Constant) and type(right.value) is int and right.value == 1 and self._is_certified_int_expr(left):
            return left
        if isinstance(node.op, ast.Mult) and isinstance(left, ast.Constant) and type(left.value) is int and left.value == 1 and self._is_certified_int_expr(right):
            return right
        node.left, node.right = left, right
        return self._try_egraph_simplify_expr(node)

    def visit_Name(self, node: ast.Name) -> Any:
        node.id = self._canon_name(node.id)
        return node


class FrameSuspensionOcEmiSynthesizerV593:
    @classmethod
    def canonicalize_with_diagnostics(cls, source: str, use_egraph_rewrite: bool = True) -> Tuple[ast.AST, Dict[str, Any]]:
        assert_kural3_zero_chr36_v593(source)
        tr1 = FrameSuspensionHardenedOcEmiTransformerV593(use_egraph_rewrite=use_egraph_rewrite)
        pass1 = tr1.visit(ast.parse(source))
        ast.fix_missing_locations(pass1)
        unparsed1 = ast.unparse(pass1)
        tr2 = FrameSuspensionHardenedOcEmiTransformerV593(
            use_egraph_rewrite=use_egraph_rewrite,
            inherited_types=tr1.exported_canon_types,
        )
        pass2 = tr2.visit(ast.parse(unparsed1))
        ast.fix_missing_locations(pass2)
        diag = {
            "pass1_suspension_barriers": tr1.suspension_barriers_applied,
            "pass1_pruned_dead_branches": tr1.pruned_dead_branches,
            "pass1_egraph_rewrites": tr1.egraph_rewrites_applied,
            "pass1_abductive_conjuncts_pruned": tr1.abductive_conjuncts_pruned,
            "pass2_idempotent_ast": ast.unparse(pass2) == unparsed1,
        }
        return pass2, diag

    @classmethod
    def canonicalize_python_ast(cls, source: str, use_egraph_rewrite: bool = True) -> ast.AST:
        tree, _ = cls.canonicalize_with_diagnostics(source, use_egraph_rewrite=use_egraph_rewrite)
        return tree
