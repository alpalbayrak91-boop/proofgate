# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Flow- and scope-sensitive PEP 654 ast.TryStar (except*) ContextVar isolation gate (PG-OCEMI-TRYSTAR-CTX-01 v2.3.0).

Closes v1 defects (D1a..D4), v2.0 runtime gaps (D5..D7), BLG-3CF73DA7 bypasses (D8..D12),
v2.2 deep CPython 3.11+ soundness & TaskGroup precision gaps (SG-1..SG-11),
and v2.3 EYLEM-737 runtime bypasses (SG-12..SG-17):
  - D1a..D4: Bare `copy_context()` no-op, late `copy_context().run(...)`, qualified/subscript/alias receivers,
             uncalled inner `def`/`lambda` isolation, and `try ... finally: reset(tok)` restoration.
  - D5..D7:  Early-exit `finally`, shared `c = copy_context()` across clauses, `del tok`, base reassignment, `match`/`case`.
  - D8a/D8b: Fail-closed `finally:` prefix whitelist (`assert False`, `[][0]`, attribute/name errors before `reset`).
  - D9:      `import ... as tok` / `from ... import ... as tok` token or receiver shadowing inside `try:`.
  - D10a/b:  Bound method aliases (`setter = ROLE.set; setter('admin')`) and `getattr(ROLE, 'set')('admin')`.
  - D12a/b:  Container subscript (`box[0] = OTHER`) and attribute (`h.var = OTHER`) target mutations inside `try:`.
  - SG-1/2:  Nested-block `if True: def f(): nonlocal tok` and pre-`try` closure `nonlocal`/`global` clobber calls.
  - SG-3/4:  In-place container mutators (`box.pop()`, `box.clear()`) and `setattr(h, 'var', ...)` / `delattr(...)`.
  - SG-5/6:  Expression-position bound methods (`(s := ROLE.set)('admin')`, ternary/list) and `c.run(setter, ...)` callbacks.
  - SG-7:    Unbound descriptor calls (`ContextVar.set(ROLE, 'admin')`) and `operator.methodcaller('set', ...)(ROLE)`.
  - SG-8:    Static container & attribute element aliasing (`box = [ROLE]`, `d = {'k': ROLE}`, `h.var = ROLE`).
  - SG-9/10: Python 3.11+ `asyncio.TaskGroup.create_task` / `loop.call_soon(..., context=...)` & external `shared_ctx.run(...)`.
  - SG-11:   Multi-clause ambient-to-named relay & sub-block `rebound_ctx` propagation inside `with`/`async with`/`if`.
  - SG-12:   PEP 572 walrus receivers & expression-level alias bindings (`(alias := ROLE).set(...)`, `(alias := ROLE); alias.set(...)`).
  - SG-13:   Arbitrary-depth inline & nested static container subscripts (`{'k': [ROLE]}['k'][0].set(...)`, `{'g': ROLE.get}['g']()`).
  - SG-14:   `functools.partial` bound/unbound/helper higher-order callables (`partial(ROLE.set, 'admin')()`, `p = partial(...)`).
  - SG-15:   PEP 572 walrus shared context snapshots (`(c := copy_context()).run(w)` leaking into `c.run(r)`).
  - SG-16:   Generator `yield`/`yield from` suspension inside `try ... finally: reset(tok)` unless closed via `contextlib.closing`.
  - SG-17:   `TryStar.finalbody` handler-to-finally leaks and nested `TryStar` unhandled subgroup re-raise propagation.
"""
from __future__ import annotations

import ast
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

TRYSTAR_V2_VERSION: str = "2.2.0"
TRYSTAR_V23_VERSION: str = "2.3.0"
_NAMED_CTX_SEP: str = "::"
_MAX_CONTAINER_ALIAS_DEPTH: int = 6

_CONTAINER_MUTATOR_METHODS: Set[str] = {
    "append",
    "clear",
    "extend",
    "insert",
    "pop",
    "popitem",
    "remove",
    "reverse",
    "setdefault",
    "sort",
    "update",
    "__delattr__",
    "__delitem__",
    "__iadd__",
    "__imul__",
    "__setattr__",
    "__setitem__",
}

_TASK_SPAWN_NAMES: Set[str] = {"create_task", "Task"}
_LOOP_CALLBACK_NAMES: Dict[str, int] = {
    "call_soon": 0,
    "call_soon_threadsafe": 0,
    "call_later": 1,
    "call_at": 1,
}


def _is_contextvar_class_expr(
    expr: ast.AST,
    ctxvar_cls_aliases: Optional[Set[str]] = None,
    ctxvars_mod_aliases: Optional[Set[str]] = None,
) -> bool:
    cls_names = ctxvar_cls_aliases or {"ContextVar"}
    mod_names = ctxvars_mod_aliases or {"contextvars"}
    if isinstance(expr, ast.Name) and expr.id in cls_names:
        return True
    if (
        isinstance(expr, ast.Attribute)
        and expr.attr == "ContextVar"
        and isinstance(expr.value, ast.Name)
        and expr.value.id in mod_names
    ):
        return True
    return False


def _is_functools_partial_expr(
    expr: ast.AST,
    partial_fn_aliases: Optional[Set[str]] = None,
    functools_mod_aliases: Optional[Set[str]] = None,
) -> bool:
    fn_names = partial_fn_aliases or {"partial", "partialmethod"}
    mod_names = functools_mod_aliases or {"functools"}
    if isinstance(expr, ast.Name) and expr.id in fn_names:
        return True
    if (
        isinstance(expr, ast.Attribute)
        and expr.attr in ("partial", "partialmethod")
        and isinstance(expr.value, ast.Name)
        and expr.value.id in mod_names
    ):
        return True
    return False


def _is_closing_cm_expr(
    expr: ast.AST, shadowed_closing: Optional[Set[str]] = None
) -> Optional[ast.Call]:
    """Return wrapped generator `Call` if `expr` is unshadowed `closing(gen(...))` or `aclosing(gen(...))`."""
    if not isinstance(expr, ast.Call) or len(expr.args) != 1 or expr.keywords:
        return None
    fn = expr.func
    shadowed = shadowed_closing or set()
    is_closing = (
        isinstance(fn, ast.Name) and fn.id in ("closing", "aclosing") and fn.id not in shadowed
    ) or (
        isinstance(fn, ast.Attribute)
        and fn.attr in ("closing", "aclosing")
        and isinstance(fn.value, ast.Name)
        and fn.value.id == "contextlib"
    )
    if is_closing and isinstance(expr.args[0], ast.Call):
        return expr.args[0]
    return None


def _unwrap_inline_ast_targets(expr: ast.AST, _depth: int = 0) -> Tuple[List[ast.AST], Set[str]]:
    """Unwrap inline PEP 572 NamedExpr, IfExp, and List/Tuple/Dict constant subscripts to leaf AST nodes."""
    if _depth > _MAX_CONTAINER_ALIAS_DEPTH:
        return [expr], set()
    if hasattr(ast, "NamedExpr") and isinstance(expr, ast.NamedExpr):
        leaves, deps = _unwrap_inline_ast_targets(expr.value, _depth + 1)
        if isinstance(expr.target, ast.Name):
            deps = set(deps) | {expr.target.id}
        return leaves, deps
    if isinstance(expr, ast.IfExp):
        b_leaves, b_deps = _unwrap_inline_ast_targets(expr.body, _depth + 1)
        o_leaves, o_deps = _unwrap_inline_ast_targets(expr.orelse, _depth + 1)
        return b_leaves + o_leaves, b_deps | o_deps
    if isinstance(expr, ast.Subscript):
        base_leaves, deps = _unwrap_inline_ast_targets(expr.value, _depth + 1)
        sl = expr.slice
        out_leaves: List[ast.AST] = []
        for iv in base_leaves:
            if isinstance(iv, (ast.List, ast.Tuple)):
                elts = iv.elts
                if isinstance(sl, ast.Constant) and isinstance(sl.value, int):
                    idx = int(sl.value)
                    if -len(elts) <= idx < len(elts):
                        sub_l, sub_d = _unwrap_inline_ast_targets(elts[idx], _depth + 1)
                        out_leaves.extend(sub_l)
                        deps |= sub_d
                else:
                    for elt in elts:
                        sub_l, sub_d = _unwrap_inline_ast_targets(elt, _depth + 1)
                        out_leaves.extend(sub_l)
                        deps |= sub_d
            elif isinstance(iv, ast.Dict):
                has_unpack_or_dyn = any(k is None or not isinstance(k, ast.Constant) for k in iv.keys)
                if isinstance(sl, ast.Constant) and not has_unpack_or_dyn:
                    matched_val: Optional[ast.AST] = None
                    for k_node, v_node in zip(iv.keys, iv.values):
                        if isinstance(k_node, ast.Constant) and k_node.value == sl.value:
                            matched_val = v_node
                    if matched_val is not None:
                        sub_l, sub_d = _unwrap_inline_ast_targets(matched_val, _depth + 1)
                        out_leaves.extend(sub_l)
                        deps |= sub_d
                elif isinstance(sl, ast.Constant):
                    for k_node, v_node in zip(iv.keys, iv.values):
                        if k_node is None or not isinstance(k_node, ast.Constant) or k_node.value == sl.value:
                            sub_l, sub_d = _unwrap_inline_ast_targets(v_node, _depth + 1)
                            out_leaves.extend(sub_l)
                            deps |= sub_d
                else:
                    for v_node in iv.values:
                        sub_l, sub_d = _unwrap_inline_ast_targets(v_node, _depth + 1)
                        out_leaves.extend(sub_l)
                        deps |= sub_d
            else:
                rebuilt = expr if iv is expr.value else ast.Subscript(value=iv, slice=sl, ctx=expr.ctx)
                out_leaves.append(rebuilt)
        return out_leaves, deps
    return [expr], set()


def _chase_alias_key(raw_key: str, aliases: Mapping[str, str], deps: Set[str]) -> str:
    cur = raw_key
    seen: Set[str] = set()
    while cur in aliases and cur not in seen:
        seen.add(cur)
        cur = aliases[cur]
        root = cur.split(".")[0].split("[")[0]
        if root:
            deps.add(root)
    return cur


def canonical_ctxvar_receivers_with_deps(expr: ast.AST, aliases: Mapping[str, str]) -> Tuple[Set[str], Set[str]]:
    """Resolve candidate canonical ContextVar receivers (handling walrus, inline containers, aliases) and root Name deps."""
    leaves, extra_deps = _unwrap_inline_ast_targets(expr)
    if len(leaves) != 1 or leaves[0] is not expr:
        out_rcvrs: Set[str] = set()
        all_deps: Set[str] = set(extra_deps)
        for lf in leaves:
            sub_r, sub_d = _canonical_single_leaf_receiver(lf, aliases)
            if sub_r:
                out_rcvrs.add(sub_r)
            all_deps |= sub_d
        return out_rcvrs, all_deps
    rcvr, deps = _canonical_single_leaf_receiver(expr, aliases)
    return ({rcvr} if rcvr else set()), deps | extra_deps


def _canonical_single_leaf_receiver(expr: ast.AST, aliases: Mapping[str, str]) -> Tuple[str, Set[str]]:
    if _is_contextvar_class_expr(expr):
        return "", set()
    if isinstance(expr, ast.Name):
        deps: Set[str] = {expr.id}
        resolved = _chase_alias_key(expr.id, aliases, deps)
        return resolved, deps
    if isinstance(expr, ast.Attribute):
        bases, deps = canonical_ctxvar_receivers_with_deps(expr.value, aliases)
        if len(bases) == 1:
            base = next(iter(bases))
            raw = f"{base}.{expr.attr}"
            resolved = _chase_alias_key(raw, aliases, deps)
            return resolved, deps
        return "", set()
    if isinstance(expr, ast.Subscript):
        bases, deps = canonical_ctxvar_receivers_with_deps(expr.value, aliases)
        sl = expr.slice
        if len(bases) == 1 and isinstance(sl, ast.Constant) and isinstance(sl.value, (str, int)):
            base = next(iter(bases))
            raw = f"{base}[{sl.value!r}]"
            resolved = _chase_alias_key(raw, aliases, deps)
            return resolved, deps
    return "", set()


def canonical_ctxvar_receiver_with_deps(expr: ast.AST, aliases: Mapping[str, str]) -> Tuple[str, Set[str]]:
    """Resolve single canonical receiver (Name, Attribute, constant Subscript, NamedExpr, or inline container) and deps."""
    rcvrs, deps = canonical_ctxvar_receivers_with_deps(expr, aliases)
    if len(rcvrs) == 1:
        return next(iter(rcvrs)), deps
    return "", set()


def canonical_ctxvar_receiver(expr: ast.AST, aliases: Mapping[str, str]) -> str:
    """Resolve single canonical ContextVar receiver."""
    rcvr, _ = canonical_ctxvar_receiver_with_deps(expr, aliases)
    return rcvr


def _syntactic_lhs_slot(expr: ast.AST, aliases: Mapping[str, str]) -> str:
    """Compute canonical LHS slot path resolving base aliases without chasing the final slot's prior alias."""
    if isinstance(expr, ast.Attribute):
        base = canonical_ctxvar_receiver(expr.value, aliases)
        return f"{base}.{expr.attr}" if base else ""
    if isinstance(expr, ast.Subscript):
        base = canonical_ctxvar_receiver(expr.value, aliases)
        sl = expr.slice
        if base and isinstance(sl, ast.Constant) and isinstance(sl.value, (str, int)):
            return f"{base}[{sl.value!r}]"
    return ""


def _extract_expr_root_deps(expr: ast.AST, aliases: Mapping[str, str]) -> Set[str]:
    """Extract all root Name dependencies (including aliased roots) of an expression."""
    _, deps = canonical_ctxvar_receivers_with_deps(expr, aliases)
    if deps:
        return deps
    cur = expr
    while isinstance(cur, (ast.Attribute, ast.Subscript)):
        cur = cur.value
    if hasattr(ast, "NamedExpr") and isinstance(cur, ast.NamedExpr):
        cur = cur.value
    if isinstance(cur, ast.Name):
        _, sub_deps = canonical_ctxvar_receivers_with_deps(cur, aliases)
        return sub_deps | {cur.id}
    return set()


def _purge_name_from_maps(
    name: str,
    aliases: Dict[str, str],
    method_aliases: Dict[str, Tuple[str, str]],
    fn_aliases: Optional[Dict[str, str]] = None,
) -> None:
    prefix_dot = f"{name}."
    prefix_sub = f"{name}["
    stale_keys = [
        k for k in aliases
        if k == name or k.startswith(prefix_dot) or k.startswith(prefix_sub)
    ]
    for k in stale_keys:
        aliases.pop(k, None)
    stale_m_keys = [
        k for k in method_aliases
        if k == name or k.startswith(prefix_dot) or k.startswith(prefix_sub)
    ]
    for k in stale_m_keys:
        method_aliases.pop(k, None)
    if fn_aliases is not None:
        stale_f_keys = [
            k for k in fn_aliases
            if k == name or k.startswith(prefix_dot) or k.startswith(prefix_sub)
        ]
        for k in stale_f_keys:
            fn_aliases.pop(k, None)


def _is_copy_context_call(
    expr: ast.AST,
    ctx_copy_vars: Set[str],
    copy_ctx_aliases: Optional[Set[str]] = None,
) -> bool:
    if not isinstance(expr, ast.Call):
        return False
    if len(expr.args) != 0 or len(expr.keywords) != 0:
        return False
    fn = expr.func
    cc_names = copy_ctx_aliases or {"copy_context"}
    if isinstance(fn, ast.Name) and fn.id in cc_names:
        return True
    if isinstance(fn, ast.Attribute):
        if fn.attr == "copy_context":
            return True
        if fn.attr == "copy" and isinstance(fn.value, ast.Name) and fn.value.id in ctx_copy_vars:
            return True
    return False


def _classify_context_expr_target(
    ctx_expr: ast.AST,
    aliases: Mapping[str, str],
    ctx_copy_vars: Set[str],
) -> Tuple[str, str]:
    """Classify a context expression as ('EPHEMERAL', ''), ('NAMED', ctx_key), or ('NONE', '')."""
    if hasattr(ast, "NamedExpr") and isinstance(ctx_expr, ast.NamedExpr) and isinstance(ctx_expr.target, ast.Name):
        lhs = ctx_expr.target.id
        if _is_copy_context_call(ctx_expr.value, ctx_copy_vars):
            return "NAMED", lhs
        inner_kind, inner_key = _classify_context_expr_target(ctx_expr.value, aliases, ctx_copy_vars)
        if inner_kind == "NAMED" and inner_key:
            return "NAMED", inner_key
        return "NAMED", lhs
    if _is_copy_context_call(ctx_expr, ctx_copy_vars):
        return "EPHEMERAL", ""
    if isinstance(ctx_expr, ast.Name) and ctx_expr.id in ctx_copy_vars:
        return "NAMED", ctx_expr.id
    rcvr_name = canonical_ctxvar_receiver(ctx_expr, aliases)
    if rcvr_name:
        return "NAMED", rcvr_name
    return "NONE", ""


_NON_CONTEXT_RUN_RECEIVERS: frozenset[str] = frozenset({
    "asyncio", "subprocess", "trio", "anyio", "uvicorn", "flask", "curio",
})


def _classify_context_run_call(
    call: ast.Call,
    aliases: Mapping[str, str],
    ctx_copy_vars: Set[str],
) -> Tuple[str, str]:
    """Classify `.run(fn, ...)` call as ('EPHEMERAL', ''), ('NAMED', ctx_key), or ('NONE', '')."""
    fn = call.func
    if not (isinstance(fn, ast.Attribute) and fn.attr == "run" and len(call.args) >= 1):
        return "NONE", ""
    if (
        isinstance(fn.value, ast.Name)
        and fn.value.id in _NON_CONTEXT_RUN_RECEIVERS
        and fn.value.id not in ctx_copy_vars
    ):
        return "NONE", ""
    return _classify_context_expr_target(fn.value, aliases, ctx_copy_vars)


def _classify_async_or_loop_schedule(
    call: ast.Call,
    aliases: Mapping[str, str],
    ctx_copy_vars: Set[str],
) -> Tuple[str, str, Optional[ast.AST], List[ast.AST], Optional[ast.AST]]:
    """Classify `create_task(coro, ..., context=...)` or `loop.call_soon(cb, ..., context=...)`."""
    fn = call.func
    fn_name = ""
    if isinstance(fn, ast.Name):
        fn_name = fn.id
    elif isinstance(fn, ast.Attribute):
        fn_name = fn.attr

    ctx_kw_expr: Optional[ast.AST] = None
    has_kw_star = False
    other_kw_vals: List[ast.AST] = []
    for kw in call.keywords:
        if kw.arg is None:
            has_kw_star = True
            other_kw_vals.append(kw.value)
        elif kw.arg == "context":
            ctx_kw_expr = kw.value
        else:
            other_kw_vals.append(kw.value)

    if fn_name in _TASK_SPAWN_NAMES and len(call.args) >= 1:
        coro_node = call.args[0]
        eager_nodes: List[ast.AST] = list(call.args[1:]) + other_kw_vals
        if has_kw_star:
            return "UNSAFE_DYNAMIC_CTX", "", coro_node, eager_nodes, ctx_kw_expr
        if ctx_kw_expr is None or (isinstance(ctx_kw_expr, ast.Constant) and ctx_kw_expr.value is None):
            return "TASK_EPHEMERAL", "", coro_node, eager_nodes, None
        kind, c_key = _classify_context_expr_target(ctx_kw_expr, aliases, ctx_copy_vars)
        if kind == "EPHEMERAL":
            return "TASK_EPHEMERAL", "", coro_node, eager_nodes, ctx_kw_expr
        if kind == "NAMED":
            return "TASK_NAMED", c_key, coro_node, eager_nodes, ctx_kw_expr
        return "UNSAFE_DYNAMIC_CTX", "", coro_node, eager_nodes + [ctx_kw_expr], None

    if fn_name in _LOOP_CALLBACK_NAMES:
        cb_idx = _LOOP_CALLBACK_NAMES[fn_name]
        if len(call.args) > cb_idx:
            cb_node = call.args[cb_idx]
            eager_cb_args: List[ast.AST] = [
                a for i, a in enumerate(call.args) if i != cb_idx
            ] + other_kw_vals
            if has_kw_star:
                return "UNSAFE_DYNAMIC_CTX", "", cb_node, eager_cb_args, ctx_kw_expr
            if ctx_kw_expr is None or (isinstance(ctx_kw_expr, ast.Constant) and ctx_kw_expr.value is None):
                return "CB_EPHEMERAL", "", cb_node, eager_cb_args, None
            kind, c_key = _classify_context_expr_target(ctx_kw_expr, aliases, ctx_copy_vars)
            if kind == "EPHEMERAL":
                return "CB_EPHEMERAL", "", cb_node, eager_cb_args, ctx_kw_expr
            if kind == "NAMED":
                return "CB_NAMED", c_key, cb_node, eager_cb_args, ctx_kw_expr
            return "UNSAFE_DYNAMIC_CTX", "", cb_node, eager_cb_args + [ctx_kw_expr], None

    return "NONE", "", None, [], None


def _resolve_unbound_or_methodcaller_ops(
    call: ast.Call,
    aliases: Mapping[str, str],
) -> Set[Tuple[str, str]]:
    """Resolve `ContextVar.set(ROLE, 'admin')` and `operator.methodcaller('set', 'admin')(ROLE)`."""
    if len(call.args) < 1:
        return set()
    fn = call.func
    if isinstance(fn, ast.Attribute) and fn.attr in ("get", "set", "reset"):
        is_cls = _is_contextvar_class_expr(fn.value) or (
            isinstance(fn.value, ast.Call)
            and isinstance(fn.value.func, ast.Name)
            and fn.value.func.id == "type"
            and len(fn.value.args) == 1
        )
        if is_cls:
            rcvrs, _ = canonical_ctxvar_receivers_with_deps(call.args[0], aliases)
            return {(r, fn.attr) for r in rcvrs if r}
    if isinstance(fn, ast.Call):
        mfn = fn.func
        is_mc = (isinstance(mfn, ast.Name) and mfn.id == "methodcaller") or (
            isinstance(mfn, ast.Attribute)
            and mfn.attr == "methodcaller"
            and isinstance(mfn.value, ast.Name)
            and mfn.value.id == "operator"
        )
        if is_mc and len(fn.args) >= 1 and isinstance(fn.args[0], ast.Constant):
            op = fn.args[0].value
            if op in ("get", "set", "reset"):
                rcvrs, _ = canonical_ctxvar_receivers_with_deps(call.args[0], aliases)
                return {(r, str(op)) for r in rcvrs if r}
    return set()


def _resolve_ctxvar_method_refs(
    expr: ast.AST,
    aliases: Mapping[str, str],
    method_aliases: Mapping[str, Tuple[str, str]],
) -> Set[Tuple[str, str]]:
    """Resolve bound/partial ContextVar method references (`ROLE.set`, `setter`, `getattr`, `functools.partial`, inline containers)."""
    leaves, _ = _unwrap_inline_ast_targets(expr)
    if len(leaves) != 1 or leaves[0] is not expr:
        out: Set[Tuple[str, str]] = set()
        for lf in leaves:
            out |= _resolve_single_method_leaf(lf, aliases, method_aliases)
        return out
    return _resolve_single_method_leaf(expr, aliases, method_aliases)


def _resolve_single_method_leaf(
    expr: ast.AST,
    aliases: Mapping[str, str],
    method_aliases: Mapping[str, Tuple[str, str]],
) -> Set[Tuple[str, str]]:
    if isinstance(expr, ast.Name):
        if expr.id in method_aliases:
            return {method_aliases[expr.id]}
        return set()
    if isinstance(expr, ast.Subscript):
        slot = _syntactic_lhs_slot(expr, aliases)
        if slot and slot in method_aliases:
            return {method_aliases[slot]}
        return set()
    if isinstance(expr, ast.Attribute):
        slot = _syntactic_lhs_slot(expr, aliases)
        if slot and slot in method_aliases:
            return {method_aliases[slot]}
        if expr.attr in ("get", "set", "reset"):
            if _is_contextvar_class_expr(expr.value):
                return set()
            rcvrs, _ = canonical_ctxvar_receivers_with_deps(expr.value, aliases)
            return {(r, expr.attr) for r in rcvrs if r}
        return set()
    if isinstance(expr, ast.Call):
        fn = expr.func
        is_getattr = (isinstance(fn, ast.Name) and fn.id == "getattr") or (
            isinstance(fn, ast.Attribute)
            and fn.attr == "getattr"
            and isinstance(fn.value, ast.Name)
            and fn.value.id == "builtins"
        )
        if is_getattr and len(expr.args) >= 2:
            attr_node = expr.args[1]
            if isinstance(attr_node, ast.Constant) and attr_node.value in ("get", "set", "reset"):
                rcvrs, _ = canonical_ctxvar_receivers_with_deps(expr.args[0], aliases)
                return {(r, str(attr_node.value)) for r in rcvrs if r}
        if _is_functools_partial_expr(fn) and len(expr.args) >= 1:
            inner_refs = _resolve_ctxvar_method_refs(expr.args[0], aliases, method_aliases)
            if inner_refs:
                return inner_refs
            if len(expr.args) >= 2:
                synthetic_call = ast.Call(
                    func=expr.args[0],
                    args=list(expr.args[1:]),
                    keywords=list(expr.keywords),
                )
                return _resolve_unbound_or_methodcaller_ops(synthetic_call, aliases)
        return set()
    return set()


def _resolve_local_fn_target(
    expr: ast.AST,
    local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
    fn_aliases: Mapping[str, str],
    partial_fn_aliases: Optional[Set[str]] = None,
    functools_mod_aliases: Optional[Set[str]] = None,
) -> Optional[str]:
    """Resolve direct local function Name, self.<attr>, function alias, or `functools.partial/partialmethod(local_fn, ...)` target name."""
    leaves, _ = _unwrap_inline_ast_targets(expr)
    if len(leaves) != 1:
        return None
    cur = leaves[0]
    if isinstance(cur, ast.Name):
        if cur.id in local_fns:
            return cur.id
        if cur.id in fn_aliases and fn_aliases[cur.id] in local_fns:
            return fn_aliases[cur.id]
        return None
    if isinstance(cur, ast.Attribute) and isinstance(cur.value, ast.Name) and cur.value.id in ("self", "cls"):
        if cur.attr in local_fns:
            return cur.attr
        if cur.attr in fn_aliases and fn_aliases[cur.attr] in local_fns:
            return fn_aliases[cur.attr]
        return None
    if (
        isinstance(cur, ast.Call)
        and _is_functools_partial_expr(cur.func, partial_fn_aliases, functools_mod_aliases)
        and len(cur.args) >= 1
    ):
        return _resolve_local_fn_target(cur.args[0], local_fns, fn_aliases, partial_fn_aliases, functools_mod_aliases)
    return None


def _contains_shallow_yield(stmts: Sequence[ast.stmt]) -> bool:
    """Return True if `stmts` contains `yield` or `yield from` without crossing nested function/class/lambda scopes."""
    for st in stmts:
        stack: List[ast.AST] = [st]
        while stack:
            node = stack.pop()
            if node is not st and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
                continue
            if isinstance(node, (ast.Yield, ast.YieldFrom)):
                return True
            stack.extend(ast.iter_child_nodes(node))
    return False


def _extract_set_binding(
    stmt: ast.stmt,
    aliases: Mapping[str, str],
    method_aliases: Mapping[str, Tuple[str, str]],
) -> Optional[Tuple[str, str, Set[str], Optional[ast.expr]]]:
    tok_name: Optional[str] = None
    val_node: Optional[ast.expr] = None
    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        tok_name = stmt.targets[0].id
        val_node = stmt.value
    elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
        tok_name = stmt.target.id
        val_node = stmt.value
    if tok_name is None or not isinstance(val_node, ast.Call) or val_node.keywords:
        return None
    if (
        isinstance(val_node.func, ast.Attribute)
        and val_node.func.attr == "set"
        and not _is_contextvar_class_expr(val_node.func.value)
        and len(val_node.args) == 1
    ):
        rcvr, rcvr_deps = canonical_ctxvar_receiver_with_deps(val_node.func.value, aliases)
        if rcvr:
            return tok_name, rcvr, rcvr_deps, val_node.args[0]
    refs = _resolve_ctxvar_method_refs(val_node.func, aliases, method_aliases)
    if len(refs) == 1 and len(val_node.args) >= 0:
        rcvr, op = next(iter(refs))
        if op == "set" and rcvr:
            root = rcvr.split(".")[0].split("[")[0]
            deps = {root} if root else set()
            if isinstance(val_node.func, ast.Name):
                deps.add(val_node.func.id)
            arg0 = val_node.args[0] if len(val_node.args) >= 1 else None
            return tok_name, rcvr, deps, arg0
    return None


def _is_matching_reset_stmt(
    stmt: ast.stmt,
    expected_rcvr: str,
    expected_tok: str,
    aliases: Mapping[str, str],
    method_aliases: Mapping[str, Tuple[str, str]],
) -> bool:
    if not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
        return False
    call = stmt.value
    if call.keywords or len(call.args) != 1:
        return False
    if not (isinstance(call.args[0], ast.Name) and call.args[0].id == expected_tok):
        return False
    if isinstance(call.func, ast.Attribute) and call.func.attr == "reset" and not _is_contextvar_class_expr(call.func.value):
        return canonical_ctxvar_receiver(call.func.value, aliases) == expected_rcvr
    refs = _resolve_ctxvar_method_refs(call.func, aliases, method_aliases)
    if len(refs) == 1:
        rcvr, op = next(iter(refs))
        return op == "reset" and rcvr == expected_rcvr
    return False


def _collect_store_names_shallow(
    stmts: Sequence[ast.stmt],
    aliases: Optional[Mapping[str, str]] = None,
    *,
    include_named_expr: bool = True,
) -> Set[str]:
    """Collect bound, deleted, imported, pattern-captured, and container/attr-mutated base names."""
    alias_map: Mapping[str, str] = aliases or {}
    out: Set[str] = set()
    for st in stmts:
        stack: List[ast.AST] = [st]
        while stack:
            sub = stack.pop()
            if sub is not st and isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
                continue
            if hasattr(ast, "NamedExpr") and isinstance(sub, ast.NamedExpr):
                if include_named_expr and isinstance(sub.target, ast.Name):
                    out.add(sub.target.id)
                stack.append(sub.value)
                continue
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, (ast.Store, ast.Del)):
                out.add(sub.id)
            elif isinstance(sub, (ast.Subscript, ast.Attribute)) and isinstance(sub.ctx, (ast.Store, ast.Del)):
                out |= _extract_expr_root_deps(sub.value, alias_map)
            elif isinstance(sub, ast.AugAssign) and isinstance(sub.target, (ast.Subscript, ast.Attribute)):
                out |= _extract_expr_root_deps(sub.target.value, alias_map)
            elif isinstance(sub, ast.AnnAssign) and isinstance(sub.target, (ast.Subscript, ast.Attribute)):
                out |= _extract_expr_root_deps(sub.target.value, alias_map)
            elif isinstance(sub, (ast.Import, ast.ImportFrom)):
                for al in sub.names:
                    bound = al.asname if al.asname else al.name.split(".")[0]
                    if bound and bound != "*":
                        out.add(bound)
            elif isinstance(sub, ast.Call):
                fn = sub.func
                if isinstance(fn, ast.Name) and fn.id in ("setattr", "delattr") and len(sub.args) >= 1:
                    out |= _extract_expr_root_deps(sub.args[0], alias_map)
                elif isinstance(fn, ast.Attribute) and fn.attr in _CONTAINER_MUTATOR_METHODS:
                    out |= _extract_expr_root_deps(fn.value, alias_map)
            elif isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                out.add(sub.name)
            elif isinstance(sub, ast.ExceptHandler) and sub.name:
                out.add(sub.name)
            elif isinstance(sub, (ast.Global, ast.Nonlocal)):
                out.update(sub.names)
            elif hasattr(ast, "MatchAs") and isinstance(sub, ast.MatchAs) and sub.name:
                out.add(sub.name)
            elif hasattr(ast, "MatchStar") and isinstance(sub, ast.MatchStar) and sub.name:
                out.add(sub.name)
            elif hasattr(ast, "MatchMapping") and isinstance(sub, ast.MatchMapping) and sub.rest:
                out.add(sub.rest)
            stack.extend(ast.iter_child_nodes(sub))
    return out


def _collect_deep_nonlocal_and_helper_clobbers(
    stmts: Sequence[ast.stmt],
    aliases: Mapping[str, str],
    local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
) -> Set[str]:
    """Collect any `nonlocal`/`global` declarations at arbitrary depth inside `stmts` (SG-1)
    plus outer-scope mutations performed by pre-defined local functions called inside `stmts` (SG-2)."""
    clobbered: Set[str] = set()
    called_fn_names: Set[str] = set()

    for st in stmts:
        for sub in ast.walk(st):
            if isinstance(sub, (ast.Nonlocal, ast.Global)):
                clobbered.update(sub.names)
            elif isinstance(sub, ast.Call):
                if isinstance(sub.func, ast.Name) and sub.func.id in local_fns:
                    called_fn_names.add(sub.func.id)
                for arg in sub.args:
                    if isinstance(arg, ast.Name) and arg.id in local_fns:
                        called_fn_names.add(arg.id)

    visited: Set[str] = set()
    queue: List[str] = list(called_fn_names)
    while queue:
        fn_nm = queue.pop()
        if fn_nm in visited or fn_nm not in local_fns:
            continue
        visited.add(fn_nm)
        fn_def = local_fns[fn_nm]
        param_names: Set[str] = {a.arg for a in fn_def.args.posonlyargs + fn_def.args.args + fn_def.args.kwonlyargs}
        if fn_def.args.vararg:
            param_names.add(fn_def.args.vararg.arg)
        if fn_def.args.kwarg:
            param_names.add(fn_def.args.kwarg.arg)
        for sub in ast.walk(fn_def):
            if isinstance(sub, (ast.Nonlocal, ast.Global)):
                clobbered.update(sub.names)
            elif isinstance(sub, (ast.Subscript, ast.Attribute)) and isinstance(sub.ctx, (ast.Store, ast.Del)):
                roots = _extract_expr_root_deps(sub.value, aliases)
                clobbered.update(roots - param_names)
            elif isinstance(sub, ast.Call):
                if isinstance(sub.func, ast.Name):
                    if sub.func.id in ("setattr", "delattr") and len(sub.args) >= 1:
                        clobbered.update(_extract_expr_root_deps(sub.args[0], aliases) - param_names)
                    elif sub.func.id in local_fns and sub.func.id not in visited:
                        queue.append(sub.func.id)
                elif isinstance(sub.func, ast.Attribute) and sub.func.attr in _CONTAINER_MUTATOR_METHODS:
                    clobbered.update(_extract_expr_root_deps(sub.func.value, aliases) - param_names)

    return clobbered


def _is_total_constant_expr(expr: ast.AST) -> bool:
    if isinstance(expr, ast.Constant):
        return True
    if isinstance(expr, (ast.Tuple, ast.List)):
        return all(_is_total_constant_expr(e) for e in expr.elts)
    return False


def _stmt_guaranteed_non_aborting(stmt: ast.stmt) -> bool:
    """Fail-closed whitelist for `finally:` statements preceding `var.reset(tok)` (closes D5, D8a, D8b)."""
    if isinstance(stmt, ast.Pass):
        return True
    if isinstance(stmt, ast.Expr) and _is_total_constant_expr(stmt.value):
        return True
    if isinstance(stmt, ast.Assign) and _is_total_constant_expr(stmt.value):
        return all(isinstance(t, ast.Name) for t in stmt.targets)
    if (
        isinstance(stmt, ast.AnnAssign)
        and isinstance(stmt.target, ast.Name)
        and isinstance(stmt.annotation, ast.Name)
        and (stmt.value is None or _is_total_constant_expr(stmt.value))
    ):
        return True
    return False


def _display_slot_name(slot_key: str) -> str:
    if _NAMED_CTX_SEP in slot_key:
        return slot_key.split(_NAMED_CTX_SEP, 1)[1]
    return slot_key


def _populate_static_container_bindings(
    prefix: str,
    node: ast.AST,
    snap_aliases: Mapping[str, str],
    snap_methods: Mapping[str, Tuple[str, str]],
    out_aliases: Dict[str, str],
    out_methods: Dict[str, Tuple[str, str]],
    _depth: int = 0,
) -> None:
    if _depth > _MAX_CONTAINER_ALIAS_DEPTH:
        return
    cur = node
    while hasattr(ast, "NamedExpr") and isinstance(cur, ast.NamedExpr):
        cur = cur.value
    if isinstance(cur, (ast.List, ast.Tuple)):
        for i, elt in enumerate(cur.elts):
            slot = f"{prefix}[{i!r}]"
            m_refs = _resolve_ctxvar_method_refs(elt, snap_aliases, snap_methods)
            if len(m_refs) == 1:
                out_methods[slot] = next(iter(m_refs))
                continue
            r_elt = canonical_ctxvar_receiver(elt, snap_aliases)
            if r_elt:
                out_aliases[slot] = r_elt
            else:
                _populate_static_container_bindings(
                    slot, elt, snap_aliases, snap_methods, out_aliases, out_methods, _depth + 1
                )
    elif isinstance(cur, ast.Dict):
        for k_node, v_node in zip(cur.keys, cur.values):
            if k_node is not None and isinstance(k_node, ast.Constant) and isinstance(k_node.value, (str, int)):
                slot = f"{prefix}[{k_node.value!r}]"
                m_refs = _resolve_ctxvar_method_refs(v_node, snap_aliases, snap_methods)
                if len(m_refs) == 1:
                    out_methods[slot] = next(iter(m_refs))
                    continue
                r_val = canonical_ctxvar_receiver(v_node, snap_aliases)
                if r_val:
                    out_aliases[slot] = r_val
                else:
                    _populate_static_container_bindings(
                        slot, v_node, snap_aliases, snap_methods, out_aliases, out_methods, _depth + 1
                    )


class TryStarContextVarAuditorV2:
    """Flow-, alias-, partial-, suspension-, and TaskGroup-aware PEP 654 except* ContextVar auditor (v2.3.0)."""

    def __init__(self) -> None:
        self.findings: List[Dict[str, Any]] = []

    def audit_tree(self, tree: ast.AST) -> List[Dict[str, Any]]:
        self.findings = []
        self._shadowed_closing: Set[str] = set()
        self._ctxvars_mod_aliases: Set[str] = {"contextvars"}
        self._ctxvar_cls_aliases: Set[str] = {"ContextVar"}
        self._copy_ctx_aliases: Set[str] = {"copy_context"}
        self._functools_mod_aliases: Set[str] = {"functools"}
        self._partial_fn_aliases: Set[str] = {"partial", "partialmethod"}
        self._lambda_aliases: Dict[str, ast.Lambda] = {}
        for _node in ast.walk(tree):
            if isinstance(_node, ast.Import):
                for _al in _node.names:
                    _bound = _al.asname or _al.name.split(".")[0]
                    if _al.name == "contextvars":
                        self._ctxvars_mod_aliases.add(_bound)
                    elif _al.name == "functools":
                        self._functools_mod_aliases.add(_bound)
            elif isinstance(_node, ast.ImportFrom):
                for _al in _node.names:
                    _bound = _al.asname or _al.name
                    if _node.module == "contextvars":
                        if _al.name == "ContextVar":
                            self._ctxvar_cls_aliases.add(_bound)
                        elif _al.name == "copy_context":
                            self._copy_ctx_aliases.add(_bound)
                    elif _node.module == "functools" and _al.name in ("partial", "partialmethod"):
                        self._partial_fn_aliases.add(_bound)
            if isinstance(_node, (ast.FunctionDef, ast.AsyncFunctionDef)) and _node.name in ("closing", "aclosing"):
                self._shadowed_closing.add(_node.name)
            elif isinstance(_node, ast.ImportFrom):
                for _al in _node.names:
                    _bound = _al.asname or _al.name
                    if _bound in ("closing", "aclosing") and (_node.module != "contextlib" or _al.name not in ("closing", "aclosing")):
                        self._shadowed_closing.add(_bound)
            elif isinstance(_node, ast.Assign):
                for _tgt in _node.targets:
                    if isinstance(_tgt, ast.Name) and _tgt.id in ("closing", "aclosing"):
                        self._shadowed_closing.add(_tgt.id)
        if isinstance(tree, ast.Module):
            self._scan_block(tree.body, {}, {}, set(), inside_isolated_run=False)
        elif isinstance(tree, ast.stmt):
            self._scan_block([tree], {}, {}, set(), inside_isolated_run=False)
        return list(self.findings)

    def _record_context_effects(
        self,
        *,
        is_ephemeral: bool,
        ctx_key: str,
        r_cb: Set[str],
        sw_cb: Set[str],
        inside_isolated_run: bool,
        ambient_reads: Set[str],
        scoped_writes: Set[str],
        unrestored_writes: Set[str],
        rebound_ctx_vars: Optional[Set[str]],
    ) -> None:
        if is_ephemeral:
            ambient_reads |= r_cb
            scoped_writes |= sw_cb
        else:
            is_fresh_local = rebound_ctx_vars is not None and ctx_key in rebound_ctx_vars
            for r_slot in r_cb:
                ambient_reads.add(r_slot)
                if not is_fresh_local:
                    ambient_reads.add(f"{ctx_key}{_NAMED_CTX_SEP}{r_slot}")
            for w_slot in sw_cb:
                named_slot = f"{ctx_key}{_NAMED_CTX_SEP}{w_slot}"
                scoped_writes.add(named_slot)
                if not inside_isolated_run:
                    unrestored_writes.add(named_slot)

    def _scan_callback_target(
        self,
        target_fn: ast.AST,
        aliases: Mapping[str, str],
        method_aliases: Mapping[str, Tuple[str, str]],
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
        fn_aliases: Mapping[str, str],
        *,
        inside_isolated_run: bool,
        visiting_fns: Set[str],
    ) -> Tuple[Set[str], Set[str], Set[str]]:
        r_cb: Set[str] = set()
        sw_cb: Set[str] = set()
        uw_cb: Set[str] = set()

        method_refs = _resolve_ctxvar_method_refs(target_fn, aliases, method_aliases)
        if method_refs:
            for rcvr, op in method_refs:
                if op == "get":
                    r_cb.add(rcvr)
                elif op in ("set", "reset"):
                    sw_cb.add(rcvr)
                    if not inside_isolated_run:
                        uw_cb.add(rcvr)
            return r_cb, sw_cb, uw_cb

        fn_target = _resolve_local_fn_target(target_fn, local_fns, fn_aliases)
        if fn_target is not None and fn_target not in visiting_fns:
            fn_def = local_fns[fn_target]
            r_sub, sw_sub, uw_sub, _ = self._scan_block(
                fn_def.body,
                aliases,
                method_aliases,
                set(),
                inside_isolated_run=inside_isolated_run,
                parent_local_fns=local_fns,
                init_fn_aliases=fn_aliases,
                visiting_fns=visiting_fns | {fn_target},
            )
            r_cb |= r_sub
            sw_cb |= sw_sub
            if not inside_isolated_run:
                uw_cb |= uw_sub
            return r_cb, sw_cb, uw_cb

        leaves, _ = _unwrap_inline_ast_targets(target_fn)
        for lf in leaves:
            if isinstance(lf, ast.Lambda):
                temp_aliases = dict(aliases)
                temp_methods = dict(method_aliases)
                temp_fn_aliases = dict(fn_aliases)
                self._scan_expr(
                    lf.body,
                    temp_aliases,
                    temp_methods,
                    set(),
                    local_fns,
                    temp_fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=r_cb,
                    scoped_writes=sw_cb,
                    unrestored_writes=uw_cb,
                    visiting_fns=visiting_fns,
                )
        return r_cb, sw_cb, uw_cb

    def _scan_coroutine_target(
        self,
        coro_expr: ast.AST,
        aliases: Dict[str, str],
        method_aliases: Dict[str, Tuple[str, str]],
        ctx_copy_vars: Set[str],
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
        fn_aliases: Dict[str, str],
        *,
        inside_isolated_run: bool,
        caller_reads: Set[str],
        caller_sw: Set[str],
        caller_uw: Set[str],
        visiting_fns: Set[str],
        rebound_ctx_vars: Optional[Set[str]],
    ) -> Tuple[Set[str], Set[str], Set[str]]:
        if isinstance(coro_expr, ast.Call):
            fn_target = _resolve_local_fn_target(coro_expr.func, local_fns, fn_aliases)
            if fn_target is not None and fn_target not in visiting_fns:
                for arg in coro_expr.args:
                    self._scan_expr(
                        arg, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=caller_reads, scoped_writes=caller_sw,
                        unrestored_writes=caller_uw, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                for kw in coro_expr.keywords:
                    self._scan_expr(
                        kw.value, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=caller_reads, scoped_writes=caller_sw,
                        unrestored_writes=caller_uw, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                fn_def = local_fns[fn_target]
                r_sub, sw_sub, uw_sub, _ = self._scan_block(
                    fn_def.body,
                    aliases,
                    method_aliases,
                    set(),
                    inside_isolated_run=True,
                    parent_local_fns=local_fns,
                    init_fn_aliases=fn_aliases,
                    visiting_fns=visiting_fns | {fn_target},
                )
                return r_sub, sw_sub, uw_sub

        r_c: Set[str] = set()
        sw_c: Set[str] = set()
        uw_c: Set[str] = set()
        self._scan_expr(
            coro_expr, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
            inside_isolated_run=True,
            ambient_reads=r_c, scoped_writes=sw_c,
            unrestored_writes=uw_c, visiting_fns=visiting_fns,
            rebound_ctx_vars=rebound_ctx_vars,
        )
        return r_c, sw_c, uw_c

    def _scan_expr(
        self,
        expr: Optional[ast.AST],
        aliases: Dict[str, str],
        method_aliases: Dict[str, Tuple[str, str]],
        ctx_copy_vars: Set[str],
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
        fn_aliases: Dict[str, str],
        *,
        inside_isolated_run: bool,
        ambient_reads: Set[str],
        scoped_writes: Set[str],
        unrestored_writes: Set[str],
        visiting_fns: Set[str],
        rebound_ctx_vars: Optional[Set[str]] = None,
    ) -> None:
        if expr is None or isinstance(expr, ast.Lambda):
            return

        if hasattr(ast, "NamedExpr") and isinstance(expr, ast.NamedExpr):
            self._scan_expr(
                expr.value, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                inside_isolated_run=inside_isolated_run,
                ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                rebound_ctx_vars=rebound_ctx_vars,
            )
            if isinstance(expr.target, ast.Name):
                rebound_target = rebound_ctx_vars if rebound_ctx_vars is not None else set()
                self._bind_rhs_aliases(
                    expr.target.id,
                    expr.value,
                    aliases,
                    method_aliases,
                    ctx_copy_vars,
                    rebound_target,
                    local_fns,
                    fn_aliases,
                    track_local_rebound_ctx=(rebound_ctx_vars is not None),
                )
            return

        if isinstance(expr, ast.Call):
            run_kind, ctx_var = _classify_context_run_call(expr, aliases, ctx_copy_vars)
            if run_kind in ("EPHEMERAL", "NAMED"):
                if isinstance(expr.func, ast.Attribute):
                    self._scan_expr(
                        expr.func.value, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                target_fn = expr.args[0]
                self._scan_expr(
                    target_fn, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                    inside_isolated_run=True,
                    ambient_reads=set(), scoped_writes=set(),
                    unrestored_writes=set(), visiting_fns=visiting_fns,
                    rebound_ctx_vars=rebound_ctx_vars,
                )
                for arg in expr.args[1:]:
                    self._scan_expr(
                        arg, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                for kw in expr.keywords:
                    self._scan_expr(
                        kw.value, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                r_cb, sw_cb, _ = self._scan_callback_target(
                    target_fn, aliases, method_aliases, local_fns, fn_aliases,
                    inside_isolated_run=True, visiting_fns=visiting_fns,
                )
                self._record_context_effects(
                    is_ephemeral=(run_kind == "EPHEMERAL"),
                    ctx_key=ctx_var,
                    r_cb=r_cb,
                    sw_cb=sw_cb,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads,
                    scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes,
                    rebound_ctx_vars=rebound_ctx_vars,
                )
                return

            sched_mode, sched_ctx, sched_target, eager_args, ctx_kw_node = _classify_async_or_loop_schedule(
                expr, aliases, ctx_copy_vars
            )
            if sched_mode != "NONE" and sched_target is not None:
                self._scan_expr(
                    expr.func, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                    rebound_ctx_vars=rebound_ctx_vars,
                )
                if ctx_kw_node is not None:
                    self._scan_expr(
                        ctx_kw_node, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                for ea in eager_args:
                    self._scan_expr(
                        ea, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                if sched_mode in ("TASK_EPHEMERAL", "TASK_NAMED"):
                    r_cb, sw_cb, _ = self._scan_coroutine_target(
                        sched_target, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        caller_reads=ambient_reads, caller_sw=scoped_writes,
                        caller_uw=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                    self._record_context_effects(
                        is_ephemeral=(sched_mode == "TASK_EPHEMERAL"),
                        ctx_key=sched_ctx,
                        r_cb=r_cb,
                        sw_cb=sw_cb,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads,
                        scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                    return
                if sched_mode in ("CB_EPHEMERAL", "CB_NAMED"):
                    r_cb, sw_cb, _ = self._scan_callback_target(
                        sched_target, aliases, method_aliases, local_fns, fn_aliases,
                        inside_isolated_run=True, visiting_fns=visiting_fns,
                    )
                    self._record_context_effects(
                        is_ephemeral=(sched_mode == "CB_EPHEMERAL"),
                        ctx_key=sched_ctx,
                        r_cb=r_cb,
                        sw_cb=sw_cb,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads,
                        scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
                    return
                r_cb, sw_cb, uw_cb = self._scan_callback_target(
                    sched_target, aliases, method_aliases, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run, visiting_fns=visiting_fns,
                )
                ambient_reads |= r_cb
                scoped_writes |= sw_cb
                unrestored_writes |= uw_cb
                self._scan_expr(
                    sched_target, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                    rebound_ctx_vars=rebound_ctx_vars,
                )
                return

            # Scan func and args first so any PEP 572 walrus bindings inside receiver/args take effect
            self._scan_expr(
                expr.func, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                inside_isolated_run=inside_isolated_run,
                ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                rebound_ctx_vars=rebound_ctx_vars,
            )
            for arg in expr.args:
                self._scan_expr(
                    arg, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                    rebound_ctx_vars=rebound_ctx_vars,
                )
            for kw in expr.keywords:
                self._scan_expr(
                    kw.value, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                    rebound_ctx_vars=rebound_ctx_vars,
                )

            direct_refs = _resolve_ctxvar_method_refs(expr.func, aliases, method_aliases)
            unbound_refs = _resolve_unbound_or_methodcaller_ops(expr, aliases)
            all_ops = direct_refs | unbound_refs
            if all_ops:
                for rcvr, op in all_ops:
                    if op == "get":
                        ambient_reads.add(rcvr)
                    elif op in ("set", "reset"):
                        scoped_writes.add(rcvr)
                        if not inside_isolated_run:
                            unrestored_writes.add(rcvr)
                return

            if (
                isinstance(expr.func, ast.Attribute)
                and expr.func.attr in ("callback", "push_async_callback")
                and expr.args
            ):
                r_cb, sw_cb, uw_cb = self._scan_callback_target(
                    expr.args[0],
                    aliases,
                    method_aliases,
                    local_fns,
                    fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    visiting_fns=visiting_fns,
                )
                ambient_reads |= r_cb
                scoped_writes |= sw_cb
                if not inside_isolated_run:
                    unrestored_writes |= uw_cb
                return

            fn_target = _resolve_local_fn_target(
                expr.func,
                local_fns,
                fn_aliases,
                getattr(self, "_partial_fn_aliases", None),
                getattr(self, "_functools_mod_aliases", None),
            )
            if fn_target is not None and fn_target not in visiting_fns:
                fn_def = local_fns[fn_target]
                r_sub, sw_sub, uw_sub, _ = self._scan_block(
                    fn_def.body,
                    aliases,
                    method_aliases,
                    ctx_copy_vars,
                    inside_isolated_run=inside_isolated_run,
                    parent_local_fns=local_fns,
                    init_fn_aliases=fn_aliases,
                    visiting_fns=visiting_fns | {fn_target},
                )
                ambient_reads |= r_sub
                scoped_writes |= sw_sub
                if not inside_isolated_run:
                    unrestored_writes |= uw_sub
                return

            func_leaves, _ = _unwrap_inline_ast_targets(expr.func)
            lam_map = getattr(self, "_lambda_aliases", {})
            for fl in func_leaves:
                if isinstance(fl, ast.Name) and fl.id in lam_map:
                    fl = lam_map[fl.id]
                elif (
                    isinstance(fl, ast.Attribute)
                    and isinstance(fl.value, ast.Name)
                    and fl.value.id in ("self", "cls")
                    and fl.attr in lam_map
                ):
                    fl = lam_map[fl.attr]
                if isinstance(fl, ast.Lambda):
                    self._scan_expr(
                        fl.body, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                        rebound_ctx_vars=rebound_ctx_vars,
                    )
            return

        for child in ast.iter_child_nodes(expr):
            if isinstance(child, ast.expr):
                self._scan_expr(
                    child, aliases, method_aliases, ctx_copy_vars, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=visiting_fns,
                    rebound_ctx_vars=rebound_ctx_vars,
                )

    def _bind_rhs_aliases(
        self,
        lhs_name: str,
        rhs: ast.AST,
        aliases: Dict[str, str],
        method_aliases: Dict[str, Tuple[str, str]],
        ctx_copies: Set[str],
        rebound_ctx: Set[str],
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
        fn_aliases: Dict[str, str],
        *,
        track_local_rebound_ctx: bool,
    ) -> None:
        cur_rhs = rhs
        while hasattr(ast, "NamedExpr") and isinstance(cur_rhs, ast.NamedExpr):
            cur_rhs = cur_rhs.value

        if _is_copy_context_call(cur_rhs, ctx_copies, getattr(self, "_copy_ctx_aliases", None)):
            _purge_name_from_maps(lhs_name, aliases, method_aliases, fn_aliases)
            ctx_copies.add(lhs_name)
            if track_local_rebound_ctx:
                rebound_ctx.add(lhs_name)
            return

        if isinstance(cur_rhs, ast.Name) and cur_rhs.id in ctx_copies:
            _purge_name_from_maps(lhs_name, aliases, method_aliases, fn_aliases)
            aliases[lhs_name] = canonical_ctxvar_receiver(cur_rhs, aliases) or cur_rhs.id
            ctx_copies.add(lhs_name)
            if track_local_rebound_ctx and cur_rhs.id in rebound_ctx:
                rebound_ctx.add(lhs_name)
            else:
                rebound_ctx.discard(lhs_name)
            return

        ctx_copies.discard(lhs_name)
        rebound_ctx.discard(lhs_name)

        m_refs = _resolve_ctxvar_method_refs(cur_rhs, aliases, method_aliases)
        if len(m_refs) == 1:
            _purge_name_from_maps(lhs_name, aliases, method_aliases, fn_aliases)
            method_aliases[lhs_name] = next(iter(m_refs))
            return

        fn_target = _resolve_local_fn_target(
            cur_rhs,
            local_fns,
            fn_aliases,
            getattr(self, "_partial_fn_aliases", None),
            getattr(self, "_functools_mod_aliases", None),
        )
        if fn_target is not None:
            _purge_name_from_maps(lhs_name, aliases, method_aliases, fn_aliases)
            fn_aliases[lhs_name] = fn_target
            return
        if (
            isinstance(cur_rhs, ast.Call)
            and _is_functools_partial_expr(
                cur_rhs.func,
                getattr(self, "_partial_fn_aliases", None),
                getattr(self, "_functools_mod_aliases", None),
            )
            and cur_rhs.args
            and isinstance(cur_rhs.args[0], ast.Lambda)
        ):
            if hasattr(self, "_lambda_aliases"):
                self._lambda_aliases[lhs_name] = cur_rhs.args[0]
            return

        if isinstance(cur_rhs, (ast.List, ast.Tuple, ast.Dict)):
            snap_aliases = dict(aliases)
            snap_methods = dict(method_aliases)
            new_aliases: Dict[str, str] = {}
            new_methods: Dict[str, Tuple[str, str]] = {}
            _populate_static_container_bindings(
                lhs_name, cur_rhs, snap_aliases, snap_methods, new_aliases, new_methods
            )
            _purge_name_from_maps(lhs_name, aliases, method_aliases, fn_aliases)
            aliases.update(new_aliases)
            method_aliases.update(new_methods)
            return

        rcvr_rhs = canonical_ctxvar_receiver(cur_rhs, aliases)
        _purge_name_from_maps(lhs_name, aliases, method_aliases, fn_aliases)
        if rcvr_rhs and rcvr_rhs != lhs_name:
            aliases[lhs_name] = rcvr_rhs

    def _scan_block(
        self,
        stmts: Sequence[ast.stmt],
        init_aliases: Mapping[str, str],
        init_method_aliases: Mapping[str, Tuple[str, str]],
        init_ctx_copies: Set[str],
        *,
        inside_isolated_run: bool,
        parent_local_fns: Optional[Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef]] = None,
        init_fn_aliases: Optional[Mapping[str, str]] = None,
        visiting_fns: Optional[Set[str]] = None,
        track_local_rebound_ctx: bool = False,
        init_rebound_ctx: Optional[Set[str]] = None,
        allow_yield_reset: bool = False,
        nested_trystar_uw: Optional[Set[str]] = None,
        final_out_aliases: Optional[Dict[str, str]] = None,
        final_out_methods: Optional[Dict[str, Tuple[str, str]]] = None,
        final_out_fn_aliases: Optional[Dict[str, str]] = None,
    ) -> Tuple[Set[str], Set[str], Set[str], Set[str]]:
        aliases: Dict[str, str] = dict(init_aliases)
        method_aliases: Dict[str, Tuple[str, str]] = dict(init_method_aliases)
        fn_aliases: Dict[str, str] = dict(init_fn_aliases or {})
        ctx_copies: Set[str] = set(init_ctx_copies)
        rebound_ctx: Set[str] = set(init_rebound_ctx or set())
        local_fns: Dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = dict(parent_local_fns or {})
        active_visiting: Set[str] = set(visiting_fns or set())

        ambient_reads: Set[str] = set()
        scoped_writes: Set[str] = set()
        unrestored_writes: Set[str] = set()
        exported_ctx_copies: Set[str] = set(init_ctx_copies)

        idx = 0
        n = len(stmts)
        while idx < n:
            st = stmts[idx]

            binding = _extract_set_binding(st, aliases, method_aliases)
            if binding is not None and (idx + 1) < n and isinstance(stmts[idx + 1], ast.Try):
                tok_name, rcvr, rcvr_deps, val_expr = binding
                try_node = stmts[idx + 1]
                assert isinstance(try_node, ast.Try)
                protected_names = {tok_name} | rcvr_deps
                try_nonfinal_stmts: List[ast.stmt] = list(try_node.body) + list(try_node.orelse)
                for h in try_node.handlers:
                    try_nonfinal_stmts.extend(h.body)
                mutated_in_try = (
                    _collect_store_names_shallow(try_node.body, aliases)
                    | _collect_store_names_shallow(try_node.orelse, aliases)
                    | _collect_deep_nonlocal_and_helper_clobbers(try_nonfinal_stmts, aliases, local_fns)
                )
                for h in try_node.handlers:
                    mutated_in_try |= _collect_store_names_shallow(h.body, aliases)
                    if h.name:
                        mutated_in_try.add(h.name)

                has_unsafe_yield = (not allow_yield_reset) and _contains_shallow_yield(try_nonfinal_stmts)
                reset_pos: Optional[int] = None
                if not has_unsafe_yield and not (protected_names & mutated_in_try) and try_node.finalbody:
                    for f_i, f_stmt in enumerate(try_node.finalbody):
                        if _is_matching_reset_stmt(f_stmt, rcvr, tok_name, aliases, method_aliases):
                            reset_pos = f_i
                            break
                        if not _stmt_guaranteed_non_aborting(f_stmt):
                            break
                        f_clobber = _collect_store_names_shallow([f_stmt], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                            [f_stmt], aliases, local_fns
                        )
                        if protected_names & f_clobber:
                            break

                if reset_pos is not None:
                    self._scan_expr(
                        val_expr, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                        rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                    )
                    scoped_writes.add(rcvr)
                    _purge_name_from_maps(tok_name, aliases, method_aliases, fn_aliases)
                    ctx_copies.discard(tok_name)
                    rebound_ctx.discard(tok_name)

                    for sub_block in (try_node.body, try_node.orelse):
                        r_b, sw_b, uw_b, sub_exp = self._scan_block(
                            sub_block, aliases, method_aliases, ctx_copies,
                            inside_isolated_run=inside_isolated_run,
                            parent_local_fns=local_fns, init_fn_aliases=fn_aliases,
                            visiting_fns=active_visiting,
                            track_local_rebound_ctx=track_local_rebound_ctx,
                            init_rebound_ctx=rebound_ctx if track_local_rebound_ctx else None,
                            allow_yield_reset=allow_yield_reset,
                            nested_trystar_uw=nested_trystar_uw,
                        )
                        ambient_reads |= r_b
                        scoped_writes |= sw_b
                        unrestored_writes |= uw_b
                        ctx_copies |= sub_exp
                    for h in try_node.handlers:
                        r_h, sw_h, uw_h, sub_exp = self._scan_block(
                            h.body, aliases, method_aliases, ctx_copies,
                            inside_isolated_run=inside_isolated_run,
                            parent_local_fns=local_fns, init_fn_aliases=fn_aliases,
                            visiting_fns=active_visiting,
                            track_local_rebound_ctx=track_local_rebound_ctx,
                            init_rebound_ctx=rebound_ctx if track_local_rebound_ctx else None,
                            allow_yield_reset=allow_yield_reset,
                            nested_trystar_uw=nested_trystar_uw,
                        )
                        ambient_reads |= r_h
                        scoped_writes |= sw_h
                        unrestored_writes |= uw_h
                        ctx_copies |= sub_exp
                    rem_final = [fs for fi, fs in enumerate(try_node.finalbody) if fi != reset_pos]
                    r_f, sw_f, uw_f, sub_exp = self._scan_block(
                        rem_final, aliases, method_aliases, ctx_copies,
                        inside_isolated_run=inside_isolated_run,
                        parent_local_fns=local_fns, init_fn_aliases=fn_aliases,
                        visiting_fns=active_visiting,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                        init_rebound_ctx=rebound_ctx if track_local_rebound_ctx else None,
                        allow_yield_reset=allow_yield_reset,
                        nested_trystar_uw=nested_trystar_uw,
                    )
                    ambient_reads |= r_f
                    scoped_writes |= sw_f
                    unrestored_writes |= uw_f
                    ctx_copies |= sub_exp
                    all_try_mut = _collect_store_names_shallow([try_node], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                        [try_node], aliases, local_fns
                    )
                    for m_nm in all_try_mut:
                        _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                        rebound_ctx.discard(m_nm)
                    exported_ctx_copies = set(ctx_copies)
                    idx += 2
                    continue

            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
                local_fns[st.name] = st
                _purge_name_from_maps(st.name, aliases, method_aliases, fn_aliases)
                ctx_copies.discard(st.name)
                rebound_ctx.discard(st.name)
                param_names: Set[str] = {
                    a.arg for a in (*st.args.posonlyargs, *st.args.args, *st.args.kwonlyargs)
                }
                if st.args.vararg is not None:
                    param_names.add(st.args.vararg.arg)
                if st.args.kwarg is not None:
                    param_names.add(st.args.kwarg.arg)
                child_aliases = {k: v for k, v in aliases.items() if k not in param_names}
                child_methods = {k: v for k, v in method_aliases.items() if k not in param_names}
                child_fn_aliases = {k: v for k, v in fn_aliases.items() if k not in param_names}
                child_local_fns = {k: v for k, v in local_fns.items() if k not in param_names}
                self._scan_block(
                    st.body,
                    child_aliases,
                    child_methods,
                    set(),
                    inside_isolated_run=False,
                    parent_local_fns=child_local_fns,
                    init_fn_aliases=child_fn_aliases,
                    visiting_fns=active_visiting | {st.name},
                )
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, ast.ClassDef):
                _purge_name_from_maps(st.name, aliases, method_aliases, fn_aliases)
                ctx_copies.discard(st.name)
                rebound_ctx.discard(st.name)
                self._scan_block(
                    st.body,
                    dict(aliases),
                    dict(method_aliases),
                    set(),
                    inside_isolated_run=False,
                    parent_local_fns=local_fns,
                    init_fn_aliases=dict(fn_aliases),
                )
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                r_ts, sw_ts, uw_ts, ts_escaped_uw = self._audit_trystar_node(
                    st, aliases, method_aliases, fn_aliases, ctx_copies,
                    inside_isolated_run=inside_isolated_run, local_fns=local_fns,
                )
                ambient_reads |= r_ts
                scoped_writes |= sw_ts
                unrestored_writes |= uw_ts
                if nested_trystar_uw is not None and not inside_isolated_run:
                    nested_trystar_uw |= ts_escaped_uw
                for m_nm in _collect_store_names_shallow([st], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                    [st], aliases, local_fns
                ):
                    _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                    ctx_copies.discard(m_nm)
                    rebound_ctx.discard(m_nm)
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, ast.Assign):
                self._scan_expr(
                    st.value, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                )
                for tgt in st.targets:
                    self._scan_expr(
                        tgt, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                        rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                    )
                if len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    self._bind_rhs_aliases(
                        st.targets[0].id,
                        st.value,
                        aliases,
                        method_aliases,
                        ctx_copies,
                        rebound_ctx,
                        local_fns,
                        fn_aliases,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                    )
                elif len(st.targets) == 1 and isinstance(st.targets[0], (ast.Attribute, ast.Subscript)):
                    lhs_slot = _syntactic_lhs_slot(st.targets[0], aliases)
                    rhs_rcvr = canonical_ctxvar_receiver(st.value, aliases)
                    rhs_m = _resolve_ctxvar_method_refs(st.value, aliases, method_aliases)
                    if lhs_slot:
                        aliases.pop(lhs_slot, None)
                        method_aliases.pop(lhs_slot, None)
                        if len(rhs_m) == 1:
                            method_aliases[lhs_slot] = next(iter(rhs_m))
                        elif rhs_rcvr and rhs_rcvr != lhs_slot:
                            aliases[lhs_slot] = rhs_rcvr
                    else:
                        for m_nm in _collect_store_names_shallow([st], aliases, include_named_expr=False):
                            _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                            ctx_copies.discard(m_nm)
                            rebound_ctx.discard(m_nm)
                else:
                    for m_nm in _collect_store_names_shallow([st], aliases, include_named_expr=False):
                        _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                        ctx_copies.discard(m_nm)
                        rebound_ctx.discard(m_nm)
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, ast.AnnAssign):
                self._scan_expr(
                    st.value, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                )
                if isinstance(st.target, ast.Name) and st.value is not None:
                    self._bind_rhs_aliases(
                        st.target.id,
                        st.value,
                        aliases,
                        method_aliases,
                        ctx_copies,
                        rebound_ctx,
                        local_fns,
                        fn_aliases,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                    )
                elif isinstance(st.target, (ast.Attribute, ast.Subscript)) and st.value is not None:
                    lhs_slot = _syntactic_lhs_slot(st.target, aliases)
                    rhs_rcvr = canonical_ctxvar_receiver(st.value, aliases)
                    rhs_m = _resolve_ctxvar_method_refs(st.value, aliases, method_aliases)
                    if lhs_slot:
                        aliases.pop(lhs_slot, None)
                        method_aliases.pop(lhs_slot, None)
                        if len(rhs_m) == 1:
                            method_aliases[lhs_slot] = next(iter(rhs_m))
                        elif rhs_rcvr and rhs_rcvr != lhs_slot:
                            aliases[lhs_slot] = rhs_rcvr
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, ast.If):
                self._scan_expr(
                    st.test, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                )
                sub_exp_union: Set[str] = set()
                for sub_b in (st.body, st.orelse):
                    r_b, sw_b, uw_b, sub_exp = self._scan_block(
                        sub_b, aliases, method_aliases, ctx_copies,
                        inside_isolated_run=inside_isolated_run,
                        parent_local_fns=local_fns, init_fn_aliases=fn_aliases,
                        visiting_fns=active_visiting,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                        init_rebound_ctx=rebound_ctx if track_local_rebound_ctx else None,
                        allow_yield_reset=allow_yield_reset,
                        nested_trystar_uw=nested_trystar_uw,
                    )
                    ambient_reads |= r_b
                    scoped_writes |= sw_b
                    unrestored_writes |= uw_b
                    sub_exp_union |= sub_exp
                branch_mut = (
                    _collect_store_names_shallow(st.body, aliases)
                    | _collect_store_names_shallow(st.orelse, aliases)
                    | _collect_deep_nonlocal_and_helper_clobbers(list(st.body) + list(st.orelse), aliases, local_fns)
                )
                for m_nm in branch_mut:
                    _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                    if m_nm not in sub_exp_union:
                        ctx_copies.discard(m_nm)
                    rebound_ctx.discard(m_nm)
                ctx_copies |= sub_exp_union
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
                header_expr = st.iter if isinstance(st, (ast.For, ast.AsyncFor)) else st.test
                self._scan_expr(
                    header_expr, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                )
                mut = _collect_store_names_shallow([st], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                    [st], aliases, local_fns
                )
                loop_aliases = dict(aliases)
                loop_methods = dict(method_aliases)
                loop_fn_aliases = dict(fn_aliases)
                for m_nm in mut:
                    _purge_name_from_maps(m_nm, loop_aliases, loop_methods, loop_fn_aliases)
                header_walrus = set()
                if isinstance(st, ast.While) and hasattr(ast, "NamedExpr"):
                    for _hn in ast.walk(st.test):
                        if isinstance(_hn, ast.NamedExpr) and isinstance(_hn.target, ast.Name):
                            header_walrus.add(_hn.target.id)
                loop_copies = {c for c in ctx_copies if c not in mut or c in header_walrus}
                loop_rebound = {c for c in rebound_ctx if c not in mut or c in header_walrus}
                for sub_b in (st.body, st.orelse):
                    r_b, sw_b, uw_b, _ = self._scan_block(
                        sub_b, loop_aliases, loop_methods, loop_copies,
                        inside_isolated_run=inside_isolated_run,
                        parent_local_fns=local_fns, init_fn_aliases=loop_fn_aliases,
                        visiting_fns=active_visiting,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                        init_rebound_ctx=loop_rebound if track_local_rebound_ctx else None,
                        allow_yield_reset=allow_yield_reset,
                        nested_trystar_uw=nested_trystar_uw,
                    )
                    ambient_reads |= r_b
                    scoped_writes |= sw_b
                    unrestored_writes |= uw_b
                for m_nm in mut:
                    _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                    ctx_copies.discard(m_nm)
                    rebound_ctx.discard(m_nm)
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, ast.Try):
                sub_exp_union = set()
                for sub_b in (st.body, st.orelse, st.finalbody):
                    r_b, sw_b, uw_b, sub_exp = self._scan_block(
                        sub_b, aliases, method_aliases, ctx_copies,
                        inside_isolated_run=inside_isolated_run,
                        parent_local_fns=local_fns, init_fn_aliases=fn_aliases,
                        visiting_fns=active_visiting,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                        init_rebound_ctx=rebound_ctx if track_local_rebound_ctx else None,
                        allow_yield_reset=allow_yield_reset,
                        nested_trystar_uw=nested_trystar_uw,
                    )
                    ambient_reads |= r_b
                    scoped_writes |= sw_b
                    unrestored_writes |= uw_b
                    sub_exp_union |= sub_exp
                for h in st.handlers:
                    r_h, sw_h, uw_h, sub_exp = self._scan_block(
                        h.body, aliases, method_aliases, ctx_copies,
                        inside_isolated_run=inside_isolated_run,
                        parent_local_fns=local_fns, init_fn_aliases=fn_aliases,
                        visiting_fns=active_visiting,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                        init_rebound_ctx=rebound_ctx if track_local_rebound_ctx else None,
                        allow_yield_reset=allow_yield_reset,
                        nested_trystar_uw=nested_trystar_uw,
                    )
                    ambient_reads |= r_h
                    scoped_writes |= sw_h
                    unrestored_writes |= uw_h
                    sub_exp_union |= sub_exp
                for m_nm in _collect_store_names_shallow([st], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                    [st], aliases, local_fns
                ):
                    _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                    if m_nm not in sub_exp_union:
                        ctx_copies.discard(m_nm)
                    rebound_ctx.discard(m_nm)
                ctx_copies |= sub_exp_union
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if isinstance(st, (ast.With, ast.AsyncWith)):
                with_header_mut: Set[str] = set()
                body_mut_preview = _collect_store_names_shallow(st.body, aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                    st.body, aliases, local_fns
                )
                for item in st.items:
                    if item.optional_vars is not None:
                        for sub in ast.walk(item.optional_vars):
                            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                                with_header_mut.add(sub.id)
                    wrapped_gen_call = _is_closing_cm_expr(item.context_expr, getattr(self, "_shadowed_closing", None))
                    opt_var_clobbered = (
                        isinstance(item.optional_vars, ast.Name) and item.optional_vars.id in body_mut_preview
                    )
                    if wrapped_gen_call is not None and not opt_var_clobbered:
                        gen_fn_nm = _resolve_local_fn_target(wrapped_gen_call.func, local_fns, fn_aliases)
                        if gen_fn_nm is not None and gen_fn_nm not in active_visiting:
                            for g_arg in wrapped_gen_call.args:
                                self._scan_expr(
                                    g_arg, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                                    inside_isolated_run=inside_isolated_run,
                                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                                )
                            for g_kw in wrapped_gen_call.keywords:
                                self._scan_expr(
                                    g_kw.value, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                                    inside_isolated_run=inside_isolated_run,
                                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                                )
                            gen_def = local_fns[gen_fn_nm]
                            r_g, sw_g, uw_g, _ = self._scan_block(
                                gen_def.body,
                                aliases,
                                method_aliases,
                                ctx_copies,
                                inside_isolated_run=inside_isolated_run,
                                parent_local_fns=local_fns,
                                init_fn_aliases=fn_aliases,
                                visiting_fns=active_visiting | {gen_fn_nm},
                                allow_yield_reset=True,
                            )
                            ambient_reads |= r_g
                            scoped_writes |= sw_g
                            if not inside_isolated_run:
                                unrestored_writes |= uw_g
                            continue
                    self._scan_expr(
                        item.context_expr, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                        rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                    )
                w_aliases = dict(aliases)
                w_methods = dict(method_aliases)
                w_fn_aliases = dict(fn_aliases)
                for m_nm in with_header_mut:
                    _purge_name_from_maps(m_nm, w_aliases, w_methods, w_fn_aliases)
                w_copies = {c for c in ctx_copies if c not in with_header_mut}
                w_rebound = {c for c in rebound_ctx if c not in with_header_mut}
                r_b, sw_b, uw_b, sub_exp = self._scan_block(
                    st.body, w_aliases, w_methods, w_copies,
                    inside_isolated_run=inside_isolated_run,
                    parent_local_fns=local_fns, init_fn_aliases=w_fn_aliases,
                    visiting_fns=active_visiting,
                    track_local_rebound_ctx=track_local_rebound_ctx,
                    init_rebound_ctx=w_rebound if track_local_rebound_ctx else None,
                    allow_yield_reset=allow_yield_reset,
                    nested_trystar_uw=nested_trystar_uw,
                )
                ambient_reads |= r_b
                scoped_writes |= sw_b
                unrestored_writes |= uw_b
                for m_nm in _collect_store_names_shallow([st], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                    [st], aliases, local_fns
                ):
                    _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                    if m_nm not in sub_exp:
                        ctx_copies.discard(m_nm)
                    rebound_ctx.discard(m_nm)
                ctx_copies |= sub_exp
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            if hasattr(ast, "Match") and isinstance(st, ast.Match):
                self._scan_expr(
                    st.subject, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                    inside_isolated_run=inside_isolated_run,
                    ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                    unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                    rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                )
                for case in st.cases:
                    case_mut = _collect_store_names_shallow([case], aliases) - _collect_store_names_shallow(
                        case.body, aliases
                    )
                    c_aliases = dict(aliases)
                    c_methods = dict(method_aliases)
                    c_fn_aliases = dict(fn_aliases)
                    for m_nm in case_mut:
                        _purge_name_from_maps(m_nm, c_aliases, c_methods, c_fn_aliases)
                    c_copies = {c for c in ctx_copies if c not in case_mut}
                    c_rebound = {c for c in rebound_ctx if c not in case_mut}
                    self._scan_expr(
                        case.guard, c_aliases, c_methods, c_copies, local_fns, c_fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                        rebound_ctx_vars=c_rebound if track_local_rebound_ctx else None,
                    )
                    r_c, sw_c, uw_c, _ = self._scan_block(
                        case.body, c_aliases, c_methods, c_copies,
                        inside_isolated_run=inside_isolated_run,
                        parent_local_fns=local_fns, init_fn_aliases=c_fn_aliases,
                        visiting_fns=active_visiting,
                        track_local_rebound_ctx=track_local_rebound_ctx,
                        init_rebound_ctx=c_rebound if track_local_rebound_ctx else None,
                        allow_yield_reset=allow_yield_reset,
                        nested_trystar_uw=nested_trystar_uw,
                    )
                    ambient_reads |= r_c
                    scoped_writes |= sw_c
                    unrestored_writes |= uw_c
                for m_nm in _collect_store_names_shallow([st], aliases) | _collect_deep_nonlocal_and_helper_clobbers(
                    [st], aliases, local_fns
                ):
                    _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                    ctx_copies.discard(m_nm)
                    rebound_ctx.discard(m_nm)
                exported_ctx_copies = set(ctx_copies)
                idx += 1
                continue

            for child in ast.iter_child_nodes(st):
                if isinstance(child, ast.expr):
                    self._scan_expr(
                        child, aliases, method_aliases, ctx_copies, local_fns, fn_aliases,
                        inside_isolated_run=inside_isolated_run,
                        ambient_reads=ambient_reads, scoped_writes=scoped_writes,
                        unrestored_writes=unrestored_writes, visiting_fns=active_visiting,
                        rebound_ctx_vars=rebound_ctx if track_local_rebound_ctx else None,
                    )
            for m_nm in _collect_store_names_shallow([st], aliases, include_named_expr=False) | _collect_deep_nonlocal_and_helper_clobbers(
                [st], aliases, local_fns
            ):
                _purge_name_from_maps(m_nm, aliases, method_aliases, fn_aliases)
                ctx_copies.discard(m_nm)
                rebound_ctx.discard(m_nm)
            exported_ctx_copies = set(ctx_copies)
            idx += 1

        if final_out_aliases is not None:
            final_out_aliases.update(aliases)
        if final_out_methods is not None:
            final_out_methods.update(method_aliases)
        if final_out_fn_aliases is not None:
            final_out_fn_aliases.update(fn_aliases)

        return ambient_reads, scoped_writes, unrestored_writes, exported_ctx_copies

    def _audit_trystar_node(
        self,
        node: ast.TryStar,
        aliases: Mapping[str, str],
        method_aliases: Mapping[str, Tuple[str, str]],
        fn_aliases: Mapping[str, str],
        ctx_copies: Set[str],
        *,
        inside_isolated_run: bool,
        local_fns: Mapping[str, ast.FunctionDef | ast.AsyncFunctionDef],
    ) -> Tuple[Set[str], Set[str], Set[str], Set[str]]:
        total_reads: Set[str] = set()
        total_sw: Set[str] = set()
        total_uw: Set[str] = set()
        body_trystar_uw: Set[str] = set()

        r_body, sw_body, uw_body, body_ctx_copies = self._scan_block(
            node.body, aliases, method_aliases, ctx_copies,
            inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns,
            init_fn_aliases=fn_aliases, nested_trystar_uw=body_trystar_uw,
        )
        total_reads |= r_body
        total_sw |= sw_body
        total_uw |= uw_body

        prior_unrestored: Set[str] = set(body_trystar_uw)
        body_mutated = _collect_store_names_shallow(node.body, aliases) | _collect_deep_nonlocal_and_helper_clobbers(
            node.body, aliases, local_fns
        )
        base_aliases = dict(aliases)
        base_methods = dict(method_aliases)
        base_fn_aliases = dict(fn_aliases)
        for m_nm in body_mutated:
            _purge_name_from_maps(m_nm, base_aliases, base_methods, base_fn_aliases)

        rolling_aliases = dict(base_aliases)
        rolling_methods = dict(base_methods)
        rolling_fn_aliases = dict(base_fn_aliases)
        rolling_ctx_copies: Set[str] = ({c for c in ctx_copies if c not in body_mutated} | body_ctx_copies)

        for idx, handler in enumerate(node.handlers):
            h_aliases = dict(rolling_aliases)
            h_methods = dict(rolling_methods)
            h_fn_aliases = dict(rolling_fn_aliases)
            h_copies = set(rolling_ctx_copies)
            if handler.name:
                _purge_name_from_maps(handler.name, h_aliases, h_methods, h_fn_aliases)
                h_copies.discard(handler.name)
            out_a: Dict[str, str] = {}
            out_m: Dict[str, Tuple[str, str]] = {}
            out_f: Dict[str, str] = {}
            r_h, sw_h, uw_h, h_out_copies = self._scan_block(
                handler.body,
                h_aliases,
                h_methods,
                h_copies,
                inside_isolated_run=inside_isolated_run,
                parent_local_fns=local_fns,
                init_fn_aliases=h_fn_aliases,
                track_local_rebound_ctx=True,
                final_out_aliases=out_a,
                final_out_methods=out_m,
                final_out_fn_aliases=out_f,
            )
            raw_rw = prior_unrestored.intersection(r_h)
            raw_ww = prior_unrestored.intersection(sw_h | uw_h)
            cross_rw = sorted({_display_slot_name(s) for s in raw_rw})
            cross_ww = sorted({_display_slot_name(s) for s in raw_ww})
            if cross_rw or cross_ww:
                self.findings.append(
                    {
                        "rule_id": "PG-OCEMI-TRYSTAR-CTX-01",
                        "code": "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK",
                        "lineno": int(getattr(handler, "lineno", node.lineno) or 1),
                        "col_offset": int(getattr(handler, "col_offset", node.col_offset) or 0),
                        "end_lineno": int(getattr(handler, "end_lineno", getattr(handler, "lineno", 1)) or 1),
                        "end_col_offset": int(getattr(handler, "end_col_offset", getattr(handler, "col_offset", 0)) or 0),
                        "handler_index": idx,
                        "clause_kind": "except*",
                        "cross_read_after_write": cross_rw,
                        "cross_write_after_write": cross_ww,
                    }
                )
            prior_unrestored |= uw_h
            rolling_ctx_copies |= h_out_copies
            for k_a, v_a in out_a.items():
                if k_a not in base_aliases and k_a != handler.name:
                    rolling_aliases[k_a] = v_a
            for k_m, v_m in out_m.items():
                if k_m not in base_methods and k_m != handler.name:
                    rolling_methods[k_m] = v_m
            for k_f, v_f in out_f.items():
                if k_f not in base_fn_aliases and k_f != handler.name:
                    rolling_fn_aliases[k_f] = v_f
            total_reads |= {_display_slot_name(s) for s in r_h}
            total_sw |= {_display_slot_name(s) for s in sw_h}
            total_uw |= {_display_slot_name(s) for s in uw_h if _NAMED_CTX_SEP not in s}

        if node.orelse:
            r_o, sw_o, uw_o, _ = self._scan_block(
                node.orelse, base_aliases, base_methods, rolling_ctx_copies,
                inside_isolated_run=inside_isolated_run, parent_local_fns=local_fns,
                init_fn_aliases=base_fn_aliases,
            )
            total_reads |= {_display_slot_name(s) for s in r_o}
            total_sw |= {_display_slot_name(s) for s in sw_o}
            total_uw |= {_display_slot_name(s) for s in uw_o if _NAMED_CTX_SEP not in s}

        if node.finalbody:
            r_f, sw_f, uw_f, _ = self._scan_block(
                node.finalbody,
                rolling_aliases,
                rolling_methods,
                rolling_ctx_copies,
                inside_isolated_run=inside_isolated_run,
                parent_local_fns=local_fns,
                init_fn_aliases=rolling_fn_aliases,
                track_local_rebound_ctx=True,
            )
            raw_rw_f = prior_unrestored.intersection(r_f)
            raw_ww_f = prior_unrestored.intersection(sw_f | uw_f)
            cross_rw_f = sorted({_display_slot_name(s) for s in raw_rw_f})
            cross_ww_f = sorted({_display_slot_name(s) for s in raw_ww_f})
            if cross_rw_f or cross_ww_f:
                f0 = node.finalbody[0]
                self.findings.append(
                    {
                        "rule_id": "PG-OCEMI-TRYSTAR-CTX-01",
                        "code": "REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK",
                        "lineno": int(getattr(f0, "lineno", node.lineno) or 1),
                        "col_offset": int(getattr(f0, "col_offset", node.col_offset) or 0),
                        "end_lineno": int(getattr(f0, "end_lineno", getattr(f0, "lineno", 1)) or 1),
                        "end_col_offset": int(getattr(f0, "end_col_offset", getattr(f0, "col_offset", 0)) or 0),
                        "handler_index": len(node.handlers),
                        "clause_kind": "finally",
                        "cross_read_after_write": cross_rw_f,
                        "cross_write_after_write": cross_ww_f,
                    }
                )
            prior_unrestored |= uw_f
            total_reads |= {_display_slot_name(s) for s in r_f}
            total_sw |= {_display_slot_name(s) for s in sw_f}
            total_uw |= {_display_slot_name(s) for s in uw_f if _NAMED_CTX_SEP not in s}

        return total_reads, total_sw, total_uw, prior_unrestored


TryStarContextVarAuditorV23 = TryStarContextVarAuditorV2


def audit_python_trystar_v2(source: str) -> Dict[str, Any]:
    tree = ast.parse(source)
    auditor = TryStarContextVarAuditorV2()
    findings = auditor.audit_tree(tree)
    return {
        "verdict": "ACCEPT" if not findings else "REJECT",
        "violation_count": len(findings),
        "version": TRYSTAR_V2_VERSION,
        "findings": findings,
    }


def audit_python_trystar_v23(source: str) -> Dict[str, Any]:
    tree = ast.parse(source)
    auditor = TryStarContextVarAuditorV23()
    findings = auditor.audit_tree(tree)
    return {
        "verdict": "ACCEPT" if not findings else "REJECT",
        "violation_count": len(findings),
        "version": TRYSTAR_V23_VERSION,
        "findings": findings,
    }


__all__ = [
    "TRYSTAR_V2_VERSION",
    "TRYSTAR_V23_VERSION",
    "TryStarContextVarAuditorV2",
    "TryStarContextVarAuditorV23",
    "audit_python_trystar_v2",
    "audit_python_trystar_v23",
    "canonical_ctxvar_receiver",
    "canonical_ctxvar_receiver_with_deps",
    "canonical_ctxvar_receivers_with_deps",
]
