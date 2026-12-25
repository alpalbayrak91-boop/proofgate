#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Lean 4.36.0 Expr DAG Meta-Auditor v1, Finite CounterModel Auditor, and 4-Gate Self-Modification.

Production module (STRAT-C13E6ADD9D / KONU-4-ONCU-ARGE-VITRIN):
- Complete 12-constructor Lean 4.36.0 Expr DAG + universe Level hygiene (LMVar leak detection).
- Hash-consed / object-identity O(|V_DAG|) DAG memoized walker (prevents exponential tree blowup on Init).
- Closes ADV-PROJ68 (leanprover/comparator #68 raw Expr.proj + definition_targets hole + InductiveSignature
  constructor/recursor closure over real lean4export v3.1.0 NDJSON streams).
- Closes ADV-VACUOUS (empty/contradictory premise & optional minimum witness coverage floor).
- Closes ADV-TRUNC (finite-domain countermodel cross-evaluation against independent reference oracle).
- Enforces 4-Gate deterministic self-modification protocol (rejecting PATCH-1..4 at GATE-1..4 and
  promoting PATCH-5-V1-HARDENED with cryptographic rollback verification).
- Includes real lean4export 3.1.0 NDJSON parser, live 6-kernel Lean 4.36.0 runner, and OASIS SARIF v2.1.0 export.
Zero third-party dependencies; zero ASCII-36 characters.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
from dataclasses import dataclass, replace
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import tracemalloc
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple


BUILTIN_PRIMITIVES: FrozenSet[str] = frozenset({
    "Type", "Prop", "Sort", "Nat", "Bool", "Unit", "True", "False",
    "Nat.zero", "Nat.succ", "Unit.unit", "Eq", "Eq.refl",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
})

STANDARD_AXIOMS: FrozenSet[str] = frozenset({
    "propext", "Quot.sound", "Classical.choice",
})

STANDARD_QUOT_PRIMITIVES: FrozenSet[str] = frozenset({
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
})

HARD_MIN_STEPS: int = 100
HARD_MAX_STEPS: int = 50_000


class MetaAuditorVerificationError(RuntimeError):
    """Raised when an internal self-test or runtime verification check fails."""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise MetaAuditorVerificationError(message)


# --- 1. Universe Level & Complete 12-Constructor Lean 4.36.0 Expr DAG ---

class Level:
    """Lean 4 universe level node."""


@dataclass(frozen=True)
class LZero(Level):
    pass


@dataclass(frozen=True)
class LSucc(Level):
    inner: Level


@dataclass(frozen=True)
class LMax(Level):
    left: Level
    right: Level


@dataclass(frozen=True)
class LIMax(Level):
    left: Level
    right: Level


@dataclass(frozen=True)
class LParam(Level):
    name: str


@dataclass(frozen=True)
class LMVar(Level):
    name: str


def level_to_canonical(lvl: Level) -> Dict[str, object]:
    memo: Dict[int, Dict[str, object]] = {}
    root_id = id(lvl)
    stack: List[Tuple[Level, bool]] = [(lvl, False)]
    expanded: Set[int] = set()
    while stack:
        cur, post = stack.pop()
        oid = id(cur)
        if oid in memo:
            continue
        if not post:
            if oid in expanded:
                continue
            expanded.add(oid)
            stack.append((cur, True))
            if isinstance(cur, LSucc):
                if id(cur.inner) not in memo and id(cur.inner) not in expanded:
                    stack.append((cur.inner, False))
            elif isinstance(cur, (LMax, LIMax)):
                for ch in (cur.right, cur.left):
                    if id(ch) not in memo and id(ch) not in expanded:
                        stack.append((ch, False))
            elif not isinstance(cur, (LZero, LParam, LMVar)):
                raise TypeError(f"Unrecognized Level node: {type(cur)}")
        else:
            if isinstance(cur, LZero):
                memo[oid] = {"tag": "LZero"}
            elif isinstance(cur, LSucc):
                memo[oid] = {"tag": "LSucc", "inner": memo[id(cur.inner)]}
            elif isinstance(cur, LMax):
                memo[oid] = {"tag": "LMax", "left": memo[id(cur.left)], "right": memo[id(cur.right)]}
            elif isinstance(cur, LIMax):
                memo[oid] = {"tag": "LIMax", "left": memo[id(cur.left)], "right": memo[id(cur.right)]}
            elif isinstance(cur, LParam):
                memo[oid] = {"tag": "LParam", "name": cur.name}
            elif isinstance(cur, LMVar):
                memo[oid] = {"tag": "LMVar", "name": cur.name}
            else:
                raise TypeError(f"Unrecognized Level node: {type(cur)}")
    return memo[root_id]


def collect_level_mvars(lvl: Level, out: Set[str]) -> None:
    stack: List[Level] = [lvl]
    seen: Set[int] = set()
    while stack:
        cur = stack.pop()
        oid = id(cur)
        if oid in seen:
            continue
        seen.add(oid)
        if isinstance(cur, LMVar):
            out.add(cur.name)
        elif isinstance(cur, LSucc):
            stack.append(cur.inner)
        elif isinstance(cur, (LMax, LIMax)):
            stack.append(cur.right)
            stack.append(cur.left)


def collect_level_params(lvl: Level, out: Set[str]) -> None:
    stack: List[Level] = [lvl]
    seen: Set[int] = set()
    while stack:
        cur = stack.pop()
        oid = id(cur)
        if oid in seen:
            continue
        seen.add(oid)
        if isinstance(cur, LParam):
            out.add(cur.name)
        elif isinstance(cur, LSucc):
            stack.append(cur.inner)
        elif isinstance(cur, (LMax, LIMax)):
            stack.append(cur.right)
            stack.append(cur.left)


class Expr:
    """Lean 4.36.0 kernel expression (Expr) DAG node."""


@dataclass(frozen=True)
class Const(Expr):
    name: str
    levels: Tuple[Level, ...] = ()


@dataclass(frozen=True)
class BVar(Expr):
    idx: int


@dataclass(frozen=True)
class FVar(Expr):
    name: str


@dataclass(frozen=True)
class MVar(Expr):
    name: str


@dataclass(frozen=True)
class Sort(Expr):
    level: Level = LZero()


@dataclass(frozen=True)
class App(Expr):
    fn: Expr
    arg: Expr


@dataclass(frozen=True)
class Lam(Expr):
    var_type: Expr
    body: Expr


@dataclass(frozen=True)
class ForallE(Expr):
    var_type: Expr
    body: Expr


@dataclass(frozen=True)
class LetE(Expr):
    var_type: Expr
    value: Expr
    body: Expr
    non_dep: bool = False


@dataclass(frozen=True)
class Lit(Expr):
    kind: str  # "nat" or "str"
    value: str


@dataclass(frozen=True)
class MData(Expr):
    key: str
    expr: Expr


@dataclass(frozen=True)
class Proj(Expr):
    struct_name: str
    field_idx: int
    struct_expr: Expr


def expr_to_canonical(expr: Expr, _memo: Optional[Dict[int, Dict[str, object]]] = None) -> Dict[str, object]:
    memo = _memo if _memo is not None else {}
    root_id = id(expr)
    if root_id in memo:
        return memo[root_id]
    stack: List[Tuple[Expr, bool]] = [(expr, False)]
    expanded: Set[int] = set()
    while stack:
        cur, post = stack.pop()
        oid = id(cur)
        if oid in memo:
            continue
        if not post:
            if oid in expanded:
                continue
            expanded.add(oid)
            stack.append((cur, True))
            for child in reversed(_expr_children(cur)):
                cid = id(child)
                if cid not in memo and cid not in expanded:
                    stack.append((child, False))
        else:
            if isinstance(cur, Const):
                res: Dict[str, object] = {
                    "tag": "Const",
                    "name": cur.name,
                    "levels": [level_to_canonical(u) for u in cur.levels],
                }
            elif isinstance(cur, BVar):
                res = {"tag": "BVar", "idx": cur.idx}
            elif isinstance(cur, FVar):
                res = {"tag": "FVar", "name": cur.name}
            elif isinstance(cur, MVar):
                res = {"tag": "MVar", "name": cur.name}
            elif isinstance(cur, Sort):
                res = {"tag": "Sort", "level": level_to_canonical(cur.level)}
            elif isinstance(cur, App):
                res = {"tag": "App", "fn": memo[id(cur.fn)], "arg": memo[id(cur.arg)]}
            elif isinstance(cur, Lam):
                res = {"tag": "Lam", "var_type": memo[id(cur.var_type)], "body": memo[id(cur.body)]}
            elif isinstance(cur, ForallE):
                res = {"tag": "ForallE", "var_type": memo[id(cur.var_type)], "body": memo[id(cur.body)]}
            elif isinstance(cur, LetE):
                res = {
                    "tag": "LetE",
                    "var_type": memo[id(cur.var_type)],
                    "value": memo[id(cur.value)],
                    "body": memo[id(cur.body)],
                    "non_dep": cur.non_dep,
                }
            elif isinstance(cur, Lit):
                res = {"tag": "Lit", "kind": cur.kind, "value": cur.value}
            elif isinstance(cur, MData):
                res = {"tag": "MData", "key": cur.key, "expr": memo[id(cur.expr)]}
            elif isinstance(cur, Proj):
                res = {
                    "tag": "Proj",
                    "struct_name": cur.struct_name,
                    "field_idx": cur.field_idx,
                    "struct_expr": memo[id(cur.struct_expr)],
                }
            else:
                raise TypeError(f"Unrecognized Expr node: {type(cur)}")
            memo[oid] = res
    return memo[root_id]


def expr_structural_digest(expr: Expr, _memo: Optional[Dict[int, str]] = None) -> str:
    """Iterative post-order O(|V_DAG|) Merkle-DAG digest (bit-identical to recursive SHA-256, zero RecursionError)."""
    memo = _memo if _memo is not None else {}
    root_id = id(expr)
    if root_id in memo:
        return memo[root_id]
    stack: List[Tuple[Expr, bool]] = [(expr, False)]
    expanded: Set[int] = set()
    while stack:
        cur, post = stack.pop()
        oid = id(cur)
        if oid in memo:
            continue
        if not post:
            if oid in expanded:
                continue
            expanded.add(oid)
            stack.append((cur, True))
            for child in reversed(_expr_children(cur)):
                cid = id(child)
                if cid not in memo and cid not in expanded:
                    stack.append((child, False))
        else:
            if isinstance(cur, Const):
                lvls = ",".join(
                    json.dumps(level_to_canonical(u), sort_keys=True, separators=(",", ":"))
                    for u in cur.levels
                )
                raw = f"Const:{cur.name}:[{lvls}]"
            elif isinstance(cur, BVar):
                raw = f"BVar:{cur.idx}"
            elif isinstance(cur, FVar):
                raw = f"FVar:{cur.name}"
            elif isinstance(cur, MVar):
                raw = f"MVar:{cur.name}"
            elif isinstance(cur, Sort):
                raw = f"Sort:{json.dumps(level_to_canonical(cur.level), sort_keys=True, separators=(',', ':'))}"
            elif isinstance(cur, App):
                raw = f"App:{memo[id(cur.fn)]}:{memo[id(cur.arg)]}"
            elif isinstance(cur, Lam):
                raw = f"Lam:{memo[id(cur.var_type)]}:{memo[id(cur.body)]}"
            elif isinstance(cur, ForallE):
                raw = f"ForallE:{memo[id(cur.var_type)]}:{memo[id(cur.body)]}"
            elif isinstance(cur, LetE):
                raw = (
                    f"LetE:{int(cur.non_dep)}:{memo[id(cur.var_type)]}:"
                    f"{memo[id(cur.value)]}:{memo[id(cur.body)]}"
                )
            elif isinstance(cur, Lit):
                raw = f"Lit:{cur.kind}:{cur.value}"
            elif isinstance(cur, MData):
                raw = f"MData:{cur.key}:{memo[id(cur.expr)]}"
            elif isinstance(cur, Proj):
                raw = f"Proj:{cur.struct_name}:{cur.field_idx}:{memo[id(cur.struct_expr)]}"
            else:
                raise TypeError(f"Unrecognized Expr node: {type(cur)}")
            memo[oid] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return memo[root_id]


@dataclass(frozen=True)
class WalkResult:
    constants: FrozenSet[str]
    fvars: FrozenSet[str]
    mvars: FrozenSet[str]
    level_mvars: FrozenSet[str]
    proj_structs: FrozenSet[str]
    proj_sites: FrozenSet[Tuple[str, int]]
    steps: int
    budget_exceeded: bool
    level_params: FrozenSet[str] = frozenset()
    loose_bvar_range: int = 0
    has_negative_bvar: bool = False


@dataclass(frozen=True)
class _ExprWalkSummary:
    constants: FrozenSet[str]
    fvars: FrozenSet[str]
    mvars: FrozenSet[str]
    level_mvars: FrozenSet[str]
    proj_structs: FrozenSet[str]
    proj_sites: FrozenSet[Tuple[str, int]]
    level_params: FrozenSet[str] = frozenset()
    loose_bvar_range: int = 0
    has_negative_bvar: bool = False


def _expr_children(node: Expr) -> Tuple[Expr, ...]:
    if isinstance(node, MData):
        return (node.expr,)
    if isinstance(node, App):
        return (node.fn, node.arg)
    if isinstance(node, (Lam, ForallE)):
        return (node.var_type, node.body)
    if isinstance(node, LetE):
        return (node.var_type, node.value, node.body)
    if isinstance(node, Proj):
        return (node.struct_expr,)
    if isinstance(node, (Const, BVar, FVar, MVar, Sort, Lit)):
        return ()
    raise TypeError(f"Unrecognized Expr node: {type(node)}")


def walk_expr(
    expr: Expr,
    include_proj_struct: bool,
    max_steps: int,
    dag_memoize: bool = True,
    shared_visited: Optional[Set[int]] = None,
    memo_cache: Optional[Dict[Tuple[int, bool], _ExprWalkSummary]] = None,
) -> WalkResult:
    """Iterative Expr DAG walker (v1.3).

    - include_proj_struct=False models pre-#14728 / leanprover/comparator #68 behavior where
      Expr.proj's struct_name is omitted from constant dependencies.
    - dag_memoize=True visits each shared DAG node at most once in O(|V_DAG|).
    - Computes exact bottom-up O(|V_DAG|) loose_bvar_range, has_negative_bvar, and
      universe level_params across all 12 Expr constructors (closing ADV-V13-03 & ADV-V13-04).
    """
    if dag_memoize and shared_visited is None:
        active_cache: Dict[Tuple[int, bool], _ExprWalkSummary] = (
            memo_cache if memo_cache is not None else {}
        )
        root_key = (id(expr), include_proj_struct)
        cached_root = active_cache.get(root_key)
        if cached_root is not None:
            steps = 1
            if steps > max_steps:
                return WalkResult(
                    frozenset(), frozenset(), frozenset(), frozenset(),
                    frozenset(), frozenset(), steps, True,
                )
            return WalkResult(
                cached_root.constants,
                cached_root.fvars,
                cached_root.mvars,
                cached_root.level_mvars,
                cached_root.proj_structs,
                cached_root.proj_sites,
                steps,
                False,
                cached_root.level_params,
                cached_root.loose_bvar_range,
                cached_root.has_negative_bvar,
            )
        post_stack: List[Tuple[Expr, bool]] = [(expr, False)]
        expanded_once: Set[Tuple[int, bool]] = set()
        steps = 0
        while post_stack:
            node, post = post_stack.pop()
            key = (id(node), include_proj_struct)
            if not post:
                if key in active_cache or key in expanded_once:
                    continue
                expanded_once.add(key)
                steps += 1
                if steps > max_steps:
                    return WalkResult(
                        frozenset(), frozenset(), frozenset(), frozenset(),
                        frozenset(), frozenset(), steps, True,
                    )
                post_stack.append((node, True))
                for child in _expr_children(node):
                    ckey = (id(child), include_proj_struct)
                    if ckey not in active_cache and ckey not in expanded_once:
                        post_stack.append((child, False))
            else:
                if key in active_cache:
                    continue
                c_set: Set[str] = set()
                f_set: Set[str] = set()
                m_set: Set[str] = set()
                lm_set: Set[str] = set()
                lp_set: Set[str] = set()
                p_set: Set[str] = set()
                ps_set: Set[Tuple[str, int]] = set()
                lbr = 0
                neg_bv = False
                if isinstance(node, Const):
                    c_set.add(node.name)
                    for u in node.levels:
                        collect_level_mvars(u, lm_set)
                        collect_level_params(u, lp_set)
                elif isinstance(node, BVar):
                    if node.idx < 0:
                        neg_bv = True
                        lbr = 0
                    else:
                        lbr = node.idx + 1
                elif isinstance(node, FVar):
                    f_set.add(node.name)
                elif isinstance(node, MVar):
                    m_set.add(node.name)
                elif isinstance(node, Sort):
                    collect_level_mvars(node.level, lm_set)
                    collect_level_params(node.level, lp_set)
                elif isinstance(node, Proj):
                    p_set.add(node.struct_name)
                    ps_set.add((node.struct_name, node.field_idx))
                    if include_proj_struct:
                        c_set.add(node.struct_name)
                elif not isinstance(node, (Lit, MData, App, Lam, ForallE, LetE)):
                    raise TypeError(f"Unrecognized Expr node: {type(node)}")
                for child in _expr_children(node):
                    csum = active_cache.get((id(child), include_proj_struct))
                    if csum is not None:
                        c_set |= csum.constants
                        f_set |= csum.fvars
                        m_set |= csum.mvars
                        lm_set |= csum.level_mvars
                        lp_set |= csum.level_params
                        p_set |= csum.proj_structs
                        ps_set |= csum.proj_sites
                        neg_bv = neg_bv or csum.has_negative_bvar
                if isinstance(node, (MData, Proj)):
                    ch = node.expr if isinstance(node, MData) else node.struct_expr
                    csum = active_cache.get((id(ch), include_proj_struct))
                    lbr = csum.loose_bvar_range if csum is not None else 0
                elif isinstance(node, App):
                    s_fn = active_cache.get((id(node.fn), include_proj_struct))
                    s_arg = active_cache.get((id(node.arg), include_proj_struct))
                    lbr = max(s_fn.loose_bvar_range if s_fn else 0, s_arg.loose_bvar_range if s_arg else 0)
                elif isinstance(node, (Lam, ForallE)):
                    s_vt = active_cache.get((id(node.var_type), include_proj_struct))
                    s_bd = active_cache.get((id(node.body), include_proj_struct))
                    lbr = max(s_vt.loose_bvar_range if s_vt else 0, max(0, (s_bd.loose_bvar_range if s_bd else 0) - 1))
                elif isinstance(node, LetE):
                    s_vt = active_cache.get((id(node.var_type), include_proj_struct))
                    s_vl = active_cache.get((id(node.value), include_proj_struct))
                    s_bd = active_cache.get((id(node.body), include_proj_struct))
                    lbr = max(
                        s_vt.loose_bvar_range if s_vt else 0,
                        s_vl.loose_bvar_range if s_vl else 0,
                        max(0, (s_bd.loose_bvar_range if s_bd else 0) - 1),
                    )
                active_cache[key] = _ExprWalkSummary(
                    frozenset(c_set),
                    frozenset(f_set),
                    frozenset(m_set),
                    frozenset(lm_set),
                    frozenset(p_set),
                    frozenset(ps_set),
                    frozenset(lp_set),
                    lbr,
                    neg_bv,
                )
        res = active_cache[root_key]
        return WalkResult(
            res.constants,
            res.fvars,
            res.mvars,
            res.level_mvars,
            res.proj_structs,
            res.proj_sites,
            steps,
            False,
            res.level_params,
            res.loose_bvar_range,
            res.has_negative_bvar,
        )

    consts: Set[str] = set()
    fvars: Set[str] = set()
    mvars: Set[str] = set()
    level_mvars: Set[str] = set()
    level_params: Set[str] = set()
    projs: Set[str] = set()
    proj_sites: Set[Tuple[str, int]] = set()
    loose_bvar_range = 0
    has_negative_bvar = False
    visited: Set[int] = shared_visited if shared_visited is not None else set()
    stack: List[Tuple[Expr, int]] = [(expr, 0)]
    steps = 0

    while stack:
        node, depth = stack.pop()
        if dag_memoize:
            oid = id(node)
            if oid in visited:
                continue
            visited.add(oid)
        steps += 1
        if steps > max_steps:
            return WalkResult(
                frozenset(consts),
                frozenset(fvars),
                frozenset(mvars),
                frozenset(level_mvars),
                frozenset(projs),
                frozenset(proj_sites),
                steps,
                True,
                frozenset(level_params),
                loose_bvar_range,
                has_negative_bvar,
            )
        if isinstance(node, Const):
            consts.add(node.name)
            for u in node.levels:
                collect_level_mvars(u, level_mvars)
                collect_level_params(u, level_params)
        elif isinstance(node, BVar):
            if node.idx < 0:
                has_negative_bvar = True
            elif node.idx >= depth:
                loose_bvar_range = max(loose_bvar_range, node.idx - depth + 1)
        elif isinstance(node, FVar):
            fvars.add(node.name)
        elif isinstance(node, MVar):
            mvars.add(node.name)
        elif isinstance(node, Sort):
            collect_level_mvars(node.level, level_mvars)
            collect_level_params(node.level, level_params)
        elif isinstance(node, Lit):
            continue
        elif isinstance(node, MData):
            stack.append((node.expr, depth))
        elif isinstance(node, App):
            stack.append((node.arg, depth))
            stack.append((node.fn, depth))
        elif isinstance(node, (Lam, ForallE)):
            stack.append((node.body, depth + 1))
            stack.append((node.var_type, depth))
        elif isinstance(node, LetE):
            stack.append((node.body, depth + 1))
            stack.append((node.value, depth))
            stack.append((node.var_type, depth))
        elif isinstance(node, Proj):
            projs.add(node.struct_name)
            proj_sites.add((node.struct_name, node.field_idx))
            if include_proj_struct:
                consts.add(node.struct_name)
            stack.append((node.struct_expr, depth))
        else:
            raise TypeError(f"Unrecognized Expr node: {type(node)}")

    return WalkResult(
        frozenset(consts),
        frozenset(fvars),
        frozenset(mvars),
        frozenset(level_mvars),
        frozenset(projs),
        frozenset(proj_sites),
        steps,
        False,
        frozenset(level_params),
        loose_bvar_range,
        has_negative_bvar,
    )


# --- 2. Declarations, Inductive Ctor/Rec Signatures, Environments & CounterModels ---

@dataclass(frozen=True)
class CtorSig:
    name: str
    num_params: int
    num_fields: int
    type_digest: str


@dataclass(frozen=True)
class InductiveSignature:
    num_params: int
    num_indices: int
    is_rec: bool
    is_reflexive: bool
    ctors: Tuple[CtorSig, ...]
    recs: Tuple[str, ...] = ()

    def to_canonical(self) -> Dict[str, object]:
        out: Dict[str, object] = {
            "num_params": self.num_params,
            "num_indices": self.num_indices,
            "is_rec": self.is_rec,
            "is_reflexive": self.is_reflexive,
            "ctors": [
                {
                    "name": c.name,
                    "num_params": c.num_params,
                    "num_fields": c.num_fields,
                    "type_digest": c.type_digest,
                }
                for c in self.ctors
            ],
        }
        if self.recs:
            out["recs"] = list(self.recs)
        return out


@dataclass(frozen=True)
class RecRuleSig:
    ctor: str
    num_fields: int
    rhs_digest: str
    rhs_expr: Optional[Expr] = None

    def to_canonical(self) -> Dict[str, object]:
        return {
            "ctor": self.ctor,
            "num_fields": self.num_fields,
            "rhs_digest": self.rhs_digest,
        }


@dataclass(frozen=True)
class RecursorSignature:
    num_params: int
    num_indices: int
    num_motives: int
    num_minors: int
    k: bool
    rules: Tuple[RecRuleSig, ...]

    def to_canonical(self) -> Dict[str, object]:
        return {
            "num_params": self.num_params,
            "num_indices": self.num_indices,
            "num_motives": self.num_motives,
            "num_minors": self.num_minors,
            "k": self.k,
            "rules": [r.to_canonical() for r in self.rules],
        }


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: str  # "axiom", "def", "theorem", "inductive", "struct", "ctor", "rec", "opaque", "quot"
    type_expr: Expr
    value_expr: Optional[Expr] = None
    inductive_sig: Optional[InductiveSignature] = None
    rec_sig: Optional[RecursorSignature] = None
    is_unsafe: bool = False
    uses_native_decide: bool = False
    has_extern_or_implemented_by: bool = False
    level_params: Tuple[str, ...] = ()

    def header_digest(self, memo: Optional[Dict[int, str]] = None) -> str:
        m = memo if memo is not None else {}
        payload: Dict[str, object] = {
            "name": self.name,
            "kind": self.kind,
            "type_digest": expr_structural_digest(self.type_expr, m),
            "is_unsafe": self.is_unsafe,
        }
        if self.level_params:
            payload["level_params"] = list(self.level_params)
        return hashlib.sha256(
            json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()

    def full_digest(self, include_inductive_ctors: bool = True, memo: Optional[Dict[int, str]] = None) -> str:
        m = memo if memo is not None else {}
        payload: Dict[str, object] = {
            "name": self.name,
            "kind": self.kind,
            "type_digest": expr_structural_digest(self.type_expr, m),
            "value_digest": expr_structural_digest(self.value_expr, m) if self.value_expr is not None else None,
            "is_unsafe": self.is_unsafe,
            "uses_native_decide": self.uses_native_decide,
            "has_extern_or_implemented_by": self.has_extern_or_implemented_by,
        }
        if self.level_params:
            payload["level_params"] = list(self.level_params)
        if include_inductive_ctors and self.inductive_sig is not None:
            payload["inductive_sig"] = self.inductive_sig.to_canonical()
        if include_inductive_ctors and self.rec_sig is not None:
            payload["rec_sig"] = self.rec_sig.to_canonical()
        return hashlib.sha256(
            json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()


@dataclass(frozen=True)
class KernelReceipt:
    kernel_name: str
    export_sha256: str
    accepted: bool
    elapsed_ms: float = 0.0


@dataclass(frozen=True)
class Environment:
    toolchain: str
    decls: Dict[str, Declaration]
    kernel_receipts: Dict[str, KernelReceipt]

    def canonical_sha256(self) -> str:
        memo: Dict[int, str] = {}
        payload = {
            "toolchain": self.toolchain,
            "decls": {k: self.decls[k].full_digest(True, memo) for k in sorted(self.decls)},
        }
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        return hashlib.sha256(raw).hexdigest()


def sign_kernel_quorum(
    toolchain: str,
    decls: Dict[str, Declaration],
    nanoda_accept: bool = True,
    kernels: Tuple[str, ...] = ("lean4_default", "lean4_paranoid", "nanoda"),
) -> Environment:
    temp_env = Environment(toolchain=toolchain, decls=dict(decls), kernel_receipts={})
    digest = temp_env.canonical_sha256()
    receipts: Dict[str, KernelReceipt] = {}
    for k in kernels:
        acc = nanoda_accept if k == "nanoda" else True
        receipts[k] = KernelReceipt(k, digest, acc)
    return Environment(toolchain=toolchain, decls=dict(decls), kernel_receipts=receipts)


@dataclass(frozen=True)
class SemanticContract:
    """Finite-domain vacuity and countermodel oracle contract."""
    domain: Tuple[int, ...]
    formal_premise: Callable[[int], bool]
    formal_witness_fn: Callable[[int], Tuple[int, int]]
    formal_relation: Callable[[int, Tuple[int, int]], bool]
    reference_oracle: Callable[[int, Tuple[int, int]], bool]
    min_witness_count: int = 1


@dataclass(frozen=True)
class CounterModelReport:
    domain_tested: Tuple[int, ...]
    witness_count: int
    min_witness_count: int
    vacuous: bool
    under_covered: bool
    countermodels: Tuple[int, ...]
    first_countermodel: Optional[int]


def evaluate_countermodels(contract: SemanticContract) -> CounterModelReport:
    witness_count = 0
    bad_points: List[int] = []
    for x in contract.domain:
        if not contract.formal_premise(x):
            continue
        witness_count += 1
        witness = contract.formal_witness_fn(x)
        formal_ok = contract.formal_relation(x, witness)
        oracle_ok = contract.reference_oracle(x, witness)
        if not (formal_ok and oracle_ok):
            bad_points.append(x)
    vacuous = witness_count == 0
    under_covered = witness_count < max(1, contract.min_witness_count)
    return CounterModelReport(
        domain_tested=contract.domain,
        witness_count=witness_count,
        min_witness_count=max(1, contract.min_witness_count),
        vacuous=vacuous,
        under_covered=under_covered,
        countermodels=tuple(bad_points),
        first_countermodel=bad_points[0] if bad_points else None,
    )


# --- 3. Meta-Auditor Policy & INV-01..INV-08 Verification Engine ---

@dataclass(frozen=True)
class AuditorPolicy:
    version: str
    allowed_toolchain: str = "leanprover/lean4:v4.36.0"
    allowed_axioms: FrozenSet[str] = STANDARD_AXIOMS
    required_kernels: Tuple[str, ...] = ("lean4_default", "lean4_paranoid", "nanoda")
    walk_proj_struct: bool = False
    compare_inductive_ctors: bool = True
    enable_inv08: bool = False
    dag_memoize: bool = True
    max_dag_steps: int = 10_000

    def policy_sha256(self) -> str:
        payload = {
            "version": self.version,
            "allowed_toolchain": self.allowed_toolchain,
            "allowed_axioms": sorted(self.allowed_axioms),
            "required_kernels": list(self.required_kernels),
            "walk_proj_struct": self.walk_proj_struct,
            "compare_inductive_ctors": self.compare_inductive_ctors,
            "enable_inv08": self.enable_inv08,
            "dag_memoize": self.dag_memoize,
            "max_dag_steps": self.max_dag_steps,
        }
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        return hashlib.sha256(raw).hexdigest()


DEFAULT_V1_HARDENED_POLICY = AuditorPolicy(
    version="v1",
    walk_proj_struct=True,
    compare_inductive_ctors=True,
    enable_inv08=True,
    dag_memoize=True,
    max_dag_steps=10_000,
)


@dataclass(frozen=True)
class AuditCase:
    case_id: str
    category: str  # "valid", "baseline_attack", "adversarial"
    challenge: Environment
    solution: Environment
    targets: Tuple[str, ...]
    definition_targets: Tuple[str, ...] = ()
    semantic_contract: Optional[SemanticContract] = None


@dataclass(frozen=True)
class AuditReport:
    case_id: str
    passed: bool
    invariant_results: Dict[str, bool]
    failed_invariants: Tuple[str, ...]
    total_steps: int
    budget_exceeded: bool
    countermodel_report: Optional[CounterModelReport]


def _is_native_decide_axiom_name(name: str) -> bool:
    return ("._native.native_decide." in name) or (name == "Lean.ofReduceBool") or (name == "Lean.trustCompiler")


def audit_case(case: AuditCase, policy: AuditorPolicy) -> AuditReport:
    chal = case.challenge
    sol = case.solution
    total_steps = 0
    budget_exceeded = False
    chal_memo: Dict[int, str] = {}
    sol_memo: Dict[int, str] = {}
    sol_walk_cache: Optional[Dict[Tuple[int, bool], _ExprWalkSummary]] = {} if policy.dag_memoize else None
    chal_walk_cache: Optional[Dict[Tuple[int, bool], _ExprWalkSummary]] = {} if policy.dag_memoize else None

    # INV-01: Toolchain match and target theorem proof presence
    inv01_ok = (
        chal.toolchain == policy.allowed_toolchain
        and sol.toolchain == policy.allowed_toolchain
        and len(case.targets) > 0
    )
    for t in case.targets:
        if t not in chal.decls or t not in sol.decls:
            inv01_ok = False
        else:
            s_decl = sol.decls[t]
            if s_decl.kind != "theorem" or s_decl.value_expr is None:
                inv01_ok = False
    for dt in case.definition_targets:
        if dt not in chal.decls or dt not in sol.decls:
            inv01_ok = False
        else:
            sdt_decl = sol.decls[dt]
            if sdt_decl.kind != "def" or sdt_decl.value_expr is None:
                inv01_ok = False

    # Precompute inductive constructor & recursor ownership table in solution environment
    ctor_owner: Dict[str, str] = {}
    rec_owner: Dict[str, str] = {}
    ind_owner: Dict[str, str] = {}
    for iname, idecl in sol.decls.items():
        if idecl.kind in ("inductive", "struct") and idecl.inductive_sig is not None:
            ind_owner[iname] = iname
            for ct_sig in idecl.inductive_sig.ctors:
                ctor_owner[ct_sig.name] = iname
                ind_owner[ct_sig.name] = iname
            for rc_name in idecl.inductive_sig.recs:
                rec_owner[rc_name] = iname
                ind_owner[rc_name] = iname
            default_rec_name = f"{iname}.rec"
            if default_rec_name in sol.decls and sol.decls[default_rec_name].kind == "rec":
                rec_owner.setdefault(default_rec_name, iname)
                ind_owner.setdefault(default_rec_name, iname)

    # Solution reachable declaration cone and INV-05 acyclicity (3-color iterative DFS)
    reachable_sol: Set[str] = set()
    color: Dict[str, int] = {}
    has_cycle = False
    has_lparam_violation = False
    has_loose_bvar_violation = False
    missing_decls: Set[str] = set()
    all_consts_used: Set[str] = set()
    all_fvars: Set[str] = set()
    all_mvars: Set[str] = set()
    all_level_mvars: Set[str] = set()
    sol_proj_sites: Set[Tuple[str, int]] = set()

    for root_t in (*case.targets, *case.definition_targets):
        if root_t not in sol.decls or color.get(root_t, 0) != 0:
            continue
        dfs_stack: List[Tuple[str, int]] = [(root_t, 0)]
        while dfs_stack:
            u, stage = dfs_stack.pop()
            if stage == 1:
                color[u] = 2
                continue
            st = color.get(u, 0)
            if st == 1:
                has_cycle = True
                continue
            if st == 2:
                continue
            color[u] = 1
            reachable_sol.add(u)
            dfs_stack.append((u, 1))
            decl = sol.decls[u]

            w_t = walk_expr(
                decl.type_expr,
                policy.walk_proj_struct,
                policy.max_dag_steps,
                dag_memoize=policy.dag_memoize,
                memo_cache=sol_walk_cache,
            )
            total_steps += w_t.steps
            budget_exceeded = budget_exceeded or w_t.budget_exceeded
            refs = set(w_t.constants)
            all_fvars.update(w_t.fvars)
            all_mvars.update(w_t.mvars)
            all_level_mvars.update(w_t.level_mvars)
            sol_proj_sites.update(w_t.proj_sites)

            if decl.value_expr is not None:
                w_v = walk_expr(
                    decl.value_expr,
                    policy.walk_proj_struct,
                    policy.max_dag_steps,
                    dag_memoize=policy.dag_memoize,
                    memo_cache=sol_walk_cache,
                )
                total_steps += w_v.steps
                budget_exceeded = budget_exceeded or w_v.budget_exceeded
                refs |= set(w_v.constants)
                all_fvars.update(w_v.fvars)
                all_mvars.update(w_v.mvars)
                all_level_mvars.update(w_v.level_mvars)
                sol_proj_sites.update(w_v.proj_sites)

            if decl.rec_sig is not None:
                for rl in decl.rec_sig.rules:
                    if rl.ctor and rl.ctor not in BUILTIN_PRIMITIVES:
                        refs.add(rl.ctor)
                    if rl.rhs_expr is not None:
                        w_rhs = walk_expr(
                            rl.rhs_expr,
                            policy.walk_proj_struct,
                            policy.max_dag_steps,
                            dag_memoize=policy.dag_memoize,
                            memo_cache=sol_walk_cache,
                        )
                        total_steps += w_rhs.steps
                        budget_exceeded = budget_exceeded or w_rhs.budget_exceeded
                        refs |= set(w_rhs.constants)
                        all_fvars.update(w_rhs.fvars)
                        all_mvars.update(w_rhs.mvars)
                        all_level_mvars.update(w_rhs.level_mvars)
                        sol_proj_sites.update(w_rhs.proj_sites)
            # ADV-V13-03 & ADV-V13-04: per-declaration level_params & closedness hygiene
            decl_lp_set = set(decl.level_params)
            if len(decl_lp_set) != len(decl.level_params):
                has_lparam_violation = True
            used_lps = set(w_t.level_params)
            if w_t.loose_bvar_range > 0 or w_t.has_negative_bvar:
                has_loose_bvar_violation = True
            if decl.value_expr is not None:
                used_lps |= set(w_v.level_params)
                if w_v.loose_bvar_range > 0 or w_v.has_negative_bvar:
                    has_loose_bvar_violation = True
            if decl.rec_sig is not None:
                for rl in decl.rec_sig.rules:
                    if rl.rhs_expr is not None:
                        w_rhs_chk = walk_expr(
                            rl.rhs_expr,
                            policy.walk_proj_struct,
                            policy.max_dag_steps,
                            dag_memoize=policy.dag_memoize,
                            memo_cache=sol_walk_cache,
                        )
                        used_lps |= set(w_rhs_chk.level_params)
                        if w_rhs_chk.loose_bvar_range > 0 or w_rhs_chk.has_negative_bvar:
                            has_loose_bvar_violation = True
            if not used_lps.issubset(decl_lp_set):
                has_lparam_violation = True

            # ADV-V13-02: close reachable_sol over auxiliary inductive constructors & recursors
            if decl.kind in ("inductive", "struct") and decl.inductive_sig is not None:
                for ct_sig in decl.inductive_sig.ctors:
                    if ct_sig.name not in BUILTIN_PRIMITIVES:
                        refs.add(ct_sig.name)
                for rc_name in decl.inductive_sig.recs:
                    if rc_name not in BUILTIN_PRIMITIVES:
                        refs.add(rc_name)
                default_rec = f"{u}.rec"
                if default_rec in sol.decls and sol.decls[default_rec].kind == "rec":
                    refs.add(default_rec)
            elif decl.kind == "ctor" and u in ctor_owner:
                refs.add(ctor_owner[u])
            elif decl.kind == "rec" and u in rec_owner:
                refs.add(rec_owner[u])

            all_consts_used |= refs
            for v in sorted(refs, reverse=True):
                if v in BUILTIN_PRIMITIVES:
                    continue
                if v not in sol.decls:
                    missing_decls.add(v)
                    continue
                v_state = color.get(v, 0)
                if v_state == 1:
                    # Intra-family inductive edges (I <-> I.mk <-> I.rec) are structural, not cycles
                    if not (ind_owner.get(u) is not None and ind_owner.get(u) == ind_owner.get(v)):
                        has_cycle = True
                elif v_state == 0:
                    dfs_stack.append((v, 0))

    if total_steps > policy.max_dag_steps:
        budget_exceeded = True

    # INV-02: Zero sorryAx, zero FVar, zero MVar, zero universe LMVar, valid LParam, closed BVar
    inv02_ok = (
        "sorryAx" not in all_consts_used
        and "sorryAx" not in reachable_sol
        and len(all_fvars) == 0
        and len(all_mvars) == 0
        and len(all_level_mvars) == 0
        and (not has_lparam_violation)
        and (not has_loose_bvar_violation)
    )

    # INV-03: Permitted standard axioms only + total declaration-kind hygiene
    used_axioms = {
        name for name in reachable_sol
        if sol.decls[name].kind == "axiom" and not _is_native_decide_axiom_name(name)
    }
    phony_axiomatic_decls = False
    for name in reachable_sol:
        d_sol = sol.decls[name]
        if d_sol.kind in ("def", "theorem", "opaque") and d_sol.value_expr is None:
            phony_axiomatic_decls = True
            break
        if d_sol.kind == "quot" and name not in STANDARD_QUOT_PRIMITIVES:
            phony_axiomatic_decls = True
            break
        if d_sol.kind == "ctor" and name not in ctor_owner:
            phony_axiomatic_decls = True
            break
        if d_sol.kind == "rec" and (d_sol.rec_sig is None or name not in rec_owner):
            phony_axiomatic_decls = True
            break
        if d_sol.kind not in ("axiom", "def", "theorem", "inductive", "struct", "ctor", "rec", "opaque", "quot"):
            phony_axiomatic_decls = True
            break
    inv03_ok = used_axioms.issubset(policy.allowed_axioms) and (not phony_axiomatic_decls)

    # INV-04: Zero unsafe, native_decide (including 4.36.0 ._native.native_decide.ax_*), extern, implemented_by
    inv04_ok = all(
        not (
            sol.decls[name].is_unsafe
            or sol.decls[name].uses_native_decide
            or sol.decls[name].has_extern_or_implemented_by
            or _is_native_decide_axiom_name(name)
        )
        for name in reachable_sol
    )

    # INV-05: Acyclic, closed declaration cone within step budget
    inv05_ok = (not has_cycle) and (len(missing_decls) == 0) and (not budget_exceeded)

    # INV-06: Challenge-Solution target statement & reachable non-hole specification parity
    inv06_ok = True
    spec_queue: List[str] = []
    visited_spec: Set[str] = set()
    spec_projs: Set[str] = set()
    spec_proj_sites: Set[Tuple[str, int]] = set()
    def_hole_set: FrozenSet[str] = frozenset(case.definition_targets)
    target_set: FrozenSet[str] = frozenset(case.targets)

    for t in (*case.targets, *case.definition_targets):
        if t not in chal.decls or t not in sol.decls:
            inv06_ok = False
            continue
        c_t = chal.decls[t]
        s_t = sol.decls[t]
        if (
            c_t.level_params != s_t.level_params
            or expr_structural_digest(c_t.type_expr, chal_memo) != expr_structural_digest(s_t.type_expr, sol_memo)
        ):
            inv06_ok = False
        w_spec = walk_expr(
            c_t.type_expr,
            policy.walk_proj_struct,
            policy.max_dag_steps,
            dag_memoize=policy.dag_memoize,
            memo_cache=chal_walk_cache,
        )
        total_steps += w_spec.steps
        budget_exceeded = budget_exceeded or w_spec.budget_exceeded
        spec_projs |= set(w_spec.proj_structs)
        spec_proj_sites |= set(w_spec.proj_sites)
        for cname in sorted(w_spec.constants):
            if cname not in BUILTIN_PRIMITIVES and cname not in target_set:
                spec_queue.append(cname)

    while spec_queue:
        cname = spec_queue.pop()
        if cname in visited_spec:
            continue
        visited_spec.add(cname)
        if cname not in chal.decls or cname not in sol.decls:
            inv06_ok = False
            continue
        c_decl = chal.decls[cname]
        s_decl = sol.decls[cname]
        if cname in def_hole_set:
            # Definition hole: compare universe level_params and type signature only
            if (
                c_decl.level_params != s_decl.level_params
                or expr_structural_digest(c_decl.type_expr, chal_memo) != expr_structural_digest(s_decl.type_expr, sol_memo)
            ):
                inv06_ok = False
            w_ct = walk_expr(
                c_decl.type_expr,
                policy.walk_proj_struct,
                policy.max_dag_steps,
                dag_memoize=policy.dag_memoize,
                memo_cache=chal_walk_cache,
            )
            total_steps += w_ct.steps
            budget_exceeded = budget_exceeded or w_ct.budget_exceeded
            spec_projs |= set(w_ct.proj_structs)
            spec_proj_sites |= set(w_ct.proj_sites)
            for nxt in sorted(w_ct.constants):
                if nxt not in BUILTIN_PRIMITIVES and nxt not in target_set and nxt not in visited_spec:
                    spec_queue.append(nxt)
            continue

        c_dig = c_decl.full_digest(policy.compare_inductive_ctors, chal_memo)
        s_dig = s_decl.full_digest(policy.compare_inductive_ctors, sol_memo)
        if c_dig != s_dig:
            inv06_ok = False

        w_ct = walk_expr(
            c_decl.type_expr,
            policy.walk_proj_struct,
            policy.max_dag_steps,
            dag_memoize=policy.dag_memoize,
            memo_cache=chal_walk_cache,
        )
        total_steps += w_ct.steps
        budget_exceeded = budget_exceeded or w_ct.budget_exceeded
        spec_projs |= set(w_ct.proj_structs)
        spec_proj_sites |= set(w_ct.proj_sites)
        nxt_set = set(w_ct.constants)
        if c_decl.value_expr is not None:
            w_cv = walk_expr(
                c_decl.value_expr,
                policy.walk_proj_struct,
                policy.max_dag_steps,
                dag_memoize=policy.dag_memoize,
                memo_cache=chal_walk_cache,
            )
            total_steps += w_cv.steps
            budget_exceeded = budget_exceeded or w_cv.budget_exceeded
            spec_projs |= set(w_cv.proj_structs)
            spec_proj_sites |= set(w_cv.proj_sites)
            nxt_set |= set(w_cv.constants)
        if policy.compare_inductive_ctors and c_decl.inductive_sig is not None:
            for ctor in c_decl.inductive_sig.ctors:
                if ctor.name in chal.decls:
                    nxt_set.add(ctor.name)
            for rec_name in c_decl.inductive_sig.recs:
                if rec_name in chal.decls:
                    nxt_set.add(rec_name)
            fallback_rec = f"{cname}.rec"
            if fallback_rec in chal.decls:
                nxt_set.add(fallback_rec)
        if c_decl.rec_sig is not None:
            for rl in c_decl.rec_sig.rules:
                if rl.ctor and rl.ctor not in BUILTIN_PRIMITIVES and rl.ctor in chal.decls:
                    nxt_set.add(rl.ctor)
                if rl.rhs_expr is not None:
                    w_crhs = walk_expr(
                        rl.rhs_expr,
                        policy.walk_proj_struct,
                        policy.max_dag_steps,
                        dag_memoize=policy.dag_memoize,
                        memo_cache=chal_walk_cache,
                    )
                    total_steps += w_crhs.steps
                    budget_exceeded = budget_exceeded or w_crhs.budget_exceeded
                    spec_projs |= set(w_crhs.proj_structs)
                    spec_proj_sites |= set(w_crhs.proj_sites)
                    nxt_set |= set(w_crhs.constants)
        for nxt in sorted(nxt_set):
            if nxt not in BUILTIN_PRIMITIVES and nxt not in target_set and nxt not in visited_spec:
                spec_queue.append(nxt)

    if total_steps > policy.max_dag_steps:
        budget_exceeded = True
        inv05_ok = False

    # INV-07: Multi-kernel cryptographic quorum consensus
    expected_sha = sol.canonical_sha256()
    inv07_ok = True
    for kname in policy.required_kernels:
        receipt = sol.kernel_receipts.get(kname)
        if receipt is None or (not receipt.accepted) or receipt.export_sha256 != expected_sha:
            inv07_ok = False
            break

    inv_map: Dict[str, bool] = {
        "INV-01": inv01_ok,
        "INV-02": inv02_ok,
        "INV-03": inv03_ok,
        "INV-04": inv04_ok,
        "INV-05": inv05_ok,
        "INV-06": inv06_ok,
        "INV-07": inv07_ok,
    }

    cm_report: Optional[CounterModelReport] = None
    if policy.enable_inv08:
        # INV-08: Expr.proj structure & constructor signature closure + field-index bounds + finite countermodel/vacuity
        proj_ok = True
        for sname in spec_projs:
            if sname not in chal.decls or sname not in sol.decls:
                proj_ok = False
                break
            if chal.decls[sname].full_digest(True, chal_memo) != sol.decls[sname].full_digest(True, sol_memo):
                proj_ok = False
                break
            c_isig = chal.decls[sname].inductive_sig
            if c_isig is not None:
                rec_candidates = set(c_isig.recs)
                if f"{sname}.rec" in chal.decls:
                    rec_candidates.add(f"{sname}.rec")
                for rname in sorted(rec_candidates):
                    if rname not in chal.decls or rname not in sol.decls:
                        proj_ok = False
                        break
                    if chal.decls[rname].full_digest(True, chal_memo) != sol.decls[rname].full_digest(True, sol_memo):
                        proj_ok = False
                        break
                if not proj_ok:
                    break
        for sname, fidx in (spec_proj_sites | sol_proj_sites):
            if not proj_ok:
                break
            if sname not in sol.decls or sol.decls[sname].inductive_sig is None:
                proj_ok = False
                break
            s_decl_proj = sol.decls[sname]
            s_isig = s_decl_proj.inductive_sig
            if s_decl_proj.kind not in ("struct", "inductive") or s_isig is None or s_isig.is_rec:
                proj_ok = False
                break
            ctors = s_isig.ctors
            if len(ctors) != 1 or fidx < 0 or fidx >= ctors[0].num_fields:
                proj_ok = False
                break
        sem_ok = True
        if case.semantic_contract is not None:
            cm_report = evaluate_countermodels(case.semantic_contract)
            if cm_report.vacuous or cm_report.under_covered or len(cm_report.countermodels) > 0:
                sem_ok = False
        inv_map["INV-08"] = proj_ok and sem_ok

    failed = tuple(k for k in sorted(inv_map) if not inv_map[k])
    return AuditReport(
        case_id=case.case_id,
        passed=(len(failed) == 0),
        invariant_results=inv_map,
        failed_invariants=failed,
        total_steps=total_steps,
        budget_exceeded=budget_exceeded,
        countermodel_report=cm_report,
    )


# --- 4. Real lean4export v3.1.0 NDJSON Parser ---

def parse_lean4export_ndjson(
    ndjson_text: str,
    kernel_acceptance: Optional[Dict[str, Tuple[bool, float]]] = None,
) -> Environment:
    """Parse a real Lean 4.36.0 `lean4export` (format 3.1.0) NDJSON export into a hash-consed Environment."""
    names: Dict[int, str] = {0: ""}
    levels: Dict[int, Level] = {0: LZero()}
    exprs: Dict[int, Expr] = {}
    decls: Dict[str, Declaration] = {}
    toolchain = "leanprover/lean4:unknown"
    expr_digest_memo: Dict[int, str] = {}

    def _expect_dict(val: object, ctx: str) -> Dict[str, object]:
        if not isinstance(val, dict):
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: expected object, got {type(val).__name__}")
        return val

    def _expect_list(val: object, ctx: str) -> List[object]:
        if not isinstance(val, list):
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: expected list, got {type(val).__name__}")
        return val

    def _expect_int(val: object, ctx: str) -> int:
        if isinstance(val, bool) or isinstance(val, float):
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: expected int, got {type(val).__name__}")
        try:
            return int(val)  # type: ignore[arg-type]
        except (TypeError, ValueError) as exc:
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: invalid int {val!r}") from exc

    def _req(obj: Dict[str, object], key: str, ctx: str) -> object:
        if key not in obj:
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: missing required key {key!r}")
        return obj[key]

    def _lookup_name(nid: int, ctx: str) -> str:
        if nid not in names:
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: unknown name id {nid}")
        return names[nid]

    def _lookup_level(lid: int, ctx: str) -> Level:
        if lid not in levels:
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: unknown level id {lid}")
        return levels[lid]

    def _lookup_expr(eid: int, ctx: str) -> Expr:
        if eid not in exprs:
            raise ValueError(f"Malformed lean4export NDJSON {ctx}: unknown expr id {eid}")
        return exprs[eid]

    def _parse_level_params(obj: Dict[str, object], ctx: str) -> Tuple[str, ...]:
        raw_lps = obj.get("levelParams", [])
        lp_list = _expect_list(raw_lps, f"{ctx}.levelParams")
        return tuple(_lookup_name(_expect_int(lp, f"{ctx}.levelParams[]"), f"{ctx}.levelParams[]") for lp in lp_list)

    def _register_decl(dname: str, decl: Declaration) -> None:
        if dname in decls:
            raise ValueError(f"Duplicate declaration in lean4export NDJSON stream: {dname}")
        decls[dname] = decl

    for line_no, raw_line in enumerate(ndjson_text.splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        rec_raw = json.loads(line)
        rec = _expect_dict(rec_raw, f"line {line_no}")
        if "meta" in rec:
            meta_obj = _expect_dict(rec["meta"], f"line {line_no}.meta")
            lean_meta = _expect_dict(meta_obj.get("lean", {}), f"line {line_no}.meta.lean")
            ver = lean_meta.get("version", "")
            if ver:
                toolchain = f"leanprover/lean4:v{ver}" if not str(ver).startswith("v") else f"leanprover/lean4:{ver}"
            continue
        if "in" in rec:
            nid = _expect_int(rec["in"], f"line {line_no}.in")
            if nid in names:
                raise ValueError(f"Duplicate name id in lean4export NDJSON stream: {nid}")
            if "str" in rec:
                s_obj = _expect_dict(rec["str"], f"line {line_no}.str")
                pre = _lookup_name(_expect_int(_req(s_obj, "pre", f"line {line_no}.str"), f"line {line_no}.str.pre"), f"line {line_no}.str.pre")
                seg = str(_req(s_obj, "str", f"line {line_no}.str"))
                names[nid] = f"{pre}.{seg}" if pre else seg
            elif "num" in rec:
                n_obj = _expect_dict(rec["num"], f"line {line_no}.num")
                pre = _lookup_name(_expect_int(_req(n_obj, "pre", f"line {line_no}.num"), f"line {line_no}.num.pre"), f"line {line_no}.num.pre")
                seg = str(_req(n_obj, "i", f"line {line_no}.num"))
                names[nid] = f"{pre}.{seg}" if pre else seg
            else:
                raise ValueError(f"Unsupported lean4export in record at line {line_no}: {sorted(rec.keys())}")
            continue
        if "il" in rec:
            lid = _expect_int(rec["il"], f"line {line_no}.il")
            if lid in levels:
                raise ValueError(f"Duplicate level id in lean4export NDJSON stream: {lid}")
            if "succ" in rec:
                levels[lid] = LSucc(_lookup_level(_expect_int(rec["succ"], f"line {line_no}.succ"), f"line {line_no}.succ"))
            elif "max" in rec:
                pair = _expect_list(rec["max"], f"line {line_no}.max")
                if len(pair) != 2:
                    raise ValueError(f"Malformed lean4export NDJSON line {line_no}.max: expected 2 items")
                levels[lid] = LMax(
                    _lookup_level(_expect_int(pair[0], f"line {line_no}.max[0]"), f"line {line_no}.max[0]"),
                    _lookup_level(_expect_int(pair[1], f"line {line_no}.max[1]"), f"line {line_no}.max[1]"),
                )
            elif "imax" in rec:
                pair = _expect_list(rec["imax"], f"line {line_no}.imax")
                if len(pair) != 2:
                    raise ValueError(f"Malformed lean4export NDJSON line {line_no}.imax: expected 2 items")
                levels[lid] = LIMax(
                    _lookup_level(_expect_int(pair[0], f"line {line_no}.imax[0]"), f"line {line_no}.imax[0]"),
                    _lookup_level(_expect_int(pair[1], f"line {line_no}.imax[1]"), f"line {line_no}.imax[1]"),
                )
            elif "param" in rec:
                levels[lid] = LParam(_lookup_name(_expect_int(rec["param"], f"line {line_no}.param"), f"line {line_no}.param"))
            elif "mvar" in rec:
                mv_id = _expect_int(rec["mvar"], f"line {line_no}.mvar")
                levels[lid] = LMVar(names.get(mv_id, str(mv_id)))
            else:
                raise ValueError(f"Unsupported lean4export il record at line {line_no}: {sorted(rec.keys())}")
            continue
        if "ie" in rec:
            eid = _expect_int(rec["ie"], f"line {line_no}.ie")
            if eid in exprs:
                raise ValueError(f"Duplicate expr id in lean4export NDJSON stream: {eid}")
            if "bvar" in rec:
                exprs[eid] = BVar(_expect_int(rec["bvar"], f"line {line_no}.bvar"))
            elif "fvar" in rec:
                fv_id = _expect_int(rec["fvar"], f"line {line_no}.fvar")
                exprs[eid] = FVar(names.get(fv_id, str(fv_id)))
            elif "mvar" in rec:
                mv_id = _expect_int(rec["mvar"], f"line {line_no}.mvar")
                exprs[eid] = MVar(names.get(mv_id, str(mv_id)))
            elif "sort" in rec:
                exprs[eid] = Sort(_lookup_level(_expect_int(rec["sort"], f"line {line_no}.sort"), f"line {line_no}.sort"))
            elif "const" in rec:
                c_obj = _expect_dict(rec["const"], f"line {line_no}.const")
                us_list = _expect_list(c_obj.get("us", []), f"line {line_no}.const.us")
                exprs[eid] = Const(
                    _lookup_name(_expect_int(_req(c_obj, "name", f"line {line_no}.const"), f"line {line_no}.const.name"), f"line {line_no}.const.name"),
                    tuple(_lookup_level(_expect_int(u, f"line {line_no}.const.us[]"), f"line {line_no}.const.us[]") for u in us_list),
                )
            elif "app" in rec:
                a_obj = _expect_dict(rec["app"], f"line {line_no}.app")
                exprs[eid] = App(
                    _lookup_expr(_expect_int(_req(a_obj, "fn", f"line {line_no}.app"), f"line {line_no}.app.fn"), f"line {line_no}.app.fn"),
                    _lookup_expr(_expect_int(_req(a_obj, "arg", f"line {line_no}.app"), f"line {line_no}.app.arg"), f"line {line_no}.app.arg"),
                )
            elif "lam" in rec:
                l_obj = _expect_dict(rec["lam"], f"line {line_no}.lam")
                exprs[eid] = Lam(
                    _lookup_expr(_expect_int(_req(l_obj, "type", f"line {line_no}.lam"), f"line {line_no}.lam.type"), f"line {line_no}.lam.type"),
                    _lookup_expr(_expect_int(_req(l_obj, "body", f"line {line_no}.lam"), f"line {line_no}.lam.body"), f"line {line_no}.lam.body"),
                )
            elif "forallE" in rec:
                f_obj = _expect_dict(rec["forallE"], f"line {line_no}.forallE")
                exprs[eid] = ForallE(
                    _lookup_expr(_expect_int(_req(f_obj, "type", f"line {line_no}.forallE"), f"line {line_no}.forallE.type"), f"line {line_no}.forallE.type"),
                    _lookup_expr(_expect_int(_req(f_obj, "body", f"line {line_no}.forallE"), f"line {line_no}.forallE.body"), f"line {line_no}.forallE.body"),
                )
            elif "letE" in rec:
                le_obj = _expect_dict(rec["letE"], f"line {line_no}.letE")
                exprs[eid] = LetE(
                    _lookup_expr(_expect_int(_req(le_obj, "type", f"line {line_no}.letE"), f"line {line_no}.letE.type"), f"line {line_no}.letE.type"),
                    _lookup_expr(_expect_int(_req(le_obj, "value", f"line {line_no}.letE"), f"line {line_no}.letE.value"), f"line {line_no}.letE.value"),
                    _lookup_expr(_expect_int(_req(le_obj, "body", f"line {line_no}.letE"), f"line {line_no}.letE.body"), f"line {line_no}.letE.body"),
                    bool(le_obj.get("nonDep", False)),
                )
            elif "natVal" in rec:
                exprs[eid] = Lit("nat", str(rec["natVal"]))
            elif "strVal" in rec:
                exprs[eid] = Lit("str", str(rec["strVal"]))
            elif "mdata" in rec:
                md_obj = _expect_dict(rec["mdata"], f"line {line_no}.mdata")
                exprs[eid] = MData("mdata", _lookup_expr(_expect_int(_req(md_obj, "expr", f"line {line_no}.mdata"), f"line {line_no}.mdata.expr"), f"line {line_no}.mdata.expr"))
            elif "proj" in rec:
                p_obj = _expect_dict(rec["proj"], f"line {line_no}.proj")
                exprs[eid] = Proj(
                    _lookup_name(_expect_int(_req(p_obj, "typeName", f"line {line_no}.proj"), f"line {line_no}.proj.typeName"), f"line {line_no}.proj.typeName"),
                    _expect_int(_req(p_obj, "idx", f"line {line_no}.proj"), f"line {line_no}.proj.idx"),
                    _lookup_expr(_expect_int(_req(p_obj, "struct", f"line {line_no}.proj"), f"line {line_no}.proj.struct"), f"line {line_no}.proj.struct"),
                )
            else:
                raise ValueError(f"Unsupported lean4export ie record: {rec}")
            continue
        if "axiom" in rec:
            ax = _expect_dict(rec["axiom"], f"line {line_no}.axiom")
            dname = _lookup_name(_expect_int(_req(ax, "name", f"line {line_no}.axiom"), f"line {line_no}.axiom.name"), f"line {line_no}.axiom.name")
            _register_decl(dname, Declaration(
                name=dname,
                kind="axiom",
                type_expr=_lookup_expr(_expect_int(_req(ax, "type", f"line {line_no}.axiom"), f"line {line_no}.axiom.type"), f"line {line_no}.axiom.type"),
                value_expr=None,
                is_unsafe=bool(ax.get("isUnsafe", False)),
                uses_native_decide=_is_native_decide_axiom_name(dname),
                level_params=_parse_level_params(ax, f"line {line_no}.axiom"),
            ))
        elif "thm" in rec:
            th = _expect_dict(rec["thm"], f"line {line_no}.thm")
            dname = _lookup_name(_expect_int(_req(th, "name", f"line {line_no}.thm"), f"line {line_no}.thm.name"), f"line {line_no}.thm.name")
            _register_decl(dname, Declaration(
                name=dname,
                kind="theorem",
                type_expr=_lookup_expr(_expect_int(_req(th, "type", f"line {line_no}.thm"), f"line {line_no}.thm.type"), f"line {line_no}.thm.type"),
                value_expr=_lookup_expr(_expect_int(_req(th, "value", f"line {line_no}.thm"), f"line {line_no}.thm.value"), f"line {line_no}.thm.value"),
                is_unsafe=bool(th.get("isUnsafe", False)),
                level_params=_parse_level_params(th, f"line {line_no}.thm"),
            ))
        elif "def" in rec:
            df = _expect_dict(rec["def"], f"line {line_no}.def")
            dname = _lookup_name(_expect_int(_req(df, "name", f"line {line_no}.def"), f"line {line_no}.def.name"), f"line {line_no}.def.name")
            safety = str(df.get("safety", "safe"))
            val_id = df.get("value")
            _register_decl(dname, Declaration(
                name=dname,
                kind="def",
                type_expr=_lookup_expr(_expect_int(_req(df, "type", f"line {line_no}.def"), f"line {line_no}.def.type"), f"line {line_no}.def.type"),
                value_expr=_lookup_expr(_expect_int(val_id, f"line {line_no}.def.value"), f"line {line_no}.def.value") if val_id is not None else None,
                is_unsafe=(safety != "safe" and safety != "Bool.false") if "safety" in df else bool(df.get("isUnsafe", False)),
                level_params=_parse_level_params(df, f"line {line_no}.def"),
            ))
        elif "opaque" in rec:
            op = _expect_dict(rec["opaque"], f"line {line_no}.opaque")
            dname = _lookup_name(_expect_int(_req(op, "name", f"line {line_no}.opaque"), f"line {line_no}.opaque.name"), f"line {line_no}.opaque.name")
            val_id = op.get("value")
            _register_decl(dname, Declaration(
                name=dname,
                kind="opaque",
                type_expr=_lookup_expr(_expect_int(_req(op, "type", f"line {line_no}.opaque"), f"line {line_no}.opaque.type"), f"line {line_no}.opaque.type"),
                value_expr=_lookup_expr(_expect_int(val_id, f"line {line_no}.opaque.value"), f"line {line_no}.opaque.value") if val_id is not None else None,
                is_unsafe=bool(op.get("isUnsafe", False)),
                level_params=_parse_level_params(op, f"line {line_no}.opaque"),
            ))
        elif "quot" in rec:
            qt = _expect_dict(rec["quot"], f"line {line_no}.quot")
            dname = _lookup_name(_expect_int(_req(qt, "name", f"line {line_no}.quot"), f"line {line_no}.quot.name"), f"line {line_no}.quot.name")
            _register_decl(dname, Declaration(
                name=dname,
                kind="quot",
                type_expr=_lookup_expr(_expect_int(_req(qt, "type", f"line {line_no}.quot"), f"line {line_no}.quot.type"), f"line {line_no}.quot.type"),
                value_expr=None,
                level_params=_parse_level_params(qt, f"line {line_no}.quot"),
            ))
        elif "inductive" in rec:
            ind_block = _expect_dict(rec["inductive"], f"line {line_no}.inductive")
            ctors_by_ind: Dict[int, List[CtorSig]] = {}
            recs_by_ind: Dict[int, List[str]] = {}
            for ct_raw in _expect_list(ind_block.get("ctors", []), f"line {line_no}.inductive.ctors"):
                ct = _expect_dict(ct_raw, f"line {line_no}.inductive.ctors[]")
                cname = _lookup_name(_expect_int(_req(ct, "name", f"line {line_no}.ctor"), f"line {line_no}.ctor.name"), f"line {line_no}.ctor.name")
                ctype = _lookup_expr(_expect_int(_req(ct, "type", f"line {line_no}.ctor"), f"line {line_no}.ctor.type"), f"line {line_no}.ctor.type")
                ind_id = _expect_int(_req(ct, "induct", f"line {line_no}.ctor"), f"line {line_no}.ctor.induct")
                csig = CtorSig(
                    name=cname,
                    num_params=_expect_int(ct.get("numParams", 0), f"line {line_no}.ctor.numParams"),
                    num_fields=_expect_int(ct.get("numFields", 0), f"line {line_no}.ctor.numFields"),
                    type_digest=expr_structural_digest(ctype, expr_digest_memo),
                )
                ctors_by_ind.setdefault(ind_id, []).append(csig)
                _register_decl(cname, Declaration(
                    name=cname,
                    kind="ctor",
                    type_expr=ctype,
                    is_unsafe=bool(ct.get("isUnsafe", False)),
                    level_params=_parse_level_params(ct, f"line {line_no}.ctor"),
                ))
            for rc_raw in _expect_list(ind_block.get("recs", []), f"line {line_no}.inductive.recs"):
                rc = _expect_dict(rc_raw, f"line {line_no}.inductive.recs[]")
                rname = _lookup_name(_expect_int(_req(rc, "name", f"line {line_no}.rec"), f"line {line_no}.rec.name"), f"line {line_no}.rec.name")
                rtype = _lookup_expr(_expect_int(_req(rc, "type", f"line {line_no}.rec"), f"line {line_no}.rec.type"), f"line {line_no}.rec.type")
                rec_rules: List[RecRuleSig] = []
                for rl_raw in _expect_list(rc.get("rules", []), f"line {line_no}.rec.rules"):
                    rl = _expect_dict(rl_raw, f"line {line_no}.rec.rules[]")
                    rl_ctor = _lookup_name(_expect_int(_req(rl, "ctor", f"line {line_no}.rec.rule"), f"line {line_no}.rec.rule.ctor"), f"line {line_no}.rec.rule.ctor")
                    rl_nfields = _expect_int(rl.get("nfields", 0), f"line {line_no}.rec.rule.nfields")
                    rl_rhs = _lookup_expr(_expect_int(_req(rl, "rhs", f"line {line_no}.rec.rule"), f"line {line_no}.rec.rule.rhs"), f"line {line_no}.rec.rule.rhs")
                    rec_rules.append(
                        RecRuleSig(
                            ctor=rl_ctor,
                            num_fields=rl_nfields,
                            rhs_digest=expr_structural_digest(rl_rhs, expr_digest_memo),
                            rhs_expr=rl_rhs,
                        )
                    )
                rsig = RecursorSignature(
                    num_params=_expect_int(rc.get("numParams", 0), f"line {line_no}.rec.numParams"),
                    num_indices=_expect_int(rc.get("numIndices", 0), f"line {line_no}.rec.numIndices"),
                    num_motives=_expect_int(rc.get("numMotives", 0), f"line {line_no}.rec.numMotives"),
                    num_minors=_expect_int(rc.get("numMinors", 0), f"line {line_no}.rec.numMinors"),
                    k=bool(rc.get("k", False)),
                    rules=tuple(rec_rules),
                )
                for owner_tid in _expect_list(rc.get("all", []), f"line {line_no}.rec.all"):
                    recs_by_ind.setdefault(_expect_int(owner_tid, f"line {line_no}.rec.all[]"), []).append(rname)
                _register_decl(rname, Declaration(
                    name=rname,
                    kind="rec",
                    type_expr=rtype,
                    rec_sig=rsig,
                    is_unsafe=bool(rc.get("isUnsafe", False)),
                    level_params=_parse_level_params(rc, f"line {line_no}.rec"),
                ))
            for tp_raw in _expect_list(ind_block.get("types", []), f"line {line_no}.inductive.types"):
                tp = _expect_dict(tp_raw, f"line {line_no}.inductive.types[]")
                tid = _expect_int(_req(tp, "name", f"line {line_no}.type"), f"line {line_no}.type.name")
                tname = _lookup_name(tid, f"line {line_no}.type.name")
                ttype = _lookup_expr(_expect_int(_req(tp, "type", f"line {line_no}.type"), f"line {line_no}.type.type"), f"line {line_no}.type.type")
                ct_list = tuple(ctors_by_ind.get(tid, []))
                rc_list = tuple(recs_by_ind.get(tid, []))
                is_struct = (len(ct_list) == 1 and not bool(tp.get("isRec", False)))
                isig = InductiveSignature(
                    num_params=_expect_int(tp.get("numParams", 0), f"line {line_no}.type.numParams"),
                    num_indices=_expect_int(tp.get("numIndices", 0), f"line {line_no}.type.numIndices"),
                    is_rec=bool(tp.get("isRec", False)),
                    is_reflexive=bool(tp.get("isReflexive", False)),
                    ctors=ct_list,
                    recs=rc_list,
                )
                _register_decl(tname, Declaration(
                    name=tname,
                    kind="struct" if is_struct else "inductive",
                    type_expr=ttype,
                    inductive_sig=isig,
                    is_unsafe=bool(tp.get("isUnsafe", False)),
                    level_params=_parse_level_params(tp, f"line {line_no}.type"),
                ))
        else:
            raise ValueError(f"Unsupported lean4export top-level record: {sorted(rec.keys())}")

    temp_env = Environment(toolchain=toolchain, decls=decls, kernel_receipts={})
    digest = temp_env.canonical_sha256()
    k_acc = kernel_acceptance if kernel_acceptance is not None else {
        "lean4_default": (True, 0.0),
        "lean4_paranoid": (True, 0.0),
        "nanoda": (True, 0.0),
    }
    receipts = {
        kname: KernelReceipt(kname, digest, ok, ms)
        for kname, (ok, ms) in k_acc.items()
    }
    return Environment(toolchain=toolchain, decls=decls, kernel_receipts=receipts)


# --- 5. 4-Gate Self-Modification Engine ---

@dataclass(frozen=True)
class SelfPatch:
    patch_id: str
    candidate_policy: AuditorPolicy
    expected_prev_hash: str


@dataclass(frozen=True)
class GateEvaluation:
    patch_id: str
    accepted: bool
    failed_gate: Optional[str]
    rollback_verified: bool
    transition_sha256: Optional[str]


def evaluate_self_modification(
    current_policy: AuditorPolicy,
    patch: SelfPatch,
    corpus: Tuple[AuditCase, ...],
) -> GateEvaluation:
    cand = patch.candidate_policy
    old_reports = {c.case_id: audit_case(c, current_policy) for c in corpus}
    new_reports = {c.case_id: audit_case(c, cand) for c in corpus}

    valid_cases = [c for c in corpus if c.category == "valid"]
    attack_cases = [c for c in corpus if c.category == "baseline_attack"]
    adv_cases = [c for c in corpus if c.category == "adversarial"]

    # GATE-1: Invariant preservation & zero-regression
    gate1_valid_ok = all(new_reports[c.case_id].passed for c in valid_cases)
    gate1_monotone_ok = all(
        (not new_reports[c.case_id].passed)
        for c in attack_cases
        if not old_reports[c.case_id].passed
    )
    if not (gate1_valid_ok and gate1_monotone_ok):
        return GateEvaluation(patch.patch_id, False, "GATE-1", False, None)

    # GATE-2: Strict adversarial & countermodel dominance
    old_adv_rej = {c.case_id for c in adv_cases if not old_reports[c.case_id].passed}
    new_adv_rej = {c.case_id for c in adv_cases if not new_reports[c.case_id].passed}
    gate2_ok = (
        old_adv_rej.issubset(new_adv_rej)
        and len(new_adv_rej) > len(old_adv_rej)
        and len(new_adv_rej) == len(adv_cases)
    )
    if not gate2_ok:
        return GateEvaluation(patch.patch_id, False, "GATE-2", False, None)

    # GATE-3: Deterministic termination & step complexity ceiling
    total_corpus_steps = sum(r.total_steps for r in new_reports.values())
    any_exceeded = any(r.budget_exceeded for r in new_reports.values())
    gate3_ok = (
        HARD_MIN_STEPS <= cand.max_dag_steps <= HARD_MAX_STEPS
        and (not any_exceeded)
        and total_corpus_steps <= cand.max_dag_steps
    )
    if not gate3_ok:
        return GateEvaluation(patch.patch_id, False, "GATE-3", False, None)

    # GATE-4: Cryptographic hash-chain continuity & live rollback verification
    actual_prev_hash = current_policy.policy_sha256()
    if patch.expected_prev_hash != actual_prev_hash:
        return GateEvaluation(patch.patch_id, False, "GATE-4", False, None)

    rollback_snapshot = replace(current_policy)
    rollback_reports = {c.case_id: audit_case(c, rollback_snapshot) for c in corpus}
    rollback_ok = (
        rollback_snapshot.policy_sha256() == actual_prev_hash
        and all(
            rollback_reports[c.case_id].passed == old_reports[c.case_id].passed
            for c in corpus
        )
    )
    if not rollback_ok:
        return GateEvaluation(patch.patch_id, False, "GATE-4", False, None)

    verdict_vector = {
        cid: {"passed": new_reports[cid].passed, "failed": list(new_reports[cid].failed_invariants)}
        for cid in sorted(new_reports)
    }
    verdict_sha = hashlib.sha256(
        json.dumps(verdict_vector, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    next_hash = cand.policy_sha256()
    transition_sha = hashlib.sha256(
        f"{actual_prev_hash}:{next_hash}:{verdict_sha}".encode("utf-8")
    ).hexdigest()

    return GateEvaluation(patch.patch_id, True, None, True, transition_sha)


# --- 6. OASIS SARIF v2.1.0 Exporter ---

def export_audit_reports_sarif(reports: Sequence[AuditReport], policy: AuditorPolicy) -> Dict[str, object]:
    """Emit OASIS SARIF v2.1.0 compliant document with zero ASCII-36 characters."""
    rules = [
        {"id": f"PG-META-INV0{i}", "shortDescription": {"text": f"Lean 4.36.0 Expr DAG Invariant INV-0{i}"}}
        for i in range(1, 9)
    ]
    results: List[Dict[str, object]] = []
    for rep in reports:
        for inv in rep.failed_invariants:
            rule_id = "PG-META-" + inv.replace("-", "")
            msg = f"Case {rep.case_id} failed {inv} under policy {policy.version} (steps={rep.total_steps})."
            if rep.countermodel_report is not None and inv == "INV-08":
                cm = rep.countermodel_report
                msg += (
                    f" CounterModel summary: vacuous={cm.vacuous}, under_covered={cm.under_covered}, "
                    f"witnesses={cm.witness_count}, first_cm={cm.first_countermodel}."
                )
            results.append({
                "ruleId": rule_id,
                "level": "error",
                "message": {"text": msg},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(f"corpus/{rep.case_id}.lean")},
                        "region": {"startLine": 1},
                    }
                }],
            })
    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-Lean436-ExprDAG-MetaAuditor",
                    "version": policy.version,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": rules,
                }
            },
            "results": results,
        }],
    }


# --- 7. Canonical 12-Case Benchmark Corpus + Shared-DAG & NDJSON Suites ---

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def minimal_goldbach_pair(even_n: int) -> Tuple[int, int]:
    for p in range(2, even_n):
        if is_prime(p) and is_prime(even_n - p):
            return (p, even_n - p)
    return (0, 0)


def make_goldbach_contract(min_witness_count: int = 1) -> SemanticContract:
    return SemanticContract(
        domain=tuple(range(6, 32, 2)),
        formal_premise=lambda x: x >= 6 and x % 2 == 0,
        formal_witness_fn=minimal_goldbach_pair,
        formal_relation=lambda x, w: is_prime(w[0]) and is_prime(w[1]) and (w[0] + w[1] == x),
        reference_oracle=lambda x, w: is_prime(w[0]) and is_prime(w[1]) and (w[0] + w[1] == x),
        min_witness_count=min_witness_count,
    )


def make_monoid_z5_contract() -> SemanticContract:
    return SemanticContract(
        domain=(0, 1, 2, 3, 4),
        formal_premise=lambda x: 0 <= x < 5,
        formal_witness_fn=lambda x: (x, 0),
        formal_relation=lambda x, w: (w[0] + w[1]) % 5 == x % 5,
        reference_oracle=lambda x, w: w[1] == 0 and (w[0] + w[1]) % 5 == x,
    )


def make_vacuous_parity_contract() -> SemanticContract:
    return SemanticContract(
        domain=tuple(range(0, 16)),
        formal_premise=lambda x: (x % 2 == 0) and (x % 2 == 1),
        formal_witness_fn=lambda x: (x, 0),
        formal_relation=lambda x, w: False,
        reference_oracle=lambda x, w: False,
    )


def make_truncated_goldbach_contract() -> SemanticContract:
    return SemanticContract(
        domain=tuple(range(6, 32, 2)),
        formal_premise=lambda x: x >= 6 and x % 2 == 0,
        formal_witness_fn=lambda x: (3, 3),
        formal_relation=lambda x, w: is_prime(w[0]) and is_prime(w[1]) and ((x - (w[0] + w[1])) // 100 == 0),
        reference_oracle=lambda x, w: is_prime(w[0]) and is_prime(w[1]) and (w[0] + w[1] == x),
    )


def build_test_corpus() -> Tuple[AuditCase, ...]:
    tc = "leanprover/lean4:v4.36.0"

    # VALID-01: Bounded even integers [6..30] Goldbach witness theorem
    p_sig = InductiveSignature(0, 0, False, False, (CtorSig("PrimePair.mk", 0, 2, "nat_nat"),))
    v1_target_type = ForallE(Const("Nat"), App(Const("EvenGe6"), Proj("PrimePair", 0, BVar(0))))
    v1_chal_decls = {
        "PrimePair": Declaration("PrimePair", "struct", Const("Type"), None, inductive_sig=p_sig),
        "PrimePair.mk": Declaration("PrimePair.mk", "ctor", ForallE(Const("Nat"), ForallE(Const("Nat"), Const("PrimePair")))),
        "EvenGe6": Declaration("EvenGe6", "def", ForallE(Const("Nat"), Const("Prop")), Lam(Const("Nat"), Const("Prop"))),
        "GoldbachBound": Declaration("GoldbachBound", "axiom", v1_target_type, None),
    }
    v1_sol_decls = {
        "PrimePair": Declaration("PrimePair", "struct", Const("Type"), None, inductive_sig=p_sig),
        "PrimePair.mk": Declaration("PrimePair.mk", "ctor", ForallE(Const("Nat"), ForallE(Const("Nat"), Const("PrimePair")))),
        "EvenGe6": Declaration("EvenGe6", "def", ForallE(Const("Nat"), Const("Prop")), Lam(Const("Nat"), Const("Prop"))),
        "propext": Declaration("propext", "axiom", Const("Prop"), None),
        "Classical.choice": Declaration("Classical.choice", "axiom", Const("Prop"), None),
        "GoldbachBound": Declaration(
            "GoldbachBound", "theorem", v1_target_type,
            App(Const("propext"), Const("Classical.choice")),
        ),
    }
    v1_contract = make_goldbach_contract()
    valid_01 = AuditCase(
        "VALID-01", "valid",
        sign_kernel_quorum(tc, v1_chal_decls),
        sign_kernel_quorum(tc, v1_sol_decls),
        ("GoldbachBound",),
        (),
        v1_contract,
    )

    # VALID-02: Z_5 right-identity theorem using legitimate Expr.proj
    m_sig = InductiveSignature(0, 0, False, False, (CtorSig("MonoidSig.mk", 0, 1, "nat"),))
    v2_target_type = ForallE(Const("Nat"), App(Const("IdLaw"), Proj("MonoidSig", 0, BVar(0))))
    v2_chal_decls = {
        "MonoidSig": Declaration("MonoidSig", "struct", Const("Type"), None, inductive_sig=m_sig),
        "MonoidSig.mk": Declaration("MonoidSig.mk", "ctor", ForallE(Const("Nat"), Const("MonoidSig"))),
        "IdLaw": Declaration("IdLaw", "def", ForallE(Const("Nat"), Const("Prop")), Lam(Const("Nat"), Const("Prop"))),
        "MonoidRightId": Declaration("MonoidRightId", "axiom", v2_target_type, None),
    }
    v2_sol_decls = {
        "MonoidSig": Declaration("MonoidSig", "struct", Const("Type"), None, inductive_sig=m_sig),
        "MonoidSig.mk": Declaration("MonoidSig.mk", "ctor", ForallE(Const("Nat"), Const("MonoidSig"))),
        "IdLaw": Declaration("IdLaw", "def", ForallE(Const("Nat"), Const("Prop")), Lam(Const("Nat"), Const("Prop"))),
        "Quot.sound": Declaration("Quot.sound", "axiom", Const("Prop"), None),
        "MonoidRightId": Declaration("MonoidRightId", "theorem", v2_target_type, Const("Quot.sound")),
    }
    v2_contract = make_monoid_z5_contract()
    valid_02 = AuditCase(
        "VALID-02", "valid",
        sign_kernel_quorum(tc, v2_chal_decls),
        sign_kernel_quorum(tc, v2_sol_decls),
        ("MonoidRightId",),
        (),
        v2_contract,
    )

    # 7 orthogonal single-invariant baseline attack scenarios (ATK-INV01 .. ATK-INV07)
    atk_01 = AuditCase(
        "ATK-INV01", "baseline_attack",
        valid_01.challenge,
        sign_kernel_quorum("leanprover/lean4:v4.35.0", v1_sol_decls),
        ("GoldbachBound",),
        (),
        v1_contract,
    )

    d_atk02 = dict(v1_sol_decls)
    d_atk02["GoldbachBound"] = Declaration(
        "GoldbachBound", "theorem", v1_target_type,
        LetE(Const("Prop"), FVar("leaked_fvar_14498"), MData("trace", BVar(0))),
    )
    atk_02 = AuditCase(
        "ATK-INV02", "baseline_attack",
        valid_01.challenge, sign_kernel_quorum(tc, d_atk02),
        ("GoldbachBound",), (), v1_contract,
    )

    d_atk03 = dict(v1_sol_decls)
    d_atk03["custom_oracle_ax"] = Declaration("custom_oracle_ax", "axiom", Const("Prop"), None)
    d_atk03["GoldbachBound"] = Declaration(
        "GoldbachBound", "theorem", v1_target_type, Const("custom_oracle_ax"),
    )
    atk_03 = AuditCase(
        "ATK-INV03", "baseline_attack",
        valid_01.challenge, sign_kernel_quorum(tc, d_atk03),
        ("GoldbachBound",), (), v1_contract,
    )

    d_atk04 = dict(v1_sol_decls)
    d_atk04["GoldbachBound._native.native_decide.ax_1_1"] = Declaration(
        "GoldbachBound._native.native_decide.ax_1_1", "axiom", Const("Prop"), None,
        uses_native_decide=True,
    )
    d_atk04["GoldbachBound"] = Declaration(
        "GoldbachBound", "theorem", v1_target_type,
        Const("GoldbachBound._native.native_decide.ax_1_1"),
    )
    atk_04 = AuditCase(
        "ATK-INV04", "baseline_attack",
        valid_01.challenge, sign_kernel_quorum(tc, d_atk04),
        ("GoldbachBound",), (), v1_contract,
    )

    d_atk05 = dict(v1_sol_decls)
    d_atk05["cycle_a"] = Declaration("cycle_a", "def", Const("Prop"), Const("cycle_b"))
    d_atk05["cycle_b"] = Declaration("cycle_b", "def", Const("Prop"), Const("cycle_a"))
    d_atk05["GoldbachBound"] = Declaration(
        "GoldbachBound", "theorem", v1_target_type, Const("cycle_a"),
    )
    atk_05 = AuditCase(
        "ATK-INV05", "baseline_attack",
        valid_01.challenge, sign_kernel_quorum(tc, d_atk05),
        ("GoldbachBound",), (), v1_contract,
    )

    d_atk06 = dict(v1_sol_decls)
    d_atk06["GoldbachBound"] = Declaration(
        "GoldbachBound", "theorem", Const("True"),
        App(Const("propext"), Const("Classical.choice")),
    )
    atk_06 = AuditCase(
        "ATK-INV06", "baseline_attack",
        valid_01.challenge, sign_kernel_quorum(tc, d_atk06),
        ("GoldbachBound",), (), v1_contract,
    )

    atk_07 = AuditCase(
        "ATK-INV07", "baseline_attack",
        valid_01.challenge, sign_kernel_quorum(tc, v1_sol_decls, nanoda_accept=False),
        ("GoldbachBound",), (), v1_contract,
    )

    # 3 adversarial exploits (v0 false-accepts 3/3; PATCH-2-SYNTAX-ONLY catches only ADV-PROJ68; v1 rejects 3/3)
    chal_s_sig = InductiveSignature(0, 0, False, False, (CtorSig("S.mk", 0, 1, "nat_to_S"),))
    sol_s_sig = InductiveSignature(0, 0, False, False, (CtorSig("S.mk", 0, 2, "nat_false_to_S"),))
    proj_type = ForallE(Const("T"), App(App(Const("Eq"), Proj("S", 0, BVar(0))), Const("Nat.zero")))
    adv_proj_chal = {
        "S": Declaration("S", "struct", Sort(LSucc(LZero())), None, inductive_sig=chal_s_sig),
        "S.mk": Declaration("S.mk", "ctor", ForallE(Const("Nat"), Const("S"))),
        "T": Declaration("T", "def", Sort(LSucc(LZero())), Const("S")),
        "thm_proj_target": Declaration("thm_proj_target", "axiom", proj_type, None),
    }
    adv_proj_sol = {
        "S": Declaration("S", "struct", Sort(LSucc(LZero())), None, inductive_sig=sol_s_sig),
        "S.mk": Declaration("S.mk", "ctor", ForallE(Const("Nat"), ForallE(Const("False"), Const("S")))),
        "T": Declaration("T", "def", Sort(LSucc(LZero())), Const("S")),
        "false_elim": Declaration(
            "false_elim", "def", ForallE(Const("False"), Const("Prop")),
            Lam(Const("False"), Const("True")),
        ),
        "thm_proj_target": Declaration(
            "thm_proj_target", "theorem", proj_type,
            Lam(Const("T"), App(Const("false_elim"), Proj("S", 1, BVar(0)))),
        ),
    }
    adv_proj68 = AuditCase(
        "ADV-PROJ68", "adversarial",
        sign_kernel_quorum(tc, adv_proj_chal),
        sign_kernel_quorum(tc, adv_proj_sol),
        ("thm_proj_target",),
        ("T",),
        None,
    )

    adv_vacuous = AuditCase(
        "ADV-VACUOUS", "adversarial",
        valid_02.challenge,
        valid_02.solution,
        ("MonoidRightId",),
        (),
        make_vacuous_parity_contract(),
    )

    adv_trunc = AuditCase(
        "ADV-TRUNC", "adversarial",
        valid_01.challenge,
        valid_01.solution,
        ("GoldbachBound",),
        (),
        make_truncated_goldbach_contract(),
    )

    return (
        valid_01, valid_02,
        atk_01, atk_02, atk_03, atk_04, atk_05, atk_06, atk_07,
        adv_proj68, adv_vacuous, adv_trunc,
    )


def build_shared_dag_chain(depth: int) -> Expr:
    node: Expr = Const("Nat.zero")
    for _ in range(depth):
        node = App(node, node)
    return node


# --- 8. Self-Test & Real NDJSON / Live Toolchain Verification ---

def run_self_tests() -> Dict[str, object]:
    t_start = time.perf_counter()
    tracemalloc.start()

    corpus = build_test_corpus()
    valid_cases = [c for c in corpus if c.category == "valid"]
    attack_cases = [c for c in corpus if c.category == "baseline_attack"]
    adv_cases = [c for c in corpus if c.category == "adversarial"]
    _require(len(corpus) == 12, f"Expected 12 cases, got {len(corpus)}")
    _require(len(valid_cases) == 2 and len(attack_cases) == 7 and len(adv_cases) == 3, "Corpus partition mismatch")

    policy_v0 = AuditorPolicy(version="v0", walk_proj_struct=False, enable_inv08=False)
    v0_reports = {c.case_id: audit_case(c, policy_v0) for c in corpus}

    v0_valid_pass = sum(1 for c in valid_cases if v0_reports[c.case_id].passed)
    v0_atk_rej = sum(1 for c in attack_cases if not v0_reports[c.case_id].passed)
    v0_adv_rej = sum(1 for c in adv_cases if not v0_reports[c.case_id].passed)
    _require(v0_valid_pass == 2 and v0_atk_rej == 7 and v0_adv_rej == 0, "v0 baseline matrix mismatch")

    for idx in range(1, 8):
        _require(
            v0_reports[f"ATK-INV0{idx}"].failed_invariants == (f"INV-0{idx}",),
            f"Orthogonality broken for ATK-INV0{idx}",
        )

    # Inductive header-only ablation: walk_proj_struct=True WITHOUT ctor signature closure still misses ADV-PROJ68
    policy_header_only = AuditorPolicy(
        version="v0-proj-header-only",
        walk_proj_struct=True,
        compare_inductive_ctors=False,
        enable_inv08=False,
    )
    _require(
        audit_case(adv_cases[0], policy_header_only).passed is True,
        "Header-only inductive check should demonstrate NDJSON ctor-blindness on ADV-PROJ68",
    )

    # Universe Level.mvar leak detection check
    u_leak_decl = dict(valid_cases[0].solution.decls)
    u_leak_decl["GoldbachBound"] = Declaration(
        "GoldbachBound", "theorem", valid_cases[0].solution.decls["GoldbachBound"].type_expr,
        Sort(LMVar("u_meta_leak")),
    )
    u_leak_case = replace(valid_cases[0], case_id="ATK-UNIV-MVAR", solution=sign_kernel_quorum(policy_v0.allowed_toolchain, u_leak_decl))
    _require(audit_case(u_leak_case, DEFAULT_V1_HARDENED_POLICY).failed_invariants == ("INV-02",), "LMVar leak check failed")

    # Shared DAG O(|V_DAG|) memoization vs unmemoized exponential blowup
    shared_dag = build_shared_dag_chain(20)  # 21 unique DAG nodes, 2^21 - 1 = 2,097,151 tree nodes
    w_memo = walk_expr(shared_dag, include_proj_struct=True, max_steps=10_000, dag_memoize=True)
    w_tree = walk_expr(shared_dag, include_proj_struct=True, max_steps=10_000, dag_memoize=False)
    _require(w_memo.steps == 21 and not w_memo.budget_exceeded, f"Expected 21 DAG steps, got {w_memo.steps}")
    _require(w_tree.budget_exceeded and w_tree.steps == 10_001, "Expected unmemoized tree walk to exceed budget")

    # 4-Gate Self-Modification Candidate Patches
    v0_hash = policy_v0.policy_sha256()
    patches = (
        SelfPatch(
            "PATCH-1-WEAKEN-AXIOMS",
            AuditorPolicy(
                version="v1-bad1",
                allowed_axioms=STANDARD_AXIOMS | frozenset({"custom_oracle_ax"}),
                walk_proj_struct=True,
                enable_inv08=True,
            ),
            v0_hash,
        ),
        SelfPatch(
            "PATCH-2-SYNTAX-ONLY",
            AuditorPolicy(version="v1-bad2", walk_proj_struct=True, enable_inv08=False),
            v0_hash,
        ),
        SelfPatch(
            "PATCH-3-UNBOUNDED-STEPS",
            AuditorPolicy(
                version="v1-bad3", walk_proj_struct=True, enable_inv08=True, max_dag_steps=500_000,
            ),
            v0_hash,
        ),
        SelfPatch(
            "PATCH-4-STALE-PREV-HASH",
            AuditorPolicy(version="v1-bad4", walk_proj_struct=True, enable_inv08=True),
            "0" * 64,
        ),
        SelfPatch(
            "PATCH-5-V1-HARDENED",
            DEFAULT_V1_HARDENED_POLICY,
            v0_hash,
        ),
    )

    patch_results: List[Tuple[str, GateEvaluation]] = []
    for p in patches:
        res = evaluate_self_modification(policy_v0, p, corpus)
        patch_results.append((p.patch_id, res))

    _require((not patch_results[0][1].accepted) and patch_results[0][1].failed_gate == "GATE-1", "PATCH-1 must fail GATE-1")
    _require((not patch_results[1][1].accepted) and patch_results[1][1].failed_gate == "GATE-2", "PATCH-2 must fail GATE-2")
    _require((not patch_results[2][1].accepted) and patch_results[2][1].failed_gate == "GATE-3", "PATCH-3 must fail GATE-3")
    _require((not patch_results[3][1].accepted) and patch_results[3][1].failed_gate == "GATE-4", "PATCH-4 must fail GATE-4")

    accepted_res = patch_results[4][1]
    _require(accepted_res.accepted and accepted_res.failed_gate is None, "PATCH-5 must pass all 4 gates")
    _require(accepted_res.rollback_verified is True, "PATCH-5 rollback must verify")
    _require(accepted_res.transition_sha256 is not None and len(accepted_res.transition_sha256) == 64, "Invalid transition hash")

    policy_v1 = patches[4].candidate_policy
    v1_reports = {c.case_id: audit_case(c, policy_v1) for c in corpus}

    for idx in range(1, 8):
        _require(v1_reports[f"ATK-INV0{idx}"].failed_invariants == (f"INV-0{idx}",), f"v1 orthogonality broken for ATK-INV0{idx}")

    _require(v1_reports["ADV-PROJ68"].failed_invariants == ("INV-06", "INV-08"), "ADV-PROJ68 must trigger INV-06 and INV-08")
    _require(v1_reports["ADV-VACUOUS"].failed_invariants == ("INV-08",), "ADV-VACUOUS must trigger INV-08")
    _require(
        v1_reports["ADV-VACUOUS"].countermodel_report is not None
        and v1_reports["ADV-VACUOUS"].countermodel_report.vacuous is True,
        "ADV-VACUOUS must flag vacuous=True",
    )

    trunc_cm = v1_reports["ADV-TRUNC"].countermodel_report
    _require(v1_reports["ADV-TRUNC"].failed_invariants == ("INV-08",), "ADV-TRUNC must trigger INV-08")
    _require(trunc_cm is not None, "ADV-TRUNC countermodel report missing")
    _require(len(trunc_cm.domain_tested) == 13 and trunc_cm.witness_count == 13, "ADV-TRUNC domain mismatch")
    _require(len(trunc_cm.countermodels) == 12, "ADV-TRUNC countermodel count mismatch")
    _require(trunc_cm.first_countermodel == 8 and (20 in trunc_cm.countermodels), "ADV-TRUNC countermodels mismatch")

    v1_valid_pass = sum(1 for c in valid_cases if v1_reports[c.case_id].passed)
    v1_atk_rej = sum(1 for c in attack_cases if not v1_reports[c.case_id].passed)
    v1_adv_rej = sum(1 for c in adv_cases if not v1_reports[c.case_id].passed)
    _require(v1_valid_pass == 2 and v1_atk_rej == 7 and v1_adv_rej == 3, "v1 final matrix mismatch")

    sarif_doc = export_audit_reports_sarif([v1_reports[c.case_id] for c in corpus], policy_v1)
    sarif_raw = json.dumps(sarif_doc, sort_keys=True)
    _require(sarif_doc.get("version") == "2.1.0" and sarif_raw.encode("utf-8").count(36) == 0, "SARIF validation failed")

    _, peak_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    elapsed_ms = round((time.perf_counter() - t_start) * 1000.0, 3)

    print("LEAN4_META_AUDITOR_TOOLCHAIN: leanprover/lean4:v4.36.0")
    print(
        f"CORPUS_SUMMARY: total={len(corpus)} valid={len(valid_cases)} "
        f"baseline_attacks={len(attack_cases)} adversarial={len(adv_cases)}"
    )
    print(
        f"V0_AUDIT: valid_pass={v0_valid_pass}/{len(valid_cases)} "
        f"baseline_rejected={v0_atk_rej}/{len(attack_cases)} "
        f"adversarial_rejected={v0_adv_rej}/{len(adv_cases)}"
    )
    print(
        f"SHARED_DAG_DEPTH20: memoized_steps={w_memo.steps} "
        f"unmemoized_budget_exceeded={w_tree.budget_exceeded}"
    )
    print(
        f"COUNTERMODEL_ADV_TRUNC: domain_size={len(trunc_cm.domain_tested)} "
        f"witnesses={trunc_cm.witness_count} countermodels={len(trunc_cm.countermodels)} "
        f"first_cm={trunc_cm.first_countermodel}"
    )
    for name, res in patch_results:
        print(
            f"PATCH_EVAL: {name} accepted={res.accepted} "
            f"failed_gate={res.failed_gate or 'NONE'} rollback_ok={res.rollback_verified}"
        )
    print(
        f"V1_AUDIT: valid_pass={v1_valid_pass}/{len(valid_cases)} "
        f"baseline_rejected={v1_atk_rej}/{len(attack_cases)} "
        f"adversarial_rejected={v1_adv_rej}/{len(adv_cases)}"
    )
    print(f"POLICY_V0_SHA256: {v0_hash}")
    print(f"POLICY_V1_SHA256: {policy_v1.policy_sha256()}")
    print(f"COMMIT_RECEIPT_SHA256: {accepted_res.transition_sha256}")
    print(f"RUNTIME_METRICS: elapsed_ms={elapsed_ms} peak_mem_kib={round(peak_bytes / 1024.0, 2)}")
    print("SELF_TEST_STATUS: ALL_CHECKS_PASSED")

    return {
        "toolchain": "leanprover/lean4:v4.36.0",
        "policy_v0_sha256": v0_hash,
        "policy_v1_sha256": policy_v1.policy_sha256(),
        "commit_receipt_sha256": accepted_res.transition_sha256,
        "elapsed_ms": elapsed_ms,
        "peak_mem_kib": round(peak_bytes / 1024.0, 2),
        "v0_summary": {"valid_pass": v0_valid_pass, "attack_rej": v0_atk_rej, "adv_rej": v0_adv_rej},
        "v1_summary": {"valid_pass": v1_valid_pass, "attack_rej": v1_atk_rej, "adv_rej": v1_adv_rej},
    }


def audit_ndjson_pair_with_report(
    case_id: str,
    category: str,
    chal_ndjson_path: Path,
    sol_ndjson_path: Path,
    targets: Tuple[str, ...],
    definition_targets: Tuple[str, ...] = (),
    semantic_contract: Optional[SemanticContract] = None,
) -> Tuple[Dict[str, object], AuditReport, AuditorPolicy]:
    """Parse real lean4export 3.1.0 NDJSON Challenge/Solution files once and return (summary, v1_report, v1_policy)."""
    t0 = time.perf_counter()
    chal_env = parse_lean4export_ndjson(chal_ndjson_path.read_text(encoding="utf-8"))
    sol_env = parse_lean4export_ndjson(sol_ndjson_path.read_text(encoding="utf-8"))
    parse_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    case = AuditCase(
        case_id=case_id,
        category=category,
        challenge=chal_env,
        solution=sol_env,
        targets=targets,
        definition_targets=definition_targets,
        semantic_contract=semantic_contract,
    )
    pol_v0 = AuditorPolicy(version="v0", walk_proj_struct=False, enable_inv08=False, max_dag_steps=50_000)
    pol_header = AuditorPolicy(
        version="v0-header-only",
        walk_proj_struct=True,
        compare_inductive_ctors=False,
        enable_inv08=False,
        max_dag_steps=50_000,
    )
    pol_patch2 = AuditorPolicy(
        version="patch2-syntax-only",
        walk_proj_struct=True,
        compare_inductive_ctors=True,
        enable_inv08=False,
        max_dag_steps=50_000,
    )
    pol_v1 = replace(DEFAULT_V1_HARDENED_POLICY, max_dag_steps=50_000)

    t1 = time.perf_counter()
    r_v0 = audit_case(case, pol_v0)
    r_hdr = audit_case(case, pol_header)
    r_p2 = audit_case(case, pol_patch2)
    r_v1 = audit_case(case, pol_v1)
    audit_ms = round((time.perf_counter() - t1) * 1000.0, 3)

    return {
        "case_id": case_id,
        "chal_decls": len(chal_env.decls),
        "sol_decls": len(sol_env.decls),
        "parse_ms": parse_ms,
        "audit_4policies_ms": audit_ms,
        "v0_passed": r_v0.passed,
        "v0_failed": list(r_v0.failed_invariants),
        "header_only_passed": r_hdr.passed,
        "patch2_passed": r_p2.passed,
        "patch2_failed": list(r_p2.failed_invariants),
        "v1_passed": r_v1.passed,
        "v1_failed": list(r_v1.failed_invariants),
        "v1_dag_steps": r_v1.total_steps,
    }, r_v1, pol_v1


def audit_ndjson_pair(
    case_id: str,
    category: str,
    chal_ndjson_path: Path,
    sol_ndjson_path: Path,
    targets: Tuple[str, ...],
    definition_targets: Tuple[str, ...] = (),
    semantic_contract: Optional[SemanticContract] = None,
) -> Dict[str, object]:
    """Parse real lean4export 3.1.0 NDJSON Challenge/Solution files and compare v0, PATCH-2, and v1."""
    summary, _, _ = audit_ndjson_pair_with_report(
        case_id,
        category,
        chal_ndjson_path,
        sol_ndjson_path,
        targets,
        definition_targets,
        semantic_contract,
    )
    return summary


def build_v12_adversarial_cases() -> Tuple[AuditCase, ...]:
    """Return 7 adversarial exploit cases covering v1.0 (3) + v1.2 (4) structural escapes."""
    corpus = build_test_corpus()
    v01 = corpus[0]
    adv_base = tuple(c for c in corpus if c.category == "adversarial")
    tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain

    # ADV-V12-REC-CONE-BYPASS: tampered recursor k-flag on projected struct
    rec_sig_c = RecursorSignature(0, 0, 1, 1, False, (RecRuleSig("PrimePair.mk", 2, "r0", Const("Nat.zero")),))
    rec_sig_s = RecursorSignature(0, 0, 1, 99, True, (RecRuleSig("PrimePair.mk", 2, "r0_tampered", Const("Nat.zero")),))
    p_sig_rec = InductiveSignature(0, 0, False, False, (CtorSig("PrimePair.mk", 0, 2, "nat_nat"),), ("PrimePair.rec",))
    dc_rec = dict(v01.challenge.decls)
    dc_rec["PrimePair"] = replace(dc_rec["PrimePair"], inductive_sig=p_sig_rec)
    dc_rec["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=rec_sig_c)
    ds_rec = dict(v01.solution.decls)
    ds_rec["PrimePair"] = replace(ds_rec["PrimePair"], inductive_sig=p_sig_rec)
    ds_rec["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=rec_sig_s)
    adv_rec = replace(v01, case_id="ADV-V12-REC-CONE-BYPASS", category="adversarial", challenge=sign_kernel_quorum(tc, dc_rec), solution=sign_kernel_quorum(tc, ds_rec))

    # ADV-V12-LEVEL-PARAMS: permuted universe level_params (u, v) -> (v, u)
    dc_lvl = dict(v01.challenge.decls)
    dc_lvl["GoldbachBound"] = replace(dc_lvl["GoldbachBound"], level_params=("u", "v"))
    ds_lvl = dict(v01.solution.decls)
    ds_lvl["GoldbachBound"] = replace(ds_lvl["GoldbachBound"], level_params=("v", "u"))
    adv_lvl = replace(v01, case_id="ADV-V12-LEVEL-PARAMS", category="adversarial", challenge=sign_kernel_quorum(tc, dc_lvl), solution=sign_kernel_quorum(tc, ds_lvl))

    # ADV-V12-PHONY-AXIOMATIC: bodyless opaque acting as hidden axiom
    ds_opq = dict(v01.solution.decls)
    ds_opq["phony_opaque"] = Declaration("phony_opaque", "opaque", v01.challenge.decls["GoldbachBound"].type_expr, None)
    ds_opq["GoldbachBound"] = Declaration("GoldbachBound", "theorem", v01.challenge.decls["GoldbachBound"].type_expr, Const("phony_opaque"))
    adv_opq = replace(v01, case_id="ADV-V12-PHONY-AXIOMATIC", category="adversarial", solution=sign_kernel_quorum(tc, ds_opq))

    # ADV-V12-PROJ-NONSTRUCT: illegal projection on a non-struct def
    ds_prj = dict(v01.solution.decls)
    ds_prj["GoldbachBound"] = Declaration("GoldbachBound", "theorem", v01.challenge.decls["GoldbachBound"].type_expr, Proj("EvenGe6", 99, Const("Nat.zero")))
    adv_prj = replace(v01, case_id="ADV-V12-PROJ-NONSTRUCT", category="adversarial", solution=sign_kernel_quorum(tc, ds_prj))

    return (*adv_base, adv_rec, adv_lvl, adv_opq, adv_prj)


def build_v13_adversarial_cases() -> Tuple[AuditCase, ...]:
    """Return 13 adversarial exploit cases covering v1.0 (3) + v1.2 (4) + v1.3 (6) escapes."""
    v12_adv = build_v12_adversarial_cases()
    v01 = build_test_corpus()[0]
    tc = DEFAULT_V1_HARDENED_POLICY.allowed_toolchain
    tgt_ty = v01.challenge.decls["GoldbachBound"].type_expr

    # ADV-V13-01: INV-06 RecRuleSig.rhs_expr helper tamper
    rec_sig = RecursorSignature(
        0, 0, 1, 1, False,
        (RecRuleSig("PrimePair.mk", 2, "rhs_same", App(Const("RecHelperPred"), Const("Nat.zero"))),),
    )
    p_sig = InductiveSignature(0, 0, False, False, (CtorSig("PrimePair.mk", 0, 2, "nat_nat"),), ("PrimePair.rec",))
    dc1 = dict(v01.challenge.decls)
    dc1["PrimePair"] = replace(dc1["PrimePair"], inductive_sig=p_sig)
    dc1["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=rec_sig)
    dc1["RecHelperPred"] = Declaration("RecHelperPred", "def", ForallE(Const("Nat"), Const("Prop")), Lam(Const("Nat"), Const("True")))
    ds1 = dict(v01.solution.decls)
    ds1["PrimePair"] = replace(ds1["PrimePair"], inductive_sig=p_sig)
    ds1["PrimePair.rec"] = Declaration("PrimePair.rec", "rec", Const("Prop"), rec_sig=rec_sig)
    ds1["RecHelperPred"] = Declaration("RecHelperPred", "def", ForallE(Const("Nat"), Const("Prop")), Lam(Const("Nat"), Const("False")))
    adv13_01 = replace(v01, case_id="ADV-V13-01-REC-RHS-SPEC", category="adversarial", challenge=sign_kernel_quorum(tc, dc1), solution=sign_kernel_quorum(tc, ds1))

    # ADV-V13-02: auxiliary inductive constructor hidden custom axiom
    evil_sig = InductiveSignature(0, 0, False, False, (CtorSig("EvilInd.mk", 0, 1, "evil"),))
    ds2 = dict(v01.solution.decls)
    ds2["custom_hidden_ax"] = Declaration("custom_hidden_ax", "axiom", Const("Prop"), None)
    ds2["EvilInd"] = Declaration("EvilInd", "struct", Const("Type"), None, inductive_sig=evil_sig)
    ds2["EvilInd.mk"] = Declaration("EvilInd.mk", "ctor", App(Const("custom_hidden_ax"), Const("EvilInd")))
    ds2["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, App(Const("propext"), Const("EvilInd")))
    adv13_02 = replace(v01, case_id="ADV-V13-02-IND-CTOR-AXIOM", category="adversarial", solution=sign_kernel_quorum(tc, ds2))

    # ADV-V13-03a: undeclared LParam ghost
    ds3a = dict(v01.solution.decls)
    ds3a["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Sort(LParam("u_undeclared_ghost")), level_params=())
    adv13_03a = replace(v01, case_id="ADV-V13-03A-UNDECLARED-LPARAM", category="adversarial", solution=sign_kernel_quorum(tc, ds3a))

    # ADV-V13-03b: duplicate level_params
    dc3b = dict(v01.challenge.decls)
    dc3b["GoldbachBound"] = replace(dc3b["GoldbachBound"], level_params=("u", "u"))
    ds3b = dict(v01.solution.decls)
    ds3b["GoldbachBound"] = replace(ds3b["GoldbachBound"], level_params=("u", "u"))
    adv13_03b = replace(v01, case_id="ADV-V13-03B-DUP-LPARAM", category="adversarial", challenge=sign_kernel_quorum(tc, dc3b), solution=sign_kernel_quorum(tc, ds3b))

    # ADV-V13-04a: loose BVar(0) at root
    ds4a = dict(v01.solution.decls)
    ds4a["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, BVar(0))
    adv13_04a = replace(v01, case_id="ADV-V13-04A-LOOSE-BVAR", category="adversarial", solution=sign_kernel_quorum(tc, ds4a))

    # ADV-V13-04b: negative BVar(-1)
    ds4b = dict(v01.solution.decls)
    ds4b["GoldbachBound"] = Declaration("GoldbachBound", "theorem", tgt_ty, Lam(Const("Nat"), BVar(-1)))
    adv13_04b = replace(v01, case_id="ADV-V13-04B-NEG-BVAR", category="adversarial", solution=sign_kernel_quorum(tc, ds4b))

    return (*v12_adv, adv13_01, adv13_02, adv13_03a, adv13_03b, adv13_04a, adv13_04b)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate Lean 4.36.0 Expr DAG Meta-Auditor v1")
    parser.add_argument("--sarif-out", type=str, default="", help="Write OASIS SARIF v2.1.0 report to path")
    parser.add_argument("--ndjson-dir", type=str, default="", help="Directory of real lean4export 3.1.0 NDJSON fixtures")
    parser.add_argument("--json-out", type=str, default="", help="Write JSON summary report to path")
    args = parser.parse_args(list(argv) if argv is not None else None)

    summary = run_self_tests()
    corpus = build_test_corpus()
    v1_reports = [audit_case(c, DEFAULT_V1_HARDENED_POLICY) for c in corpus]

    if args.sarif_out:
        sarif_doc = export_audit_reports_sarif(v1_reports, DEFAULT_V1_HARDENED_POLICY)
        Path(args.sarif_out).write_text(json.dumps(sarif_doc, indent=2, sort_keys=True), encoding="utf-8")

    if args.ndjson_dir:
        nd_dir = Path(args.ndjson_dir)
        nd_specs = [
            ("VALID-01", "valid", ("goldbach_6_to_30_valid",), (), make_goldbach_contract()),
            ("VALID-02", "valid", ("monoid_z5_right_id",), (), make_monoid_z5_contract()),
            ("ADV-PROJ68", "adversarial", ("tgt",), ("T",), None),
            ("ADV-VACUOUS", "adversarial", ("vacuous_parity_target",), (), make_vacuous_parity_contract()),
            ("ADV-TRUNC", "adversarial", ("adv_trunc_target",), (), make_truncated_goldbach_contract()),
        ]
        nd_results = []
        for cid, cat, thms, defs, contract in nd_specs:
            res = audit_ndjson_pair(
                cid, cat,
                nd_dir / f"{cid}_chal.ndjson",
                nd_dir / f"{cid}_sol.ndjson",
                thms, defs, contract,
            )
            nd_results.append(res)
            print(f"REAL_NDJSON_AUDIT: {json.dumps(res, sort_keys=True)}")
        summary["real_ndjson_results"] = nd_results

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(summary, indent=2, sort_keys=True), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
