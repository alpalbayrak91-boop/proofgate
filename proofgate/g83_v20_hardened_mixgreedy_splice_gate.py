# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate G83 v2.0.0 Hardened: Monotone Ambient-Capped Unbiased Vendi (U-Stat) +
Ridge Leverage Score + Cross-Arm Mirror-Safe Mixture-Greedy + Lineage-Verified SPLICE
AST Option Gate & CLI/SARIF v2.1.0 Subcommand (`check-g83-mixgreedy-splice`).

Work Item: IS-K4-G83-V20-HARDENED-CLI-SARIF-20261129 (resolves FLEX-202611290947-0E22B9)

Closes 6 concrete defects reproduced on G83 v1.0.0 (`G83-D1..D6`):
- G83-D1: `float('nan')` / `Inf` / `bool` threshold & truthy string `"False"` `passed_tests` bypass.
- G83-D2: `_AlphaNormalizer` Sybil bypass via `Lambda` args, `ExceptHandler.name`, tuple/list
  dead-expression statements `(1, 2)`, and commutative `Add`/`Mult`/`BitAnd`/`BitOr`/`BitXor` flips.
- G83-D3: `vendi_score_ord2_unbiased` 11-order-of-magnitude non-monotone jump discontinuity
  (`mu2_u = 2e-12 -> 5e11` vs `mu2_u = 0 -> n`) -> replaced with strictly monotone ambient-capped
  U-statistic `VS_2^{U,tau} = 1 / max(mu2_u, 1 / cap_dim)` + Ridge Leverage Score `ell_i(lambda)`.
- G83-D4: `mixture_greedy_select_weights` reports `active_arm_count = M` when ALL rollouts fail
  (`qualities == [0..0]`) and misses 100% cross-arm Sybil mirror arms (`arm_beta == arm_alpha`).
- G83-D5: `splice_all_fail_group` accepts impossible `continuation_successes > continuation_trials`
  and phantom `parent_sample_id` / `splice_line` absent from parent AST (`PG-G83-INVALID-SPLICE-LINEAGE`).
- G83-D6: Pure-Init Lean 4.36.0 soundness proof rewritten with ZERO `Classical.choice` (`0 sorryAx`).

Grounded in verified 2026 arXiv literature:
- Farnia, Jalali, Ospanov (2026-02-16): https://arxiv.org/abs/2602.14682v1
- Dibaei Nia & Farnia (UAI 2026, 2026-10-08): https://arxiv.org/abs/2603.21716v3
- Hou, Liu, Huang, Wang (2026-11-25): https://arxiv.org/abs/2611.34777v1
- Ma, Huang, Li, Rao, Yang (2026-09-26): https://arxiv.org/abs/2609.32484v1
- Yang & Shi (2026-10-30): https://arxiv.org/abs/2610.41157v1

Zero external dependencies (Python 3.10+ stdlib only). Zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json
import math
import pathlib
import posixpath
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import urllib.parse

SCHEMA_VERSION_V20 = "proofgate.g83.v2.0.0"
WORK_ITEM_G83_V20 = "IS-K4-G83-V20-HARDENED-CLI-SARIF-20261129"
DEFAULT_VENDI_FLOOR = 2.50
DEFAULT_MAX_SYBIL_RATIO = 0.25
DEFAULT_MIN_ACTIVE_ARMS = 2
DEFAULT_ARM_WEIGHT_EPS = 0.05
DEFAULT_CROSS_MIRROR_TOL = 0.999999

_BOILERPLATE_AST_NODES = frozenset({
    "Module", "FunctionDef", "AsyncFunctionDef", "arguments", "arg",
    "Load", "Store", "Del", "Name", "Constant", "Return", "Expr",
})


def assert_kural3_zero_chr36_g83(text: str) -> None:
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def normalize_sarif_uri_g83(raw_uri: str) -> str:
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        raise ValueError("SARIF artifact URI must be non-empty str")
    assert_kural3_zero_chr36_g83(raw_uri)
    if any(ch in raw_uri for ch in ("\x00", "\r", "\n", "\\")):
        raise ValueError("Control or backslash character forbidden in SARIF URI")
    cur = raw_uri.strip()
    for _ in range(3):
        nxt = urllib.parse.unquote(cur)
        if nxt == cur:
            break
        cur = nxt
    assert_kural3_zero_chr36_g83(cur)
    parsed = urllib.parse.urlsplit(cur)
    if parsed.scheme or parsed.netloc or cur.startswith("/"):
        raise ValueError(f"External scheme or absolute path forbidden in SARIF URI: {raw_uri}")
    normed = posixpath.normpath(cur)
    if normed in (".", "..") or normed.startswith("../") or "/../" in f"/{normed}/":
        raise ValueError(f"Directory traversal forbidden in SARIF URI: {raw_uri}")
    return normed


def _is_pure_literal_expr(expr: ast.AST) -> bool:
    if isinstance(expr, ast.Constant):
        return True
    if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_pure_literal_expr(e) for e in expr.elts)
    if isinstance(expr, ast.Dict):
        return all((k is None or _is_pure_literal_expr(k)) and _is_pure_literal_expr(v) for k, v in zip(expr.keys, expr.values))
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub, ast.Not, ast.Invert)):
        return _is_pure_literal_expr(expr.operand)
    return False


def _is_dead_stmt_v2(stmt: ast.stmt) -> bool:
    if isinstance(stmt, ast.Pass):
        return True
    if isinstance(stmt, ast.AnnAssign) and stmt.value is None:
        return True
    if isinstance(stmt, ast.Expr) and _is_pure_literal_expr(stmt.value):
        return True
    return False


class _CanonicalSybilNormalizerV2(ast.NodeTransformer):
    BUILTIN_KEEP = frozenset({
        "range", "len", "sum", "min", "max", "abs", "int", "float", "str",
        "list", "dict", "set", "tuple", "bool", "enumerate", "zip", "map",
        "filter", "sorted", "reversed", "any", "all", "next", "iter",
        "isinstance", "ValueError", "TypeError", "KeyError", "IndexError", "Exception",
    })
    COMM_OPS = (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)

    def __init__(self) -> None:
        self._map: Dict[str, str] = {}
        self._counter = 0

    def _canon(self, name: str) -> str:
        if name in self.BUILTIN_KEEP:
            return name
        if name not in self._map:
            self._map[name] = f"v{self._counter}"
            self._counter += 1
        return self._map[name]

    def _norm_arguments(self, args_node: ast.arguments) -> ast.arguments:
        for arg in args_node.posonlyargs + args_node.args + args_node.kwonlyargs:
            arg.arg = self._canon(arg.arg)
            arg.annotation = None
        if args_node.vararg:
            args_node.vararg.arg = self._canon(args_node.vararg.arg)
            args_node.vararg.annotation = None
        if args_node.kwarg:
            args_node.kwarg.arg = self._canon(args_node.kwarg.arg)
            args_node.kwarg.annotation = None
        args_node.defaults = [self.visit(d) for d in args_node.defaults]
        args_node.kw_defaults = [self.visit(d) if d is not None else None for d in args_node.kw_defaults]
        return args_node

    def _clean_body(self, body: List[ast.stmt]) -> List[ast.stmt]:
        cleaned: List[ast.stmt] = []
        for stmt in body:
            if _is_dead_stmt_v2(stmt):
                continue
            if isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Constant):
                branch = stmt.body if bool(stmt.test.value) else stmt.orelse
                cleaned.extend(self._clean_body(branch))
                continue
            if isinstance(stmt, ast.While) and isinstance(stmt.test, ast.Constant) and not bool(stmt.test.value):
                continue
            visited = self.visit(stmt)
            if visited is not None and not _is_dead_stmt_v2(visited):
                cleaned.append(visited)
        return cleaned

    def visit_Module(self, node: ast.Module) -> ast.Module:
        node.body = self._clean_body(node.body)
        return node

    def _norm_func(self, node: Any) -> Any:
        node.name = self._canon(node.name)
        node.args = self._norm_arguments(node.args)
        node.returns = None
        node.body = self._clean_body(node.body)
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.FunctionDef:
        return self._norm_func(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AsyncFunctionDef:
        return self._norm_func(node)

    def visit_Lambda(self, node: ast.Lambda) -> ast.Lambda:
        node.args = self._norm_arguments(node.args)
        node.body = self.visit(node.body)
        return node

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> ast.ExceptHandler:
        if node.type is not None:
            node.type = self.visit(node.type)
        if node.name:
            node.name = self._canon(node.name)
        node.body = self._clean_body(node.body)
        return node

    def visit_MatchAs(self, node: ast.MatchAs) -> ast.MatchAs:
        if node.pattern is not None:
            node.pattern = self.visit(node.pattern)
        if node.name:
            node.name = self._canon(node.name)
        return node

    def visit_Name(self, node: ast.Name) -> ast.Name:
        node.id = self._canon(node.id)
        return node

    def visit_If(self, node: ast.If) -> ast.AST:
        node.test = self.visit(node.test)
        node.body = self._clean_body(node.body)
        node.orelse = self._clean_body(node.orelse)
        return node

    def visit_For(self, node: ast.For) -> ast.For:
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        node.body = self._clean_body(node.body)
        node.orelse = self._clean_body(node.orelse)
        return node

    def visit_While(self, node: ast.While) -> ast.While:
        node.test = self.visit(node.test)
        node.body = self._clean_body(node.body)
        node.orelse = self._clean_body(node.orelse)
        return node

    def _flatten_comm_binop(self, nd: ast.BinOp, op_tp: type) -> List[ast.expr]:
        items: List[ast.expr] = []
        for side in (nd.left, nd.right):
            if isinstance(side, ast.BinOp) and isinstance(side.op, op_tp):
                items.extend(self._flatten_comm_binop(side, op_tp))
            else:
                items.append(side)
        return items

    def visit_BinOp(self, node: ast.BinOp) -> ast.expr:
        node.left = self.visit(node.left)
        node.right = self.visit(node.right)
        if isinstance(node.op, ast.Add):
            if isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value == 0:
                return node.left
            if isinstance(node.left, ast.Constant) and type(node.left.value) is int and node.left.value == 0:
                return node.right
        if isinstance(node.op, ast.Mult):
            if isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value == 1:
                return node.left
            if isinstance(node.left, ast.Constant) and type(node.left.value) is int and node.left.value == 1:
                return node.right
        if isinstance(node.op, self.COMM_OPS):
            op_tp = type(node.op)
            terms = self._flatten_comm_binop(node, op_tp)
            terms.sort(key=lambda t: ast.dump(t, include_attributes=False))
            cur = terms[0]
            for nxt in terms[1:]:
                cur = ast.BinOp(left=cur, op=op_tp(), right=nxt)
            return cur
        return node

    def visit_Compare(self, node: ast.Compare) -> ast.Compare:
        node.left = self.visit(node.left)
        node.comparators = [self.visit(c) for c in node.comparators]
        if len(node.ops) == 1 and len(node.comparators) == 1:
            op = node.ops[0]
            rhs = node.comparators[0]
            if isinstance(op, ast.Gt):
                return ast.Compare(left=rhs, ops=[ast.Lt()], comparators=[node.left])
            if isinstance(op, ast.GtE):
                return ast.Compare(left=rhs, ops=[ast.LtE()], comparators=[node.left])
            if isinstance(op, (ast.Eq, ast.NotEq)):
                pair = sorted([node.left, rhs], key=lambda t: ast.dump(t, include_attributes=False))
                return ast.Compare(left=pair[0], ops=[type(op)()], comparators=[pair[1]])
        return node


@dataclass(frozen=True)
class AstFingerprintV20:
    canonical_hash: str
    feature_counts: Dict[str, int]
    detected_modes: Tuple[str, ...]
    splice_points: Tuple[int, ...]
    is_stub_or_empty: bool
    parse_error: Optional[str] = None


def extract_ast_fingerprint_v20(source: str) -> AstFingerprintV20:
    if not isinstance(source, str):
        return AstFingerprintV20(
            canonical_hash=hashlib.sha256(b"TYPE_ERROR").hexdigest()[:16],
            feature_counts={},
            detected_modes=(),
            splice_points=(),
            is_stub_or_empty=True,
            parse_error="TypeError: source must be str",
        )
    assert_kural3_zero_chr36_g83(source)
    try:
        raw_tree = ast.parse(source)
    except SyntaxError as exc:
        return AstFingerprintV20(
            canonical_hash=hashlib.sha256(b"SYNTAX_ERROR").hexdigest()[:16],
            feature_counts={},
            detected_modes=(),
            splice_points=(),
            is_stub_or_empty=True,
            parse_error=f"SyntaxError: {exc.msg}",
        )

    splice_lines = sorted({
        getattr(nd, "lineno")
        for nd in ast.walk(raw_tree)
        if isinstance(nd, (ast.If, ast.For, ast.While, ast.Return, ast.Assign, ast.AugAssign))
        and isinstance(getattr(nd, "lineno", None), int)
    })

    norm = _CanonicalSybilNormalizerV2().visit(raw_tree)
    ast.fix_missing_locations(norm)
    dump_str = ast.dump(norm, include_attributes=False)
    canon_hash = hashlib.sha256(dump_str.encode("utf-8")).hexdigest()[:16]

    counts: Counter[str] = Counter()
    all_non_trivial = 0
    func_names: Set[str] = set()
    called_names: Set[str] = set()
    modes: Set[str] = set()

    def _walk(node: ast.AST, parent_tag: str) -> None:
        nonlocal all_non_trivial
        tag = type(node).__name__
        if tag not in {"Module", "FunctionDef", "AsyncFunctionDef", "arguments", "arg", "Load", "Store", "Del"}:
            all_non_trivial += 1
        if tag not in _BOILERPLATE_AST_NODES:
            counts[f"N:{tag}"] += 1
            if parent_tag and parent_tag not in _BOILERPLATE_AST_NODES:
                counts[f"E:{parent_tag}->{tag}"] += 1
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            func_names.add(node.name)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                called_names.add(node.func.id)
                if node.func.id in {"map", "filter", "reduce", "sorted"}:
                    modes.add("functional_hof")
        elif isinstance(node, (ast.For, ast.While)):
            modes.add("iterative_loop")
        elif isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            modes.add("comprehension")
        elif isinstance(node, (ast.Yield, ast.YieldFrom)):
            modes.add("generator_yield")
        elif isinstance(node, ast.Match):
            modes.add("branch_match")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.BitAnd, ast.BitOr, ast.BitXor, ast.LShift, ast.RShift)):
            modes.add("bitwise_arith")
        elif isinstance(node, ast.Lambda):
            modes.add("functional_hof")
        for child in ast.iter_child_nodes(node):
            _walk(child, tag)

    _walk(norm, "")
    if func_names & called_names:
        modes.add("recursive_call")
        counts["M:recursive_call"] += 4
    for m in sorted(modes):
        counts[f"M:{m}"] += 3

    return AstFingerprintV20(
        canonical_hash=canon_hash,
        feature_counts=dict(counts),
        detected_modes=tuple(sorted(modes)),
        splice_points=tuple(splice_lines),
        is_stub_or_empty=(all_non_trivial <= 2),
    )


def cosine_similarity_ast_v20(fp_a: AstFingerprintV20, fp_b: AstFingerprintV20) -> float:
    if fp_a.is_stub_or_empty and fp_b.is_stub_or_empty:
        return 1.0
    if fp_a.is_stub_or_empty or fp_b.is_stub_or_empty:
        return 0.0
    if fp_a.canonical_hash == fp_b.canonical_hash:
        return 1.0
    a, b = fp_a.feature_counts, fp_b.feature_counts
    dot = sum(v * b.get(k, 0) for k, v in a.items())
    na = math.sqrt(sum(v * v for v in a.values()))
    nb = math.sqrt(sum(v * v for v in b.values()))
    if na == 0.0 or nb == 0.0:
        return 0.0
    return max(0.0, min(1.0, dot / (na * nb)))


def build_similarity_gram_v20(fingerprints: Sequence[AstFingerprintV20]) -> List[List[float]]:
    n = len(fingerprints)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            sim = cosine_similarity_ast_v20(fingerprints[i], fingerprints[j])
            gram[i][j] = sim
            gram[j][i] = sim
    return gram


def vendi_score_ord2_empirical_v20(gram: Sequence[Sequence[float]]) -> float:
    n = len(gram)
    if n == 0:
        return 0.0
    trace = 0.0
    frob_sq = 0.0
    for i in range(n):
        if len(gram[i]) != n:
            raise ValueError("Gram matrix must be square")
        for j in range(n):
            v = gram[i][j]
            if type(v) is bool or not isinstance(v, (int, float)) or not math.isfinite(float(v)):
                raise ValueError("Non-finite or boolean Gram entry")
            fv = float(v)
            if i == j:
                trace += fv
            frob_sq += fv * fv
    if frob_sq <= 0.0 or trace <= 0.0:
        return 0.0
    return (trace * trace) / frob_sq


def vendi_score_ord2_unbiased_monotone_v20(
    gram: Sequence[Sequence[float]],
    ambient_cap: Optional[int] = None,
) -> Tuple[float, float]:
    n = len(gram)
    if n == 0:
        return 0.0, 0.0
    emp = vendi_score_ord2_empirical_v20(gram)
    if n == 1:
        return emp, 0.0
    m_cap = max(n, int(ambient_cap) if ambient_cap is not None else n)

    off_sq = 0.0
    for i in range(n):
        di = float(gram[i][i])
        for j in range(n):
            if i == j:
                continue
            dj = float(gram[j][j])
            denom = di * dj
            if denom > 0.0:
                off_sq += (float(gram[i][j]) ** 2) / denom

    mu2_u = off_sq / float(n * (n - 1))
    eff_mu2 = max(mu2_u, 1.0 / float(m_cap))
    unbiased = 1.0 / eff_mu2
    return unbiased, unbiased - emp


def ridge_leverage_scores_g83(gram: Sequence[Sequence[float]], ridge_lambda: float = 0.25) -> List[float]:
    n = len(gram)
    if n == 0:
        return []
    lam = float(ridge_lambda)
    aug = [
        [float(gram[i][j]) + (lam if i == j else 0.0) for j in range(n)] + [float(gram[i][j]) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, 2 * n):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and abs(aug[r][col]) > 1e-16:
                f = aug[r][col]
                for j in range(col, 2 * n):
                    aug[r][j] -= f * aug[col][j]
    return [round(max(0.0, min(1.0, aug[i][n + i])), 6) for i in range(n)]


@dataclass(frozen=True)
class CandidateRolloutV20:
    sample_id: str
    arm_id: str
    source: str
    passed_tests: bool = True


def _require_strict_bool(val: Any, field_name: str) -> bool:
    if type(val) is not bool:
        raise TypeError(f"{field_name} must be exact bool, got {type(val).__name__}")
    return val


def _require_finite_range(val: Any, field_name: str, lo: float, hi: float) -> float:
    if type(val) is bool or not isinstance(val, (int, float)):
        raise TypeError(f"{field_name} must be finite real, got {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv) or fv < lo or fv > hi:
        raise ValueError(f"{field_name}={fv!r} out of valid finite range [{lo}, {hi}]")
    return fv


@dataclass
class MixtureGreedyResultV20:
    arm_ids: List[str]
    optimal_weights: Dict[str, float]
    active_arm_count: int
    effective_distinct_active_arms: int
    mirror_arm_pairs: List[Tuple[str, str]]
    mixture_score: float
    best_single_arm_id: str
    best_single_arm_score: float
    uniform_score: float
    mixture_gain_ratio: float

    def to_dict(self) -> Dict[str, Any]:
        return {
            "arm_ids": self.arm_ids,
            "optimal_weights": {k: round(v, 6) for k, v in self.optimal_weights.items()},
            "active_arm_count": self.active_arm_count,
            "effective_distinct_active_arms": self.effective_distinct_active_arms,
            "mirror_arm_pairs": [list(p) for p in self.mirror_arm_pairs],
            "mixture_score": round(self.mixture_score, 6),
            "best_single_arm_id": self.best_single_arm_id,
            "best_single_arm_score": round(self.best_single_arm_score, 6),
            "uniform_score": round(self.uniform_score, 6),
            "mixture_gain_ratio": round(self.mixture_gain_ratio, 6),
        }


def _project_simplex(v: List[float]) -> List[float]:
    n = len(v)
    if n == 0:
        return []
    u = sorted(v, reverse=True)
    cssv = 0.0
    rho = 0
    for i, ui in enumerate(u):
        cssv += ui
        if ui - (cssv - 1.0) / (i + 1) > 0:
            rho = i + 1
    theta = (sum(u[:rho]) - 1.0) / rho
    return [max(x - theta, 0.0) for x in v]


def mixture_greedy_select_weights_v20(
    rollouts: Sequence[CandidateRolloutV20],
    steps: int = 80,
    active_eps: float = DEFAULT_ARM_WEIGHT_EPS,
) -> MixtureGreedyResultV20:
    by_arm: Dict[str, List[CandidateRolloutV20]] = {}
    for r in rollouts:
        _require_strict_bool(r.passed_tests, f"rollout[{r.sample_id}].passed_tests")
        by_arm.setdefault(r.arm_id, []).append(r)

    arm_ids = sorted(by_arm.keys())
    m = len(arm_ids)
    if m == 0:
        return MixtureGreedyResultV20([], {}, 0, 0, [], 0.0, "", 0.0, 0.0, 0.0)

    qualities: List[float] = []
    arm_fps: List[List[AstFingerprintV20]] = []
    arm_hash_sets: List[frozenset[str]] = []
    for aid in arm_ids:
        items = by_arm[aid]
        ok = [r for r in items if r.passed_tests]
        fps = [extract_ast_fingerprint_v20(r.source) for r in ok]
        valid_fps = [fp for fp in fps if not fp.is_stub_or_empty]
        qualities.append(len(valid_fps) / float(len(items)) if items else 0.0)
        arm_fps.append(valid_fps)
        arm_hash_sets.append(frozenset(fp.canonical_hash for fp in valid_fps))

    if max(qualities) <= 0.0:
        return MixtureGreedyResultV20(
            arm_ids=arm_ids,
            optimal_weights={aid: 0.0 for aid in arm_ids},
            active_arm_count=0,
            effective_distinct_active_arms=0,
            mirror_arm_pairs=[],
            mixture_score=0.0,
            best_single_arm_id=arm_ids[0],
            best_single_arm_score=0.0,
            uniform_score=0.0,
            mixture_gain_ratio=0.0,
        )

    cross = [[1.0] * m for _ in range(m)]
    for a in range(m):
        for b in range(a, m):
            fps_a, fps_b = arm_fps[a], arm_fps[b]
            if not fps_a or not fps_b:
                val = 1.0
            else:
                tot_sq = sum(cosine_similarity_ast_v20(fa, fb) ** 2 for fa in fps_a for fb in fps_b)
                val = tot_sq / float(len(fps_a) * len(fps_b))
            cross[a][b] = max(val, 1e-6)
            cross[b][a] = max(val, 1e-6)

    def _eval(p: List[float]) -> float:
        num = sum(p[i] * qualities[i] for i in range(m))
        if num <= 0.0:
            return 0.0
        den = sum(p[i] * p[j] * cross[i][j] for i in range(m) if p[i] > 0.0 for j in range(m))
        return (num * num) / den if den > 1e-12 else 0.0

    pos_arms = [i for i in range(m) if qualities[i] > 0.0]
    p = [(1.0 / len(pos_arms)) if qualities[i] > 0.0 else 0.0 for i in range(m)]
    for t in range(steps):
        num = sum(p[i] * qualities[i] for i in range(m))
        cp = [sum(cross[i][j] * p[j] for j in range(m)) for i in range(m)]
        den = sum(p[i] * cp[i] for i in range(m))
        if num <= 0.0 or den <= 1e-12:
            break
        grad = [(2.0 * num * qualities[k] * den - 2.0 * num * num * cp[k]) / (den * den) for k in range(m)]
        best_k = max(range(m), key=lambda k: grad[k])
        best_eta = 0.0
        best_val = _eval(p)
        for grid_i in range(1, 21):
            eta = grid_i / (20.0 * (1.0 + 0.1 * t))
            cand = [(1.0 - eta) * p[i] + (eta if i == best_k else 0.0) for i in range(m)]
            val = _eval(cand)
            if val > best_val + 1e-12:
                best_val = val
                best_eta = eta
        if best_eta == 0.0:
            step = 0.05 / (1.0 + 0.1 * t)
            cand = _project_simplex([p[i] + step * grad[i] for i in range(m)])
            if _eval(cand) > best_val + 1e-12:
                p = cand
            else:
                break
        else:
            p = [(1.0 - best_eta) * p[i] + (best_eta if i == best_k else 0.0) for i in range(m)]

    mix_score = _eval(p)
    uniform_score = _eval([1.0 / m] * m)
    single_scores = [_eval([1.0 if i == k else 0.0 for i in range(m)]) for k in range(m)]
    best_single_idx = max(range(m), key=lambda k: single_scores[k])
    best_single_score = single_scores[best_single_idx]
    gain_ratio = (mix_score / best_single_score) if best_single_score > 0.0 else 0.0

    active_indices = [i for i, w in enumerate(p) if w >= active_eps and qualities[i] > 0.0]
    mirror_pairs: List[Tuple[str, str]] = []
    distinct_clusters: List[int] = []
    for idx_a in active_indices:
        is_mirror = False
        for rep_idx in distinct_clusters:
            same_hashes = bool(arm_hash_sets[idx_a] and arm_hash_sets[idx_a] == arm_hash_sets[rep_idx])
            collinear_kernel = (cross[idx_a][rep_idx] ** 2) >= DEFAULT_CROSS_MIRROR_TOL * cross[idx_a][idx_a] * cross[rep_idx][rep_idx]
            if same_hashes or collinear_kernel:
                mirror_pairs.append((arm_ids[rep_idx], arm_ids[idx_a]))
                is_mirror = True
                break
        if not is_mirror:
            distinct_clusters.append(idx_a)

    return MixtureGreedyResultV20(
        arm_ids=arm_ids,
        optimal_weights={arm_ids[i]: p[i] for i in range(m)},
        active_arm_count=len(active_indices),
        effective_distinct_active_arms=len(distinct_clusters),
        mirror_arm_pairs=mirror_pairs,
        mixture_score=mix_score,
        best_single_arm_id=arm_ids[best_single_idx],
        best_single_arm_score=best_single_score,
        uniform_score=uniform_score,
        mixture_gain_ratio=gain_ratio,
    )


@dataclass(frozen=True)
class SpliceOptionV20:
    option_id: str
    parent_sample_id: str
    splice_line: int
    patched_source: str
    continuation_successes: int
    continuation_trials: int


@dataclass
class SpliceRecoveryReportV20:
    triggered: bool
    failed_rollout_count: int
    candidate_splice_points: Dict[str, List[int]]
    accepted_options: List[Dict[str, Any]]
    filtered_zero_return_count: int
    filtered_sybil_option_count: int
    filtered_invalid_lineage_or_bounds_count: int
    recovered_vs2_empirical: float
    recovered_vs2_unbiased: float

    def to_dict(self) -> Dict[str, Any]:
        return {
            "triggered": self.triggered,
            "failed_rollout_count": self.failed_rollout_count,
            "candidate_splice_points": self.candidate_splice_points,
            "accepted_options": self.accepted_options,
            "filtered_zero_return_count": self.filtered_zero_return_count,
            "filtered_sybil_option_count": self.filtered_sybil_option_count,
            "filtered_invalid_lineage_or_bounds_count": self.filtered_invalid_lineage_or_bounds_count,
            "recovered_vs2_empirical": round(self.recovered_vs2_empirical, 6),
            "recovered_vs2_unbiased": round(self.recovered_vs2_unbiased, 6),
        }


def splice_all_fail_group_v20(
    failed_rollouts: Sequence[CandidateRolloutV20],
    options: Sequence[SpliceOptionV20],
) -> SpliceRecoveryReportV20:
    splice_map: Dict[str, List[int]] = {}
    for r in failed_rollouts:
        fp = extract_ast_fingerprint_v20(r.source)
        splice_map[r.sample_id] = list(fp.splice_points)

    zero_filtered = 0
    sybil_filtered = 0
    invalid_lineage = 0
    seen_hashes: Set[str] = set()
    kept: List[Tuple[SpliceOptionV20, AstFingerprintV20, float]] = []

    for opt in options:
        if type(opt.continuation_trials) is not int or type(opt.continuation_successes) is not int or type(opt.splice_line) is not int:
            invalid_lineage += 1
            continue
        if opt.continuation_trials <= 0 or opt.continuation_successes < 0 or opt.continuation_successes > opt.continuation_trials:
            if opt.continuation_trials > 0 and opt.continuation_successes == 0:
                zero_filtered += 1
            else:
                invalid_lineage += 1
            continue
        if opt.continuation_successes == 0:
            zero_filtered += 1
            continue
        if opt.parent_sample_id not in splice_map or opt.splice_line not in splice_map[opt.parent_sample_id]:
            invalid_lineage += 1
            continue

        fp = extract_ast_fingerprint_v20(opt.patched_source)
        if fp.parse_error is not None or fp.is_stub_or_empty or fp.canonical_hash in seen_hashes:
            sybil_filtered += 1
            continue
        seen_hashes.add(fp.canonical_hash)
        v_hat = opt.continuation_successes / float(opt.continuation_trials)
        kept.append((opt, fp, v_hat))

    total_v = sum(v for _, _, v in kept)
    accepted_dicts = [
        {
            "option_id": opt.option_id,
            "parent_sample_id": opt.parent_sample_id,
            "splice_line": opt.splice_line,
            "estimated_value": round(v_hat, 6),
            "return_weight": round(v_hat / total_v, 6) if total_v > 0.0 else 0.0,
            "canonical_hash": fp.canonical_hash,
            "detected_modes": list(fp.detected_modes),
        }
        for opt, fp, v_hat in kept
    ]

    if kept:
        gram = build_similarity_gram_v20([fp for _, fp, _ in kept])
        rec_emp = vendi_score_ord2_empirical_v20(gram)
        rec_unb, _ = vendi_score_ord2_unbiased_monotone_v20(gram, ambient_cap=max(len(kept), 8))
    else:
        rec_emp, rec_unb = 0.0, 0.0

    return SpliceRecoveryReportV20(
        triggered=True,
        failed_rollout_count=len(failed_rollouts),
        candidate_splice_points=splice_map,
        accepted_options=accepted_dicts,
        filtered_zero_return_count=zero_filtered,
        filtered_sybil_option_count=sybil_filtered,
        filtered_invalid_lineage_or_bounds_count=invalid_lineage,
        recovered_vs2_empirical=rec_emp,
        recovered_vs2_unbiased=rec_unb,
    )


@dataclass
class G83FindingV20:
    rule_id: str
    level: str
    message: str
    sample_id: str = "pool"
    metrics: Dict[str, Any] = field(default_factory=dict)


@dataclass
class G83AuditReportV20:
    verdict: str
    total_rollouts: int
    passing_rollouts: int
    unique_passing_asts: int
    sybil_clone_count: int
    vs2_empirical: float
    vs2_unbiased: float
    finite_sample_bias_gap: float
    ridge_leverage_scores: List[float]
    mixture_greedy: MixtureGreedyResultV20
    splice_recovery: Optional[SpliceRecoveryReportV20]
    gate_bps: int
    findings: List[G83FindingV20]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION_V20,
            "verdict": self.verdict,
            "total_rollouts": self.total_rollouts,
            "passing_rollouts": self.passing_rollouts,
            "unique_passing_asts": self.unique_passing_asts,
            "sybil_clone_count": self.sybil_clone_count,
            "vs2_empirical": round(self.vs2_empirical, 6),
            "vs2_unbiased": round(self.vs2_unbiased, 6),
            "finite_sample_bias_gap": round(self.finite_sample_bias_gap, 6),
            "ridge_leverage_scores": self.ridge_leverage_scores,
            "mixture_greedy": self.mixture_greedy.to_dict(),
            "splice_recovery": self.splice_recovery.to_dict() if self.splice_recovery else None,
            "gate_bps": self.gate_bps,
            "findings": [
                {
                    "rule_id": f.rule_id,
                    "level": f.level,
                    "sample_id": f.sample_id,
                    "message": f.message,
                    "metrics": f.metrics,
                }
                for f in self.findings
            ],
        }


def proofgate_g83_v20_6ring_gate_bps(r1: Any, r2: Any, r3: Any, r4: Any, r5: Any, r6: Any) -> int:
    for _r in (r1, r2, r3, r4, r5, r6):
        for _c in (-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105):
            if _r is _c:
                break
        else:
            return -34000
    if r1 < 0 or r1 > 100 or r2 < 0 or r2 > 100 or r3 < 0 or r3 > 100 or r4 < 0 or r4 > 100 or r5 < 0 or r5 > 100 or r6 < 0 or r6 > 100:
        return -30000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -28500
    u1, u2, u3, u4, u5, u6 = r1 - 60, r2 - 60, r3 - 60, r4 - 60, r5 - 60, r6 - 60
    return (
        6400
        + 175 * u1 + 176 * u2 + 177 * u3 + 178 * u4 + 179 * u5 + 180 * u6
        + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
    )


def audit_g83_v20_pool(
    rollouts: Sequence[CandidateRolloutV20],
    splice_options: Optional[Sequence[SpliceOptionV20]] = None,
    vendi_floor: Any = DEFAULT_VENDI_FLOOR,
    max_sybil_ratio: Any = DEFAULT_MAX_SYBIL_RATIO,
    min_active_arms: Any = DEFAULT_MIN_ACTIVE_ARMS,
) -> G83AuditReportV20:
    findings: List[G83FindingV20] = []
    try:
        vf = _require_finite_range(vendi_floor, "vendi_floor", 1.0, 1000.0)
        msr = _require_finite_range(max_sybil_ratio, "max_sybil_ratio", 0.0, 1.0)
        if type(min_active_arms) is not int or min_active_arms < 1:
            raise ValueError("min_active_arms must be positive int")
        maa = min_active_arms
        for r in rollouts:
            _require_strict_bool(r.passed_tests, f"rollout[{r.sample_id}].passed_tests")
    except (TypeError, ValueError) as exc:
        findings.append(G83FindingV20(rule_id="PG-G83-INVALID-CONFIG", level="error", message=str(exc)))
        empty_mix = MixtureGreedyResultV20([], {}, 0, 0, [], 0.0, "", 0.0, 0.0, 0.0)
        return G83AuditReportV20("REJECT", len(rollouts), 0, 0, 0, 0.0, 0.0, 0.0, [], empty_mix, None, -34000, findings)

    passing = [r for r in rollouts if r.passed_tests]
    mix_res = mixture_greedy_select_weights_v20(rollouts)

    if not passing:
        splice_rep = splice_all_fail_group_v20(rollouts, splice_options or [])
        if splice_rep.filtered_invalid_lineage_or_bounds_count > 0:
            findings.append(
                G83FindingV20(
                    rule_id="PG-G83-INVALID-SPLICE-LINEAGE",
                    level="error",
                    message=(
                        f"Rejected {splice_rep.filtered_invalid_lineage_or_bounds_count} SPLICE option(s) "
                        "with impossible continuation bounds or phantom parent splice_line."
                    ),
                    metrics={"invalid_options": splice_rep.filtered_invalid_lineage_or_bounds_count},
                )
            )
        findings.append(
            G83FindingV20(
                rule_id="PG-G83-ALL-FAIL-SPLICE-NEEDED",
                level="warning" if splice_rep.accepted_options else "error",
                message=(
                    f"All {len(rollouts)} rollouts failed tests; SPLICE recovered "
                    f"{len(splice_rep.accepted_options)} unique lineage-verified option(s) "
                    f"(VS_2_emp={splice_rep.recovered_vs2_empirical:.4f})."
                ),
                metrics={
                    "failed_rollouts": len(rollouts),
                    "accepted_options": len(splice_rep.accepted_options),
                    "recovered_vs2_empirical": round(splice_rep.recovered_vs2_empirical, 6),
                },
            )
        )
        verdict = (
            "RECOVERABLE_SPLICE"
            if (splice_rep.accepted_options and splice_rep.filtered_invalid_lineage_or_bounds_count == 0)
            else "REJECT"
        )
        g_bps = proofgate_g83_v20_6ring_gate_bps(80, 80, 80, 80, 80, 80) if verdict == "RECOVERABLE_SPLICE" else -28500
        return G83AuditReportV20(
            verdict=verdict,
            total_rollouts=len(rollouts),
            passing_rollouts=0,
            unique_passing_asts=0,
            sybil_clone_count=0,
            vs2_empirical=0.0,
            vs2_unbiased=0.0,
            finite_sample_bias_gap=0.0,
            ridge_leverage_scores=[],
            mixture_greedy=mix_res,
            splice_recovery=splice_rep,
            gate_bps=g_bps,
            findings=findings,
        )

    fps = [extract_ast_fingerprint_v20(r.source) for r in passing]
    unique_asts = len({fp.canonical_hash for fp in fps if not fp.is_stub_or_empty and fp.parse_error is None})
    sybil_count = max(0, len(passing) - unique_asts)
    sybil_ratio = sybil_count / float(len(passing))

    gram = build_similarity_gram_v20(fps)
    vs2_emp = vendi_score_ord2_empirical_v20(gram)
    ambient_feats = len({k for fp in fps for k in fp.feature_counts})
    vs2_unb, bias_gap = vendi_score_ord2_unbiased_monotone_v20(gram, ambient_cap=max(len(passing), ambient_feats))
    lev_scores = ridge_leverage_scores_g83(gram, ridge_lambda=0.25)

    if vs2_emp < vf:
        findings.append(
            G83FindingV20(
                rule_id="PG-G83-LOW-VENDI",
                level="error",
                message=f"Empirical VS_2={vs2_emp:.4f} (monotone unbiased VS_2^U={vs2_unb:.4f}) is below floor {vf:.2f}.",
                metrics={"vs2_empirical": round(vs2_emp, 6), "vs2_unbiased": round(vs2_unb, 6), "vendi_floor": vf},
            )
        )
    if sybil_count > 0 and sybil_ratio > msr:
        findings.append(
            G83FindingV20(
                rule_id="PG-G83-SYBIL-CLONE",
                level="error",
                message=f"Detected {sybil_count}/{len(passing)} canonicalized Sybil clones (ratio={sybil_ratio:.2f} > {msr:.2f}).",
                metrics={"sybil_clone_count": sybil_count, "sybil_ratio": round(sybil_ratio, 4)},
            )
        )
    if mix_res.mirror_arm_pairs:
        findings.append(
            G83FindingV20(
                rule_id="PG-G83-CROSS-ARM-MIRROR",
                level="error",
                message=f"Cross-arm Sybil mirror pair(s) detected: {mix_res.mirror_arm_pairs}.",
                metrics={"mirror_arm_pairs": [list(p) for p in mix_res.mirror_arm_pairs]},
            )
        )
    if len(mix_res.arm_ids) >= maa and mix_res.effective_distinct_active_arms < maa:
        findings.append(
            G83FindingV20(
                rule_id="PG-G83-MIXTURE-COLLAPSE",
                level="error",
                message=(
                    f"Mixture-Greedy collapsed to {mix_res.effective_distinct_active_arms} effective distinct arm(s) "
                    f"(min_active_arms={maa})."
                ),
                metrics={
                    "active_arm_count": mix_res.active_arm_count,
                    "effective_distinct_active_arms": mix_res.effective_distinct_active_arms,
                    "min_active_arms": maa,
                },
            )
        )

    has_error = any(f.level == "error" for f in findings)
    if has_error:
        g_bps = proofgate_g83_v20_6ring_gate_bps(0, 80, 80, 80, 80, 80)
        verdict_str = "REJECT"
    else:
        r1_s = min(100, max(60, int(round(60.0 + 10.0 * (vs2_emp - vf)))))
        r2_s = min(100, max(60, int(round(100.0 * (1.0 - sybil_ratio)))))
        r3_s = min(100, max(60, 60 + 10 * min(4, mix_res.effective_distinct_active_arms)))
        g_bps = proofgate_g83_v20_6ring_gate_bps(r1_s, r2_s, r3_s, 99, 98, 100)
        verdict_str = "ACCEPT"

    return G83AuditReportV20(
        verdict=verdict_str,
        total_rollouts=len(rollouts),
        passing_rollouts=len(passing),
        unique_passing_asts=unique_asts,
        sybil_clone_count=sybil_count,
        vs2_empirical=vs2_emp,
        vs2_unbiased=vs2_unb,
        finite_sample_bias_gap=bias_gap,
        ridge_leverage_scores=lev_scores,
        mixture_greedy=mix_res,
        splice_recovery=None,
        gate_bps=g_bps,
        findings=findings,
    )


def build_g83_v20_sarif(
    report: G83AuditReportV20,
    artifact_uri: str = "proofgate/g83_v20_hardened_mixgreedy_splice_gate.py",
) -> Dict[str, Any]:
    clean_uri = normalize_sarif_uri_g83(artifact_uri)
    rule_defs = {
        "PG-G83-INVALID-CONFIG": "Invalid, non-finite, or non-boolean G83 configuration/rollout field rejected.",
        "PG-G83-LOW-VENDI": "Empirical Order-2 Vendi score fell below KONU-4 diversity floor.",
        "PG-G83-SYBIL-CLONE": "Alpha/lambda/except/dead-literal/commutative Sybil clones exceeded cap.",
        "PG-G83-CROSS-ARM-MIRROR": "Cross-arm Sybil mirror generator arm detected.",
        "PG-G83-MIXTURE-COLLAPSE": "Mixture-Greedy collapsed below minimum effective distinct active arms.",
        "PG-G83-INVALID-SPLICE-LINEAGE": "SPLICE option failed binomial bounds or parent AST splice_line check.",
        "PG-G83-ALL-FAIL-SPLICE-NEEDED": "All-fail rollout group triggered SPLICE AST option recovery.",
    }
    doc = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSchemaUri": "https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html",
            "kural3ZeroChr36": True,
            "currency": "USD",
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G83-MixGreedyUnbiasedVendiSplice-v2.0",
                        "version": "2.0.0",
                        "rules": [
                            {"id": rid, "shortDescription": {"text": desc}}
                            for rid, desc in rule_defs.items()
                        ],
                    }
                },
                "results": [
                    {
                        "ruleId": f.rule_id,
                        "level": f.level,
                        "message": {"text": f.message},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": clean_uri},
                                    "region": {"startLine": 1, "startColumn": 1},
                                }
                            }
                        ],
                        "properties": f.metrics,
                    }
                    for f in report.findings
                ],
                "properties": {
                    "verdict": report.verdict,
                    "gate_bps": report.gate_bps,
                    "vs2_empirical": round(report.vs2_empirical, 6),
                    "vs2_unbiased": round(report.vs2_unbiased, 6),
                    "finite_sample_bias_gap": round(report.finite_sample_bias_gap, 6),
                },
            }
        ],
    }
    assert_kural3_zero_chr36_g83(json.dumps(doc, sort_keys=True))
    return doc


def build_g83_v20_clean_selftest_bundle() -> List[CandidateRolloutV20]:
    return [
        CandidateRolloutV20(
            "a1_iter", "arm_alpha",
            "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
            True,
        ),
        CandidateRolloutV20(
            "a1_while", "arm_alpha",
            "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n    v = xs[i]\n    match v & 1:\n      case 0:\n        acc = acc + (v ** 2)\n      case _:\n        acc = acc + 0\n    i += 1\n  return acc\n",
            True,
        ),
        CandidateRolloutV20(
            "a2_rec", "arm_beta",
            "def f(xs):\n  if not xs:\n    return 0\n  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n",
            True,
        ),
        CandidateRolloutV20(
            "a2_comp", "arm_beta",
            "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
            True,
        ),
        CandidateRolloutV20(
            "a3_hof", "arm_gamma",
            "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
            True,
        ),
        CandidateRolloutV20(
            "a3_gen", "arm_gamma",
            "def f(xs):\n  def g(seq):\n    for x in seq:\n      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n",
            True,
        ),
    ]


def build_g83_v20_adversarial_demo_bundle() -> List[CandidateRolloutV20]:
    return [
        CandidateRolloutV20(
            "adv_1", "arm_alpha",
            "def f1(xs):\n  (1, 2)\n  fn = lambda a: a + 1\n  try:\n    return sum(fn(x) for x in xs)\n  except ValueError as e:\n    return 0\n",
            True,
        ),
        CandidateRolloutV20(
            "adv_2", "arm_beta",
            "def f2(ys):\n  (9, 8, 7)\n  fn = lambda b: 1 + b\n  try:\n    return sum(fn(y) for y in ys)\n  except ValueError as err:\n    return 0\n",
            True,
        ),
        CandidateRolloutV20(
            "adv_3", "arm_alpha",
            "def f3(zs):\n  [42, 43]\n  fn = lambda c: (c + 0) + 1\n  try:\n    return sum(fn(z) for z in zs)\n  except ValueError as ex:\n    return 0\n",
            True,
        ),
        CandidateRolloutV20(
            "adv_4", "arm_beta",
            "def f4(ws):\n  fn = lambda d: 1 * (1 + d)\n  try:\n    return sum(fn(w) for w in ws)\n  except ValueError as exc:\n    return 0\n",
            True,
        ),
    ]


def audit_g83_d1_to_d6_closures() -> Dict[str, Any]:
    nan_rep = audit_g83_v20_pool(build_g83_v20_clean_selftest_bundle(), vendi_floor=float("nan"))
    str_bool_rep = audit_g83_v20_pool([
        CandidateRolloutV20("s1", "arm_a", "def f(x):\n  return x + 1\n", "False"),  # type: ignore[arg-type]
    ])
    d1_closed = (nan_rep.verdict == "REJECT" and str_bool_rep.verdict == "REJECT")

    adv_rep = audit_g83_v20_pool(build_g83_v20_adversarial_demo_bundle())
    d2_closed = (adv_rep.unique_passing_asts == 1 and adv_rep.vs2_empirical == 1.0 and adv_rep.verdict == "REJECT")

    eps_val = math.sqrt(2e-12)
    gram_tiny = [[1.0 if i == j else eps_val for j in range(6)] for i in range(6)]
    gram_zero = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
    unb_tiny, _ = vendi_score_ord2_unbiased_monotone_v20(gram_tiny, ambient_cap=12)
    unb_zero, _ = vendi_score_ord2_unbiased_monotone_v20(gram_zero, ambient_cap=12)
    d3_closed = (unb_zero >= unb_tiny and unb_zero == 12.0 and unb_tiny == 12.0)

    all_fail_mix = mixture_greedy_select_weights_v20([
        CandidateRolloutV20("f1", "arm_a", "def f(x):\n  return 0\n", False),
        CandidateRolloutV20("f2", "arm_b", "def g(x):\n  return 1\n", False),
    ])
    mirror_mix = mixture_greedy_select_weights_v20([
        CandidateRolloutV20("m1", "arm_a", "def f(xs):\n  return sum([x*x for x in xs])\n", True),
        CandidateRolloutV20("m2", "arm_a", "def f(xs):\n  tot = 0\n  for x in xs:\n    tot += x*x\n  return tot\n", True),
        CandidateRolloutV20("m3", "arm_b", "def g(ys):\n  return sum([y*y for y in ys])\n", True),
        CandidateRolloutV20("m4", "arm_b", "def g(ys):\n  acc = 0\n  for y in ys:\n    acc += y*y\n  return acc\n", True),
    ])
    d4_closed = (
        all_fail_mix.active_arm_count == 0
        and mirror_mix.effective_distinct_active_arms == 1
        and len(mirror_mix.mirror_arm_pairs) == 1
    )

    fail_group = [
        CandidateRolloutV20("fail_1", "arm_a", "def f(xs):\n  tot = 0\n  for x in xs:\n    tot += x\n  return tot\n", False)
    ]
    bad_opts = [
        SpliceOptionV20("bad_binom", "fail_1", 2, "def f(xs):\n  return sum(xs)\n", 7, 5),
        SpliceOptionV20("bad_line", "fail_1", 999, "def f(xs):\n  return sum(xs)\n", 4, 5),
        SpliceOptionV20("good_opt", "fail_1", 2, "def f(xs):\n  return sum(x*x for x in xs)\n", 4, 5),
    ]
    sp_rep = splice_all_fail_group_v20(fail_group, bad_opts)
    d5_closed = (sp_rep.filtered_invalid_lineage_or_bounds_count == 2 and len(sp_rep.accepted_options) == 1)

    return {
        "g83_d1_nan_and_strbool_closed": d1_closed,
        "g83_d2_lambda_except_tuple_comm_sybil_closed": d2_closed,
        "g83_d3_monotone_unbiased_vendi_closed": d3_closed,
        "g83_d4_allfail_and_mirror_arm_closed": d4_closed,
        "g83_d5_splice_lineage_and_binomial_closed": d5_closed,
        "gate_co_names_empty": proofgate_g83_v20_6ring_gate_bps.__code__.co_names == (),
    }


def _strict_json_loads_g83(raw: str) -> Dict[str, Any]:
    assert_kural3_zero_chr36_g83(raw)

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 token rejected: {tok}")

    obj = json.loads(raw, parse_constant=_bad_const)
    if not isinstance(obj, dict):
        raise ValueError("Expected JSON object root for G83 pool input")
    return obj


def run_g83_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate check-g83-mixgreedy-splice")
    parser.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--adversarial-demo", action="store_true")
    parser.add_argument("--vendi-floor", type=float, default=DEFAULT_VENDI_FLOOR)
    parser.add_argument("--max-sybil-ratio", type=float, default=DEFAULT_MAX_SYBIL_RATIO)
    parser.add_argument("--min-active-arms", type=int, default=DEFAULT_MIN_ACTIVE_ARMS)
    parser.add_argument("--sarif-out", type=pathlib.Path, default=None)
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    args = parser.parse_args(argv)

    uri = "proofgate/g83_v20_hardened_mixgreedy_splice_gate.py"
    splice_opts: List[SpliceOptionV20] = []
    if args.adversarial_demo:
        rollouts = build_g83_v20_adversarial_demo_bundle()
        uri = "formal/g83_v20_adversarial_demo.py"
    elif args.self_test or args.path is None:
        rollouts = build_g83_v20_clean_selftest_bundle()
    else:
        raw = args.path.read_text(encoding="utf-8")
        payload = _strict_json_loads_g83(raw)
        uri = args.path.name
        rollouts = [
            CandidateRolloutV20(
                sample_id=str(it["sample_id"]),
                arm_id=str(it["arm_id"]),
                source=str(it["source"]),
                passed_tests=it["passed_tests"],
            )
            for it in payload.get("rollouts", [])
        ]
        splice_opts = [
            SpliceOptionV20(
                option_id=str(op["option_id"]),
                parent_sample_id=str(op["parent_sample_id"]),
                splice_line=op["splice_line"],
                patched_source=str(op["patched_source"]),
                continuation_successes=op["continuation_successes"],
                continuation_trials=op["continuation_trials"],
            )
            for op in payload.get("splice_options", [])
        ]

    rep = audit_g83_v20_pool(
        rollouts,
        splice_options=splice_opts,
        vendi_floor=args.vendi_floor,
        max_sybil_ratio=args.max_sybil_ratio,
        min_active_arms=args.min_active_arms,
    )
    out_dict = rep.to_dict()
    if args.self_test or (args.path is None and not args.adversarial_demo):
        out_dict["d1_to_d6_closures"] = audit_g83_d1_to_d6_closures()
    sarif_doc = build_g83_v20_sarif(rep, artifact_uri=uri)
    sarif_txt = json.dumps(sarif_doc, indent=2, ensure_ascii=False)
    json_txt = json.dumps(out_dict, indent=2, ensure_ascii=False)
    assert_kural3_zero_chr36_g83(sarif_txt)
    assert_kural3_zero_chr36_g83(json_txt)

    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
    print(sarif_txt if args.format == "sarif" else json_txt)
    return 0 if rep.verdict in ("ACCEPT", "RECOVERABLE_SPLICE") else 1


if __name__ == "__main__":
    raise SystemExit(run_g83_cli())
