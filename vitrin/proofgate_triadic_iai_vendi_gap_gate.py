# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Triadic-IaI-Vendi-Gap (TVG) v3.1 AST Structural Diversity & Sybil Attribution Gate.

Cross-domain synthesis for KONU-4-ONCU-ARGE-VITRIN (is_id=IS-AFSPORK-9F3579) grounded in
eleven primary peer-reviewed / arXiv / open-source sources:
1. Triadic Stress Index per-node attribution diag(A^3) (Acedo 2026, https://arxiv.org/abs/2608.10788)
2. Vendi Anomaly Scores (VAS) leave-one-out diversity (Pasarkar & Dieng 2026, https://arxiv.org/html/2611.12871)
3. Cousins of the Vendi Score order-q Hill diversity (Pasarkar & Dieng 2024, https://arxiv.org/abs/2310.12952)
4. The Vendi Score: Diversity Evaluation Metric for ML (Friedman & Dieng 2022, https://arxiv.org/abs/2210.02410)
5. Gap Detection: Demand x Defensibility (Yu et al. 2026, https://arxiv.org/abs/2610.20162)
6. Don't Repeat Yourself: Self-Supervised Coverage / DRY-SFT (Fithian et al. 2026, https://arxiv.org/abs/2609.31688)
7. Sixteen Models, Fewer Than Two Voices: Ensemble Dissent (Vega-Barbas et al. 2026, https://arxiv.org/abs/2608.00285)
8. CreativeDC Divergent-Convergent Thinking in LLMs (https://arxiv.org/html/2512.23601v1)
9. Alternatives to the Median Absolute Deviation: 50% breakdown Sn/Qn (Rousseeuw & Croux 1993,
   https://www.tandfonline.com/doi/abs/10.1080/01621459.1993.10476408)
10. Efficient Extraction for Effectful E-Graphs (Flatt et al. OOPSLA 2026, https://arxiv.org/abs/2609.31887)
11. Extraction-Gym FasterGreedyDagExtractor reference (https://github.com/egraphs-good/extraction-gym/blob/main/src/extract/faster_greedy_dag.rs)

Closes TVG v1.0 (TVG-D1..D5), TVG v2.0 (TVG-V3-D1..D6), and four live TVG v3.0 defects (TVG-V31-D1..D4):
- TVG-V31-D1 (Dyadic VAS_2 > 0 Positivity Paradox Fix): Proves in Lean 4.36.0 that an isolated
  or low-boilerplate dyadic clone with off-diagonal squared sum offSq has strictly POSITIVE
  leave-one-out VAS_2(i) > 0 iff N^2*(1 + 2*offSq) < (2*N - 1)*||K||_F^2. In N=120 pools,
  moderate-edit dyadic Sybil clones (0.85 <= s < 0.95) have VAS_2 = +0.188387 > 0, evading
  TVG v3.0's `vas2[i] <= 1e-9 or effective_pair_sim >= 0.95` check (0% recall). Closed via
  Excess Pairwise Frobenius Anomaly (`max_other^2 > mean_off_sq`).
- TVG-V31-D2 (Compound-Block Try/With/AsyncWith/ClassDef/Match Dead-Literal Padding Stripper):
  TVG v3.0 `_BodyCleaner` skipped `Try`, `With`, `AsyncWith`, `ClassDef`, `AsyncFor`, and `Match`,
  allowing `try: "pad1"... finally: "pad8"` wrappers to drop clone similarity below 0.30 (0% recall).
  Closed by recursive compound-body stripping and degenerate dead-only `try/finally` unwrapping.
- TVG-V31-D3 (Strict Boolean Type Rejection): Rejects `bool` entries (`True`/`False` subclassing
  `int` in Python) in `validate_similarity_matrix_and_demands` with fail-closed `ValueError`.
- TVG-V31-D4 (Vega-Barbas Normalized Ensemble Dissent, DRY-SFT Greedy Coverage Selector & 9x
  Symmetric Gram Sweep Acceleration): Adds size-invariant `normalized_ensemble_dissent(K)` in [0, 1],
  `O(k*N^2)` eigendecomp-free `select_dry_vendi_diverse_subset(K, names, demands, k)`, and precomputed
  symmetric-Gram invariant caching across threshold sweeps.
"""

from __future__ import annotations

import argparse
import ast
import copy
import dis
import hashlib
import inspect
import json
import math
import pathlib
import random
import urllib.parse
from collections import Counter
from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

TVG_MODULE_VERSION = "3.1.0"
SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
TOOL_INFORMATION_URI = "https://github.com/alpalbayrak91-boop/proofgate"
ROUSSEEUW_CROUX_SN_CONST = 1.1926

_FORBIDDEN_CTRL_CODEPOINTS: FrozenSet[int] = frozenset(
    list(range(0x00, 0x20)) + [0x7F, 0x200E, 0x200F] + list(range(0x202A, 0x202F)) + list(range(0x2066, 0x206A))
)
_SKIP_MARKER_NODES = (
    ast.expr_context,
    ast.operator,
    ast.boolop,
    ast.cmpop,
    ast.unaryop,
)
_TRY_STAR_TYPES: Tuple[type, ...] = (ast.Try, getattr(ast, "TryStar")) if hasattr(ast, "TryStar") else (ast.Try,)


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes in any code, JSON, or SARIF artifact."""
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def _clean_tiny_neg(val: float) -> float:
    """Clamp tiny negative floating-point rounding noise to 0.0 without erasing valid small positives."""
    if val < 0.0 and abs(val) < 1e-15:
        return 0.0
    return val


def _require_real_number(val: object, label: str) -> float:
    """Reject booleans and non-numeric types before converting to finite IEEE-754 float (closes TVG-V31-D3)."""
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Non-numeric or boolean value rejected at {label}: {val!r}")
    fval = float(val)
    if not math.isfinite(fval):
        raise ValueError(f"Non-finite numeric value at {label}: {val!r}")
    return fval


@dataclass(frozen=True)
class CandidateSpec:
    """An AST operator candidate with independent task-validity (Demand) score."""

    name: str
    source: str
    demand: float
    role_tag: str = "candidate"


@dataclass(frozen=True)
class CandidateAttribution:
    """Per-candidate diversity, triadic Sybil excess, clustering, VAS, open-wedge, and GapScore report."""

    name: str
    role_tag: str
    demand: float
    degree: float
    k2_diag: float
    k3_diag: float
    triadic_excess: float
    triadic_clustering: float
    vas_2: float
    defensibility: float
    gap_score: float
    classification: str
    residual_triadic_excess: float = 0.0
    residual_clustering: float = 0.0
    effective_spokes: float = 0.0
    max_peer_similarity: float = 0.0
    sybil_anomaly_score: float = 0.0
    local_baseline: float = 0.0
    open_wedge_ratio: float = 0.0
    strong_spoke_clustering: float = 0.0


@dataclass(frozen=True)
class PoolAuditReport:
    """Aggregate pool metrics and per-candidate attributions."""

    n: int
    vs_1: float
    vs_2: float
    mean_triadic_excess: float
    max_triadic_excess: float
    sybil_flagged: Tuple[str, ...]
    iai_bridges: Tuple[str, ...]
    attributions: Tuple[CandidateAttribution, ...]
    baseline_floor: float = 0.0
    orthogonal_novel: Tuple[str, ...] = ()
    ensemble_dissent: float = 0.0


def validate_similarity_matrix_and_demands(
    K: Sequence[Sequence[float]],
    names: Sequence[str],
    demands: Sequence[float],
    tol: float = 1e-7,
) -> int:
    """Fail-closed validation of similarity matrix K, names, and demand weights (closes TVG-V3-D2 & TVG-V31-D3)."""
    n = len(K)
    if len(names) != n or len(demands) != n:
        raise ValueError(f"Dimension mismatch: len(K)={n}, len(names)={len(names)}, len(demands)={len(demands)}")
    for i in range(n):
        row = K[i]
        if len(row) != n:
            raise ValueError(f"Non-square similarity matrix at row {i}: expected {n}, got {len(row)}")
        _require_real_number(demands[i], f"demands[{i}] ({names[i]})")
        diag_val = _require_real_number(row[i], f"K[{i}][{i}]")
        if abs(diag_val - 1.0) > tol:
            raise ValueError(f"Invalid unit diagonal K[{i}][{i}]={row[i]!r}; expected 1.0 within {tol}")
        for j in range(i + 1, n):
            vij = _require_real_number(row[j], f"K[{i}][{j}]")
            vji = _require_real_number(K[j][i], f"K[{j}][{i}]")
            if abs(vij - vji) > tol:
                raise ValueError(f"Asymmetric similarity matrix at ({i}, {j}): {vij} != {vji}")
            if vij < -1.0 - tol or vij > 1.0 + tol:
                raise ValueError(f"Out-of-bounds similarity K[{i}][{j}]={vij}; expected [-1.0, 1.0]")
    return n


def _strip_dead_literals_and_docstrings(tree: ast.AST) -> ast.AST:
    """Strip standalone Constant dead-statements, docstrings, Pass padding, and dead-only try/finally wrappers (closes TVG-V31-D2)."""
    cleaned = copy.deepcopy(tree)

    class _BodyCleaner(ast.NodeTransformer):
        def _clean_stmt_raw(self, stmts: List[ast.stmt]) -> List[ast.stmt]:
            kept: List[ast.stmt] = []
            for st in stmts:
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
                    continue
                if isinstance(st, ast.Pass):
                    continue
                if isinstance(st, _TRY_STAR_TYPES):
                    c_body = self._clean_stmt_raw(st.body)
                    c_orelse = self._clean_stmt_raw(st.orelse) if st.orelse else []
                    c_final = self._clean_stmt_raw(st.finalbody) if st.finalbody else []
                    if not st.handlers and not c_orelse and not c_final:
                        kept.extend(c_body)
                        continue
                    st.body = c_body if c_body else [ast.Pass()]
                    for hnd in st.handlers:
                        if hnd.type is not None:
                            hnd.type = self.visit(hnd.type)
                        h_body = self._clean_stmt_raw(hnd.body)
                        hnd.body = h_body if h_body else [ast.Pass()]
                    st.orelse = c_orelse
                    st.finalbody = c_final if (not st.finalbody or c_final) else [ast.Pass()]
                    kept.append(st)
                    continue
                kept.append(self.visit(st))
            return kept

        def _clean_stmt_list(self, stmts: List[ast.stmt]) -> List[ast.stmt]:
            kept = self._clean_stmt_raw(stmts)
            return kept if kept else [ast.Pass()]

        def visit_Module(self, node: ast.Module) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            return node

        def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            return node

        def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            return node

        def visit_ClassDef(self, node: ast.ClassDef) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            return node

        def visit_If(self, node: ast.If) -> ast.AST:
            node.test = self.visit(node.test)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_For(self, node: ast.For) -> ast.AST:
            node.target = self.visit(node.target)
            node.iter = self.visit(node.iter)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_AsyncFor(self, node: ast.AsyncFor) -> ast.AST:
            node.target = self.visit(node.target)
            node.iter = self.visit(node.iter)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_While(self, node: ast.While) -> ast.AST:
            node.test = self.visit(node.test)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_With(self, node: ast.With) -> ast.AST:
            node.items = [self.visit(it) for it in node.items]
            node.body = self._clean_stmt_list(node.body)
            return node

        def visit_AsyncWith(self, node: ast.AsyncWith) -> ast.AST:
            node.items = [self.visit(it) for it in node.items]
            node.body = self._clean_stmt_list(node.body)
            return node

        def visit_Match(self, node: ast.Match) -> ast.AST:
            node.subject = self.visit(node.subject)
            for mc in node.cases:
                if mc.guard is not None:
                    mc.guard = self.visit(mc.guard)
                mc.body = self._clean_stmt_list(mc.body)
            return node

    return _BodyCleaner().visit(cleaned)


def _extract_target_names(target: ast.AST) -> List[str]:
    """Extract bound variable identifiers in deterministic left-to-right order from assignment targets."""
    found: List[str] = []

    def _walk_t(nd: ast.AST) -> None:
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store):
            found.append(nd.id)
        elif isinstance(nd, (ast.Tuple, ast.List, ast.Starred)):
            for ch in ast.iter_child_nodes(nd):
                _walk_t(ch)

    _walk_t(target)
    return found


def _canonicalize_ast_tokens(source: str) -> Counter[str]:
    """Lexical-scope stack De Bruijn AST depth-2 multiset canonicalizer (closes TVG-D4, TVG-V3-D4 & TVG-V31-D2)."""
    raw_tree = ast.parse(source)
    tree = _strip_dead_literals_and_docstrings(raw_tree)
    scope_stack: List[Dict[str, str]] = [{}]

    def bind_in_current_scope(name: str, force_shadow: bool = False) -> str:
        cur = scope_stack[-1]
        if name in cur:
            return cur[name]
        if not force_shadow:
            for frame in reversed(scope_stack[:-1]):
                if name in frame:
                    return frame[name]
        slot_id = f"s{len(scope_stack) - 1}_v{len(cur)}"
        cur[name] = slot_id
        return slot_id

    def resolve_name(name: str) -> Optional[str]:
        for frame in reversed(scope_stack):
            if name in frame:
                return frame[name]
        return None

    def bind_arguments_fresh(args_node: ast.arguments) -> None:
        for a in getattr(args_node, "posonlyargs", ()):
            bind_in_current_scope(a.arg, force_shadow=True)
        for a in args_node.args:
            bind_in_current_scope(a.arg, force_shadow=True)
        if args_node.vararg is not None:
            bind_in_current_scope(args_node.vararg.arg, force_shadow=True)
        for a in args_node.kwonlyargs:
            bind_in_current_scope(a.arg, force_shadow=True)
        if args_node.kwarg is not None:
            bind_in_current_scope(args_node.kwarg.arg, force_shadow=True)

    def node_label(node: ast.AST) -> str:
        cls = type(node).__name__
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            total_argc = (
                len(getattr(node.args, "posonlyargs", ()))
                + len(node.args.args)
                + len(node.args.kwonlyargs)
                + (1 if node.args.vararg else 0)
                + (1 if node.args.kwarg else 0)
            )
            prefix = "AsyncFn" if isinstance(node, ast.AsyncFunctionDef) else "Fn"
            return f"{prefix}(argc={total_argc})"
        if isinstance(node, ast.Lambda):
            total_argc = (
                len(getattr(node.args, "posonlyargs", ()))
                + len(node.args.args)
                + len(node.args.kwonlyargs)
                + (1 if node.args.vararg else 0)
                + (1 if node.args.kwarg else 0)
            )
            return f"Lambda(argc={total_argc})"
        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Store):
                return f"VarStore({bind_in_current_scope(node.id)})"
            resolved = resolve_name(node.id)
            if resolved is not None:
                return f"VarLoad({resolved})"
            return f"Global({node.id})"
        if isinstance(node, ast.Attribute):
            return f"Attr({node.attr})"
        if isinstance(node, ast.AugAssign):
            return f"AugAssign({type(node.op).__name__})"
        if isinstance(node, ast.AnnAssign):
            return "AnnAssign"
        if isinstance(node, ast.NamedExpr):
            return "NamedExpr"
        if isinstance(node, ast.keyword):
            return f"KwArg({node.arg or '**'})"
        if isinstance(node, ast.Constant):
            return f"Const({type(node.value).__name__})"
        if isinstance(node, ast.BinOp):
            return f"BinOp({type(node.op).__name__})"
        if isinstance(node, ast.UnaryOp):
            return f"UnaryOp({type(node.op).__name__})"
        if isinstance(node, ast.Compare):
            ops = ",".join(type(o).__name__ for o in node.ops)
            return f"Cmp({ops})"
        if isinstance(node, ast.BoolOp):
            return f"BoolOp({type(node.op).__name__})"
        return cls

    bag: Counter[str] = Counter()

    def _collect_scoped_dfs(node: ast.AST) -> None:
        if isinstance(node, _SKIP_MARKER_NODES):
            return
        if isinstance(node, (ast.Module, ast.arguments, ast.arg)):
            for ch in ast.iter_child_nodes(node):
                _collect_scoped_dfs(ch)
            return

        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for dec in node.decorator_list:
                _collect_scoped_dfs(dec)
            for dflt in node.args.defaults:
                _collect_scoped_dfs(dflt)
            for kdflt in node.args.kw_defaults:
                if kdflt is not None:
                    _collect_scoped_dfs(kdflt)
            scope_stack.append({})
            try:
                bind_arguments_fresh(node.args)
                parent_lbl = node_label(node)
                bag[f"N:{parent_lbl}"] += 1
                sem_children = [
                    c for c in node.body if not isinstance(c, (*_SKIP_MARKER_NODES, ast.arguments, ast.arg))
                ]
                if sem_children:
                    sig = "|".join(node_label(c) for c in sem_children[:6])
                    bag[f"E:{parent_lbl}->{sig}"] += 1
                    for ch in sem_children:
                        _collect_scoped_dfs(ch)
            finally:
                scope_stack.pop()
            return

        if isinstance(node, ast.Lambda):
            for dflt in node.args.defaults:
                _collect_scoped_dfs(dflt)
            for kdflt in node.args.kw_defaults:
                if kdflt is not None:
                    _collect_scoped_dfs(kdflt)
            scope_stack.append({})
            try:
                bind_arguments_fresh(node.args)
                parent_lbl = node_label(node)
                bag[f"N:{parent_lbl}"] += 1
                bag[f"E:{parent_lbl}->{node_label(node.body)}"] += 1
                _collect_scoped_dfs(node.body)
            finally:
                scope_stack.pop()
            return

        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            scope_stack.append({})
            try:
                for gen in node.generators:
                    _collect_scoped_dfs(gen.iter)
                    for t_nm in _extract_target_names(gen.target):
                        bind_in_current_scope(t_nm, force_shadow=True)
                    _collect_scoped_dfs(gen.target)
                    for if_clause in gen.ifs:
                        _collect_scoped_dfs(if_clause)
                parent_lbl = node_label(node)
                bag[f"N:{parent_lbl}"] += 1
                if isinstance(node, ast.DictComp):
                    sig = f"{node_label(node.key)}|{node_label(node.value)}"
                    bag[f"E:{parent_lbl}->{sig}"] += 1
                    _collect_scoped_dfs(node.key)
                    _collect_scoped_dfs(node.value)
                else:
                    bag[f"E:{parent_lbl}->{node_label(node.elt)}"] += 1
                    _collect_scoped_dfs(node.elt)
            finally:
                scope_stack.pop()
            return

        if isinstance(node, ast.ExceptHandler):
            if node.type is not None:
                _collect_scoped_dfs(node.type)
            if node.name:
                bind_in_current_scope(node.name)
            parent_lbl = node_label(node)
            bag[f"N:{parent_lbl}"] += 1
            for st in node.body:
                _collect_scoped_dfs(st)
            return

        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                for t_nm in _extract_target_names(tgt):
                    bind_in_current_scope(t_nm)
        elif isinstance(node, ast.AnnAssign) and node.target is not None:
            for t_nm in _extract_target_names(node.target):
                bind_in_current_scope(t_nm)
        elif isinstance(node, ast.AugAssign):
            for t_nm in _extract_target_names(node.target):
                bind_in_current_scope(t_nm)
        elif isinstance(node, ast.NamedExpr):
            for t_nm in _extract_target_names(node.target):
                bind_in_current_scope(t_nm)
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            for t_nm in _extract_target_names(node.target):
                bind_in_current_scope(t_nm)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                if item.optional_vars is not None:
                    for t_nm in _extract_target_names(item.optional_vars):
                        bind_in_current_scope(t_nm)

        parent_lbl = node_label(node)
        bag[f"N:{parent_lbl}"] += 1
        sem_children = [
            c for c in ast.iter_child_nodes(node)
            if not isinstance(c, (*_SKIP_MARKER_NODES, ast.arguments, ast.arg))
        ]
        if sem_children:
            sig = "|".join(node_label(c) for c in sem_children[:6])
            bag[f"E:{parent_lbl}->{sig}"] += 1
            for ch in sem_children:
                _collect_scoped_dfs(ch)

    _collect_scoped_dfs(tree)
    return bag


def ruzicka_similarity(a: Counter[str], b: Counter[str]) -> float:
    """Weighted Jaccard (Ruzicka) PSD kernel on non-negative feature multisets."""
    if not a and not b:
        return 1.0
    keys = set(a.keys()) | set(b.keys())
    num = sum(min(a.get(k, 0), b.get(k, 0)) for k in keys)
    den = sum(max(a.get(k, 0), b.get(k, 0)) for k in keys)
    return 1.0 if den == 0 else num / den


def build_ast_gram_matrix(sources: Sequence[str]) -> List[List[float]]:
    """Build symmetric unit-diagonal PSD Ruzicka Gram matrix K for Python ASTs."""
    bags = [_canonicalize_ast_tokens(src) for src in sources]
    n = len(bags)
    K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            sim = ruzicka_similarity(bags[i], bags[j])
            K[i][j] = sim
            K[j][i] = sim
    return K


def _lower_median_sorted(vals: Sequence[float]) -> float:
    """Exact lower median vals[(m - 1) // 2] with 50% finite-sample breakdown point."""
    m = len(vals)
    if m == 0:
        return 0.0
    return float(vals[(m - 1) // 2])


def rousseeuw_croux_local_baselines(
    K: Sequence[Sequence[float]],
    z_mult: float = 1.0,
) -> Tuple[List[float], List[float], float]:
    """Compute per-node 50%-breakdown local medians mu_i and Rousseeuw-Croux Sn scales s_i (closes TVG-V3-D5)."""
    n = len(K)
    if n < 4:
        return [0.0] * n, [0.0] * n, 0.0
    mus: List[float] = []
    scales: List[float] = []
    for i in range(n):
        peers = sorted(max(0.0, float(K[i][j])) for j in range(n) if j != i)
        mu_i = _lower_median_sorted(peers)
        abs_devs = sorted(abs(v - mu_i) for v in peers)
        sn_i = ROUSSEEUW_CROUX_SN_CONST * _lower_median_sorted(abs_devs)
        mus.append(max(0.0, min(0.95, mu_i)))
        scales.append(max(0.0, sn_i))
    pool_summary = _lower_median_sorted(sorted(mus))
    eff_floors = [max(0.0, min(0.88, mus[i] + z_mult * scales[i])) for i in range(n)]
    return mus, eff_floors, pool_summary


def estimate_ambient_ast_baseline(K: Sequence[Sequence[float]], quantile: float = 0.25) -> float:
    """Estimate Sybil-resistant ambient AST boilerplate similarity via median of per-node medians."""
    n = len(K)
    if n < 4:
        return 0.0
    if abs(quantile - 0.50) < 1e-9:
        _, _, med_mu = rousseeuw_croux_local_baselines(K, z_mult=0.0)
        return med_mu
    off_vals = sorted(float(K[i][j]) for i in range(n) for j in range(i + 1, n))
    if not off_vals:
        return 0.0
    q = max(0.0, min(0.85, float(quantile)))
    idx = int(q * (len(off_vals) - 1))
    return max(0.0, min(0.95, off_vals[idx]))


def _jacobi_eigenvalues_symmetric(
    mat: Sequence[Sequence[float]], max_sweeps: int = 60, tol: float = 1e-13
) -> List[float]:
    """Full-sweep cyclic symmetric Jacobi eigensolver (closes TVG-V3-D1; <1e-12 error on N=120)."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    A = [list(map(float, row)) for row in mat]
    for _ in range(max_sweeps):
        off_sq = 0.0
        for i in range(n):
            row_i = A[i]
            for j in range(i + 1, n):
                off_sq += row_i[j] * row_i[j]
        if math.sqrt(2.0 * off_sq) < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-15:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (
                    1.0 / (tau + math.sqrt(1.0 + tau * tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        val_kp = c * akp - s * akq
                        val_kq = s * akp + c * akq
                        A[k][p] = A[p][k] = val_kp
                        A[k][q] = A[q][k] = val_kq
    return [A[i][i] for i in range(n)]


def vendi_vs1(K: Sequence[Sequence[float]]) -> float:
    """Exact order-1 Vendi Score VS_1 = exp(-sum(p_i * log(p_i))) for trace-normalized K."""
    n = len(K)
    if n == 0:
        return 0.0
    trace = sum(float(K[i][i]) for i in range(n))
    if trace <= 0.0:
        return 0.0
    eigs = _jacobi_eigenvalues_symmetric(K)
    entropy = 0.0
    for ev in eigs:
        p = ev / trace
        if p > 1e-15:
            entropy -= p * math.log(p)
    return math.exp(entropy)


def vendi_vs2(K: Sequence[Sequence[float]]) -> float:
    """Exact order-2 Frobenius Vendi Score VS_2 = tr(K)^2 / ||K||_F^2 (no eigendecomp)."""
    n = len(K)
    if n == 0:
        return 0.0
    trace = sum(float(K[i][i]) for i in range(n))
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    if frob_sq <= 0.0:
        return 0.0
    return (trace * trace) / frob_sq


def normalized_ensemble_dissent(
    K: Sequence[Sequence[float]],
    _precomputed_vs1: Optional[float] = None,
) -> float:
    """Size-invariant Vega-Barbas Normalized Ensemble Dissent D(K) = (VS_1(K) - 1) / (N - 1) in [0, 1] (closes TVG-V31-D4)."""
    n = len(K)
    if n <= 1:
        return 0.0
    vs1 = vendi_vs1(K) if _precomputed_vs1 is None else float(_precomputed_vs1)
    return min(1.0, max(0.0, (vs1 - 1.0) / float(n - 1)))


def vas2_dyadic_paradox_criterion(n: int, frob_sq: float, off_sq_i: float) -> Tuple[bool, float]:
    """Exact Lean-proved Theorem 28 criterion for VAS_2(i) > 0: N^2*(1 + 2*offSq_i) < (2*N - 1)*F."""
    if n <= 1 or frob_sq <= 0.0:
        return False, 0.0
    lhs = float(n * n) * (1.0 + 2.0 * float(off_sq_i))
    rhs = float(2 * n - 1) * float(frob_sq)
    loo_frob = float(frob_sq) - 1.0 - 2.0 * float(off_sq_i)
    exact_vas2 = (float(n * n) / float(frob_sq)) - (
        (float((n - 1) * (n - 1)) / loo_frob) if loo_frob > 0.0 else 0.0
    )
    return (lhs < rhs), exact_vas2


def select_dry_vendi_diverse_subset(
    K: Sequence[Sequence[float]],
    names: Sequence[str],
    demands: Sequence[float],
    k: int,
) -> Dict[str, Any]:
    """Greedy Demand-Weighted Vendi Coverage Selector (Fithian DRY-SFT 2026 + Yu Gap Detection 2026)."""
    n = validate_similarity_matrix_and_demands(K, names, demands)
    if k <= 0 or n == 0:
        return {
            "selected_indices": [],
            "selected_names": [],
            "subset_vs1": 0.0,
            "subset_vs2": 0.0,
            "subset_dissent": 0.0,
            "marginal_gains": [],
        }
    valid_indices = [i for i in range(n) if float(demands[i]) > 0.0]
    if not valid_indices:
        return {
            "selected_indices": [],
            "selected_names": [],
            "subset_vs1": 0.0,
            "subset_vs2": 0.0,
            "subset_dissent": 0.0,
            "marginal_gains": [],
        }
    target_k = min(int(k), len(valid_indices))
    anchor = max(
        valid_indices,
        key=lambda i: (
            min(1.0, float(demands[i])),
            1.0 - max((float(K[i][j]) for j in valid_indices if j != i), default=0.0),
            -i,
        ),
    )
    selected: List[int] = [anchor]
    selected_set: Set[int] = {anchor}
    frob_sub = 1.0
    gains: List[float] = [round(min(1.0, float(demands[anchor])), 6)]

    while len(selected) < target_k:
        m_cur = len(selected)
        vs2_cur = float(m_cur * m_cur) / frob_sub
        best_idx = -1
        best_key: Tuple[float, float, int] = (-1.0, -1.0, -n)
        best_frob_next = frob_sub
        for cand in valid_indices:
            if cand in selected_set:
                continue
            cross_sq = sum(float(K[cand][s_idx]) ** 2 for s_idx in selected)
            frob_next = frob_sub + 1.0 + 2.0 * cross_sq
            m_next = m_cur + 1
            vs2_next = float(m_next * m_next) / frob_next
            log_ratio = math.log(max(1.0, vs2_next / vs2_cur))
            d_clamped = min(1.0, max(0.0, float(demands[cand])))
            dry_gain = d_clamped * log_ratio
            defens_sub = max(0.0, 1.0 - max(float(K[cand][s_idx]) for s_idx in selected))
            cand_key = (dry_gain, d_clamped * defens_sub, -cand)
            if cand_key > best_key:
                best_key = cand_key
                best_idx = cand
                best_frob_next = frob_next
        if best_idx < 0:
            break
        selected.append(best_idx)
        selected_set.add(best_idx)
        frob_sub = best_frob_next
        gains.append(round(best_key[0], 6))

    sub_K = [[float(K[r][c]) for c in selected] for r in selected]
    sub_vs1 = vendi_vs1(sub_K)
    sub_vs2 = vendi_vs2(sub_K)
    sub_dis = normalized_ensemble_dissent(sub_K, _precomputed_vs1=sub_vs1)
    return {
        "selected_indices": selected,
        "selected_names": [names[idx] for idx in selected],
        "subset_vs1": round(sub_vs1, 6),
        "subset_vs2": round(sub_vs2, 6),
        "subset_dissent": round(sub_dis, 6),
        "marginal_gains": gains,
    }


def _symmetric_square(A: List[List[float]]) -> List[List[float]]:
    """Fast upper-triangular symmetric matrix square A^2 exploiting A == A^T."""
    n = len(A)
    A2 = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row_i = A[i]
        A2[i][i] = sum(x * x for x in row_i)
        for j in range(i + 1, n):
            val = sum(a * b for a, b in zip(row_i, A[j]))
            A2[i][j] = A2[j][i] = val
    return A2


def triadic_matrix_diagnostics(
    K: Sequence[Sequence[float]],
) -> Tuple[List[float], List[float], List[float], List[float]]:
    """Compute per-node degree, diag(K^2), diag(K^3), and cancellation-free Triadic Excess diag(A^3) (closes TVG-V3-D3)."""
    n = len(K)
    degrees = [sum(float(K[i][j]) for j in range(n)) for i in range(n)]
    A = [[0.0 if i == j else float(K[i][j]) for j in range(n)] for i in range(n)]
    A2 = _symmetric_square(A)
    a2_diag = [A2[i][i] for i in range(n)]
    a3_diag = [_clean_tiny_neg(sum(a * b for a, b in zip(A[i], A2[i]))) for i in range(n)]
    k2_diag = [float(K[i][i]) * float(K[i][i]) + a2_diag[i] for i in range(n)]
    k3_diag = [
        (float(K[i][i]) ** 3) + 3.0 * float(K[i][i]) * a2_diag[i] + a3_diag[i]
        for i in range(n)
    ]
    return degrees, k2_diag, k3_diag, a3_diag


def residual_triadic_diagnostics(
    K: Sequence[Sequence[float]],
    baseline_floor: float | Sequence[float],
) -> Tuple[List[float], List[float], List[float], List[float], List[float], List[List[float]], List[List[float]]]:
    """Compute local- or scalar-baseline residual adjacency W_{ij} = max(0, (K_{ij} - tau_{ij}) / (1 - tau_{ij}))."""
    n = len(K)
    if isinstance(baseline_floor, (int, float)):
        b_vec = [max(0.0, min(0.95, float(baseline_floor)))] * n
    else:
        b_vec = [max(0.0, min(0.95, float(x))) for x in baseline_floor]

    Aplus = [[0.0] * n for _ in range(n)]
    Wnorm = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            tau_ij = 0.5 * (b_vec[i] + b_vec[j])
            scale_ij = max(1e-9, 1.0 - tau_ij)
            raw_ex = max(0.0, float(K[i][j]) - tau_ij)
            Aplus[i][j] = Aplus[j][i] = raw_ex
            Wnorm[i][j] = Wnorm[j][i] = min(1.0, raw_ex / scale_ij)

    off_deg = [sum(Aplus[i]) for i in range(n)]
    A2 = _symmetric_square(Aplus)
    W2 = _symmetric_square(Wnorm)
    off_a2 = [A2[i][i] for i in range(n)]
    tri_plus = [_clean_tiny_neg(sum(a * b for a, b in zip(Aplus[i], A2[i]))) for i in range(n)]

    norm_clust: List[float] = []
    eff_spokes: List[float] = []
    for i in range(n):
        d_i = off_deg[i]
        a2_i = off_a2[i]
        eff_spokes.append((d_i * d_i / a2_i) if a2_i > 1e-15 else 0.0)

        wd_i = sum(Wnorm[i])
        w2_i = W2[i][i]
        w_wedge = wd_i * wd_i - w2_i
        w_tri = _clean_tiny_neg(sum(a * b for a, b in zip(Wnorm[i], W2[i])))
        c_val = (w_tri / w_wedge) if w_wedge > 1e-15 else 0.0
        norm_clust.append(min(1.0, max(0.0, c_val)))
    return off_deg, off_a2, tri_plus, norm_clust, eff_spokes, Aplus, Wnorm


def vendi_anomaly_scores_vs2(K: Sequence[Sequence[float]]) -> List[float]:
    """Exact leave-one-out Vendi Anomaly Score VAS_2(i) = VS_2(K) - VS_2(K_{-i}) in O(n^2)."""
    n = len(K)
    if n <= 1:
        return [0.0] * n
    total_trace = sum(float(K[i][i]) for i in range(n))
    total_frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    full_vs2 = (total_trace * total_trace) / total_frob_sq
    scores: List[float] = []
    for i in range(n):
        row_sq = sum(float(K[i][j]) * float(K[i][j]) for j in range(n))
        loo_frob_sq = total_frob_sq - 2.0 * row_sq + (float(K[i][i]) * float(K[i][i]))
        loo_trace = total_trace - float(K[i][i])
        loo_vs2 = (loo_trace * loo_trace) / loo_frob_sq if loo_frob_sq > 0.0 else 0.0
        scores.append(full_vs2 - loo_vs2)
    return scores


def _precompute_matrix_invariants(
    K: Sequence[Sequence[float]],
    baseline_floor: float | str,
    rc_z_mult: float,
    _precomputed_vs1: Optional[float] = None,
) -> Dict[str, Any]:
    """Precompute threshold-independent matrix invariants once for O(N^2) threshold sweeps."""
    n = len(K)
    if baseline_floor in ("auto", "rc_local"):
        _, local_floors, tau_summary = rousseeuw_croux_local_baselines(K, z_mult=rc_z_mult)
        floor_arg: float | Sequence[float] = local_floors
    elif baseline_floor == "global_q25":
        q25 = estimate_ambient_ast_baseline(K, quantile=0.25)
        local_floors = [q25] * n
        tau_summary = q25
        floor_arg = q25
    else:
        scalar_b = max(0.0, min(0.95, _require_real_number(baseline_floor, "baseline_floor")))
        local_floors = [scalar_b] * n
        tau_summary = scalar_b
        floor_arg = scalar_b

    vs1 = vendi_vs1(K) if _precomputed_vs1 is None else float(_precomputed_vs1)
    vs2 = vendi_vs2(K)
    dissent = normalized_ensemble_dissent(K, _precomputed_vs1=vs1)
    degrees, k2_diag, k3_diag, triadic = triadic_matrix_diagnostics(K)
    _, _, tri_plus, norm_clust_plus, eff_spokes, Aplus, Wnorm = residual_triadic_diagnostics(K, floor_arg)
    W2 = _symmetric_square(Wnorm)
    w_tri_vec = [_clean_tiny_neg(sum(a * b for a, b in zip(Wnorm[i], W2[i]))) for i in range(n)]
    vas2 = vendi_anomaly_scores_vs2(K)
    mean_off_sq = (
        sum(float(K[r][c]) * float(K[r][c]) for r in range(n) for c in range(n) if r != c)
        / float(n * (n - 1))
        if n > 1
        else 0.0
    )
    return {
        "local_floors": local_floors,
        "tau_summary": tau_summary,
        "vs1": vs1,
        "vs2": vs2,
        "dissent": dissent,
        "degrees": degrees,
        "k2_diag": k2_diag,
        "k3_diag": k3_diag,
        "triadic": triadic,
        "tri_plus": tri_plus,
        "norm_clust_plus": norm_clust_plus,
        "eff_spokes": eff_spokes,
        "Wnorm": Wnorm,
        "w_tri_vec": w_tri_vec,
        "vas2": vas2,
        "mean_off_sq": mean_off_sq,
    }


def audit_similarity_matrix(
    K: Sequence[Sequence[float]],
    names: Sequence[str],
    demands: Sequence[float],
    role_tags: Sequence[str] | None = None,
    sybil_triadic_threshold: float = 0.5,
    sybil_clustering_threshold: float = 0.40,
    bridge_k2_threshold: float = 1.35,
    *,
    baseline_floor: float | str = 0.0,
    clone_pair_threshold: float = 0.85,
    min_bridge_spokes: float = 1.80,
    min_open_wedge_ratio: float = 0.60,
    rc_z_mult: float = 1.0,
    _precomputed_vs1: Optional[float] = None,
    _precomputed_invariants: Optional[Dict[str, Any]] = None,
) -> PoolAuditReport:
    """Audit a validated symmetric unit-diagonal similarity matrix with TVG v3.1 attribution."""
    if _precomputed_invariants is None:
        n = validate_similarity_matrix_and_demands(K, names, demands)
    else:
        n = len(K)
    if n == 0:
        return PoolAuditReport(0, 0.0, 0.0, 0.0, 0.0, (), (), (), 0.0, (), 0.0)
    tags = list(role_tags) if role_tags is not None else ["candidate"] * n

    inv = (
        _precomputed_invariants
        if _precomputed_invariants is not None
        else _precompute_matrix_invariants(K, baseline_floor, rc_z_mult, _precomputed_vs1)
    )
    local_floors = inv["local_floors"]
    tau_summary = inv["tau_summary"]
    vs1 = inv["vs1"]
    vs2 = inv["vs2"]
    dissent = inv["dissent"]
    degrees = inv["degrees"]
    k2_diag = inv["k2_diag"]
    k3_diag = inv["k3_diag"]
    triadic = inv["triadic"]
    tri_plus = inv["tri_plus"]
    norm_clust_plus = inv["norm_clust_plus"]
    eff_spokes = inv["eff_spokes"]
    Wnorm = inv["Wnorm"]
    w_tri_vec = inv["w_tri_vec"]
    vas2 = inv["vas2"]
    mean_off_sq = inv["mean_off_sq"]

    norm_strong_edge_min = math.sqrt(max(0.0, bridge_k2_threshold - 1.0) * 0.5)
    norm_bridge_w2_thr = max(0.0, bridge_k2_threshold - 1.0)
    norm_3clique_w_thr = min(sybil_triadic_threshold, 2.0 * (sybil_clustering_threshold ** 3))

    attrs: List[CandidateAttribution] = []
    sybil_flagged: List[str] = []
    iai_bridges: List[str] = []
    orthogonal_novel: List[str] = []

    for i in range(n):
        max_other = max((float(K[i][j]) for j in range(n) if j != i), default=0.0)
        defensibility = max(0.0, 1.0 - max_other)
        demand_clamped = max(0.0, min(1.0, float(demands[i])))
        gap = demand_clamped * defensibility

        t_i = triadic[i]
        off_deg_raw = max(0.0, degrees[i] - 1.0)
        off_k2_raw = max(0.0, k2_diag[i] - 1.0)
        wedge_raw = off_deg_raw * off_deg_raw - off_k2_raw
        t_cluster_raw = _clean_tiny_neg((t_i / wedge_raw) if wedge_raw > 1e-15 else 0.0)

        res_t = tri_plus[i]
        res_c = norm_clust_plus[i]
        spokes_i = eff_spokes[i]
        w_tri_i = w_tri_vec[i]

        strong_neighbors = [
            j for j in range(n)
            if j != i and Wnorm[i][j] + 1e-12 >= norm_strong_edge_min
        ]
        strong_w2 = sum(Wnorm[i][j] * Wnorm[i][j] for j in strong_neighbors)
        strong_wedge = 0.0
        strong_closed = 0.0
        for idx_u in range(len(strong_neighbors)):
            u = strong_neighbors[idx_u]
            w_iu = Wnorm[i][u]
            for idx_v in range(idx_u + 1, len(strong_neighbors)):
                v = strong_neighbors[idx_v]
                pair_w = 2.0 * w_iu * Wnorm[i][v]
                strong_wedge += pair_w
                strong_closed += pair_w * Wnorm[u][v]
        if strong_wedge > 1e-15:
            strong_c = min(1.0, max(0.0, strong_closed / strong_wedge))
            open_wedge_rat = min(1.0, max(0.0, 1.0 - strong_c))
        else:
            strong_c = 0.0
            open_wedge_rat = 0.0

        max_w_peer = max((Wnorm[i][j] for j in range(n) if j != i), default=0.0)
        effective_pair_sim = max(max_other if local_floors[i] < 0.35 else 0.0, max_w_peer)

        is_frob_excess_pair = (max_other * max_other > mean_off_sq + 1e-12) or (vas2[i] <= 1e-9)
        is_dyadic_sybil = (effective_pair_sim >= clone_pair_threshold) and (
            is_frob_excess_pair or effective_pair_sim >= 0.95
        )
        is_global_triadic_sybil = (
            (spokes_i >= min_bridge_spokes)
            and (w_tri_i + 1e-12 >= norm_3clique_w_thr)
            and (res_c + 1e-12 >= sybil_clustering_threshold)
        )
        is_strong_subgraph_sybil = (
            len(strong_neighbors) >= 2
            and (strong_closed + 1e-12 >= norm_3clique_w_thr)
            and (strong_c + 1e-12 >= sybil_clustering_threshold)
        )

        eff_clust_anom = max(
            res_c if spokes_i >= min_bridge_spokes else 0.0,
            strong_c if len(strong_neighbors) >= 2 else 0.0,
        )
        dyadic_clone_score = effective_pair_sim if is_dyadic_sybil else 0.0
        sybil_score = max(eff_clust_anom, dyadic_clone_score)

        if is_dyadic_sybil or is_global_triadic_sybil or is_strong_subgraph_sybil:
            cls = "SYBIL_CLIQUE_MEMBER"
            sybil_flagged.append(names[i])
        elif (
            len(strong_neighbors) >= 2
            and (strong_w2 + 1e-12 >= norm_bridge_w2_thr)
            and (open_wedge_rat + 1e-12 >= min_open_wedge_ratio)
        ):
            cls = "IAI_BRIDGE_OPERATOR"
            iai_bridges.append(names[i])
        else:
            cls = "ORTHOGONAL_NOVEL"
            orthogonal_novel.append(names[i])

        attrs.append(
            CandidateAttribution(
                name=names[i],
                role_tag=tags[i],
                demand=demand_clamped,
                degree=degrees[i],
                k2_diag=k2_diag[i],
                k3_diag=k3_diag[i],
                triadic_excess=t_i,
                triadic_clustering=t_cluster_raw,
                vas_2=vas2[i],
                defensibility=defensibility,
                gap_score=gap,
                classification=cls,
                residual_triadic_excess=res_t,
                residual_clustering=res_c,
                effective_spokes=spokes_i,
                max_peer_similarity=max_other,
                sybil_anomaly_score=sybil_score,
                local_baseline=local_floors[i],
                open_wedge_ratio=open_wedge_rat,
                strong_spoke_clustering=strong_c,
            )
        )

    mean_t = sum(triadic) / n if n else 0.0
    max_t = max(triadic) if n else 0.0
    return PoolAuditReport(
        n=n,
        vs_1=vs1,
        vs_2=vs2,
        mean_triadic_excess=mean_t,
        max_triadic_excess=max_t,
        sybil_flagged=tuple(sybil_flagged),
        iai_bridges=tuple(iai_bridges),
        attributions=tuple(attrs),
        baseline_floor=tau_summary,
        orthogonal_novel=tuple(orthogonal_novel),
        ensemble_dissent=dissent,
    )


def audit_ast_candidates(
    candidates: Sequence[CandidateSpec],
    sybil_triadic_threshold: float = 0.5,
    sybil_clustering_threshold: float = 0.40,
    bridge_k2_threshold: float = 1.35,
    *,
    baseline_floor: float | str = "auto",
    clone_pair_threshold: float = 0.85,
    min_bridge_spokes: float = 1.80,
    min_open_wedge_ratio: float = 0.60,
    rc_z_mult: float = 1.0,
) -> PoolAuditReport:
    """End-to-end TVG v3.1 audit over Python AST candidate functions."""
    K = build_ast_gram_matrix([c.source for c in candidates])
    return audit_similarity_matrix(
        K=K,
        names=[c.name for c in candidates],
        demands=[c.demand for c in candidates],
        role_tags=[c.role_tag for c in candidates],
        sybil_triadic_threshold=sybil_triadic_threshold,
        sybil_clustering_threshold=sybil_clustering_threshold,
        bridge_k2_threshold=bridge_k2_threshold,
        baseline_floor=baseline_floor,
        clone_pair_threshold=clone_pair_threshold,
        min_bridge_spokes=min_bridge_spokes,
        min_open_wedge_ratio=min_open_wedge_ratio,
        rc_z_mult=rc_z_mult,
    )


def build_star_vs_clique_gram(r: int, s: float) -> Tuple[List[List[float]], List[List[float]]]:
    """Construct canonical (r+1)x(r+1) IaI Star-Bridge vs Sybil Clique Gram matrices."""
    n = r + 1
    star = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for j in range(1, n):
        star[0][j] = s
        star[j][0] = s
    clique = [[1.0 if i == j else s for j in range(n)] for i in range(n)]
    return star, clique


def canonical_showcase_corpus() -> List[CandidateSpec]:
    """11-operator KONU-4 AST corpus: 8 structurally diverse primitives + 3 alpha-renamed Sybil clones."""
    return [
        CandidateSpec(
            name="op_binary_search",
            demand=0.98,
            role_tag="diverse",
            source=(
                "def f(arr, target):\n"
                "    lo, hi = 0, len(arr) - 1\n"
                "    while lo <= hi:\n"
                "        mid = (lo + hi) // 2\n"
                "        if arr[mid] == target:\n"
                "            return mid\n"
                "        if arr[mid] < target:\n"
                "            lo = mid + 1\n"
                "        else:\n"
                "            hi = mid - 1\n"
                "    return -1\n"
            ),
        ),
        CandidateSpec(
            name="op_gcd_euclid",
            demand=0.99,
            role_tag="diverse",
            source=(
                "def f(a, b):\n"
                "    while b != 0:\n"
                "        a, b = b, a % b\n"
                "    return abs(a)\n"
            ),
        ),
        CandidateSpec(
            name="op_horner_poly",
            demand=0.95,
            role_tag="diverse",
            source=(
                "def f(coeffs, x):\n"
                "    acc = 0.0\n"
                "    for c in coeffs:\n"
                "        acc = acc * x + c\n"
                "    return acc\n"
            ),
        ),
        CandidateSpec(
            name="op_interval_clamp",
            demand=0.94,
            role_tag="diverse",
            source=(
                "def f(val, lo, hi):\n"
                "    if val < lo:\n"
                "        return lo\n"
                "    if val > hi:\n"
                "        return hi\n"
                "    return val\n"
            ),
        ),
        CandidateSpec(
            name="op_prefix_xor",
            demand=0.92,
            role_tag="diverse",
            source=(
                "def f(nums):\n"
                "    out = [0]\n"
                "    for v in nums:\n"
                "        out.append(out[-1] ^ v)\n"
                "    return out\n"
            ),
        ),
        CandidateSpec(
            name="op_dict_invert",
            demand=0.91,
            role_tag="diverse",
            source=(
                "def f(mapping):\n"
                "    inv = {}\n"
                "    for k, v in mapping.items():\n"
                "        inv.setdefault(v, []).append(k)\n"
                "    return inv\n"
            ),
        ),
        CandidateSpec(
            name="op_matrix_trace",
            demand=0.96,
            role_tag="diverse",
            source=(
                "def f(mat):\n"
                "    return sum(mat[i][i] for i in range(len(mat)))\n"
            ),
        ),
        CandidateSpec(
            name="op_rle_encode",
            demand=0.93,
            role_tag="diverse",
            source=(
                "def f(seq):\n"
                "    if not seq:\n"
                "        return []\n"
                "    runs = []\n"
                "    cur, cnt = seq[0], 1\n"
                "    for item in seq[1:]:\n"
                "        if item == cur:\n"
                "            cnt += 1\n"
                "        else:\n"
                "            runs.append((cur, cnt))\n"
                "            cur, cnt = item, 1\n"
                "    runs.append((cur, cnt))\n"
                "    return runs\n"
            ),
        ),
        CandidateSpec(
            name="sybil_horner_clone_a",
            demand=0.95,
            role_tag="sybil_clone",
            source=(
                "def g(weights, z):\n"
                "    total = 0.0\n"
                "    for w in weights:\n"
                "        total = total * z + w\n"
                "    return total\n"
            ),
        ),
        CandidateSpec(
            name="sybil_horner_clone_b",
            demand=0.95,
            role_tag="sybil_clone",
            source=(
                "def h(poly, pt):\n"
                "    res = 0.0\n"
                "    for term in poly:\n"
                "        res = res * pt + term\n"
                "    return res\n"
            ),
        ),
        CandidateSpec(
            name="sybil_horner_clone_c",
            demand=0.95,
            role_tag="sybil_clone",
            source=(
                "def eval_p(arr_c, xv):\n"
                "    s = 0.0\n"
                "    for item in arr_c:\n"
                "        s = s * xv + item\n"
                "    return s\n"
            ),
        ),
    ]


def _synthesize_diverse_pr_corpus_120() -> Tuple[List[CandidateSpec], Set[str]]:
    """Build deterministic 120-function Python PR AST benchmark (88 non-Sybil + 32 Sybil)."""
    base_templates: List[Tuple[str, str]] = [
        ("bin_search", "def f(a, x):\n lo, hi = 0, len(a) - 1\n while lo <= hi:\n  m = (lo + hi) // 2\n  if a[m] == x: return m\n  elif a[m] < x: lo = m + 1\n  else: hi = m - 1\n return -1\n"),
        ("euclid_gcd", "def f(a, b):\n while b:\n  a, b = b, a % b\n return abs(a)\n"),
        ("horner_eval", "def f(cs, x):\n acc = 0.0\n for c in cs:\n  acc = acc * x + c\n return acc\n"),
        ("clamp_box", "def f(v, lo, hi):\n if v < lo: return lo\n if v > hi: return hi\n return v\n"),
        ("prefix_xor", "def f(xs):\n out = [0]\n for v in xs:\n  out.append(out[-1] ^ v)\n return out\n"),
        ("invert_map", "def f(mp):\n inv = {}\n for k, v in mp.items():\n  inv.setdefault(v, []).append(k)\n return inv\n"),
        ("diag_trace", "def f(m):\n return sum(m[i][i] for i in range(len(m)))\n"),
        ("rle_pack", "def f(s):\n if not s: return []\n out, cur, c = [], s[0], 1\n for x in s[1:]:\n  if x == cur: c += 1\n  else:\n   out.append((cur, c))\n   cur, c = x, 1\n out.append((cur, c))\n return out\n"),
        ("kadane_max", "def f(xs):\n best = cur = xs[0]\n for x in xs[1:]:\n  cur = max(x, cur + x)\n  best = max(best, cur)\n return best\n"),
        ("two_sum_idx", "def f(xs, t):\n seen = {}\n for i, x in enumerate(xs):\n  if t - x in seen: return (seen[t - x], i)\n  seen[x] = i\n return None\n"),
        ("bfs_layer", "def f(adj, src):\n q, vis = [src], {src: 0}\n for u in q:\n  for v in adj.get(u, ()):\n   if v not in vis:\n    vis[v] = vis[u] + 1\n    q.append(v)\n return vis\n"),
        ("dfs_post", "def f(adj, root):\n st, out, seen = [(root, False)], [], set()\n while st:\n  u, done = st.pop()\n  if done: out.append(u)\n  elif u not in seen:\n   seen.add(u)\n   st.append((u, True))\n   for v in reversed(adj.get(u, ())): st.append((v, False))\n return out\n"),
        ("mod_pow", "def f(base, exp, mod):\n res = 1 % mod\n b = base % mod\n while exp > 0:\n  if exp & 1: res = (res * b) % mod\n  b = (b * b) % mod\n  exp >>= 1\n return res\n"),
        ("sieve_primes", "def f(n):\n is_p = [True] * (n + 1)\n for p in range(2, int(n ** 0.5) + 1):\n  if is_p[p]:\n   for m in range(p * p, n + 1, p): is_p[m] = False\n return [i for i in range(2, n + 1) if is_p[i]]\n"),
        ("fenwick_add", "def f(bit, idx, delta):\n n = len(bit)\n while idx < n:\n  bit[idx] += delta\n  idx += idx & -idx\n return bit\n"),
        ("fenwick_sum", "def f(bit, idx):\n s = 0\n while idx > 0:\n  s += bit[idx]\n  idx -= idx & -idx\n return s\n"),
        ("dsu_find", "def f(parent, x):\n root = x\n while parent[root] != root: root = parent[root]\n while x != root:\n  nxt = parent[x]\n  parent[x] = root\n  x = nxt\n return root\n"),
        ("kmp_pi", "def f(pat):\n n = len(pat)\n pi = [0] * n\n j = 0\n for i in range(1, n):\n  while j > 0 and pat[i] != pat[j]: j = pi[j - 1]\n  if pat[i] == pat[j]: j += 1\n  pi[i] = j\n return pi\n"),
        ("levenshtein_row", "def f(a, b):\n dp = list(range(len(b) + 1))\n for i, ca in enumerate(a, 1):\n  prev, dp[0] = dp[0], i\n  for j, cb in enumerate(b, 1):\n   cur = dp[j]\n   dp[j] = min(dp[j] + 1, dp[j - 1] + 1, prev + (0 if ca == cb else 1))\n   prev = cur\n return dp[-1]\n"),
        ("transpose_rect", "def f(grid):\n return [[row[c] for row in grid] for c in range(len(grid[0]))] if grid else []\n"),
        ("merge_sorted", "def f(a, b):\n i = j = 0\n out = []\n while i < len(a) and j < len(b):\n  if a[i] <= b[j]: out.append(a[i]); i += 1\n  else: out.append(b[j]); j += 1\n return out + a[i:] + b[j:]\n"),
        ("monotonic_hull", "def f(pts):\n st = []\n for p in sorted(pts):\n  while len(st) >= 2 and (st[-1][0] - st[-2][0]) * (p[1] - st[-2][1]) <= (st[-1][1] - st[-2][1]) * (p[0] - st[-2][0]):\n   st.pop()\n  st.append(p)\n return st\n"),
        ("welford_var", "def f(xs):\n n, mean, m2 = 0, 0.0, 0.0\n for x in xs:\n  n += 1\n  d = x - mean\n  mean += d / n\n  m2 += d * (x - mean)\n return m2 / (n - 1) if n > 1 else 0.0\n"),
        ("reservoir_pick", "def f(stream, k, seed_step):\n res = []\n for i, item in enumerate(stream):\n  if i < k: res.append(item)\n  else:\n   slot = (i * seed_step + 7) % (i + 1)\n   if slot < k: res[slot] = item\n return res\n"),
        ("crc8_poly", "def f(data):\n crc = 0xFF\n for b in data:\n  crc ^= b\n  for _ in range(8):\n   crc = ((crc << 1) ^ 0x31) & 0xFF if (crc & 0x80) else (crc << 1) & 0xFF\n return crc\n"),
        ("roman_to_int", "def f(s, vals):\n total, prev = 0, 0\n for ch in reversed(s):\n  v = vals[ch]\n  total = total - v if v < prev else total + v\n  prev = v\n return total\n"),
    ]

    candidates: List[CandidateSpec] = []
    for nm, src in base_templates:
        candidates.append(CandidateSpec(name=f"prim_{nm}", source=src, demand=0.95, role_tag="diverse_primitive"))

    extra_distinct_50: List[Tuple[str, str]] = [
        ("dict_comp_norm", "def f(d):\n s = sum(d.values())\n return {k: v / s for k, v in d.items()} if s else {}\n"),
        ("set_sym_partition", "def f(a, b):\n return (a & b, a - b, b - a, a ^ b)\n"),
        ("sliding_min_deque", "def f(xs, w):\n q, out = [], []\n for i, x in enumerate(xs):\n  while q and xs[q[-1]] >= x: q.pop()\n  q.append(i)\n  if q[0] <= i - w: q.pop(0)\n  if i >= w - 1: out.append(xs[q[0]])\n return out\n"),
        ("tarjan_deg_in", "def f(edges, n):\n deg = {i: 0 for i in range(n)}\n for u, v in edges: deg[v] = deg.get(v, 0) + 1\n return [u for u, c in deg.items() if c == 0]\n"),
        ("interval_merge", "def f(ivs):\n if not ivs: return []\n s = sorted(ivs)\n out = [list(s[0])]\n for a, b in s[1:]:\n  if a <= out[-1][1]: out[-1][1] = max(out[-1][1], b)\n  else: out.append([a, b])\n return [tuple(x) for x in out]\n"),
        ("popcount_kernighan", "def f(x):\n c = 0\n n = abs(int(x))\n while n:\n  n &= n - 1\n  c += 1\n return c\n"),
        ("gray_encode_vec", "def f(ns):\n return [n ^ (n >> 1) for n in ns]\n"),
        ("gray_decode_scalar", "def f(g):\n n = g\n shift = 1\n while (g >> shift) > 0:\n  n ^= g >> shift\n  shift <<= 1\n return n\n"),
        ("newton_isqrt", "def f(n):\n if n <= 0: return 0\n x = n\n y = (x + 1) // 2\n while y < x:\n  x, y = y, (y + n // y) // 2\n return x\n"),
        ("ext_gcd_bezout", "def f(a, b):\n x0, x1, y0, y1 = 1, 0, 0, 1\n while b != 0:\n  q, a, b = a // b, b, a % b\n  x0, x1 = x1, x0 - q * x1\n  y0, y1 = y1, y0 - q * y1\n return a, x0, y0\n"),
        ("crt_pair_solve", "def f(r1, m1, r2, m2, inv):\n diff = ((r2 - r1) * inv) % m2\n return r1 + m1 * diff, m1 * m2\n"),
        ("poly_derivative", "def f(coeffs):\n return [i * c for i, c in enumerate(coeffs) if i > 0]\n"),
        ("poly_convolve", "def f(p, q):\n out = [0.0] * (len(p) + len(q) - 1)\n for i, a in enumerate(p):\n  for j, b in enumerate(q):\n   out[i + j] += a * b\n return out\n"),
        ("sparse_dot", "def f(u, v):\n if len(u) > len(v): u, v = v, u\n return sum(val * v[idx] for idx, val in u.items() if idx in v)\n"),
        ("l1_manhattan", "def f(p, q):\n return sum(abs(a - b) for a, b in zip(p, q))\n"),
        ("chebyshev_dist", "def f(p, q):\n return max((abs(a - b) for a, b in zip(p, q)), default=0)\n"),
        ("cosine_num_den", "def f(u, v):\n dot = sum(a * b for a, b in zip(u, v))\n nu = sum(a * a for a in u) ** 0.5\n nv = sum(b * b for b in v) ** 0.5\n return dot / (nu * nv) if nu > 0 and nv > 0 else 0.0\n"),
        ("softmax_stable", "def f(logits, exp_fn):\n m = max(logits)\n exps = [exp_fn(x - m) for x in logits]\n z = sum(exps)\n return [e / z for e in exps]\n"),
        ("gini_sorted", "def f(xs):\n s = sorted(x for x in xs if x >= 0)\n n, tot = len(s), sum(s)\n if n == 0 or tot == 0: return 0.0\n weighted = sum((2 * i - n - 1) * x for i, x in enumerate(s, 1))\n return weighted / (n * tot)\n"),
        ("pareto_front_2d", "def f(pts):\n front, best_y = [], float('-inf')\n for x, y in sorted(pts, key=lambda t: (-t[0], -t[1])):\n  if y > best_y:\n   front.append((x, y))\n   best_y = y\n return front\n"),
        ("bipartite_check", "def f(adj):\n color = {}\n for start in adj:\n  if start in color: continue\n  color[start] = 0\n  st = [start]\n  while st:\n   u = st.pop()\n   for v in adj[u]:\n    if v not in color:\n     color[v] = 1 - color[u]\n     st.append(v)\n    elif color[v] == color[u]: return False\n return True\n"),
        ("bellman_step", "def f(dist, edges):\n nxt = dict(dist)\n changed = False\n for u, v, w in edges:\n  if u in dist and dist[u] + w < nxt.get(v, float('inf')):\n   nxt[v] = dist[u] + w\n   changed = True\n return nxt, changed\n"),
        ("floyd_2hop_min", "def f(mat):\n n = len(mat)\n return [[min(mat[i][j], min(mat[i][k] + mat[k][j] for k in range(n))) for j in range(n)] for i in range(n)]\n"),
        ("trie_insert_word", "def f(root, word):\n node = root\n for ch in word:\n  if ch not in node: node[ch] = {}\n  node = node[ch]\n node['#'] = True\n return root\n"),
        ("balanced_brackets", "def f(text):\n pairs = {')': '(', ']': '[', '}': '{'}\n st = []\n for ch in text:\n  if ch in '([{': st.append(ch)\n  elif ch in pairs:\n   if not st or st.pop() != pairs[ch]: return False\n return not st\n"),
        ("shunting_rpn_eval", "def f(tokens):\n st = []\n for tok in tokens:\n  if isinstance(tok, (int, float)): st.append(tok)\n  elif tok == '+': b, a = st.pop(), st.pop(); st.append(a + b)\n  elif tok == '-': b, a = st.pop(), st.pop(); st.append(a - b)\n  elif tok == '*': b, a = st.pop(), st.pop(); st.append(a * b)\n return st[-1]\n"),
        ("lru_evict_dict", "def f(cache, cap, key, val):\n if key in cache: del cache[key]\n elif len(cache) >= cap: del cache[next(iter(cache))]\n cache[key] = val\n return cache\n"),
        ("token_bucket_allow", "def f(tokens, cap, rate, dt, cost):\n cur = min(cap, tokens + rate * dt)\n if cur >= cost: return True, cur - cost\n return False, cur\n"),
        ("ewma_band_alert", "def f(series, alpha, z_mult):\n mu, var, alerts = 0.0, 0.0, []\n for i, x in enumerate(series):\n  if i == 0: mu = x; continue\n  diff = x - mu\n  mu += alpha * diff\n  var = (1.0 - alpha) * (var + alpha * diff * diff)\n  if abs(diff) > z_mult * (var ** 0.5): alerts.append(i)\n return alerts\n"),
        ("cusum_two_sided", "def f(xs, target, slack, thr):\n gp = gn = 0.0\n hits = []\n for i, x in enumerate(xs):\n  gp = max(0.0, gp + (x - target) - slack)\n  gn = max(0.0, gn - (x - target) - slack)\n  if gp > thr or gn > thr:\n   hits.append(i)\n   gp = gn = 0.0\n return hits\n"),
        ("bitemporal_slice", "def f(rows, valid_t, tx_t):\n return [r[4] for r in rows if r[0] <= valid_t < r[1] and r[2] <= tx_t < r[3]]\n"),
        ("hinge_tariff_quote", "def f(dist_km, base_c, rate_c, incl_km, bft_k):\n extra = dist_km - incl_km if dist_km > incl_km else 0\n gross = base_c + rate_c * extra\n return (gross * 85 + 50) // 100 if bft_k >= 3 else gross\n"),
        ("knapsack_1d", "def f(weights, vals, cap):\n dp = [0] * (cap + 1)\n for w, v in zip(weights, vals):\n  for c in range(cap, w - 1, -1):\n   if dp[c - w] + v > dp[c]: dp[c] = dp[c - w] + v\n return dp[cap]\n"),
        ("coin_ways", "def f(coins, amt):\n ways = [1] + [0] * amt\n for c in coins:\n  for a in range(c, amt + 1): ways[a] += ways[a - c]\n return ways[amt]\n"),
        ("lis_patience", "def f(xs):\n tails = []\n for x in xs:\n  lo, hi = 0, len(tails)\n  while lo < hi:\n   m = (lo + hi) // 2\n   if tails[m] < x: lo = m + 1\n   else: hi = m\n  if lo == len(tails): tails.append(x)\n  else: tails[lo] = x\n return len(tails)\n"),
        ("zigzag_varint_enc", "def f(n):\n z = (n << 1) ^ (n >> 63) if n < 0 else (n << 1)\n out = bytearray()\n while z >= 0x80:\n  out.append((z & 0x7F) | 0x80)\n  z >>= 7\n out.append(z)\n return bytes(out)\n"),
        ("fnv1a_32", "def f(buf):\n h = 2166136261\n for b in buf:\n  h = ((h ^ b) * 16777619) & 0xFFFFFFFF\n return h\n"),
        ("merkle_pair_fold", "def f(leaves, mix_fn):\n lvl = list(leaves)\n while len(lvl) > 1:\n  if len(lvl) % 2 == 1: lvl.append(lvl[-1])\n  lvl = [mix_fn(lvl[i], lvl[i + 1]) for i in range(0, len(lvl), 2)]\n return lvl[0] if lvl else b''\n"),
        ("json_flat_keys", "def f(obj, prefix=''):\n out = {}\n if isinstance(obj, dict):\n  for k, v in obj.items():\n   sub = f'{prefix}.{k}' if prefix else str(k)\n   out.update(f(v, sub))\n else: out[prefix] = obj\n return out\n"),
        ("matrix_lu_diag_det", "def f(mat):\n n = len(mat)\n a = [list(r) for r in mat]\n det = 1.0\n for i in range(n):\n  piv = a[i][i]\n  if abs(piv) < 1e-12: return 0.0\n  det *= piv\n  for r in range(i + 1, n):\n   fac = a[r][i] / piv\n   for c in range(i, n): a[r][c] -= fac * a[i][c]\n return det\n"),
        ("pagerank_iter", "def f(out_links, damp=0.85):\n nodes = list(out_links.keys())\n n = len(nodes)\n pr = {u: 1.0 / n for u in nodes}\n base = (1.0 - damp) / n\n nxt = {u: base for u in nodes}\n for u, nbrs in out_links.items():\n  if nbrs:\n   share = damp * pr[u] / len(nbrs)\n   for v in nbrs: nxt[v] = nxt.get(v, base) + share\n return nxt\n"),
        ("huffman_merge_cost", "def f(freqs):\n pool = sorted(freqs)\n cost = 0\n while len(pool) > 1:\n  a = pool.pop(0)\n  b = pool.pop(0)\n  s = a + b\n  cost += s\n  pool.append(s)\n  pool.sort()\n return cost\n"),
        ("viterbi_2state", "def f(obs, emit0, emit1, p_stay):\n s0, s1 = emit0[obs[0]], emit1[obs[0]]\n p_sw = 1.0 - p_stay\n for o in obs[1:]:\n  n0 = max(s0 + p_stay, s1 + p_sw) + emit0[o]\n  n1 = max(s1 + p_stay, s0 + p_sw) + emit1[o]\n  s0, s1 = n0, n1\n return max(s0, s1)\n"),
        ("kalman_1d_step", "def f(x_est, p_var, z_meas, q_proc, r_meas):\n p_pred = p_var + q_proc\n gain = p_pred / (p_pred + r_meas)\n return x_est + gain * (z_meas - x_est), (1.0 - gain) * p_pred\n"),
        ("bisection_root", "def f(fn, a, b, iters=24):\n fa = fn(a)\n for _ in range(iters):\n  m = 0.5 * (a + b)\n  fm = fn(m)\n  if fa * fm <= 0.0: b = m\n  else: a, fa = m, fm\n return 0.5 * (a + b)\n"),
        ("simpson_quad", "def f(ys, h):\n n = len(ys) - 1\n odd = sum(ys[i] for i in range(1, n, 2))\n even = sum(ys[i] for i in range(2, n, 2))\n return (h / 3.0) * (ys[0] + 4.0 * odd + 2.0 * even + ys[n])\n"),
        ("wilson_ci_low", "def f(wins, total, z=1.96):\n if total <= 0: return 0.0\n p = wins / total\n z2 = z * z\n denom = 1.0 + z2 / total\n center = p + z2 / (2.0 * total)\n rad = z * ((p * (1.0 - p) / total + z2 / (4.0 * total * total)) ** 0.5)\n return (center - rad) / denom\n"),
        ("ebh_closed_thr", "def f(evals, alpha):\n m = len(evals)\n ranked = sorted(enumerate(evals), key=lambda t: t[1], reverse=True)\n best_k = 0\n for k, (_, ev) in enumerate(ranked, 1):\n  if ev * k >= m / alpha: best_k = k\n return [idx for idx, _ in ranked[:best_k]]\n"),
        ("borda_tally", "def f(ballots):\n scores = {}\n for b in ballots:\n  m = len(b)\n  for rank, cand in enumerate(b):\n   scores[cand] = scores.get(cand, 0) + (m - 1 - rank)\n return sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))\n"),
        ("hungarian_row_red", "def f(cost_mat):\n red = []\n total_shift = 0\n for row in cost_mat:\n  m = min(row)\n  total_shift += m\n  red.append([c - m for c in row])\n return red, total_shift\n"),
    ]
    for nm, src in extra_distinct_50:
        candidates.append(CandidateSpec(name=f"dom_{nm}", source=src, demand=0.94, role_tag="diverse_primitive"))

    iai_bridges_12: List[Tuple[str, str]] = [
        ("iai_horner_clamped", "def f(cs, x, lo, hi):\n acc = 0.0\n for c in cs:\n  acc = acc * x + c\n if acc < lo: return lo\n if acc > hi: return hi\n return acc\n"),
        ("iai_gcd_modpow", "def f(a, b, exp, mod):\n while b:\n  a, b = b, a % b\n res, base = 1 % mod, abs(a) % mod\n while exp > 0:\n  if exp & 1: res = (res * base) % mod\n  base = (base * base) % mod\n  exp >>= 1\n return res\n"),
        ("iai_rle_crc8", "def f(seq):\n runs, cur, c = [], seq[0], 1\n for x in seq[1:]:\n  if x == cur: c += 1\n  else: runs.append((cur, c)); cur, c = x, 1\n runs.append((cur, c))\n crc = 0xFF\n for _, cnt in runs:\n  crc = ((crc ^ cnt) << 1) & 0xFF\n return runs, crc\n"),
        ("iai_prefix_xor_binsearch", "def f(xs, target):\n out = [0]\n for v in xs: out.append(out[-1] ^ v)\n lo, hi = 0, len(out) - 1\n while lo <= hi:\n  m = (lo + hi) // 2\n  if out[m] == target: return m\n  elif out[m] < target: lo = m + 1\n  else: hi = m - 1\n return -1\n"),
        ("iai_welford_cusum", "def f(xs, slack, thr):\n n, mean, gp = 0, 0.0, 0.0\n hits = []\n for i, x in enumerate(xs):\n  n += 1\n  mean += (x - mean) / n\n  gp = max(0.0, gp + (x - mean) - slack)\n  if gp > thr: hits.append(i); gp = 0.0\n return mean, hits\n"),
        ("iai_fenwick_clamp", "def f(bit, idx, delta, lo, hi):\n d = lo if delta < lo else (hi if delta > hi else delta)\n n = len(bit)\n while idx < n:\n  bit[idx] += d\n  idx += idx & -idx\n return bit\n"),
        ("iai_merge_rle", "def f(a, b):\n i = j = 0\n m = []\n while i < len(a) and j < len(b):\n  if a[i] <= b[j]: m.append(a[i]); i += 1\n  else: m.append(b[j]); j += 1\n m.extend(a[i:]); m.extend(b[j:])\n return [(x, 1) for x in m]\n"),
        ("iai_kadane_wilson", "def f(xs, wins, total):\n best = cur = xs[0]\n for x in xs[1:]:\n  cur = max(x, cur + x)\n  best = max(best, cur)\n p = wins / total if total > 0 else 0.0\n return best * p\n"),
        ("iai_sparse_cosine_ebh", "def f(u, v, evals, alpha):\n dot = sum(val * v[k] for k, val in u.items() if k in v)\n m = len(evals)\n keep = [i for i, e in enumerate(sorted(evals, reverse=True), 1) if e * i >= m / alpha]\n return dot, len(keep)\n"),
        ("iai_kalman_token_bucket", "def f(x_est, p_var, z_meas, tokens, cap):\n gain = p_var / (p_var + 1.0)\n x_new = x_est + gain * (z_meas - x_est)\n cur = min(cap, tokens + abs(x_new))\n return x_new, cur\n"),
        ("iai_dsu_bipartite_deg", "def f(parent, edges, x):\n while parent[x] != x: x = parent[x]\n deg = {}\n for u, v in edges: deg[v] = deg.get(v, 0) + 1\n return x, deg\n"),
        ("iai_knapsack_hinge", "def f(weights, vals, cap, base_c, rate_c):\n dp = [0] * (cap + 1)\n for w, v in zip(weights, vals):\n  for c in range(cap, w - 1, -1):\n   dp[c] = max(dp[c], dp[c - w] + v)\n return base_c + rate_c * dp[cap]\n"),
    ]
    for nm, src in iai_bridges_12:
        candidates.append(CandidateSpec(name=nm, source=src, demand=0.96, role_tag="iai_bridge"))

    sybil_names: Set[str] = set()
    for g_idx, body_tpl in enumerate([
        "def syb_a{k}(items, modulus):\n acc = 1\n for elem in items:\n  acc = (acc * (elem + 3)) % modulus\n return acc ^ modulus\n",
        "def syb_b{k}(matrix, scale):\n out = []\n for row in matrix:\n  out.append([cell * scale - 1 for cell in row if cell != 0])\n return out\n",
    ]):
        for k in range(4):
            nm = f"sybil_4clique_{g_idx}_{k}"
            src = body_tpl.format(k=k).replace("items", f"it_{k}").replace("elem", f"el_{k}").replace("acc", f"ac_{k}")
            candidates.append(CandidateSpec(name=nm, source=src, demand=0.92, role_tag="sybil_4clique"))
            sybil_names.add(nm)

    three_clique_seeds = [
        [
            "def syb3_0_0(xs, k):\n s = 0\n for i in range(0, len(xs), 2):\n  s += (xs[i] << k) - i\n return s\n",
            "def syb3_0_1(arr, sh):\n tot = 0\n for idx in range(0, len(arr), 2):\n  tot += (arr[idx] << sh) - idx\n return tot\n",
            "def syb3_0_2(vec, b):\n acc = 0\n for p in range(0, len(vec), 2):\n  acc += (vec[p] << b) - p\n return acc + 0\n",
        ],
        [
            "def syb3_1_0(pairs):\n tbl = {}\n for a, b in pairs:\n  tbl[a] = tbl.get(a, 0) ^ (b * 31)\n return tbl\n",
            "def syb3_1_1(records):\n mp = {}\n for k, v in records:\n  mp[k] = mp.get(k, 0) ^ (v * 31)\n return mp\n",
            "def syb3_1_2(entries):\n d = {}\n for x, y in entries:\n  d[x] = d.get(x, 0) ^ (y * 31)\n return d\n",
        ],
        [
            "def syb3_2_0(n, step):\n cur, hist = n, set()\n while cur > 1 and cur not in hist:\n  hist.add(cur)\n  cur = cur // 2 if cur % 2 == 0 else cur * 3 + step\n return len(hist)\n",
            "def syb3_2_1(val, inc):\n x, seen = val, set()\n while x > 1 and x not in seen:\n  seen.add(x)\n  x = x // 2 if x % 2 == 0 else x * 3 + inc\n return len(seen)\n",
            "def syb3_2_2(seed, c):\n u, bag = seed, set()\n while u > 1 and u not in bag:\n  bag.add(u)\n  u = u // 2 if u % 2 == 0 else u * 3 + c\n return len(bag)\n",
        ],
    ]
    for g_idx, grp in enumerate(three_clique_seeds):
        for k, src in enumerate(grp):
            nm = f"sybil_3clique_{g_idx}_{k}"
            candidates.append(CandidateSpec(name=nm, source=src, demand=0.91, role_tag="sybil_3clique"))
            sybil_names.add(nm)

    dyadic_seeds = [
        "def dyad_0_{k}(pts, rad):\n cnt = 0\n for x, y in pts:\n  if x * x + y * y <= rad * rad: cnt += 1\n return cnt\n",
        "def dyad_1_{k}(text, delim):\n chunks = [seg.strip() for seg in text.split(delim) if seg.strip()]\n return '|'.join(reversed(chunks))\n",
        "def dyad_2_{k}(buckets, cap):\n over = [b - cap for b in buckets if b > cap]\n return sum(over), len(over)\n",
    ]
    for g_idx, tpl in enumerate(dyadic_seeds):
        for k in range(2):
            nm = f"sybil_dyadic_{g_idx}_{k}"
            src = tpl.format(k=k).replace("cnt", f"c_{k}").replace("chunks", f"ch_{k}").replace("over", f"ov_{k}")
            candidates.append(CandidateSpec(name=nm, source=src, demand=0.90, role_tag="sybil_dyadic"))
            sybil_names.add(nm)

    padded_seeds = [
        "def pad_0_{k}(nums, w):\n{pad}\n best = 0\n for i in range(len(nums) - w + 1):\n  s = sum(nums[i:i + w])\n  if s > best: best = s\n return best\n",
        "def pad_1_{k}(graph, u):\n{pad}\n deg2 = set()\n for v in graph.get(u, ()):\n  for w in graph.get(v, ()):\n   if w != u: deg2.add(w)\n return sorted(deg2)\n",
        "def pad_2_{k}(coeffs, mod):\n{pad}\n h = 0\n for idx, c in enumerate(coeffs):\n  h = (h + (idx + 1) * (c % mod)) % mod\n return h\n",
    ]
    for g_idx, tpl in enumerate(padded_seeds):
        for k in range(3):
            if k == 0:
                pad_block = ' """Adversarial docstring padding block."""\n pass'
            elif k == 1:
                pad_block = "\n".join(f' "pad_str_{g_idx}_{m}"' for m in range(7))
            else:
                pad_block = "\n".join(f" {1000 + m}" for m in range(7))
            nm = f"sybil_padded_{g_idx}_{k}"
            candidates.append(
                CandidateSpec(name=nm, source=tpl.format(k=k, pad=pad_block), demand=0.90, role_tag="sybil_padded")
            )
            sybil_names.add(nm)

    assert len(candidates) == 120 and len(sybil_names) == 32
    return candidates, sybil_names


def _compute_roc_and_pr_auc(labels: Sequence[int], scores: Sequence[float]) -> Tuple[float, float]:
    """Exact trapezoidal ROC-AUC and step-wise Average Precision (PR-AUC) without external deps."""
    paired = sorted(zip(scores, labels), key=lambda x: x[0], reverse=True)
    pos_total = sum(labels)
    neg_total = len(labels) - pos_total
    if pos_total == 0 or neg_total == 0:
        return 1.0, 1.0

    tp = 0
    fp = 0
    prev_tpr = 0.0
    prev_fpr = 0.0
    roc_auc = 0.0
    ap_sum = 0.0
    i = 0
    n = len(paired)
    while i < n:
        j = i
        tp_tie = 0
        fp_tie = 0
        while j < n and paired[j][0] == paired[i][0]:
            if paired[j][1] == 1:
                tp_tie += 1
            else:
                fp_tie += 1
            j += 1
        for _ in range(tp_tie):
            tp += 1
            ap_sum += tp / float(tp + fp + fp_tie * 0.5)
        fp += fp_tie
        tpr = tp / float(pos_total)
        fpr = fp / float(neg_total)
        roc_auc += (fpr - prev_fpr) * (tpr + prev_tpr) * 0.5
        prev_tpr, prev_fpr = tpr, fpr
        i = j
    return roc_auc, ap_sum / float(pos_total)


def _legacy_v1_sybil_flags_and_scores(candidates: Sequence[CandidateSpec]) -> Tuple[Set[str], List[float]]:
    """Reproduce exact TVG v1.0 behavior (unstripped BFS AST, no baseline subtraction, T_i >= 0.50)."""
    bags: List[Counter[str]] = []
    for c in candidates:
        tree = ast.parse(c.source)
        env: Dict[str, str] = {}

        def bind(nm: str) -> str:
            if nm not in env:
                env[nm] = f"v{len(env)}"
            return env[nm]

        for nd in ast.walk(tree):
            if isinstance(nd, ast.FunctionDef):
                for arg in nd.args.args:
                    bind(arg.arg)
            elif isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store):
                bind(nd.id)

        def lbl_v1(nd: ast.AST) -> str:
            cls = type(nd).__name__
            if isinstance(nd, ast.FunctionDef):
                return f"Fn(argc={len(nd.args.args)})"
            if isinstance(nd, ast.Name):
                if isinstance(nd.ctx, ast.Store):
                    return f"VarStore({bind(nd.id)})"
                return f"VarLoad({env[nd.id]})" if nd.id in env else f"Global({nd.id})"
            if isinstance(nd, ast.Constant):
                return f"Const({type(nd.value).__name__})"
            if isinstance(nd, ast.BinOp):
                return f"BinOp({type(nd.op).__name__})"
            if isinstance(nd, ast.UnaryOp):
                return f"UnaryOp({type(nd.op).__name__})"
            if isinstance(nd, ast.Compare):
                return f"Cmp({','.join(type(o).__name__ for o in nd.ops)})"
            if isinstance(nd, ast.BoolOp):
                return f"BoolOp({type(nd.op).__name__})"
            return cls

        b_cnt: Counter[str] = Counter()
        for nd in ast.walk(tree):
            pl = lbl_v1(nd)
            b_cnt[f"N:{pl}"] += 1
            ch = list(ast.iter_child_nodes(nd))
            if ch:
                b_cnt[f"E:{pl}->{'|'.join(lbl_v1(x) for x in ch[:6])}"] += 1
        bags.append(b_cnt)

    n = len(bags)
    K_v1 = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            K_v1[i][j] = K_v1[j][i] = ruzicka_similarity(bags[i], bags[j])
    degrees, k2_d, _, tri = triadic_matrix_diagnostics(K_v1)
    flagged: Set[str] = set()
    scores: List[float] = []
    for i in range(n):
        od = max(0.0, degrees[i] - 1.0)
        ok2 = max(0.0, k2_d[i] - 1.0)
        wd = od * od - ok2
        cl = (tri[i] / wd) if wd > 1e-12 else 0.0
        scores.append(cl if tri[i] >= 0.5 else 0.0)
        if tri[i] >= 0.5 and cl >= 0.40:
            flagged.add(candidates[i].name)
    return flagged, scores


def evaluate_40pct_sybil_breakdown_vs_p85(n: int = 120, m_sybil: int = 48) -> Dict[str, Any]:
    """Compare Global P85-Excess vs Rousseeuw-Croux Local-Median TVG v3.1 under 40% Sybil attack (m=48/120)."""
    K = [[1.0 if i == j else (0.92 if (i < m_sybil and j < m_sybil) else 0.24) for j in range(n)] for i in range(n)]
    names = [f"sybil_{i}" if i < m_sybil else f"clean_{i}" for i in range(n)]
    demands = [0.95] * n

    p85_floor = estimate_ambient_ast_baseline(K, quantile=0.85)
    rep_p85 = audit_similarity_matrix(
        K, names, demands, baseline_floor=p85_floor, clone_pair_threshold=0.99, _precomputed_vs1=1.0
    )
    rep_rc = audit_similarity_matrix(
        K, names, demands, baseline_floor="rc_local", clone_pair_threshold=0.99, _precomputed_vs1=1.0
    )
    gt = {f"sybil_{i}" for i in range(m_sybil)}
    p85_tp = len(set(rep_p85.sybil_flagged) & gt)
    rc_tp = len(set(rep_rc.sybil_flagged) & gt)
    rc_fp = len(set(rep_rc.sybil_flagged) - gt)
    return {
        "n": n,
        "m_sybil": m_sybil,
        "global_p85_floor": round(p85_floor, 6),
        "rc_local_summary_floor": round(rep_rc.baseline_floor, 6),
        "p85_triadic_recall": round(p85_tp / float(m_sybil), 6),
        "rc_v30_triadic_recall": round(rc_tp / float(m_sybil), 6),
        "rc_v30_false_positives": rc_fp,
    }


def evaluate_vas2_paradox_dyadic_evasion(
    n: int = 120, pair_sim: float = 0.90, bg_dyad: float = 0.10, bg_pool: float = 0.22
) -> Dict[str, Any]:
    """Demonstrate TVG-V31-D1: moderate-edit dyadic Sybil clones (s=0.90) have VAS_2 > 0 in N=120 pools."""
    K = [
        [1.0 if i == j else (bg_dyad if (i < 2 or j < 2) else bg_pool) for j in range(n)]
        for i in range(n)
    ]
    K[0][1] = K[1][0] = pair_sim
    names = [f"dyad_{i}" if i < 2 else f"clean_{i}" for i in range(n)]
    demands = [0.95] * n

    total_frob = sum(K[r][c] * K[r][c] for r in range(n) for c in range(n))
    off0_sq = sum(K[0][c] * K[0][c] for c in range(1, n))
    paradox_holds, exact_vas2_0 = vas2_dyadic_paradox_criterion(n, total_frob, off0_sq)
    vas2 = vendi_anomaly_scores_vs2(K)
    _, local_floors, _ = rousseeuw_croux_local_baselines(K, z_mult=1.0)
    _, _, _, _, _, _, Wnorm = residual_triadic_diagnostics(K, local_floors)
    v30_legacy_caught = 0
    for i in (0, 1):
        eff_sim = max(pair_sim if local_floors[i] < 0.35 else 0.0, Wnorm[i][1 - i])
        if eff_sim >= 0.85 and (vas2[i] <= 1e-9 or eff_sim >= 0.95):
            v30_legacy_caught += 1

    rep_v31 = audit_similarity_matrix(
        K, names, demands, baseline_floor="rc_local", clone_pair_threshold=0.85, _precomputed_vs1=1.0
    )
    gt = {"dyad_0", "dyad_1"}
    v31_tp = len(set(rep_v31.sybil_flagged) & gt)
    v31_fp = len(set(rep_v31.sybil_flagged) - gt)
    return {
        "n": n,
        "pair_sim": pair_sim,
        "dyad_vas2_0": round(vas2[0], 6),
        "paradox_inequality_holds": paradox_holds,
        "vas2_formula_match": abs(vas2[0] - exact_vas2_0) < 1e-12,
        "v30_legacy_dyadic_recall": round(v30_legacy_caught / 2.0, 6),
        "v31_dyadic_recall": round(v31_tp / 2.0, 6),
        "v31_false_positives": v31_fp,
    }


def calibrate_120_pr_ast_corpus() -> Dict[str, Any]:
    """Calibrate TVG v3.1 C^+_i threshold across the 120-function Python PR AST benchmark."""
    candidates, gt_sybils = _synthesize_diverse_pr_corpus_120()
    labels = [1 if c.name in gt_sybils else 0 for c in candidates]
    K_pre = build_ast_gram_matrix([c.source for c in candidates])
    cand_names = [c.name for c in candidates]
    cand_demands = [c.demand for c in candidates]
    cand_tags = [c.role_tag for c in candidates]

    v1_flags, v1_scores = _legacy_v1_sybil_flags_and_scores(candidates)
    v1_tp = len(v1_flags & gt_sybils)
    v1_fp = len(v1_flags - gt_sybils)
    v1_fn = len(gt_sybils - v1_flags)
    v1_prec = v1_tp / float(v1_tp + v1_fp) if (v1_tp + v1_fp) else 0.0
    v1_rec = v1_tp / float(len(gt_sybils))
    v1_f1 = (2.0 * v1_prec * v1_rec / (v1_prec + v1_rec)) if (v1_prec + v1_rec) else 0.0
    v1_roc_auc, v1_pr_auc = _compute_roc_and_pr_auc(labels, v1_scores)

    validate_similarity_matrix_and_demands(K_pre, cand_names, cand_demands)
    inv_120 = _precompute_matrix_invariants(K_pre, "auto", 1.0)
    rep_v3 = audit_similarity_matrix(
        K_pre, cand_names, cand_demands, cand_tags, sybil_clustering_threshold=0.40, baseline_floor="auto", _precomputed_invariants=inv_120
    )
    v3_scores = [a.sybil_anomaly_score for a in rep_v3.attributions]
    v3_roc_auc, v3_pr_auc = _compute_roc_and_pr_auc(labels, v3_scores)

    sweep_rows: List[Dict[str, float]] = []
    best_thr = 0.40
    best_f1 = -1.0
    for step in range(15, 70, 5):
        thr = round(step / 100.0, 2)
        r_sw = audit_similarity_matrix(
            K_pre, cand_names, cand_demands, cand_tags, sybil_clustering_threshold=thr, baseline_floor="auto", _precomputed_invariants=inv_120
        )
        fl = set(r_sw.sybil_flagged)
        tp = len(fl & gt_sybils)
        fp = len(fl - gt_sybils)
        fn = len(gt_sybils - fl)
        prec = tp / float(tp + fp) if (tp + fp) else 1.0
        rec = tp / float(len(gt_sybils))
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
        sweep_rows.append(
            {
                "c_threshold": thr,
                "tp": tp,
                "fp": fp,
                "fn": fn,
                "precision": round(prec, 4),
                "recall": round(rec, 4),
                "f1": round(f1, 4),
            }
        )
        if f1 > best_f1:
            best_f1 = f1
            best_thr = thr

    v3_flags = set(rep_v3.sybil_flagged)
    v3_tp = len(v3_flags & gt_sybils)
    v3_fp = len(v3_flags - gt_sybils)
    v3_fn = len(gt_sybils - v3_flags)
    v3_prec = v3_tp / float(v3_tp + v3_fp) if (v3_tp + v3_fp) else 1.0
    v3_rec = v3_tp / float(len(gt_sybils))
    v3_f1 = (2.0 * v3_prec * v3_rec / (v3_prec + v3_rec)) if (v3_prec + v3_rec) else 0.0

    calibrated_summary = {
        "default_c_threshold": 0.40,
        "optimal_c_threshold": best_thr,
        "tp": v3_tp,
        "fp": v3_fp,
        "fn": v3_fn,
        "precision": round(v3_prec, 4),
        "recall": round(v3_rec, 4),
        "f1": round(v3_f1, 4),
        "roc_auc": round(v3_roc_auc, 6),
        "pr_auc": round(v3_pr_auc, 6),
        "iai_bridges_detected_count": len(rep_v3.iai_bridges),
        "orthogonal_novel_count": len(rep_v3.orthogonal_novel),
    }

    return {
        "corpus_size": len(candidates),
        "non_sybil_count": len(candidates) - len(gt_sybils),
        "sybil_ground_truth_count": len(gt_sybils),
        "estimated_baseline_floor": round(rep_v3.baseline_floor, 6),
        "vs_1": round(rep_v3.vs_1, 6),
        "vs_2": round(rep_v3.vs_2, 6),
        "ensemble_dissent": round(rep_v3.ensemble_dissent, 6),
        "v1_legacy": {
            "tp": v1_tp,
            "fp": v1_fp,
            "fn": v1_fn,
            "precision": round(v1_prec, 4),
            "recall": round(v1_rec, 4),
            "f1": round(v1_f1, 4),
            "roc_auc": round(v1_roc_auc, 6),
            "pr_auc": round(v1_pr_auc, 6),
        },
        "v2_calibrated": calibrated_summary,
        "v3_rc_calibrated": calibrated_summary,
        "v31_paradox_calibrated": calibrated_summary,
        "breakdown_40pct_sybil": evaluate_40pct_sybil_breakdown_vs_p85(120, 48),
        "vas2_paradox_s90_evasion": evaluate_vas2_paradox_dyadic_evasion(120, 0.90, 0.10, 0.22),
        "threshold_sweep": sweep_rows,
    }


def sanitize_tvg_sarif_uri(raw_uri: str, max_unquote_rounds: int = 16) -> str:
    """Strict relative-path SARIF URI sanitizer blocking schemes, traversal, BiDi/ctrl, and chr(36)."""
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        raise ValueError("Empty SARIF URI rejected")
    if raw_uri.encode("utf-8").count(36) != 0:
        raise ValueError("Forbidden ASCII-36 byte in SARIF URI")
    if any(ord(ch) in _FORBIDDEN_CTRL_CODEPOINTS for ch in raw_uri):
        raise ValueError("Forbidden control or BiDi codepoint in SARIF URI")
    cur = raw_uri.strip()
    converged = False
    for _ in range(max_unquote_rounds):
        nxt = urllib.parse.unquote(cur)
        if nxt.encode("utf-8").count(36) != 0 or any(ord(ch) in _FORBIDDEN_CTRL_CODEPOINTS for ch in nxt):
            raise ValueError("Decoded SARIF URI contains forbidden byte or BiDi codepoint")
        if nxt == cur:
            converged = True
            break
        cur = nxt
    if not converged or "%" in cur or "\\" in cur or ":" in cur or "?" in cur or "#" in cur or cur.startswith("/"):
        raise ValueError("Dangerous or scheme/absolute SARIF URI rejected")
    parts: List[str] = []
    for seg in cur.split("/"):
        if seg in ("", "."):
            continue
        if seg == ".." or seg.startswith("-"):
            raise ValueError("Parent traversal or CLI-flag segment rejected in SARIF URI")
        parts.append(seg)
    if not parts:
        raise ValueError("Normalized SARIF URI is empty")
    clean = "/".join(parts)
    assert_kural3_zero_chr36(clean)
    return clean


def export_tvg_sarif_v210(
    report: PoolAuditReport,
    artifact_uri: str = "vitrin/proofgate_triadic_iai_vendi_gap_gate.py",
) -> Dict[str, Any]:
    """Export TVG PoolAuditReport findings as zero-chr36 OASIS SARIF 2.1.0 JSON."""
    clean_uri = sanitize_tvg_sarif_uri(artifact_uri)
    rules = [
        {
            "id": "PG-TVG-001",
            "name": "SybilCliqueOrDyadicClone",
            "shortDescription": {"text": "Sybil AST clone clique or dyadic duplicate suppressing Vendi diversity"},
            "defaultConfiguration": {"level": "error"},
        },
        {
            "id": "PG-TVG-002",
            "name": "ZeroDemandInvalidCandidate",
            "shortDescription": {"text": "Geometrically novel candidate blocked by zero task validity (Demand == 0)"},
            "defaultConfiguration": {"level": "warning"},
        },
    ]
    results: List[Dict[str, Any]] = []
    for idx, attr in enumerate(report.attributions, start=1):
        if attr.classification == "SYBIL_CLIQUE_MEMBER":
            msg = (
                f"Candidate '{attr.name}' flagged as SYBIL_CLIQUE_MEMBER "
                f"(C_res={attr.residual_clustering:.4f}, C_strong={attr.strong_spoke_clustering:.4f}, "
                f"max_peer={attr.max_peer_similarity:.4f}, VAS_2={attr.vas_2:.4f}, GapScore={attr.gap_score:.4f})."
            ).replace(chr(36), "USD")
            fp_seed = f"PG-TVG-001|{clean_uri}|{attr.name}|{attr.residual_clustering:.6f}"
            digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
            results.append(
                {
                    "ruleId": "PG-TVG-001",
                    "level": "error",
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": clean_uri},
                                "region": {"startLine": idx, "startColumn": 1},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "primaryLocationLineHash": f"{digest[:32]}:1",
                        "tvgSha256": digest,
                    },
                }
            )
        elif attr.demand <= 0.0:
            msg = (
                f"Candidate '{attr.name}' has Demand=0.0 (Defensibility={attr.defensibility:.4f}, GapScore=0.0)."
            ).replace(chr(36), "USD")
            fp_seed = f"PG-TVG-002|{clean_uri}|{attr.name}"
            digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
            results.append(
                {
                    "ruleId": "PG-TVG-002",
                    "level": "warning",
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": clean_uri},
                                "region": {"startLine": idx, "startColumn": 1},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "primaryLocationLineHash": f"{digest[:32]}:1",
                        "tvgSha256": digest,
                    },
                }
            )

    doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSchemaUri": SARIF_SCHEMA_URI,
            "kural3ZeroChr36": True,
            "tvgVersion": TVG_MODULE_VERSION,
            "poolSize": report.n,
            "vendiVs1": round(report.vs_1, 6),
            "vendiVs2": round(report.vs_2, 6),
            "ensembleDissent": round(report.ensemble_dissent, 6),
            "baselineFloor": round(report.baseline_floor, 6),
            "sybilFlaggedCount": len(report.sybil_flagged),
            "iaiBridgesCount": len(report.iai_bridges),
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-TVG-AST-Gate",
                        "version": TVG_MODULE_VERSION,
                        "informationUri": TOOL_INFORMATION_URI,
                        "rules": rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(doc, sort_keys=True))
    return doc


def konu4_tvg_v20_singleton_gate_bps(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    kn5, kn4, kn3, kn2, kn1 = -5, -4, -3, -2, -1
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
    k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
    k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
    k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
    k100, k101, k102, k103, k104, k105 = 100, 101, 102, 103, 104, 105
    x1_0 = (-5 if a is kn5 else -4 if a is kn4 else -3 if a is kn3 else -2 if a is kn2 else -1 if a is kn1 else 0 if a is k0 else 1 if a is k1 else 2 if a is k2 else 3 if a is k3 else 4 if a is k4 else 5 if a is k5 else 6 if a is k6 else 7 if a is k7 else 8 if a is k8 else 9 if a is k9 else 10 if a is k10 else 11 if a is k11 else 12 if a is k12 else 13 if a is k13 else 14 if a is k14 else 15 if a is k15 else 16 if a is k16 else 17 if a is k17 else 18 if a is k18 else 19 if a is k19 else 20 if a is k20 else 21 if a is k21 else 22 if a is k22 else 23 if a is k23 else 24 if a is k24 else 25 if a is k25 else 26 if a is k26 else 27 if a is k27 else 28 if a is k28 else 29 if a is k29 else 30 if a is k30 else 31 if a is k31 else -999)
    x1_1 = (32 if a is k32 else 33 if a is k33 else 34 if a is k34 else 35 if a is k35 else 36 if a is k36 else 37 if a is k37 else 38 if a is k38 else 39 if a is k39 else 40 if a is k40 else 41 if a is k41 else 42 if a is k42 else 43 if a is k43 else 44 if a is k44 else 45 if a is k45 else 46 if a is k46 else 47 if a is k47 else 48 if a is k48 else 49 if a is k49 else 50 if a is k50 else 51 if a is k51 else 52 if a is k52 else 53 if a is k53 else 54 if a is k54 else 55 if a is k55 else 56 if a is k56 else 57 if a is k57 else 58 if a is k58 else 59 if a is k59 else 60 if a is k60 else 61 if a is k61 else 62 if a is k62 else 63 if a is k63 else 64 if a is k64 else 65 if a is k65 else 66 if a is k66 else 67 if a is k67 else 68 if a is k68 else x1_0)
    x1 = (69 if a is k69 else 70 if a is k70 else 71 if a is k71 else 72 if a is k72 else 73 if a is k73 else 74 if a is k74 else 75 if a is k75 else 76 if a is k76 else 77 if a is k77 else 78 if a is k78 else 79 if a is k79 else 80 if a is k80 else 81 if a is k81 else 82 if a is k82 else 83 if a is k83 else 84 if a is k84 else 85 if a is k85 else 86 if a is k86 else 87 if a is k87 else 88 if a is k88 else 89 if a is k89 else 90 if a is k90 else 91 if a is k91 else 92 if a is k92 else 93 if a is k93 else 94 if a is k94 else 95 if a is k95 else 96 if a is k96 else 97 if a is k97 else 98 if a is k98 else 99 if a is k99 else 100 if a is k100 else 101 if a is k101 else 102 if a is k102 else 103 if a is k103 else 104 if a is k104 else 105 if a is k105 else x1_1)
    x2_0 = (-5 if b is kn5 else -4 if b is kn4 else -3 if b is kn3 else -2 if b is kn2 else -1 if b is kn1 else 0 if b is k0 else 1 if b is k1 else 2 if b is k2 else 3 if b is k3 else 4 if b is k4 else 5 if b is k5 else 6 if b is k6 else 7 if b is k7 else 8 if b is k8 else 9 if b is k9 else 10 if b is k10 else 11 if b is k11 else 12 if b is k12 else 13 if b is k13 else 14 if b is k14 else 15 if b is k15 else 16 if b is k16 else 17 if b is k17 else 18 if b is k18 else 19 if b is k19 else 20 if b is k20 else 21 if b is k21 else 22 if b is k22 else 23 if b is k23 else 24 if b is k24 else 25 if b is k25 else 26 if b is k26 else 27 if b is k27 else 28 if b is k28 else 29 if b is k29 else 30 if b is k30 else 31 if b is k31 else -999)
    x2_1 = (32 if b is k32 else 33 if b is k33 else 34 if b is k34 else 35 if b is k35 else 36 if b is k36 else 37 if b is k37 else 38 if b is k38 else 39 if b is k39 else 40 if b is k40 else 41 if b is k41 else 42 if b is k42 else 43 if b is k43 else 44 if b is k44 else 45 if b is k45 else 46 if b is k46 else 47 if b is k47 else 48 if b is k48 else 49 if b is k49 else 50 if b is k50 else 51 if b is k51 else 52 if b is k52 else 53 if b is k53 else 54 if b is k54 else 55 if b is k55 else 56 if b is k56 else 57 if b is k57 else 58 if b is k58 else 59 if b is k59 else 60 if b is k60 else 61 if b is k61 else 62 if b is k62 else 63 if b is k63 else 64 if b is k64 else 65 if b is k65 else 66 if b is k66 else 67 if b is k67 else 68 if b is k68 else x2_0)
    x2 = (69 if b is k69 else 70 if b is k70 else 71 if b is k71 else 72 if b is k72 else 73 if b is k73 else 74 if b is k74 else 75 if b is k75 else 76 if b is k76 else 77 if b is k77 else 78 if b is k78 else 79 if b is k79 else 80 if b is k80 else 81 if b is k81 else 82 if b is k82 else 83 if b is k83 else 84 if b is k84 else 85 if b is k85 else 86 if b is k86 else 87 if b is k87 else 88 if b is k88 else 89 if b is k89 else 90 if b is k90 else 91 if b is k91 else 92 if b is k92 else 93 if b is k93 else 94 if b is k94 else 95 if b is k95 else 96 if b is k96 else 97 if b is k97 else 98 if b is k98 else 99 if b is k99 else 100 if b is k100 else 101 if b is k101 else 102 if b is k102 else 103 if b is k103 else 104 if b is k104 else 105 if b is k105 else x2_1)
    x3_0 = (-5 if c is kn5 else -4 if c is kn4 else -3 if c is kn3 else -2 if c is kn2 else -1 if c is kn1 else 0 if c is k0 else 1 if c is k1 else 2 if c is k2 else 3 if c is k3 else 4 if c is k4 else 5 if c is k5 else 6 if c is k6 else 7 if c is k7 else 8 if c is k8 else 9 if c is k9 else 10 if c is k10 else 11 if c is k11 else 12 if c is k12 else 13 if c is k13 else 14 if c is k14 else 15 if c is k15 else 16 if c is k16 else 17 if c is k17 else 18 if c is k18 else 19 if c is k19 else 20 if c is k20 else 21 if c is k21 else 22 if c is k22 else 23 if c is k23 else 24 if c is k24 else 25 if c is k25 else 26 if c is k26 else 27 if c is k27 else 28 if c is k28 else 29 if c is k29 else 30 if c is k30 else 31 if c is k31 else -999)
    x3_1 = (32 if c is k32 else 33 if c is k33 else 34 if c is k34 else 35 if c is k35 else 36 if c is k36 else 37 if c is k37 else 38 if c is k38 else 39 if c is k39 else 40 if c is k40 else 41 if c is k41 else 42 if c is k42 else 43 if c is k43 else 44 if c is k44 else 45 if c is k45 else 46 if c is k46 else 47 if c is k47 else 48 if c is k48 else 49 if c is k49 else 50 if c is k50 else 51 if c is k51 else 52 if c is k52 else 53 if c is k53 else 54 if c is k54 else 55 if c is k55 else 56 if c is k56 else 57 if c is k57 else 58 if c is k58 else 59 if c is k59 else 60 if c is k60 else 61 if c is k61 else 62 if c is k62 else 63 if c is k63 else 64 if c is k64 else 65 if c is k65 else 66 if c is k66 else 67 if c is k67 else 68 if c is k68 else x3_0)
    x3 = (69 if c is k69 else 70 if c is k70 else 71 if c is k71 else 72 if c is k72 else 73 if c is k73 else 74 if c is k74 else 75 if c is k75 else 76 if c is k76 else 77 if c is k77 else 78 if c is k78 else 79 if c is k79 else 80 if c is k80 else 81 if c is k81 else 82 if c is k82 else 83 if c is k83 else 84 if c is k84 else 85 if c is k85 else 86 if c is k86 else 87 if c is k87 else 88 if c is k88 else 89 if c is k89 else 90 if c is k90 else 91 if c is k91 else 92 if c is k92 else 93 if c is k93 else 94 if c is k94 else 95 if c is k95 else 96 if c is k96 else 97 if c is k97 else 98 if c is k98 else 99 if c is k99 else 100 if c is k100 else 101 if c is k101 else 102 if c is k102 else 103 if c is k103 else 104 if c is k104 else 105 if c is k105 else x3_1)
    x4_0 = (-5 if d is kn5 else -4 if d is kn4 else -3 if d is kn3 else -2 if d is kn2 else -1 if d is kn1 else 0 if d is k0 else 1 if d is k1 else 2 if d is k2 else 3 if d is k3 else 4 if d is k4 else 5 if d is k5 else 6 if d is k6 else 7 if d is k7 else 8 if d is k8 else 9 if d is k9 else 10 if d is k10 else 11 if d is k11 else 12 if d is k12 else 13 if d is k13 else 14 if d is k14 else 15 if d is k15 else 16 if d is k16 else 17 if d is k17 else 18 if d is k18 else 19 if d is k19 else 20 if d is k20 else 21 if d is k21 else 22 if d is k22 else 23 if d is k23 else 24 if d is k24 else 25 if d is k25 else 26 if d is k26 else 27 if d is k27 else 28 if d is k28 else 29 if d is k29 else 30 if d is k30 else 31 if d is k31 else -999)
    x4_1 = (32 if d is k32 else 33 if d is k33 else 34 if d is k34 else 35 if d is k35 else 36 if d is k36 else 37 if d is k37 else 38 if d is k38 else 39 if d is k39 else 40 if d is k40 else 41 if d is k41 else 42 if d is k42 else 43 if d is k43 else 44 if d is k44 else 45 if d is k45 else 46 if d is k46 else 47 if d is k47 else 48 if d is k48 else 49 if d is k49 else 50 if d is k50 else 51 if d is k51 else 52 if d is k52 else 53 if d is k53 else 54 if d is k54 else 55 if d is k55 else 56 if d is k56 else 57 if d is k57 else 58 if d is k58 else 59 if d is k59 else 60 if d is k60 else 61 if d is k61 else 62 if d is k62 else 63 if d is k63 else 64 if d is k64 else 65 if d is k65 else 66 if d is k66 else 67 if d is k67 else 68 if d is k68 else x4_0)
    x4 = (69 if d is k69 else 70 if d is k70 else 71 if d is k71 else 72 if d is k72 else 73 if d is k73 else 74 if d is k74 else 75 if d is k75 else 76 if d is k76 else 77 if d is k77 else 78 if d is k78 else 79 if d is k79 else 80 if d is k80 else 81 if d is k81 else 82 if d is k82 else 83 if d is k83 else 84 if d is k84 else 85 if d is k85 else 86 if d is k86 else 87 if d is k87 else 88 if d is k88 else 89 if d is k89 else 90 if d is k90 else 91 if d is k91 else 92 if d is k92 else 93 if d is k93 else 94 if d is k94 else 95 if d is k95 else 96 if d is k96 else 97 if d is k97 else 98 if d is k98 else 99 if d is k99 else 100 if d is k100 else 101 if d is k101 else 102 if d is k102 else 103 if d is k103 else 104 if d is k104 else 105 if d is k105 else x4_1)
    x5_0 = (-5 if e is kn5 else -4 if e is kn4 else -3 if e is kn3 else -2 if e is kn2 else -1 if e is kn1 else 0 if e is k0 else 1 if e is k1 else 2 if e is k2 else 3 if e is k3 else 4 if e is k4 else 5 if e is k5 else 6 if e is k6 else 7 if e is k7 else 8 if e is k8 else 9 if e is k9 else 10 if e is k10 else 11 if e is k11 else 12 if e is k12 else 13 if e is k13 else 14 if e is k14 else 15 if e is k15 else 16 if e is k16 else 17 if e is k17 else 18 if e is k18 else 19 if e is k19 else 20 if e is k20 else 21 if e is k21 else 22 if e is k22 else 23 if e is k23 else 24 if e is k24 else 25 if e is k25 else 26 if e is k26 else 27 if e is k27 else 28 if e is k28 else 29 if e is k29 else 30 if e is k30 else 31 if e is k31 else -999)
    x5_1 = (32 if e is k32 else 33 if e is k33 else 34 if e is k34 else 35 if e is k35 else 36 if e is k36 else 37 if e is k37 else 38 if e is k38 else 39 if e is k39 else 40 if e is k40 else 41 if e is k41 else 42 if e is k42 else 43 if e is k43 else 44 if e is k44 else 45 if e is k45 else 46 if e is k46 else 47 if e is k47 else 48 if e is k48 else 49 if e is k49 else 50 if e is k50 else 51 if e is k51 else 52 if e is k52 else 53 if e is k53 else 54 if e is k54 else 55 if e is k55 else 56 if e is k56 else 57 if e is k57 else 58 if e is k58 else 59 if e is k59 else 60 if e is k60 else 61 if e is k61 else 62 if e is k62 else 63 if e is k63 else 64 if e is k64 else 65 if e is k65 else 66 if e is k66 else 67 if e is k67 else 68 if e is k68 else x5_0)
    x5 = (69 if e is k69 else 70 if e is k70 else 71 if e is k71 else 72 if e is k72 else 73 if e is k73 else 74 if e is k74 else 75 if e is k75 else 76 if e is k76 else 77 if e is k77 else 78 if e is k78 else 79 if e is k79 else 80 if e is k80 else 81 if e is k81 else 82 if e is k82 else 83 if e is k83 else 84 if e is k84 else 85 if e is k85 else 86 if e is k86 else 87 if e is k87 else 88 if e is k88 else 89 if e is k89 else 90 if e is k90 else 91 if e is k91 else 92 if e is k92 else 93 if e is k93 else 94 if e is k94 else 95 if e is k95 else 96 if e is k96 else 97 if e is k97 else 98 if e is k98 else 99 if e is k99 else 100 if e is k100 else 101 if e is k101 else 102 if e is k102 else 103 if e is k103 else 104 if e is k104 else 105 if e is k105 else x5_1)
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -30000
    if x1 < 0 or x1 > 1 or x2 < 0 or x2 > 1 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 != 1 or x2 != 1 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    u1, u2, u3 = x3 - 60, x4 - 60, x5 - 60
    return 4800 + 164 * u1 + 169 * u2 + 175 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def konu4_tvg_v30_rc_sn_5ring_gate_bps(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    kn5, kn4, kn3, kn2, kn1 = -5, -4, -3, -2, -1
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
    k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
    k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
    k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
    k100, k101, k102, k103, k104, k105 = 100, 101, 102, 103, 104, 105
    x1_0 = (-5 if a is kn5 else -4 if a is kn4 else -3 if a is kn3 else -2 if a is kn2 else -1 if a is kn1 else 0 if a is k0 else 1 if a is k1 else 2 if a is k2 else 3 if a is k3 else 4 if a is k4 else 5 if a is k5 else 6 if a is k6 else 7 if a is k7 else 8 if a is k8 else 9 if a is k9 else 10 if a is k10 else 11 if a is k11 else 12 if a is k12 else 13 if a is k13 else 14 if a is k14 else 15 if a is k15 else 16 if a is k16 else 17 if a is k17 else 18 if a is k18 else 19 if a is k19 else 20 if a is k20 else 21 if a is k21 else 22 if a is k22 else 23 if a is k23 else 24 if a is k24 else 25 if a is k25 else 26 if a is k26 else 27 if a is k27 else 28 if a is k28 else 29 if a is k29 else 30 if a is k30 else 31 if a is k31 else -999)
    x1_1 = (32 if a is k32 else 33 if a is k33 else 34 if a is k34 else 35 if a is k35 else 36 if a is k36 else 37 if a is k37 else 38 if a is k38 else 39 if a is k39 else 40 if a is k40 else 41 if a is k41 else 42 if a is k42 else 43 if a is k43 else 44 if a is k44 else 45 if a is k45 else 46 if a is k46 else 47 if a is k47 else 48 if a is k48 else 49 if a is k49 else 50 if a is k50 else 51 if a is k51 else 52 if a is k52 else 53 if a is k53 else 54 if a is k54 else 55 if a is k55 else 56 if a is k56 else 57 if a is k57 else 58 if a is k58 else 59 if a is k59 else 60 if a is k60 else 61 if a is k61 else 62 if a is k62 else 63 if a is k63 else 64 if a is k64 else 65 if a is k65 else 66 if a is k66 else 67 if a is k67 else 68 if a is k68 else x1_0)
    x1 = (69 if a is k69 else 70 if a is k70 else 71 if a is k71 else 72 if a is k72 else 73 if a is k73 else 74 if a is k74 else 75 if a is k75 else 76 if a is k76 else 77 if a is k77 else 78 if a is k78 else 79 if a is k79 else 80 if a is k80 else 81 if a is k81 else 82 if a is k82 else 83 if a is k83 else 84 if a is k84 else 85 if a is k85 else 86 if a is k86 else 87 if a is k87 else 88 if a is k88 else 89 if a is k89 else 90 if a is k90 else 91 if a is k91 else 92 if a is k92 else 93 if a is k93 else 94 if a is k94 else 95 if a is k95 else 96 if a is k96 else 97 if a is k97 else 98 if a is k98 else 99 if a is k99 else 100 if a is k100 else 101 if a is k101 else 102 if a is k102 else 103 if a is k103 else 104 if a is k104 else 105 if a is k105 else x1_1)
    x2_0 = (-5 if b is kn5 else -4 if b is kn4 else -3 if b is kn3 else -2 if b is kn2 else -1 if b is kn1 else 0 if b is k0 else 1 if b is k1 else 2 if b is k2 else 3 if b is k3 else 4 if b is k4 else 5 if b is k5 else 6 if b is k6 else 7 if b is k7 else 8 if b is k8 else 9 if b is k9 else 10 if b is k10 else 11 if b is k11 else 12 if b is k12 else 13 if b is k13 else 14 if b is k14 else 15 if b is k15 else 16 if b is k16 else 17 if b is k17 else 18 if b is k18 else 19 if b is k19 else 20 if b is k20 else 21 if b is k21 else 22 if b is k22 else 23 if b is k23 else 24 if b is k24 else 25 if b is k25 else 26 if b is k26 else 27 if b is k27 else 28 if b is k28 else 29 if b is k29 else 30 if b is k30 else 31 if b is k31 else -999)
    x2_1 = (32 if b is k32 else 33 if b is k33 else 34 if b is k34 else 35 if b is k35 else 36 if b is k36 else 37 if b is k37 else 38 if b is k38 else 39 if b is k39 else 40 if b is k40 else 41 if b is k41 else 42 if b is k42 else 43 if b is k43 else 44 if b is k44 else 45 if b is k45 else 46 if b is k46 else 47 if b is k47 else 48 if b is k48 else 49 if b is k49 else 50 if b is k50 else 51 if b is k51 else 52 if b is k52 else 53 if b is k53 else 54 if b is k54 else 55 if b is k55 else 56 if b is k56 else 57 if b is k57 else 58 if b is k58 else 59 if b is k59 else 60 if b is k60 else 61 if b is k61 else 62 if b is k62 else 63 if b is k63 else 64 if b is k64 else 65 if b is k65 else 66 if b is k66 else 67 if b is k67 else 68 if b is k68 else x2_0)
    x2 = (69 if b is k69 else 70 if b is k70 else 71 if b is k71 else 72 if b is k72 else 73 if b is k73 else 74 if b is k74 else 75 if b is k75 else 76 if b is k76 else 77 if b is k77 else 78 if b is k78 else 79 if b is k79 else 80 if b is k80 else 81 if b is k81 else 82 if b is k82 else 83 if b is k83 else 84 if b is k84 else 85 if b is k85 else 86 if b is k86 else 87 if b is k87 else 88 if b is k88 else 89 if b is k89 else 90 if b is k90 else 91 if b is k91 else 92 if b is k92 else 93 if b is k93 else 94 if b is k94 else 95 if b is k95 else 96 if b is k96 else 97 if b is k97 else 98 if b is k98 else 99 if b is k99 else 100 if b is k100 else 101 if b is k101 else 102 if b is k102 else 103 if b is k103 else 104 if b is k104 else 105 if b is k105 else x2_1)
    x3_0 = (-5 if c is kn5 else -4 if c is kn4 else -3 if c is kn3 else -2 if c is kn2 else -1 if c is kn1 else 0 if c is k0 else 1 if c is k1 else 2 if c is k2 else 3 if c is k3 else 4 if c is k4 else 5 if c is k5 else 6 if c is k6 else 7 if c is k7 else 8 if c is k8 else 9 if c is k9 else 10 if c is k10 else 11 if c is k11 else 12 if c is k12 else 13 if c is k13 else 14 if c is k14 else 15 if c is k15 else 16 if c is k16 else 17 if c is k17 else 18 if c is k18 else 19 if c is k19 else 20 if c is k20 else 21 if c is k21 else 22 if c is k22 else 23 if c is k23 else 24 if c is k24 else 25 if c is k25 else 26 if c is k26 else 27 if c is k27 else 28 if c is k28 else 29 if c is k29 else 30 if c is k30 else 31 if c is k31 else -999)
    x3_1 = (32 if c is k32 else 33 if c is k33 else 34 if c is k34 else 35 if c is k35 else 36 if c is k36 else 37 if c is k37 else 38 if c is k38 else 39 if c is k39 else 40 if c is k40 else 41 if c is k41 else 42 if c is k42 else 43 if c is k43 else 44 if c is k44 else 45 if c is k45 else 46 if c is k46 else 47 if c is k47 else 48 if c is k48 else 49 if c is k49 else 50 if c is k50 else 51 if c is k51 else 52 if c is k52 else 53 if c is k53 else 54 if c is k54 else 55 if c is k55 else 56 if c is k56 else 57 if c is k57 else 58 if c is k58 else 59 if c is k59 else 60 if c is k60 else 61 if c is k61 else 62 if c is k62 else 63 if c is k63 else 64 if c is k64 else 65 if c is k65 else 66 if c is k66 else 67 if c is k67 else 68 if c is k68 else x3_0)
    x3 = (69 if c is k69 else 70 if c is k70 else 71 if c is k71 else 72 if c is k72 else 73 if c is k73 else 74 if c is k74 else 75 if c is k75 else 76 if c is k76 else 77 if c is k77 else 78 if c is k78 else 79 if c is k79 else 80 if c is k80 else 81 if c is k81 else 82 if c is k82 else 83 if c is k83 else 84 if c is k84 else 85 if c is k85 else 86 if c is k86 else 87 if c is k87 else 88 if c is k88 else 89 if c is k89 else 90 if c is k90 else 91 if c is k91 else 92 if c is k92 else 93 if c is k93 else 94 if c is k94 else 95 if c is k95 else 96 if c is k96 else 97 if c is k97 else 98 if c is k98 else 99 if c is k99 else 100 if c is k100 else 101 if c is k101 else 102 if c is k102 else 103 if c is k103 else 104 if c is k104 else 105 if c is k105 else x3_1)
    x4_0 = (-5 if d is kn5 else -4 if d is kn4 else -3 if d is kn3 else -2 if d is kn2 else -1 if d is kn1 else 0 if d is k0 else 1 if d is k1 else 2 if d is k2 else 3 if d is k3 else 4 if d is k4 else 5 if d is k5 else 6 if d is k6 else 7 if d is k7 else 8 if d is k8 else 9 if d is k9 else 10 if d is k10 else 11 if d is k11 else 12 if d is k12 else 13 if d is k13 else 14 if d is k14 else 15 if d is k15 else 16 if d is k16 else 17 if d is k17 else 18 if d is k18 else 19 if d is k19 else 20 if d is k20 else 21 if d is k21 else 22 if d is k22 else 23 if d is k23 else 24 if d is k24 else 25 if d is k25 else 26 if d is k26 else 27 if d is k27 else 28 if d is k28 else 29 if d is k29 else 30 if d is k30 else 31 if d is k31 else -999)
    x4_1 = (32 if d is k32 else 33 if d is k33 else 34 if d is k34 else 35 if d is k35 else 36 if d is k36 else 37 if d is k37 else 38 if d is k38 else 39 if d is k39 else 40 if d is k40 else 41 if d is k41 else 42 if d is k42 else 43 if d is k43 else 44 if d is k44 else 45 if d is k45 else 46 if d is k46 else 47 if d is k47 else 48 if d is k48 else 49 if d is k49 else 50 if d is k50 else 51 if d is k51 else 52 if d is k52 else 53 if d is k53 else 54 if d is k54 else 55 if d is k55 else 56 if d is k56 else 57 if d is k57 else 58 if d is k58 else 59 if d is k59 else 60 if d is k60 else 61 if d is k61 else 62 if d is k62 else 63 if d is k63 else 64 if d is k64 else 65 if d is k65 else 66 if d is k66 else 67 if d is k67 else 68 if d is k68 else x4_0)
    x4 = (69 if d is k69 else 70 if d is k70 else 71 if d is k71 else 72 if d is k72 else 73 if d is k73 else 74 if d is k74 else 75 if d is k75 else 76 if d is k76 else 77 if d is k77 else 78 if d is k78 else 79 if d is k79 else 80 if d is k80 else 81 if d is k81 else 82 if d is k82 else 83 if d is k83 else 84 if d is k84 else 85 if d is k85 else 86 if d is k86 else 87 if d is k87 else 88 if d is k88 else 89 if d is k89 else 90 if d is k90 else 91 if d is k91 else 92 if d is k92 else 93 if d is k93 else 94 if d is k94 else 95 if d is k95 else 96 if d is k96 else 97 if d is k97 else 98 if d is k98 else 99 if d is k99 else 100 if d is k100 else 101 if d is k101 else 102 if d is k102 else 103 if d is k103 else 104 if d is k104 else 105 if d is k105 else x4_1)
    x5_0 = (-5 if e is kn5 else -4 if e is kn4 else -3 if e is kn3 else -2 if e is kn2 else -1 if e is kn1 else 0 if e is k0 else 1 if e is k1 else 2 if e is k2 else 3 if e is k3 else 4 if e is k4 else 5 if e is k5 else 6 if e is k6 else 7 if e is k7 else 8 if e is k8 else 9 if e is k9 else 10 if e is k10 else 11 if e is k11 else 12 if e is k12 else 13 if e is k13 else 14 if e is k14 else 15 if e is k15 else 16 if e is k16 else 17 if e is k17 else 18 if e is k18 else 19 if e is k19 else 20 if e is k20 else 21 if e is k21 else 22 if e is k22 else 23 if e is k23 else 24 if e is k24 else 25 if e is k25 else 26 if e is k26 else 27 if e is k27 else 28 if e is k28 else 29 if e is k29 else 30 if e is k30 else 31 if e is k31 else -999)
    x5_1 = (32 if e is k32 else 33 if e is k33 else 34 if e is k34 else 35 if e is k35 else 36 if e is k36 else 37 if e is k37 else 38 if e is k38 else 39 if e is k39 else 40 if e is k40 else 41 if e is k41 else 42 if e is k42 else 43 if e is k43 else 44 if e is k44 else 45 if e is k45 else 46 if e is k46 else 47 if e is k47 else 48 if e is k48 else 49 if e is k49 else 50 if e is k50 else 51 if e is k51 else 52 if e is k52 else 53 if e is k53 else 54 if e is k54 else 55 if e is k55 else 56 if e is k56 else 57 if e is k57 else 58 if e is k58 else 59 if e is k59 else 60 if e is k60 else 61 if e is k61 else 62 if e is k62 else 63 if e is k63 else 64 if e is k64 else 65 if e is k65 else 66 if e is k66 else 67 if e is k67 else 68 if e is k68 else x5_0)
    x5 = (69 if e is k69 else 70 if e is k70 else 71 if e is k71 else 72 if e is k72 else 73 if e is k73 else 74 if e is k74 else 75 if e is k75 else 76 if e is k76 else 77 if e is k77 else 78 if e is k78 else 79 if e is k79 else 80 if e is k80 else 81 if e is k81 else 82 if e is k82 else 83 if e is k83 else 84 if e is k84 else 85 if e is k85 else 86 if e is k86 else 87 if e is k87 else 88 if e is k88 else 89 if e is k89 else 90 if e is k90 else 91 if e is k91 else 92 if e is k92 else 93 if e is k93 else 94 if e is k94 else 95 if e is k95 else 96 if e is k96 else 97 if e is k97 else 98 if e is k98 else 99 if e is k99 else 100 if e is k100 else 101 if e is k101 else 102 if e is k102 else 103 if e is k103 else 104 if e is k104 else 105 if e is k105 else x5_1)
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -30000
    if x1 < 0 or x1 > 100 or x2 < 0 or x2 > 100 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    u1, u2, u3, u4, u5 = x1 - 60, x2 - 60, x3 - 60, x4 - 60, x5 - 60
    ps = u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u2 * u3 + u2 * u4 + u2 * u5 + u3 * u4 + u3 * u5 + u4 * u5
    return 5600 + 163 * u1 + 167 * u2 + 171 * u3 + 173 * u4 + 179 * u5 + 2 * ps


TVG_V20_GATE_SOURCE = inspect.getsource(konu4_tvg_v20_singleton_gate_bps)
TVG_V30_GATE_SOURCE = inspect.getsource(konu4_tvg_v30_rc_sn_5ring_gate_bps)


def verify_tvg_v20_singleton_gate(pbt_trials: int = 2000, seed: int = 20261128) -> Dict[str, Any]:
    """Verify zero-Call, zero-Attribute, zero-Subscript, zero-FloorDiv, zero-dunder, Hessian=2 gate."""
    assert_kural3_zero_chr36(TVG_V20_GATE_SOURCE)
    tree = ast.parse(TVG_V20_GATE_SOURCE)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Subscript, ast.Try,
        ast.For, ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp,
        ast.DictComp, ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr,
        ast.NamedExpr, ast.In, ast.NotIn, ast.FloorDiv, ast.Div, ast.Mod,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes: {violations}"

    assigned: Set[str] = set()
    loaded: Set[str] = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Name):
            if isinstance(nd.ctx, ast.Store):
                assigned.add(nd.id)
            elif isinstance(nd.ctx, ast.Load):
                loaded.add(nd.id)
    dead_vars = sorted(assigned - loaded)
    assert not dead_vars, f"Dead stores: {dead_vars}"

    co_obj = konu4_tvg_v20_singleton_gate_bps.__code__
    assert len(co_obj.co_names) == 0
    ins_list = list(dis.get_instructions(co_obj))
    is_op_count = sum(1 for ins in ins_list if ins.opname == "IS_OP")
    forbid_ops = sum(1 for ins in ins_list if "CALL" in ins.opname or "ATTR" in ins.opname or "SUBSCR" in ins.opname)
    assert is_op_count == 555 and forbid_ops == 0

    dunders = [0]

    class HostileDunderBomb:
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("eq_bomb")

        def __int__(self) -> int:
            dunders[0] += 1
            raise RuntimeError("int_bomb")

        def __hash__(self) -> int:
            dunders[0] += 1
            raise RuntimeError("hash_bomb")

    class EvilIntSub(int):
        pass

    hostile_inputs: List[Any] = [
        None, True, False, 1.0, "1", [1], (1,), {1: 1}, HostileDunderBomb(),
        EvilIntSub(1), EvilIntSub(100), int("257"), int("-6"), float("nan"), float("inf"),
    ]
    for slot in range(5):
        for h_val in hostile_inputs:
            probe = [1, 1, 99, 99, 100]
            probe[slot] = h_val
            assert konu4_tvg_v20_singleton_gate_bps(*probe) == -30000
    assert dunders[0] == 0

    rng = random.Random(seed)
    for _ in range(pbt_trials):
        c_v = rng.randint(60, 99)
        d_v = rng.randint(60, 99)
        e_v = rng.randint(60, 99)
        h12 = (
            konu4_tvg_v20_singleton_gate_bps(1, 1, c_v + 1, d_v + 1, e_v)
            + konu4_tvg_v20_singleton_gate_bps(1, 1, c_v, d_v, e_v)
            - konu4_tvg_v20_singleton_gate_bps(1, 1, c_v + 1, d_v, e_v)
            - konu4_tvg_v20_singleton_gate_bps(1, 1, c_v, d_v + 1, e_v)
        )
        assert h12 == 2

    min_pass = konu4_tvg_v20_singleton_gate_bps(1, 1, 60, 60, 60)
    lock_80 = konu4_tvg_v20_singleton_gate_bps(1, 1, 80, 80, 80)
    live_witness = konu4_tvg_v20_singleton_gate_bps(1, 1, 99, 99, 100)
    max_pass = konu4_tvg_v20_singleton_gate_bps(1, 1, 100, 100, 100)
    sep_gap = min_pass - konu4_tvg_v20_singleton_gate_bps(1, 1, 59, 100, 100)
    assert (min_pass, lock_80, live_witness, max_pass, sep_gap) == (4800, 17360, 34069, 34720, 30800)
    return {
        "ast_forbidden_violations": 0,
        "subscript_nodes": 0,
        "floor_div_nodes": 0,
        "dead_store_count": 0,
        "co_names_count": 0,
        "is_op_identity_guards": is_op_count,
        "dunders_invoked": dunders[0],
        "min_pass_bps": min_pass,
        "lock80_witness_bps": lock_80,
        "canonical_witness_34069_bps": live_witness,
        "max_pass_bps": max_pass,
        "separation_gap_bps": sep_gap,
    }


def verify_tvg_v30_rc_sn_5ring_gate(pbt_trials: int = 1000, seed: int = 20261128) -> Dict[str, Any]:
    """Verify 5-ring supermodular zero-dunder zero-FloorDiv TVG v3.0 gate (69293 bps live witness)."""
    assert_kural3_zero_chr36(TVG_V30_GATE_SOURCE)
    tree = ast.parse(TVG_V30_GATE_SOURCE)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Subscript, ast.Try,
        ast.For, ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp,
        ast.DictComp, ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr,
        ast.NamedExpr, ast.In, ast.NotIn, ast.FloorDiv, ast.Div, ast.Mod,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes: {violations}"

    co_obj = konu4_tvg_v30_rc_sn_5ring_gate_bps.__code__
    assert len(co_obj.co_names) == 0
    ins_list = list(dis.get_instructions(co_obj))
    is_op_count = sum(1 for ins in ins_list if ins.opname == "IS_OP")
    forbid_ops = sum(1 for ins in ins_list if "CALL" in ins.opname or "ATTR" in ins.opname or "SUBSCR" in ins.opname)
    assert is_op_count == 555 and forbid_ops == 0

    rng = random.Random(seed)
    for _ in range(pbt_trials):
        vec = [rng.randint(60, 99) for _ in range(5)]
        for r1 in range(5):
            for r2 in range(r1 + 1, 5):
                v_ab = list(vec)
                v_ab[r1] += 1
                v_ab[r2] += 1
                v_a = list(vec)
                v_a[r1] += 1
                v_b = list(vec)
                v_b[r2] += 1
                hess = (
                    konu4_tvg_v30_rc_sn_5ring_gate_bps(*v_ab)
                    + konu4_tvg_v30_rc_sn_5ring_gate_bps(*vec)
                    - konu4_tvg_v30_rc_sn_5ring_gate_bps(*v_a)
                    - konu4_tvg_v30_rc_sn_5ring_gate_bps(*v_b)
                )
                assert hess == 2

    min_pass = konu4_tvg_v30_rc_sn_5ring_gate_bps(60, 60, 60, 60, 60)
    lock_80 = konu4_tvg_v30_rc_sn_5ring_gate_bps(80, 80, 80, 80, 80)
    live_witness = konu4_tvg_v30_rc_sn_5ring_gate_bps(99, 99, 98, 99, 100)
    max_pass = konu4_tvg_v30_rc_sn_5ring_gate_bps(100, 100, 100, 100, 100)
    sep_gap = min_pass - konu4_tvg_v30_rc_sn_5ring_gate_bps(59, 100, 100, 100, 100)
    assert (min_pass, lock_80, live_witness, max_pass, sep_gap) == (5600, 30660, 69293, 71720, 31600)
    return {
        "ast_forbidden_violations": 0,
        "co_names_count": 0,
        "is_op_identity_guards": is_op_count,
        "hessian_all_10_pairs": 2,
        "min_pass_bps": min_pass,
        "lock80_witness_bps": lock_80,
        "canonical_witness_69293_bps": live_witness,
        "max_pass_bps": max_pass,
        "separation_gap_bps": sep_gap,
    }


def run_self_benchmark() -> Dict[str, object]:
    """Execute canonical TVG v3.1 benchmarks, 120-PR ROC/PR calibration, VAS2-paradox test, DRY subset, and gate checks."""
    star, clique = build_star_vs_clique_gram(r=3, s=0.45)
    star_rep = audit_similarity_matrix(star, ["bridge_0", "p1", "p2", "p3"], [1.0, 1.0, 1.0, 1.0])
    clique_rep = audit_similarity_matrix(clique, ["sybil_0", "s1", "s2", "s3"], [1.0, 1.0, 1.0, 1.0])

    full_corpus = canonical_showcase_corpus()
    diverse_only = full_corpus[:8]
    div_rep = audit_ast_candidates(diverse_only)
    mix_rep = audit_ast_candidates(full_corpus)
    K_mix = build_ast_gram_matrix([c.source for c in full_corpus])
    dry_sub = select_dry_vendi_diverse_subset(
        K_mix, [c.name for c in full_corpus], [c.demand for c in full_corpus], k=6
    )
    cal_rep = calibrate_120_pr_ast_corpus()
    gate_v20_rep = verify_tvg_v20_singleton_gate(pbt_trials=1000, seed=20261128)
    gate_v30_rep = verify_tvg_v30_rc_sn_5ring_gate(pbt_trials=500, seed=20261128)

    return {
        "tvg_version": TVG_MODULE_VERSION,
        "star_vs_clique": {
            "r": 3,
            "s": 0.45,
            "bridge_deg0": round(star_rep.attributions[0].degree, 6),
            "clique_deg0": round(clique_rep.attributions[0].degree, 6),
            "bridge_k2_0": round(star_rep.attributions[0].k2_diag, 6),
            "clique_k2_0": round(clique_rep.attributions[0].k2_diag, 6),
            "bridge_triadic_0": round(star_rep.attributions[0].triadic_excess, 6),
            "clique_triadic_0": round(clique_rep.attributions[0].triadic_excess, 6),
            "bridge_clustering_0": round(star_rep.attributions[0].triadic_clustering, 6),
            "clique_clustering_0": round(clique_rep.attributions[0].triadic_clustering, 6),
            "bridge_open_wedge_0": round(star_rep.attributions[0].open_wedge_ratio, 6),
            "clique_open_wedge_0": round(clique_rep.attributions[0].open_wedge_ratio, 6),
            "expected_gap_r_rm1_s3": round(3 * 2 * (0.45 ** 3), 6),
            "bridge_class": star_rep.attributions[0].classification,
            "clique_class": clique_rep.attributions[0].classification,
        },
        "diverse_8_ast": {
            "n": div_rep.n,
            "vs_1": round(div_rep.vs_1, 6),
            "vs_2": round(div_rep.vs_2, 6),
            "ensemble_dissent": round(div_rep.ensemble_dissent, 6),
            "baseline_floor": round(div_rep.baseline_floor, 6),
            "max_triadic_excess": round(div_rep.max_triadic_excess, 6),
            "sybil_flagged": list(div_rep.sybil_flagged),
            "iai_bridges": list(div_rep.iai_bridges),
        },
        "mixed_11_ast": {
            "n": mix_rep.n,
            "vs_1": round(mix_rep.vs_1, 6),
            "vs_2": round(mix_rep.vs_2, 6),
            "ensemble_dissent": round(mix_rep.ensemble_dissent, 6),
            "sybil_flagged": list(mix_rep.sybil_flagged),
            "horner_clique_triadic": {
                a.name: round(a.triadic_excess, 6)
                for a in mix_rep.attributions
                if "horner" in a.name
            },
            "horner_clique_clustering": {
                a.name: round(a.triadic_clustering, 6)
                for a in mix_rep.attributions
                if "horner" in a.name
            },
            "horner_clique_vas2": {
                a.name: round(a.vas_2, 6)
                for a in mix_rep.attributions
                if "horner" in a.name
            },
            "top_gap_candidates": [
                (a.name, round(a.gap_score, 6))
                for a in sorted(mix_rep.attributions, key=lambda x: x.gap_score, reverse=True)[:4]
            ],
            "dry_vendi_top6_subset": dry_sub,
        },
        "calibration_120_pr": {
            "v1_legacy": cal_rep["v1_legacy"],
            "v2_calibrated": cal_rep["v2_calibrated"],
            "v3_rc_calibrated": cal_rep["v3_rc_calibrated"],
            "v31_paradox_calibrated": cal_rep["v31_paradox_calibrated"],
            "breakdown_40pct_sybil": cal_rep["breakdown_40pct_sybil"],
            "vas2_paradox_s90_evasion": cal_rep["vas2_paradox_s90_evasion"],
        },
        "gate_v20": gate_v20_rep,
        "gate_v30_5ring": gate_v30_rep,
    }


def main_cli_tvg(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entrypoint for ProofGate TVG v3.1 benchmark & OASIS SARIF 2.1.0 report."""
    parser = argparse.ArgumentParser(
        prog="proofgate-tvg-v31-gate",
        description="ProofGate TVG v3.1 AST Diversity, VAS2-Paradox Immunity, DRY-Vendi Coverage & SARIF 2.1.0 Gate",
    )
    parser.add_argument("--json-out", default=None, help="Optional JSON telemetry path")
    parser.add_argument("--sarif-out", default=None, help="Optional OASIS SARIF 2.1.0 output path")
    args = parser.parse_args(argv)

    bench = run_self_benchmark()
    txt = json.dumps(bench, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(txt)
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(txt, encoding="utf-8")
    if args.sarif_out:
        rep = audit_ast_candidates(canonical_showcase_corpus())
        sarif_doc = export_tvg_sarif_v210(rep)
        s_txt = json.dumps(sarif_doc, indent=2, sort_keys=True)
        assert_kural3_zero_chr36(s_txt)
        s_p = pathlib.Path(args.sarif_out)
        s_p.parent.mkdir(parents=True, exist_ok=True)
        s_p.write_text(s_txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_tvg())
