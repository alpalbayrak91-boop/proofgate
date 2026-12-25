# SPDX-License-Identifier: MIT
"""ProofGate G82: SPECTRUM Looped Self-Distillation AST-Richness Retention
+ Gacha Instruction-Following Mode-Diversity (VS_2 / VAS_2) AST Gate.

Grounded in:
- SPECTRUM: Proximal Spectral Modulation for Looped Self-Distillation
  (Long et al., 2026-10-05, https://arxiv.org/abs/2610.07237v1)
- Gacha Decoding: Eliciting Diverse Generations Through Instruction Following
  (Geng et al., 2026-10-01, https://arxiv.org/abs/2610.01382v1)
- Vendi Anomaly Scores for Efficient and Accurate Anomaly Detection
  (Pasarkar & Dieng, 2026-11-09, https://arxiv.org/abs/2611.12871v1)

Zero external dependencies (Python 3.11+ stdlib only). Zero ASCII-36 bytes.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import hashlib
import json
import math
import random
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple


SCHEMA_VERSION = "proofgate.g82.v1.1.0"
DEFAULT_RETENTION_FLOOR_BPS = 7500   # 75.00% (separates SPECTRUM 89.9% vs Vanilla SD 66.4%)
DEFAULT_VENDI_FLOOR = 2.50           # KONU-4 minimum verification gate
DEFAULT_VENDI_TARGET = 3.00          # KONU-4 target Vendi score
DEFAULT_PSD_TOL = 1e-9

GACHA_MODE_CATALOG: Tuple[str, ...] = (
    "iterative_loop",
    "recursive_call",
    "comprehension",
    "functional_hof",
    "generator_yield",
    "branch_match",
    "bitwise_arith",
    "dict_table_lookup",
)

# Ubiquitous boilerplate AST context nodes excluded from structural similarity kernel
# to prevent anisotropic cone collapse while keeping canonical_hash 100% full-AST.
_BOILERPLATE_AST_NODES = frozenset({
    "Module", "FunctionDef", "arguments", "arg", "Load", "Store", "Del",
    "Name", "Constant", "Return", "Expr",
})


def _is_docstring_stmt(stmt: ast.stmt) -> bool:
    return (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Constant)
        and isinstance(stmt.value.value, str)
    )


def _is_dead_constant_stmt(stmt: ast.stmt) -> bool:
    if isinstance(stmt, ast.Pass):
        return True
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
        return True
    return False


def _collect_loaded_names(nodes: Sequence[ast.AST]) -> set[str]:
    """Collect all identifier names read/loaded (or augmented-assigned) within a scope."""
    loaded: set[str] = set()
    for root in nodes:
        for node in ast.walk(root):
            if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Load, ast.Del)):
                loaded.add(node.id)
            elif isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name):
                loaded.add(node.target.id)
    return loaded


def _is_dead_annassign_stmt(stmt: ast.stmt, loaded_names: set[str]) -> bool:
    """Detect dead AnnAssign padding: bare annotations (`x: int`) or
    unused dead-literal annotated assignments (`_pad: int = 1`)."""
    if not isinstance(stmt, ast.AnnAssign):
        return False
    if stmt.value is None:
        return True
    if (
        isinstance(stmt.target, ast.Name)
        and isinstance(stmt.value, ast.Constant)
        and stmt.target.id not in loaded_names
    ):
        return True
    return False


class _AlphaNormalizer(ast.NodeTransformer):
    """Alpha-renames identifiers and strips dead-code / docstring / try-finally /
    AnnAssign literal padding so Sybil clones cannot inflate AST richness or Vendi diversity."""

    BUILTIN_KEEP = frozenset({
        "range", "len", "sum", "min", "max", "abs", "int", "float", "str",
        "list", "dict", "set", "tuple", "bool", "enumerate", "zip", "map",
        "filter", "sorted", "reversed", "any", "all", "next", "iter",
        "isinstance", "ValueError", "TypeError", "KeyError", "IndexError",
    })

    def __init__(self) -> None:
        self._map: Dict[str, str] = {}
        self._counter = 0
        self._loaded_stack: List[set[str]] = []

    def _current_loaded(self) -> set[str]:
        return self._loaded_stack[-1] if self._loaded_stack else set()

    def _canon(self, name: str) -> str:
        if name in self.BUILTIN_KEEP:
            return name
        if name not in self._map:
            self._map[name] = f"v{self._counter}"
            self._counter += 1
        return self._map[name]

    def _clean_body(self, body: List[ast.stmt]) -> List[ast.stmt]:
        loaded_names = self._current_loaded()
        cleaned: List[ast.stmt] = []
        for idx, stmt in enumerate(body):
            if idx == 0 and _is_docstring_stmt(stmt):
                continue
            if _is_dead_constant_stmt(stmt):
                continue
            if _is_dead_annassign_stmt(stmt, loaded_names):
                continue
            if isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Constant):
                if not bool(stmt.test.value):
                    cleaned.extend(self._clean_body(stmt.orelse))
                    continue
                cleaned.extend(self._clean_body(stmt.body))
                continue
            if isinstance(stmt, ast.Try):
                cleaned_try_body = self._clean_body(stmt.body)
                cleaned_orelse = self._clean_body(stmt.orelse)
                cleaned_final = self._clean_body(stmt.finalbody)
                if not stmt.handlers and not cleaned_orelse:
                    if not cleaned_final:
                        cleaned.extend(cleaned_try_body)
                        continue
                    if not cleaned_try_body:
                        cleaned.extend(cleaned_final)
                        continue
                if not cleaned_try_body:
                    # Empty/dead try body cannot raise; handlers are unreachable.
                    cleaned.extend(cleaned_orelse)
                    cleaned.extend(cleaned_final)
                    continue
                new_handlers: List[ast.ExceptHandler] = []
                for handler in stmt.handlers:
                    if handler.type is not None:
                        handler.type = self.visit(handler.type)
                    if handler.name:
                        handler.name = self._canon(handler.name)
                    handler.body = self._clean_body(handler.body)
                    new_handlers.append(handler)
                stmt.body = cleaned_try_body
                stmt.handlers = new_handlers
                stmt.orelse = cleaned_orelse
                stmt.finalbody = cleaned_final
                cleaned.append(stmt)
                continue
            visited = self.visit(stmt)
            if visited is not None:
                cleaned.append(visited)
        return cleaned

    def visit_Module(self, node: ast.Module) -> ast.Module:
        self._loaded_stack.append(_collect_loaded_names(node.body))
        try:
            node.body = self._clean_body(node.body)
        finally:
            self._loaded_stack.pop()
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.FunctionDef:
        node.name = self._canon(node.name)
        for arg in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
            arg.arg = self._canon(arg.arg)
            arg.annotation = None
        if node.args.vararg:
            node.args.vararg.arg = self._canon(node.args.vararg.arg)
            node.args.vararg.annotation = None
        if node.args.kwarg:
            node.args.kwarg.arg = self._canon(node.args.kwarg.arg)
            node.args.kwarg.annotation = None
        node.returns = None
        self._loaded_stack.append(_collect_loaded_names(node.body))
        try:
            node.body = self._clean_body(node.body)
        finally:
            self._loaded_stack.pop()
        return node

    def visit_AnnAssign(self, node: ast.AnnAssign) -> Optional[ast.AST]:
        if node.value is None:
            return None
        # Normalize live annotated assignment (`tot: int = 0`) to plain `ast.Assign` (`tot = 0`)
        # so type-annotation padding cannot evade Sybil clone detection.
        target = self.visit(node.target)
        value = self.visit(node.value)
        return ast.Assign(targets=[target], value=value)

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

    def visit_Match(self, node: ast.Match) -> ast.Match:
        node.subject = self.visit(node.subject)
        for case in node.cases:
            if case.guard is not None:
                case.guard = self.visit(case.guard)
            case.body = self._clean_body(case.body)
        return node


@dataclass(frozen=True)
class AstFingerprint:
    canonical_hash: str
    feature_counts: Dict[str, int]
    detected_modes: Tuple[str, ...]
    is_stub_or_empty: bool
    parse_error: Optional[str] = None


def extract_ast_fingerprint(source: str) -> AstFingerprint:
    """Parse Python code, alpha-normalize, strip dead code, and extract
    anti-cone-collapse structural AST edges + algorithmic mode tags."""
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return AstFingerprint(
            canonical_hash=hashlib.sha256(b"SYNTAX_ERROR").hexdigest()[:16],
            feature_counts={},
            detected_modes=(),
            is_stub_or_empty=True,
            parse_error=f"SyntaxError: {exc.msg}",
        )

    norm = _AlphaNormalizer().visit(tree)
    ast.fix_missing_locations(norm)
    dump_str = ast.dump(norm, include_attributes=False)
    canon_hash = hashlib.sha256(dump_str.encode("utf-8")).hexdigest()[:16]

    counts: Counter[str] = Counter()
    all_non_trivial = 0
    func_names: set[str] = set()
    called_names: set[str] = set()
    modes: set[str] = set()

    def _walk(node: ast.AST, parent_tag: str) -> None:
        nonlocal all_non_trivial
        tag = type(node).__name__
        if tag not in {"Module", "FunctionDef", "arguments", "arg", "Load", "Store", "Del"}:
            all_non_trivial += 1
        if tag not in _BOILERPLATE_AST_NODES:
            counts[f"N:{tag}"] += 1
            if parent_tag and parent_tag not in _BOILERPLATE_AST_NODES:
                counts[f"E:{parent_tag}->{tag}"] += 1

        if isinstance(node, ast.FunctionDef):
            func_names.add(node.name)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                called_names.add(node.func.id)
                if node.func.id in {"map", "filter", "reduce", "sorted"}:
                    modes.add("functional_hof")
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in {"reduce", "accumulate"}:
                    modes.add("functional_hof")
        elif isinstance(node, (ast.For, ast.While)):
            modes.add("iterative_loop")
        elif isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            modes.add("comprehension")
        elif isinstance(node, (ast.Yield, ast.YieldFrom)):
            modes.add("generator_yield")
        elif isinstance(node, ast.Match):
            modes.add("branch_match")
        elif isinstance(node, ast.BinOp) and isinstance(
            node.op, (ast.BitAnd, ast.BitOr, ast.BitXor, ast.LShift, ast.RShift)
        ):
            modes.add("bitwise_arith")
        elif isinstance(node, ast.Dict):
            modes.add("dict_table_lookup")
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

    is_stub = all_non_trivial <= 2

    return AstFingerprint(
        canonical_hash=canon_hash,
        feature_counts=dict(counts),
        detected_modes=tuple(sorted(modes)),
        is_stub_or_empty=is_stub,
    )


def _cosine_similarity(fp_a: AstFingerprint, fp_b: AstFingerprint) -> float:
    """Zero-vector-safe cosine similarity over structural AST feature multisets.
    Stubs/empty code collide with stubs (sim=1.0) to block zero-vector Vendi inflation."""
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


def verify_gram_psd(
    gram: Sequence[Sequence[float]],
    tol: float = DEFAULT_PSD_TOL,
) -> Tuple[bool, float]:
    """Verify that a symmetric Gram matrix is Positive Semidefinite (PSD) within `tol`
    using complete-pivoted Cholesky decomposition (pure Python stdlib, zero external deps).
    Returns (is_psd, min_pivot)."""
    n = len(gram)
    if n == 0:
        return True, 0.0
    for i in range(n):
        if len(gram[i]) != n:
            return False, float("-inf")
        for j in range(i, n):
            val_ij = float(gram[i][j])
            val_ji = float(gram[j][i])
            if not (math.isfinite(val_ij) and math.isfinite(val_ji)):
                return False, float("-inf")
            if abs(val_ij - val_ji) > tol:
                return False, -abs(val_ij - val_ji)

    a = [[float(gram[i][j]) for j in range(n)] for i in range(n)]
    min_pivot = float("inf")
    for k in range(n):
        piv = k
        max_diag = a[k][k]
        min_diag = a[k][k]
        for i in range(k + 1, n):
            d = a[i][i]
            if d > max_diag:
                max_diag = d
                piv = i
            if d < min_diag:
                min_diag = d
        if min_diag < min_pivot:
            min_pivot = min_diag
        if min_diag < -tol:
            return False, min_diag
        if max_diag <= tol:
            # Remaining Schur complement must be near-zero for PSD.
            max_off = 0.0
            for i in range(k, n):
                for j in range(i + 1, n):
                    off = abs(a[i][j])
                    if off > max_off:
                        max_off = off
            if max_off > tol:
                return False, -max_off
            break
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            for r in range(n):
                a[r][k], a[r][piv] = a[r][piv], a[r][k]
        pivot_val = a[k][k]
        inv_pivot = 1.0 / pivot_val
        for i in range(k + 1, n):
            aik = a[i][k]
            if aik == 0.0:
                continue
            factor = aik * inv_pivot
            for j in range(i, n):
                updated = a[i][j] - factor * a[j][k]
                a[i][j] = updated
                a[j][i] = updated
    if not math.isfinite(min_pivot):
        min_pivot = 0.0
    return True, min_pivot


def build_similarity_gram(
    fingerprints: Sequence[AstFingerprint],
    *,
    check_psd: bool = False,
    psd_tol: float = DEFAULT_PSD_TOL,
) -> List[List[float]]:
    """Build symmetric cosine-similarity Gram matrix; optionally enforce PSD invariant."""
    n = len(fingerprints)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            sim = _cosine_similarity(fingerprints[i], fingerprints[j])
            gram[i][j] = sim
            gram[j][i] = sim
    if check_psd:
        is_psd, min_piv = verify_gram_psd(gram, tol=psd_tol)
        if not is_psd:
            raise ValueError(f"Similarity Gram matrix failed PSD check (min_pivot={min_piv:.3e}).")
    return gram


def vendi_score_ord2(gram: Sequence[Sequence[float]]) -> float:
    """Scale-invariant Order-2 Vendi Score: VS_2(K) = (tr(K))^2 / ||K||_F^2.
    For n=0 returns 0.0. Strictly invariant under K -> c*K for any c > 0."""
    n = len(gram)
    if n == 0:
        return 0.0
    trace = sum(gram[i][i] for i in range(n))
    frob_sq = sum(gram[i][j] * gram[i][j] for i in range(n) for j in range(n))
    if frob_sq <= 0.0 or trace <= 0.0:
        return 0.0
    return (trace * trace) / frob_sq


def vendi_score_ord2_exact(gram_int: Sequence[Sequence[int]]) -> Fraction:
    """Exact rational Order-2 Vendi Score for formal/PBT verification."""
    n = len(gram_int)
    if n == 0:
        return Fraction(0, 1)
    trace = sum(gram_int[i][i] for i in range(n))
    frob_sq = sum(gram_int[i][j] * gram_int[i][j] for i in range(n) for j in range(n))
    if frob_sq <= 0 or trace <= 0:
        return Fraction(0, 1)
    return Fraction(trace * trace, frob_sq)


def true_loo_vas2(gram: Sequence[Sequence[float]]) -> List[float]:
    """True Leave-One-Out Order-2 Vendi Anomaly Score (Pasarkar & Dieng 2026):
    VAS_2(i) = VS_2(K) - VS_2(K_{-i}).
    Optimized via algebraic O(1)-per-sample (O(N) LOO pass, zero submatrix allocation):
      tr(K_{-i}) = tr(K) - K_{ii},
      ||K_{-i}||_F^2 = ||K||_F^2 - row_sq[i] - col_sq[i] + K_{ii}^2.
    Positive values indicate structurally novel modes; <=0 indicates redundant clones."""
    n = len(gram)
    if n == 0:
        return []
    if n == 1:
        return [1.0]

    total_trace = 0.0
    row_sq = [0.0] * n
    col_sq = [0.0] * n
    for i in range(n):
        row_i = gram[i]
        total_trace += row_i[i]
        r_sum = 0.0
        for j in range(n):
            sq = row_i[j] * row_i[j]
            r_sum += sq
            col_sq[j] += sq
        row_sq[i] = r_sum

    total_frob_sq = sum(row_sq)
    full_vs2 = (total_trace * total_trace) / total_frob_sq if (total_frob_sq > 0.0 and total_trace > 0.0) else 0.0

    scores: List[float] = []
    for i in range(n):
        d = gram[i][i]
        sub_trace = total_trace - d
        sub_frob_sq = total_frob_sq - row_sq[i] - col_sq[i] + (d * d)
        if sub_frob_sq <= 0.0 or sub_trace <= 0.0:
            sub_vs2 = 0.0
        else:
            sub_vs2 = (sub_trace * sub_trace) / sub_frob_sq
        scores.append(full_vs2 - sub_vs2)
    return scores


def gacha_mode_schedule(seed: int, count: int) -> List[str]:
    """Deterministic external-RNG mode schedule inspired by Gacha Decoding
    (arXiv:2610.01382v1, 'planning with dice')."""
    rng = random.Random(seed)
    catalog = list(GACHA_MODE_CATALOG)
    schedule: List[str] = []
    while len(schedule) < count:
        batch = catalog[:]
        rng.shuffle(batch)
        schedule.extend(batch)
    return schedule[:count]


@dataclass
class CandidateSample:
    sample_id: str
    source: str
    passed_tests: bool = True
    requested_mode: Optional[str] = None


@dataclass
class G82Finding:
    rule_id: str
    level: str
    message: str
    sample_id: str = "pool"
    metrics: Dict[str, Any] = field(default_factory=dict)


@dataclass
class G82AuditReport:
    verdict: str
    round0_correct_count: int
    roundt_correct_count: int
    round0_unique_asts: int
    roundt_unique_asts: int
    ast_richness_retention_bps: int
    round0_vs2: float
    roundt_vs2: float
    vendi_retention_ratio: float
    sybil_clone_count: int
    covered_modes: List[str]
    vas2_by_sample: Dict[str, float]
    findings: List[G82Finding]
    gram_is_psd: bool = True
    gram_min_pivot: float = 0.0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "verdict": self.verdict,
            "round0_correct_count": self.round0_correct_count,
            "roundt_correct_count": self.roundt_correct_count,
            "round0_unique_asts": self.round0_unique_asts,
            "roundt_unique_asts": self.roundt_unique_asts,
            "ast_richness_retention_bps": self.ast_richness_retention_bps,
            "round0_vs2": round(self.round0_vs2, 6),
            "roundt_vs2": round(self.roundt_vs2, 6),
            "vendi_retention_ratio": round(self.vendi_retention_ratio, 6),
            "sybil_clone_count": self.sybil_clone_count,
            "covered_modes": self.covered_modes,
            "vas2_by_sample": {k: round(v, 6) for k, v in self.vas2_by_sample.items()},
            "gram_is_psd": self.gram_is_psd,
            "gram_min_pivot": round(self.gram_min_pivot, 9),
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


def audit_spectrum_gacha_pool(
    round0_samples: Sequence[CandidateSample],
    roundt_samples: Sequence[CandidateSample],
    retention_floor_bps: int = DEFAULT_RETENTION_FLOOR_BPS,
    vendi_floor: float = DEFAULT_VENDI_FLOOR,
    max_sybil_ratio: float = 0.25,
) -> G82AuditReport:
    """Audit a Round-t code pool against Round-0 baseline for:
    1) SPECTRUM AST-richness retention collapse (pass-rate up, AST breadth down),
    2) Gacha mode diversity & Sybil alpha-renamed / try-finally / AnnAssign clone inflation,
    3) PSD-verified similarity Gram, scale-invariant VS_2 floor & O(N) LOO VAS_2 separation."""
    r0_ok = [s for s in round0_samples if s.passed_tests]
    rt_ok = [s for s in roundt_samples if s.passed_tests]

    r0_fps = [extract_ast_fingerprint(s.source) for s in r0_ok]
    rt_fps = [extract_ast_fingerprint(s.source) for s in rt_ok]

    r0_unique = len({fp.canonical_hash for fp in r0_fps if not fp.is_stub_or_empty})
    rt_unique = len({fp.canonical_hash for fp in rt_fps if not fp.is_stub_or_empty})

    r0_gram = build_similarity_gram(r0_fps)
    rt_gram = build_similarity_gram(rt_fps)

    r0_psd, r0_min_piv = verify_gram_psd(r0_gram)
    rt_psd, rt_min_piv = verify_gram_psd(rt_gram)
    gram_is_psd = r0_psd and rt_psd
    gram_min_pivot = min(r0_min_piv, rt_min_piv)

    r0_vs2 = vendi_score_ord2(r0_gram)
    rt_vs2 = vendi_score_ord2(rt_gram)
    rt_vas2 = true_loo_vas2(rt_gram)

    retention_bps = (10000 * rt_unique) // r0_unique if r0_unique > 0 else 0
    vendi_ratio = (rt_vs2 / r0_vs2) if r0_vs2 > 0.0 else 0.0

    sybil_count = max(0, len(rt_ok) - rt_unique)
    sybil_ratio = (sybil_count / len(rt_ok)) if rt_ok else 1.0

    covered_modes = sorted({m for fp in rt_fps for m in fp.detected_modes})
    vas2_map = {s.sample_id: rt_vas2[i] for i, s in enumerate(rt_ok)}

    findings: List[G82Finding] = []

    if not gram_is_psd:
        findings.append(
            G82Finding(
                rule_id="PG-G82-NON-PSD-GRAM",
                level="error",
                message=(
                    f"Similarity Gram matrix failed PSD check (min_pivot={gram_min_pivot:.3e})."
                ),
                metrics={"r0_psd": r0_psd, "rt_psd": rt_psd, "min_pivot": round(gram_min_pivot, 9)},
            )
        )

    if r0_unique > 0 and retention_bps < retention_floor_bps:
        findings.append(
            G82Finding(
                rule_id="PG-G82-SPECTRUM-COLLAPSE",
                level="error",
                message=(
                    f"Correct-solution AST richness collapsed to {retention_bps / 100.0:.2f}% "
                    f"({rt_unique}/{r0_unique}), below floor {retention_floor_bps / 100.0:.2f}%."
                ),
                metrics={
                    "retention_bps": retention_bps,
                    "retention_floor_bps": retention_floor_bps,
                    "round0_unique_asts": r0_unique,
                    "roundt_unique_asts": rt_unique,
                },
            )
        )

    if rt_vs2 < vendi_floor:
        findings.append(
            G82Finding(
                rule_id="PG-G82-LOW-VENDI",
                level="error",
                message=f"Order-2 Vendi score VS_2={rt_vs2:.4f} is below gate floor {vendi_floor:.2f}.",
                metrics={"roundt_vs2": round(rt_vs2, 6), "vendi_floor": vendi_floor},
            )
        )

    if sybil_count > 0 and sybil_ratio > max_sybil_ratio:
        findings.append(
            G82Finding(
                rule_id="PG-G82-SYBIL-CLONE",
                level="error",
                message=(
                    f"Detected {sybil_count}/{len(rt_ok)} alpha-renamed or dead-code Sybil clones "
                    f"(ratio={sybil_ratio:.2f} > {max_sybil_ratio:.2f})."
                ),
                metrics={"sybil_clone_count": sybil_count, "sybil_ratio": round(sybil_ratio, 4)},
            )
        )

    seen_hashes: Dict[str, str] = {}
    for sample, fp in zip(rt_ok, rt_fps):
        if fp.is_stub_or_empty:
            findings.append(
                G82Finding(
                    rule_id="PG-G82-STUB-EMPTY",
                    level="error",
                    sample_id=sample.sample_id,
                    message=f"Sample {sample.sample_id} is empty, stub, or failed AST parsing.",
                    metrics={"parse_error": fp.parse_error},
                )
            )
        elif fp.canonical_hash in seen_hashes:
            findings.append(
                G82Finding(
                    rule_id="PG-G82-CLONE-PAIR",
                    level="warning",
                    sample_id=sample.sample_id,
                    message=(
                        f"Sample {sample.sample_id} is an alpha-normalized AST clone of "
                        f"{seen_hashes[fp.canonical_hash]} (hash={fp.canonical_hash})."
                    ),
                    metrics={"duplicate_of": seen_hashes[fp.canonical_hash], "hash": fp.canonical_hash},
                )
            )
        else:
            seen_hashes[fp.canonical_hash] = sample.sample_id

    has_error = any(f.level == "error" for f in findings)
    verdict = "REJECT" if has_error else "PASS"

    return G82AuditReport(
        verdict=verdict,
        round0_correct_count=len(r0_ok),
        roundt_correct_count=len(rt_ok),
        round0_unique_asts=r0_unique,
        roundt_unique_asts=rt_unique,
        ast_richness_retention_bps=retention_bps,
        round0_vs2=r0_vs2,
        roundt_vs2=rt_vs2,
        vendi_retention_ratio=vendi_ratio,
        sybil_clone_count=sybil_count,
        covered_modes=covered_modes,
        vas2_by_sample=vas2_map,
        findings=findings,
        gram_is_psd=gram_is_psd,
        gram_min_pivot=gram_min_pivot,
    )


def build_sarif_v210(report: G82AuditReport, artifact_uri: str = "pool://g82") -> Dict[str, Any]:
    """Build SARIF v2.1.0 report for ProofGate CI integration."""
    rule_defs = {
        "PG-G82-SPECTRUM-COLLAPSE": "Correct-solution AST richness collapsed below SPECTRUM retention floor.",
        "PG-G82-LOW-VENDI": "Order-2 Vendi diversity score fell below KONU-4 threshold.",
        "PG-G82-SYBIL-CLONE": "Alpha-renamed or dead-code-padded Sybil clones inflated pool size.",
        "PG-G82-STUB-EMPTY": "Empty/stub or unparseable candidate sample detected.",
        "PG-G82-CLONE-PAIR": "Candidate sample duplicates an earlier canonical AST hash.",
        "PG-G82-NON-PSD-GRAM": "Similarity Gram matrix failed positive-semidefiniteness verification.",
    }
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G82-SpectrumGachaVendi",
                        "version": "1.1.0",
                        "rules": [
                            {"id": rid, "shortDescription": {"text": desc}}
                            for rid, desc in rule_defs.items()
                        ],
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": [
                    {
                        "ruleId": f.rule_id,
                        "level": f.level,
                        "message": {"text": f.message},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(f"{artifact_uri}/{f.sample_id}")}
                                }
                            }
                        ],
                        "properties": f.metrics,
                    }
                    for f in report.findings
                ],
                "properties": {
                    "verdict": report.verdict,
                    "roundt_vs2": round(report.roundt_vs2, 6),
                    "ast_richness_retention_bps": report.ast_richness_retention_bps,
                    "gram_is_psd": report.gram_is_psd,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                },
            }
        ],
    }


def _canonical_diverse_pool() -> List[CandidateSample]:
    """Six genuinely distinct algorithmic modes solving sum-of-even-squares(n)."""
    return [
        CandidateSample(
            "m_iter",
            "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
            True,
            "iterative_loop",
        ),
        CandidateSample(
            "m_rec",
            "def f(xs):\n  if not xs:\n    return 0\n  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n",
            True,
            "recursive_call",
        ),
        CandidateSample(
            "m_comp",
            "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
            True,
            "comprehension",
        ),
        CandidateSample(
            "m_hof",
            "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
            True,
            "functional_hof",
        ),
        CandidateSample(
            "m_gen",
            "def f(xs):\n  def g(seq):\n    for x in seq:\n      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n",
            True,
            "generator_yield",
        ),
        CandidateSample(
            "m_match",
            "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n    v = xs[i]\n    match v & 1:\n      case 0:\n        acc = acc + (v ** 2)\n      case _:\n        acc = acc + 0\n    i += 1\n  return acc\n",
            True,
            "branch_match",
        ),
    ]


def run_g82_benchmark() -> Dict[str, Any]:
    """Run self-contained 3-arm benchmark:
    Arm A: SPECTRUM + Gacha diverse retention (6/6 modes retained),
    Arm B: Vanilla Looped Self-Distillation collapse (pass rate 100%, 2/6 modes retained),
    Arm C: Adversarial Sybil Clone attack (6 alpha-renamed + dead-code clones)."""
    r0 = _canonical_diverse_pool()
    arm_a_report = audit_spectrum_gacha_pool(r0, r0)

    vanilla_collapsed = [
        r0[0],
        CandidateSample(
            "v_clone_1",
            "def g(arr):\n  'doc'\n  s = 0\n  if False:\n    s = 999\n  for v in arr:\n    if v % 2 == 0:\n      s += v * v\n  return s\n",
            True,
        ),
        CandidateSample(
            "v_clone_2",
            "def h(nums):\n  pass\n  acc = 0\n  for k in nums:\n    if k % 2 == 0:\n      acc += k * k\n  return acc\n",
            True,
        ),
        r0[2],
        CandidateSample(
            "v_clone_3",
            "def q(items):\n  return sum([z * z for z in items if z % 2 == 0])\n",
            True,
        ),
        CandidateSample(
            "v_clone_4",
            "def r(vals):\n  pass\n  return sum([u * u for u in vals if u % 2 == 0])\n",
            True,
        ),
    ]
    arm_b_report = audit_spectrum_gacha_pool(r0, vanilla_collapsed)

    sybil_6 = [
        CandidateSample(
            f"sybil_{i}",
            f"def fn_{i}(a_{i}):\n  'noise_{i}'\n  t_{i} = 0\n  if False:\n    t_{i} = {i}\n  for e_{i} in a_{i}:\n    if e_{i} % 2 == 0:\n      t_{i} += e_{i} * e_{i}\n  return t_{i}\n",
            True,
        )
        for i in range(6)
    ]
    arm_c_report = audit_spectrum_gacha_pool(r0, sybil_6)

    return {
        "schema_version": SCHEMA_VERSION,
        "arm_a_spectrum_gacha": arm_a_report.to_dict(),
        "arm_b_vanilla_sd_collapse": arm_b_report.to_dict(),
        "arm_c_sybil_attack": arm_c_report.to_dict(),
    }


if __name__ == "__main__":
    print(json.dumps(run_g82_benchmark(), indent=2))
