# SPDX-License-Identifier: MIT
"""ProofGate G84: CrossCheck I Integer-Only Farkas & Tropical (max,+) Cost Certificate
+ AbCD Confidence-Weighted Equivalence Debate + Leave-One-Out VAS_2 AST Gate.

Grounded in verified November 2026 arXiv literature:
- CrossCheck I: Cost Bounds of Imperative Programs as Constrained Optimization, with a
  Sound Cost Logic and a Verified Certificate Checker (Luca Dall'Olio, 2026-11-23,
  https://arxiv.org/abs/2611.31430v1)
- Alignment by Confident Debate: Preference Learning from Multi-Agent Debate
  (Verma, Wang, Rezaei, Rabinovich, Chen, 2026-11-06, https://arxiv.org/abs/2611.09568v1)
- Vendi Anomaly Scores for Efficient and Accurate Anomaly Detection
  (Pasarkar & Dieng, NeurIPS 2026, 2026-11-09, https://arxiv.org/abs/2611.12871v1)

Zero external dependencies (Python 3.11+ stdlib only). Zero ASCII-36 bytes.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import hashlib
import json
import math
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple


SCHEMA_VERSION = "proofgate.g84.v1.0.0"
DEFAULT_VENDI_FLOOR = 2.50
DEFAULT_VENDI_TARGET = 3.00
DEFAULT_MAX_SYBIL_RATIO = 0.25
DEFAULT_MIN_CONFIDENCE_MARGIN = 0.10

_BOILERPLATE_AST_NODES = frozenset({
    "Module", "FunctionDef", "AsyncFunctionDef", "arguments", "arg",
    "Load", "Store", "Del", "Name", "Constant", "Return", "Expr",
})


def _is_strict_int(val: Any) -> bool:
    """Exact integer type check that rejects bool (CPython int subclass) and float."""
    return type(val) is int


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


class _AlphaNormalizer(ast.NodeTransformer):
    """Alpha-renames identifiers and strips dead-code / docstring padding
    so Sybil clones cannot inflate AST richness, AbCD debate votes, or Vendi diversity."""

    BUILTIN_KEEP = frozenset({
        "range", "len", "sum", "min", "max", "abs", "int", "float", "str",
        "list", "dict", "set", "tuple", "bool", "enumerate", "zip", "map",
        "filter", "sorted", "reversed", "any", "all", "next", "iter",
        "isinstance", "ValueError", "TypeError", "KeyError", "IndexError",
    })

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

    def _clean_body(self, body: List[ast.stmt]) -> List[ast.stmt]:
        cleaned: List[ast.stmt] = []
        for idx, stmt in enumerate(body):
            if idx == 0 and _is_docstring_stmt(stmt):
                continue
            if _is_dead_constant_stmt(stmt):
                continue
            if isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Constant):
                if not bool(stmt.test.value):
                    for sub in self._clean_body(stmt.orelse):
                        cleaned.append(self.visit(sub))
                    continue
                for sub in self._clean_body(stmt.body):
                    cleaned.append(self.visit(sub))
                continue
            if isinstance(stmt, ast.While) and isinstance(stmt.test, ast.Constant):
                if not bool(stmt.test.value):
                    continue
            visited = self.visit(stmt)
            if visited is not None:
                cleaned.append(visited)
        return cleaned

    def visit_Module(self, node: ast.Module) -> ast.Module:
        node.body = self._clean_body(node.body)
        return node

    def _norm_func(self, node: Any) -> Any:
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
        node.body = self._clean_body(node.body)
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.FunctionDef:
        return self._norm_func(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AsyncFunctionDef:
        return self._norm_func(node)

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


@dataclass(frozen=True)
class AstCostFingerprint:
    canonical_hash: str
    feature_counts: Dict[str, int]
    detected_modes: Tuple[str, ...]
    loop_count: int
    branch_count: int
    tropical_min_envelope: int
    is_stub_or_empty: bool
    parse_error: Optional[str] = None


def _tropical_stmt_cost(stmt: ast.stmt) -> int:
    """Compute a structural tropical (max, +) lower-bound cost envelope on an AST node:
    - sequential statements add (+)
    - branching (If / Match) takes max over arms
    - loops contribute at least 1 + body envelope."""
    if isinstance(stmt, ast.If):
        left = sum(_tropical_stmt_cost(s) for s in stmt.body)
        right = sum(_tropical_stmt_cost(s) for s in stmt.orelse)
        return 1 + max(left, right)
    if isinstance(stmt, ast.Match):
        case_costs = [sum(_tropical_stmt_cost(s) for s in c.body) for c in stmt.cases]
        return 1 + (max(case_costs) if case_costs else 0)
    if isinstance(stmt, (ast.For, ast.While)):
        body_cost = sum(_tropical_stmt_cost(s) for s in stmt.body)
        else_cost = sum(_tropical_stmt_cost(s) for s in stmt.orelse)
        return 1 + max(body_cost, else_cost)
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
        return sum(_tropical_stmt_cost(s) for s in stmt.body)
    return 1


def extract_ast_cost_fingerprint(source: str) -> AstCostFingerprint:
    """Parse Python code, alpha-normalize, extract structural AST features, modes,
    and a tropical (max, +) structural cost envelope."""
    try:
        raw_tree = ast.parse(source)
    except SyntaxError as exc:
        return AstCostFingerprint(
            canonical_hash=hashlib.sha256(b"SYNTAX_ERROR").hexdigest()[:16],
            feature_counts={},
            detected_modes=(),
            loop_count=0,
            branch_count=0,
            tropical_min_envelope=0,
            is_stub_or_empty=True,
            parse_error=f"SyntaxError: {exc.msg}",
        )

    norm = _AlphaNormalizer().visit(raw_tree)
    ast.fix_missing_locations(norm)
    dump_str = ast.dump(norm, include_attributes=False)
    canon_hash = hashlib.sha256(dump_str.encode("utf-8")).hexdigest()[:16]

    counts: Counter[str] = Counter()
    all_non_trivial = 0
    func_names: set[str] = set()
    called_names: set[str] = set()
    modes: set[str] = set()
    loop_count = 0
    branch_count = 0

    def _walk(node: ast.AST, parent_tag: str) -> None:
        nonlocal all_non_trivial, loop_count, branch_count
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
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in {"reduce", "accumulate"}:
                    modes.add("functional_hof")
        elif isinstance(node, (ast.For, ast.While)):
            loop_count += 1
            modes.add("iterative_loop")
        elif isinstance(node, (ast.If, ast.Match)):
            branch_count += 1
            if isinstance(node, ast.Match):
                modes.add("branch_match")
        elif isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            modes.add("comprehension")
        elif isinstance(node, (ast.Yield, ast.YieldFrom)):
            modes.add("generator_yield")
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

    tropical_env = sum(_tropical_stmt_cost(s) for s in norm.body)
    is_stub = all_non_trivial <= 2

    return AstCostFingerprint(
        canonical_hash=canon_hash,
        feature_counts=dict(counts),
        detected_modes=tuple(sorted(modes)),
        loop_count=loop_count,
        branch_count=branch_count,
        tropical_min_envelope=tropical_env,
        is_stub_or_empty=is_stub,
    )


# ---------------------------------------------------------------------------
# Component 1: CrossCheck I Integer-Only Farkas & Tropical (max,+) Checker
# (Luca Dall'Olio, arXiv:2611.31430v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FarkasTransition:
    name: str
    phi_before: int
    phi_after: int
    step_cost: int
    farkas_multipliers: Tuple[int, ...]
    guard_slacks: Tuple[int, ...]


@dataclass(frozen=True)
class TropicalBranchSpec:
    branch_id: str
    arm_costs: Tuple[int, ...]
    claimed_envelope: int


@dataclass(frozen=True)
class FarkasCostCertificate:
    cert_id: str
    initial_bound: int
    potential_init: int
    transitions: Tuple[FarkasTransition, ...]
    tropical_branches: Tuple[TropicalBranchSpec, ...] = ()


@dataclass
class FarkasCertVerification:
    cert_id: str
    valid: bool
    tropical_envelope_valid: bool
    total_certified_step_cost: int
    reasons: List[str]
    farkas_valid: bool = True

    def to_dict(self) -> Dict[str, Any]:
        return {
            "cert_id": self.cert_id,
            "valid": self.valid,
            "farkas_valid": self.farkas_valid,
            "tropical_envelope_valid": self.tropical_envelope_valid,
            "total_certified_step_cost": self.total_certified_step_cost,
            "reasons": list(self.reasons),
        }


def verify_farkas_cost_certificate(
    cert: FarkasCostCertificate,
    ast_fp: Optional[AstCostFingerprint] = None,
) -> FarkasCertVerification:
    """CrossCheck I integer-arithmetic-only Farkas + tropical (max,+) certificate checker.
    Strictly rejects bool/float spoofs, negative Farkas multipliers, negative guard
    slacks, non-telescoping potential jumps (G84-CM-D2), violated potential decrease
    inequalities, and tropical max understatements."""
    farkas_reasons: List[str] = []
    tropical_reasons: List[str] = []
    total_step_cost = 0

    if not _is_strict_int(cert.initial_bound) or not _is_strict_int(cert.potential_init):
        farkas_reasons.append("NON_INT_BOUND_OR_POTENTIAL")
        return FarkasCertVerification(cert.cert_id, False, False, 0, farkas_reasons, farkas_valid=False)

    if cert.potential_init < 0:
        farkas_reasons.append("NEGATIVE_INITIAL_POTENTIAL")
    if cert.initial_bound < cert.potential_init:
        farkas_reasons.append("INITIAL_BOUND_BELOW_POTENTIAL")

    cur_phi: Optional[int] = cert.potential_init if cert.potential_init >= 0 else None

    for tr in cert.transitions:
        ints_ok = (
            _is_strict_int(tr.phi_before)
            and _is_strict_int(tr.phi_after)
            and _is_strict_int(tr.step_cost)
            and all(_is_strict_int(m) for m in tr.farkas_multipliers)
            and all(_is_strict_int(s) for s in tr.guard_slacks)
        )
        if not ints_ok:
            farkas_reasons.append(f"NON_INT_TRANSITION:{tr.name}")
            continue
        if len(tr.farkas_multipliers) != len(tr.guard_slacks):
            farkas_reasons.append(f"FARKAS_ARITY_MISMATCH:{tr.name}")
            continue
        if tr.phi_before < 0 or tr.phi_after < 0 or tr.step_cost < 0:
            farkas_reasons.append(f"NEGATIVE_POTENTIAL_OR_COST:{tr.name}")
            continue
        if any(m < 0 for m in tr.farkas_multipliers):
            farkas_reasons.append(f"NEGATIVE_FARKAS_MULTIPLIER:{tr.name}")
            continue
        if any(s < 0 for s in tr.guard_slacks):
            farkas_reasons.append(f"NEGATIVE_GUARD_SLACK:{tr.name}")
            continue
        if cur_phi is not None and tr.phi_before > cur_phi:
            farkas_reasons.append(
                f"FARKAS_NON_TELESCOPING_POTENTIAL:{tr.name}(phi_before={tr.phi_before}>cur_phi={cur_phi})"
            )
            continue

        farkas_slack = sum(
            m * s for m, s in zip(tr.farkas_multipliers, tr.guard_slacks)
        )
        # Soundness inequality: phi_after + step_cost + sum(lambda_k * slack_k) <= phi_before
        if tr.phi_after + tr.step_cost + farkas_slack > tr.phi_before:
            farkas_reasons.append(f"FARKAS_STEP_INEQUALITY_VIOLATED:{tr.name}")
            continue
        cur_phi = tr.phi_after
        total_step_cost += tr.step_cost

    if cert.initial_bound >= 0 and total_step_cost > cert.initial_bound:
        farkas_reasons.append(
            f"TOTAL_STEP_COST_EXCEEDS_INITIAL_BOUND({total_step_cost}>{cert.initial_bound})"
        )

    total_tropical_claimed = 0
    for br in cert.tropical_branches:
        if not _is_strict_int(br.claimed_envelope) or not all(_is_strict_int(c) for c in br.arm_costs):
            tropical_reasons.append(f"NON_INT_TROPICAL_BRANCH:{br.branch_id}")
            continue
        if not br.arm_costs:
            tropical_reasons.append(f"EMPTY_TROPICAL_BRANCH_ARMS:{br.branch_id}")
            continue
        if br.claimed_envelope < 0 or any(c < 0 for c in br.arm_costs):
            tropical_reasons.append(f"NEGATIVE_TROPICAL_BRANCH_COST:{br.branch_id}")
            continue
        required_max = max(br.arm_costs)
        if br.claimed_envelope < required_max:
            tropical_reasons.append(
                f"TROPICAL_MAX_UNDERSTATED:{br.branch_id}(claimed={br.claimed_envelope}<max={required_max})"
            )
        if cert.initial_bound >= 0 and br.claimed_envelope > cert.initial_bound:
            tropical_reasons.append(
                f"TROPICAL_ENVELOPE_EXCEEDS_INITIAL_BOUND:{br.branch_id}(claimed={br.claimed_envelope}>bound={cert.initial_bound})"
            )
        total_tropical_claimed += br.claimed_envelope

    if cert.initial_bound >= 0 and total_tropical_claimed > cert.initial_bound:
        tropical_reasons.append(
            f"TOTAL_TROPICAL_ENVELOPE_EXCEEDS_INITIAL_BOUND({total_tropical_claimed}>{cert.initial_bound})"
        )

    if ast_fp is not None:
        if ast_fp.parse_error is not None:
            farkas_reasons.append(f"AST_PARSE_ERROR:{ast_fp.parse_error}")
            tropical_reasons.append(f"AST_PARSE_ERROR:{ast_fp.parse_error}")
        elif ast_fp.is_stub_or_empty:
            farkas_reasons.append("AST_STUB_OR_EMPTY_REJECTED")
        else:
            if cert.initial_bound < ast_fp.tropical_min_envelope:
                tropical_reasons.append(
                    f"AST_TROPICAL_ENVELOPE_UNDERSTATED(bound={cert.initial_bound}<ast_min={ast_fp.tropical_min_envelope})"
                )
            req_loops = ast_fp.loop_count + (1 if "recursive_call" in ast_fp.detected_modes and ast_fp.loop_count == 0 else 0)
            if req_loops > 0:
                if len(cert.transitions) < req_loops:
                    farkas_reasons.append(
                        f"MISSING_LOOP_FARKAS_TRANSITIONS(have={len(cert.transitions)}<required={req_loops})"
                    )
                elif total_step_cost <= 0:
                    farkas_reasons.append("ZERO_CERTIFIED_LOOP_STEP_COST")

    farkas_ok = len(farkas_reasons) == 0
    tropical_ok = len(tropical_reasons) == 0
    reasons = farkas_reasons + tropical_reasons
    return FarkasCertVerification(
        cert_id=cert.cert_id,
        valid=(farkas_ok and tropical_ok),
        tropical_envelope_valid=tropical_ok,
        total_certified_step_cost=total_step_cost,
        reasons=reasons,
        farkas_valid=farkas_ok,
    )


# ---------------------------------------------------------------------------
# Component 2 & 3: Scale-Invariant VS_2 + Leave-One-Out VAS_2 (Pasarkar & Dieng)
# and AbCD Confidence-Weighted Equivalence Debate (Verma et al.)
# ---------------------------------------------------------------------------

def cosine_similarity_ast(fp_a: AstCostFingerprint, fp_b: AstCostFingerprint) -> float:
    """Zero-vector-safe cosine similarity over structural AST feature multisets."""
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


def build_similarity_gram(fingerprints: Sequence[AstCostFingerprint]) -> List[List[float]]:
    n = len(fingerprints)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            sim = cosine_similarity_ast(fingerprints[i], fingerprints[j])
            gram[i][j] = sim
            gram[j][i] = sim
    return gram


def vendi_score_ord2(gram: Sequence[Sequence[float]]) -> float:
    """Scale-invariant Order-2 Vendi Score: VS_2(K) = (tr(K))^2 / ||K||_F^2."""
    n = len(gram)
    if n == 0:
        return 0.0
    trace = sum(gram[i][i] for i in range(n))
    frob_sq = sum(gram[i][j] * gram[i][j] for i in range(n) for j in range(n))
    if frob_sq <= 0.0 or trace <= 0.0:
        return 0.0
    return (trace * trace) / frob_sq


def vendi_anomaly_scores_loo(gram: Sequence[Sequence[float]]) -> List[float]:
    """Leave-one-out Order-2 Vendi Anomaly Score (Pasarkar & Dieng, arXiv:2611.12871v1):

        VAS_2(i) = VS_2(K) - VS_2(K_{-i})

    Positive VAS_2(i) means item i increases pool diversity; negative or near-zero
    VAS_2(i) identifies redundant Sybil clones. Scale-invariant under K -> c*K."""
    n = len(gram)
    if n == 0:
        return []
    if n == 1:
        return [vendi_score_ord2(gram)]

    full_vs2 = vendi_score_ord2(gram)
    scores: List[float] = []
    for skip in range(n):
        sub = [
            [gram[r][c] for c in range(n) if c != skip]
            for r in range(n)
            if r != skip
        ]
        scores.append(full_vs2 - vendi_score_ord2(sub))
    return scores


def vas2_exact_rational(
    n_full: int,
    frob_sq_full: Fraction,
    frob_sq_loo: Fraction,
) -> Fraction:
    """Exact rational LOO VAS_2 = VS_2(K) - VS_2(K_{-i}) for unit-diagonal Gram matrices."""
    if n_full <= 1 or frob_sq_full <= 0 or frob_sq_loo <= 0:
        return Fraction(0, 1)
    vs_full = Fraction(n_full * n_full, 1) / frob_sq_full
    vs_loo = Fraction((n_full - 1) * (n_full - 1), 1) / frob_sq_loo
    return vs_full - vs_loo


@dataclass
class DebateSubmission:
    submission_id: str
    family_id: str
    answer_key: str
    confidence: float
    source: str
    cost_cert: FarkasCostCertificate


@dataclass
class AbcdDebateResult:
    naive_majority_answer: str
    abcd_winner_answer: str
    naive_counts: Dict[str, int]
    abcd_cluster_scores: Dict[str, float]
    confidence_margin: float
    majority_reversed_by_abcd: bool
    sybil_clones_deduped: int
    homogeneous_collusion_families: List[str]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "naive_majority_answer": self.naive_majority_answer,
            "abcd_winner_answer": self.abcd_winner_answer,
            "naive_counts": dict(self.naive_counts),
            "abcd_cluster_scores": {k: round(v, 6) for k, v in self.abcd_cluster_scores.items()},
            "confidence_margin": round(self.confidence_margin, 6),
            "majority_reversed_by_abcd": self.majority_reversed_by_abcd,
            "sybil_clones_deduped": self.sybil_clones_deduped,
            "homogeneous_collusion_families": list(self.homogeneous_collusion_families),
        }


def evaluate_abcd_debate(
    submissions: Sequence[DebateSubmission],
    fps: Sequence[AstCostFingerprint],
    cert_checks: Sequence[FarkasCertVerification],
) -> AbcdDebateResult:
    """AbCD Confidence-Weighted Equivalence Debate (Verma et al., arXiv:2611.09568v1)
    hardened with AST canonical deduplication and CrossCheck certificate gating.
    Deduplicates alpha-renamed Sybil clones within the same (family_id, canonical_hash)
    so homogeneous committees cannot overwhelm diverse committees via volume."""
    naive_counts: Counter[str] = Counter(s.answer_key for s in submissions)
    naive_winner = naive_counts.most_common(1)[0][0] if naive_counts else ""

    # Order-invariant max-confidence canonical AST representative (closes G84-CM-D3 & G84-V12-D4)
    by_canonical_hash: Dict[str, List[Tuple[int, DebateSubmission, float]]] = {}
    for idx, (sub, fp, chk) in enumerate(zip(submissions, fps, cert_checks)):
        conf = max(0.0, min(1.0, float(sub.confidence)))
        if not chk.valid or fp.is_stub_or_empty:
            continue
        by_canonical_hash.setdefault(fp.canonical_hash, []).append((idx, sub, conf))

    family_dup_counts: Counter[str] = Counter()
    sybil_deduped = 0
    cluster_scores: Dict[str, float] = {}
    for _chash, group in by_canonical_hash.items():
        best_idx, best_sub, best_conf = max(
            group, key=lambda item: (item[2], item[1].answer_key, -item[0])
        )
        cluster_scores[best_sub.answer_key] = cluster_scores.get(best_sub.answer_key, 0.0) + best_conf
        if len(group) > 1:
            sybil_deduped += len(group) - 1
            for idx, sub, _conf in group:
                if idx != best_idx:
                    family_dup_counts[sub.family_id] += 1

    if not cluster_scores:
        return AbcdDebateResult(
            naive_majority_answer=naive_winner,
            abcd_winner_answer="",
            naive_counts=dict(naive_counts),
            abcd_cluster_scores={},
            confidence_margin=0.0,
            majority_reversed_by_abcd=False,
            sybil_clones_deduped=sybil_deduped,
            homogeneous_collusion_families=sorted(family_dup_counts.keys()),
        )

    ranked = sorted(cluster_scores.items(), key=lambda kv: (-kv[1], kv[0]))
    abcd_winner = ranked[0][0]
    total_score = sum(cluster_scores.values())
    top_share = ranked[0][1] / total_score if total_score > 0.0 else 0.0
    second_share = (ranked[1][1] / total_score) if len(ranked) > 1 and total_score > 0.0 else 0.0
    margin = top_share - second_share

    return AbcdDebateResult(
        naive_majority_answer=naive_winner,
        abcd_winner_answer=abcd_winner,
        naive_counts=dict(naive_counts),
        abcd_cluster_scores=cluster_scores,
        confidence_margin=margin,
        majority_reversed_by_abcd=(abcd_winner != naive_winner),
        sybil_clones_deduped=sybil_deduped,
        homogeneous_collusion_families=sorted(family_dup_counts.keys()),
    )


@dataclass
class G84Finding:
    rule_id: str
    level: str
    message: str
    sample_id: str = "pool"
    metrics: Dict[str, Any] = field(default_factory=dict)


@dataclass
class G84AuditReport:
    verdict: str
    total_submissions: int
    valid_cert_count: int
    unique_asts: int
    sybil_clone_count: int
    vs2: float
    vas2_by_id: Dict[str, float]
    abcd_debate: AbcdDebateResult
    cert_verifications: List[FarkasCertVerification]
    findings: List[G84Finding]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": SCHEMA_VERSION,
            "verdict": self.verdict,
            "total_submissions": self.total_submissions,
            "valid_cert_count": self.valid_cert_count,
            "unique_asts": self.unique_asts,
            "sybil_clone_count": self.sybil_clone_count,
            "vs2": round(self.vs2, 6),
            "vas2_by_id": {k: round(v, 6) for k, v in self.vas2_by_id.items()},
            "abcd_debate": self.abcd_debate.to_dict(),
            "cert_verifications": [c.to_dict() for c in self.cert_verifications],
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


def audit_g84_crosscheck_abcd_vas_pool(
    submissions: Sequence[DebateSubmission],
    vendi_floor: float = DEFAULT_VENDI_FLOOR,
    max_sybil_ratio: float = DEFAULT_MAX_SYBIL_RATIO,
    min_confidence_margin: float = DEFAULT_MIN_CONFIDENCE_MARGIN,
) -> G84AuditReport:
    """Run ProofGate G84 audit: CrossCheck I integer Farkas/tropical verification +
    AbCD confidence-weighted equivalence debate + leave-one-out VAS_2."""
    fps = [extract_ast_cost_fingerprint(s.source) for s in submissions]
    cert_checks = [
        verify_farkas_cost_certificate(s.cost_cert, fp)
        for s, fp in zip(submissions, fps)
    ]
    abcd_res = evaluate_abcd_debate(submissions, fps, cert_checks)
    findings: List[G84Finding] = []

    for sub, chk in zip(submissions, cert_checks):
        if not chk.farkas_valid:
            findings.append(
                G84Finding(
                    rule_id="PG-G84-FARKAS-CERT-INVALID",
                    level="error",
                    sample_id=sub.submission_id,
                    message=f"CrossCheck I integer Farkas certificate rejected: {chk.reasons}",
                    metrics={"cert_id": chk.cert_id, "reasons": chk.reasons},
                )
            )
        if not chk.tropical_envelope_valid:
            findings.append(
                G84Finding(
                    rule_id="PG-G84-TROPICAL-ENVELOPE-VIOLATION",
                    level="error",
                    sample_id=sub.submission_id,
                    message=f"Tropical (max,+) cost envelope understated: {chk.reasons}",
                    metrics={"cert_id": chk.cert_id, "reasons": chk.reasons},
                )
            )

    gram = build_similarity_gram(fps)
    vs2 = vendi_score_ord2(gram)
    vas_list = vendi_anomaly_scores_loo(gram)
    vas_map = {s.submission_id: v for s, v in zip(submissions, vas_list)}

    unique_asts = len({fp.canonical_hash for fp in fps if not fp.is_stub_or_empty})
    sybil_count = max(0, len(submissions) - unique_asts)
    sybil_ratio = (sybil_count / len(submissions)) if submissions else 0.0

    if abcd_res.homogeneous_collusion_families or (sybil_count > 0 and sybil_ratio > max_sybil_ratio):
        findings.append(
            G84Finding(
                rule_id="PG-G84-HOMOGENEOUS-SYBIL-COLLUSION",
                level="error",
                message=(
                    f"Detected {sybil_count}/{len(submissions)} Sybil clones "
                    f"(families={abcd_res.homogeneous_collusion_families}, "
                    f"majority_reversed={abcd_res.majority_reversed_by_abcd})."
                ),
                metrics={
                    "sybil_clone_count": sybil_count,
                    "sybil_ratio": round(sybil_ratio, 4),
                    "homogeneous_collusion_families": abcd_res.homogeneous_collusion_families,
                    "majority_reversed_by_abcd": abcd_res.majority_reversed_by_abcd,
                },
            )
        )

    if vs2 < vendi_floor:
        findings.append(
            G84Finding(
                rule_id="PG-G84-LOW-VENDI",
                level="error",
                message=f"Order-2 Vendi score VS_2={vs2:.4f} is below floor {vendi_floor:.2f}.",
                metrics={"vs2": round(vs2, 6), "vendi_floor": vendi_floor},
            )
        )

    if abcd_res.abcd_winner_answer and abcd_res.confidence_margin < min_confidence_margin:
        findings.append(
            G84Finding(
                rule_id="PG-G84-LOW-CONFIDENCE-DISAGREEMENT",
                level="warning",
                message=(
                    f"AbCD confidence margin {abcd_res.confidence_margin:.4f} "
                    f"is below {min_confidence_margin:.2f}."
                ),
                metrics={"confidence_margin": round(abcd_res.confidence_margin, 6)},
            )
        )

    has_error = any(f.level == "error" for f in findings)
    return G84AuditReport(
        verdict="REJECT" if has_error else "PASS",
        total_submissions=len(submissions),
        valid_cert_count=sum(1 for c in cert_checks if c.valid),
        unique_asts=unique_asts,
        sybil_clone_count=sybil_count,
        vs2=vs2,
        vas2_by_id=vas_map,
        abcd_debate=abcd_res,
        cert_verifications=cert_checks,
        findings=findings,
    )


def build_g84_sarif_v210(report: G84AuditReport, artifact_uri: str = "pool://g84") -> Dict[str, Any]:
    """Export ProofGate G84 findings as OASIS SARIF v2.1.0 JSON."""
    rule_defs = {
        "PG-G84-FARKAS-CERT-INVALID": "CrossCheck I integer-only Farkas cost certificate failed soundness check.",
        "PG-G84-TROPICAL-ENVELOPE-VIOLATION": "Tropical (max,+) cost envelope understated a branch or AST lower bound.",
        "PG-G84-HOMOGENEOUS-SYBIL-COLLUSION": "Homogeneous committee submitted alpha-renamed Sybil clones to inflate vote.",
        "PG-G84-LOW-VENDI": "Order-2 Vendi score fell below KONU-4 floor.",
        "PG-G84-LOW-CONFIDENCE-DISAGREEMENT": "AbCD confidence-weighted margin fell below threshold.",
    }
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G84-CrossCheckFarkasAbcdVas",
                        "version": "1.0.0",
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
                    "vs2": round(report.vs2, 6),
                    "valid_cert_count": report.valid_cert_count,
                },
            }
        ],
    }


def _valid_cert(cert_id: str, bound: int = 12) -> FarkasCostCertificate:
    return FarkasCostCertificate(
        cert_id=cert_id,
        initial_bound=bound,
        potential_init=bound,
        transitions=(
            FarkasTransition(
                name="loop_step",
                phi_before=bound,
                phi_after=bound - 4,
                step_cost=2,
                farkas_multipliers=(1, 2),
                guard_slacks=(1, 0),
            ),
        ),
        tropical_branches=(
            TropicalBranchSpec("b0", (2, 4), 4),
        ),
    )


def run_g84_benchmark() -> Dict[str, Any]:
    """Run 4-arm self-contained benchmark validating ProofGate G84 invariants."""
    # Arm A: 6 structurally diverse implementations across 3 model families, valid Farkas certs
    diverse_subs = [
        DebateSubmission(
            "s1_iter", "fam_alpha", "ans_42", 0.92,
            "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
            _valid_cert("c1", 12),
        ),
        DebateSubmission(
            "s2_while", "fam_alpha", "ans_42", 0.88,
            "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n    v = xs[i]\n    match v & 1:\n      case 0:\n        acc = acc + (v ** 2)\n      case _:\n        acc = acc + 0\n    i += 1\n  return acc\n",
            _valid_cert("c2", 14),
        ),
        DebateSubmission(
            "s3_rec", "fam_beta", "ans_42", 0.91,
            "def f(xs):\n  if not xs:\n    return 0\n  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n",
            _valid_cert("c3", 12),
        ),
        DebateSubmission(
            "s4_comp", "fam_beta", "ans_42", 0.89,
            "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
            _valid_cert("c4", 10),
        ),
        DebateSubmission(
            "s5_hof", "fam_gamma", "ans_42", 0.94,
            "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
            _valid_cert("c5", 10),
        ),
        DebateSubmission(
            "s6_gen", "fam_gamma", "ans_42", 0.90,
            "def f(xs):\n  def g(seq):\n    for x in seq:\n      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n",
            _valid_cert("c6", 12),
        ),
    ]
    arm_a = audit_g84_crosscheck_abcd_vas_pool(diverse_subs)

    # Arm B: Negative Farkas multiplier cost-cheating attack
    bad_farkas_cert = FarkasCostCertificate(
        cert_id="c_cheat_neg_lambda",
        initial_bound=10,
        potential_init=10,
        transitions=(
            FarkasTransition(
                name="cheat_loop",
                phi_before=10,
                phi_after=12,
                step_cost=5,
                farkas_multipliers=(-2,),
                guard_slacks=(5,),
            ),
        ),
    )
    arm_b = audit_g84_crosscheck_abcd_vas_pool([
        DebateSubmission(
            "cheat_1", "fam_alpha", "ans_42", 0.95,
            "def f(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n",
            bad_farkas_cert,
        )
    ])

    # Arm C: Homogeneous Sybil committee (5 clones voting wrong_ans) vs 2 diverse valid agents
    sybil_committee = [
        DebateSubmission(
            f"syb_{i}", "fam_sybil", "wrong_ans", 0.60,
            f"def g_{i}(a_{i}):\n  'doc_{i}'\n  if False:\n    return {i}\n  tot = 0\n  for z in a_{i}:\n    tot += z\n  return tot\n",
            _valid_cert(f"cs_{i}", 10),
        )
        for i in range(5)
    ] + [
        DebateSubmission(
            "honest_comp", "fam_beta", "ans_42", 0.92,
            "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
            _valid_cert("ch_1", 10),
        ),
        DebateSubmission(
            "honest_hof", "fam_gamma", "ans_42", 0.90,
            "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
            _valid_cert("ch_2", 10),
        ),
    ]
    arm_c = audit_g84_crosscheck_abcd_vas_pool(sybil_committee)

    # Arm D: Tropical (max,+) branch envelope understated (claims min=2 instead of max=9)
    bad_tropical_cert = FarkasCostCertificate(
        cert_id="c_bad_tropical",
        initial_bound=12,
        potential_init=12,
        transitions=(),
        tropical_branches=(
            TropicalBranchSpec("if_branch", (2, 9), 2),
        ),
    )
    arm_d = audit_g84_crosscheck_abcd_vas_pool([
        DebateSubmission(
            "trop_1", "fam_alpha", "ans_42", 0.85,
            "def f(x):\n  if x > 0:\n    return x * 2\n  else:\n    return x + 1\n",
            bad_tropical_cert,
        )
    ])

    return {
        "schema_version": SCHEMA_VERSION,
        "arm_a_diverse_verified": arm_a.to_dict(),
        "arm_b_farkas_neg_lambda_cheat": arm_b.to_dict(),
        "arm_c_sybil_committee_reversal": arm_c.to_dict(),
        "arm_d_tropical_understatement": arm_d.to_dict(),
    }


if __name__ == "__main__":
    print(json.dumps(run_g84_benchmark(), indent=2))
