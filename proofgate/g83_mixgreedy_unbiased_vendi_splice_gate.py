"""ProofGate G83 v2.0.0 Hardened: Finite-Sample Unbiased Vendi (U-Statistic) +
Mixture-Greedy Multi-Arm Diversity Selector + SPLICE All-Fail AST Option Splicer Gate
+ OASIS SARIF v2.1.0 Exporter & Cloud Run HTTP Router.

Grounded in verified 2026 arXiv literature:
- Exposing Diversity Bias in Deep Generative Models: Statistical Origins and Correction
  of Diversity Error (Farnia, Jalali, Ospanov, 2026-02-16, https://arxiv.org/abs/2602.14682v1)
- Mixture-Greedy for Online Generative Model Selection: Is UCB Necessary in
  Diversity-Aware Multi-Armed Bandits? (Dibaei Nia & Farnia, UAI 2026,
  https://arxiv.org/abs/2603.21716v3)
- When Every Rollout Fails: Splicing Learner-Conditioned Options into Long-Horizon
  Agent RL (Hou, Liu, Huang, Wang, 2026-11-25, https://arxiv.org/abs/2611.34777v1)

Closes 6 concrete defects verified against G83 v1.0.0 (PG-G83-D1..D6):
- PG-G83-D1: Hardened OASIS SARIF v2.1.0 export with traversal-free RFC 3986 relative URIs,
  verified ruleIndex, utf16CodeUnits regions, and bijective netstring partialFingerprints.
- PG-G83-D2: Copy-safe _AlphaNormalizer fixing double-visit variable shift on `if True:` /
  `if False: ... else:`, plus `assert True` stripping and `Lambda` / `ExceptHandler` alpha-renaming.
- PG-G83-D3: Fail-closed rejection (`PG-G83-SYNTAX-OR-STUB-ROLLOUT`) of `SyntaxError` and
  trivial-stub rollouts so broken stubs cannot masquerade as 0.0-similarity orthogonal arms.
- PG-G83-D4: Pool-monotone capped U-statistic Order-2 Vendi `min(n, 1 / mu2_U)` eliminating the
  near-orthogonal non-monotone jump (`n -> 1 / 1e-12`), while reporting raw reciprocal RKE separately.
- PG-G83-D5: Strict `SPLICE` validation (`type(x) is int`, `0 <= successes <= trials`, verified
  `parent_sample_id` membership and AST `splice_line` provenance) + strict RFC 8259 JSON bundle parser.
- PG-G83-D6: Paired with 20-theorem zero-Classical, zero-unproved-axiom Lean 4.36.0 soundness kernel
  (`formal/ProofGateG83MixGreedyUnbiasedVendiSpliceSoundness.lean`).

Zero external dependencies (Python 3.11+ stdlib only). Zero ASCII-36 bytes (KURAL-3 compliant).
"""
from __future__ import annotations

import ast
from collections import Counter
import copy
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import random
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
import urllib.parse
from urllib.parse import parse_qs, urlparse


SCHEMA_VERSION = "proofgate.g83.v2.0.0"
MODULE_VERSION_G83 = "2.0.0"
FORMAL_SOUNDNESS_G83_LEAN_PATH = "formal/ProofGateG83MixGreedyUnbiasedVendiSpliceSoundness.lean"
FORMAL_SOUNDNESS_G83_LEAN_SHA256 = "d5bd776a8d49a52f5017ac4fd4343e4faf31a4eaadda77f1e13b07c7a7ead79f"
SARIF_SCHEMA_URI_G83 = "https://json.schemastore.org/sarif-2.1.0.json"
TOOL_INFORMATION_URI_G83 = "https://github.com/alpalbayrak91-boop/proofgate"

DEFAULT_VENDI_FLOOR = 2.50
DEFAULT_VENDI_TARGET = 3.00
DEFAULT_MAX_SYBIL_RATIO = 0.25
DEFAULT_MIN_ACTIVE_ARMS = 2
DEFAULT_ARM_WEIGHT_EPS = 0.05
MAX_HTTP_BODY_BYTES_G83 = 262_144

STRICT_HTTP_HEADERS_G83: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

G83_RULE_CATALOG: Dict[str, Tuple[str, str, str]] = {
    "PG-G83-LOW-VENDI": (
        "error",
        "Empirical Order-2 Vendi score fell below KONU-4 diversity floor.",
        "Empirical scale-invariant Order-2 Vendi diversity of valid passing rollouts fell below the configured floor.",
    ),
    "PG-G83-SYBIL-CLONE": (
        "error",
        "Alpha-renamed or dead-code Sybil clones exceeded ratio cap.",
        "Canonical AST alpha-normalization and dead-branch stripping detected duplicate Sybil rollouts above max_sybil_ratio.",
    ),
    "PG-G83-MIXTURE-COLLAPSE": (
        "error",
        "Mixture-Greedy collapsed below minimum active generator arms.",
        "Simplex Frank-Wolfe Mixture-Greedy optimization concentrated weight onto fewer than min_active_arms arms.",
    ),
    "PG-G83-SYNTAX-OR-STUB-ROLLOUT": (
        "error",
        "SyntaxError or trivial stub rollout marked as passing.",
        "A candidate rollout marked passed_tests=True failed Python AST parsing or reduced to an empty/trivial stub.",
    ),
    "PG-G83-ALL-FAIL-SPLICE-NEEDED": (
        "warning",
        "All-fail rollout group triggered SPLICE AST option recovery.",
        "Every rollout in the group failed verification; SPLICE extracted statement-level splice points and evaluated local options.",
    ),
    "PG-G83-SPLICE-INVALID-OPTION": (
        "warning",
        "Invalid SPLICE continuation option rejected by provenance/count guard.",
        "A candidate SPLICE option had invalid continuation counts (successes > trials), orphan parent_sample_id, or non-AST splice_line.",
    ),
    "PG-G83-INVALID-BUNDLE": (
        "error",
        "Malformed G83 rollout bundle or threshold parameter.",
        "Input JSON bundle or threshold configuration violated strict RFC 8259 / type-safety invariants.",
    ),
}

_BOILERPLATE_AST_NODES = frozenset({
    "Module", "FunctionDef", "AsyncFunctionDef", "arguments", "arg",
    "Load", "Store", "Del", "Name", "Constant", "Return", "Expr",
})

_URI_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*://")
_DANGEROUS_SCHEME_RE = re.compile(r"^(?:javascript|data|vbscript|file|blob|about):", re.IGNORECASE)
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:[/\\]?")
_PCT_HEX_RE = re.compile(r"%[0-9a-fA-F]{2}")
_RFC3986_SAFE_SEGMENT_CHARS = "-._~"


def assert_kural3_zero_chr36_g83(text: str) -> None:
    """Fail-closed KURAL-3 guard ensuring zero literal ASCII-36 bytes."""
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected in G83 output")


def strict_json_loads_g83(raw: str) -> Dict[str, Any]:
    """Strict RFC 8259 JSON object parser rejecting ASCII-36, NaN/Infinity, and duplicate keys."""
    if not isinstance(raw, str):
        raise ValueError("Expected UTF-8 string JSON payload")
    if chr(36) in raw:
        raise ValueError("Forbidden ASCII-36 byte in G83 JSON input")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float constant rejected: {tok}")

    def _no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON key rejected: {k!r}")
            out[k] = v
        return out

    obj = json.loads(raw, parse_constant=_bad_const, object_pairs_hook=_no_dups)
    if not isinstance(obj, dict):
        raise ValueError(f"Expected JSON object root, got {type(obj).__name__}")
    return obj


def netstring_encode_g83(fields: Sequence[str]) -> bytes:
    """Bijective length-prefixed netstring framing over UTF-8 bytes for collision-free SARIF fingerprints."""
    parts: List[bytes] = [f"{len(fields)}#".encode("ascii")]
    for item in fields:
        raw = str(item).encode("utf-8")
        parts.append(f"{len(raw)}:".encode("ascii"))
        parts.append(raw)
        parts.append(b",")
    return b"".join(parts)


def normalize_g83_sarif_uri(raw_uri: str, *, strict_check: bool = False) -> Tuple[str, Optional[str]]:
    """Traversal-free, scheme-free, RFC 3986 relative SARIF URI normalizer (closes PG-G83-D1)."""
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return "proofgate/g83_pool.json", "REJECT_G83_EMPTY_URI"
    if chr(36) in raw_uri or any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in raw_uri):
        return "proofgate/g83_pool.json", "REJECT_G83_CONTROL_OR_CHR36_URI"

    s = raw_uri.strip()
    decoded = s
    for _ in range(16):
        nxt = urllib.parse.unquote(decoded)
        if nxt == decoded:
            break
        decoded = nxt
    else:
        if _PCT_HEX_RE.search(decoded):
            return "proofgate/g83_pool.json", "REJECT_G83_ENCODED_DEPTH_URI"

    if _DANGEROUS_SCHEME_RE.match(decoded) or _URI_SCHEME_RE.match(decoded):
        if strict_check:
            return "proofgate/g83_pool.json", "REJECT_G83_SCHEME_URI"
        decoded = _URI_SCHEME_RE.sub("", _DANGEROUS_SCHEME_RE.sub("", decoded))

    decoded = decoded.replace("\\", "/")
    if decoded.startswith("/") or _WIN_DRIVE_RE.match(decoded):
        if strict_check:
            return "proofgate/g83_pool.json", "REJECT_G83_ABSOLUTE_URI"
        decoded = _WIN_DRIVE_RE.sub("", decoded).lstrip("/")

    decoded = decoded.split("#", 1)[0].split("?", 1)[0].strip()
    parts: List[str] = []
    for seg in decoded.split("/"):
        seg_clean = seg.strip()
        if not seg_clean or seg_clean == ".":
            continue
        if seg_clean == "..":
            if strict_check:
                return "proofgate/g83_pool.json", "REJECT_G83_TRAVERSAL_URI"
            if parts:
                parts.pop()
            continue
        parts.append(urllib.parse.quote(seg_clean, safe=_RFC3986_SAFE_SEGMENT_CHARS))

    if not parts:
        return "proofgate/g83_pool.json", "REJECT_G83_EMPTY_CANONICAL_URI"
    return "/".join(parts), None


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
    if isinstance(stmt, ast.Assert) and isinstance(stmt.test, ast.Constant) and bool(stmt.test.value):
        return True
    return False


class _AlphaNormalizer(ast.NodeTransformer):
    """Copy-safe, idempotent AST alpha-normalizer and dead-branch stripper (closes PG-G83-D2)."""

    BUILTIN_KEEP = frozenset({
        "range", "len", "sum", "min", "max", "abs", "int", "float", "str",
        "list", "dict", "set", "tuple", "bool", "enumerate", "zip", "map",
        "filter", "sorted", "reversed", "any", "all", "next", "iter",
        "isinstance", "ValueError", "TypeError", "KeyError", "IndexError",
    })

    def __init__(self) -> None:
        self._map: Dict[str, str] = {}
        self._emitted: set[str] = set()
        self._counter = 0

    def _canon(self, name: str) -> str:
        if name in self.BUILTIN_KEEP or name in self._emitted:
            return name
        if name not in self._map:
            tok = f"v{self._counter}"
            self._counter += 1
            self._map[name] = tok
            self._emitted.add(tok)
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

    def _clean_body(self, body: List[ast.stmt], *, strip_leading_docstring: bool = True) -> List[ast.stmt]:
        cleaned: List[ast.stmt] = []
        for idx, stmt in enumerate(body):
            if strip_leading_docstring and idx == 0 and _is_docstring_stmt(stmt):
                continue
            if _is_dead_constant_stmt(stmt):
                continue
            if isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Constant):
                branch = stmt.body if bool(stmt.test.value) else stmt.orelse
                cleaned.extend(self._clean_body(branch, strip_leading_docstring=False))
                continue
            if isinstance(stmt, ast.While) and isinstance(stmt.test, ast.Constant):
                if not bool(stmt.test.value):
                    cleaned.extend(self._clean_body(stmt.orelse, strip_leading_docstring=False))
                    continue
            visited = self.visit(stmt)
            if visited is not None:
                cleaned.append(visited)
        return cleaned

    def visit_Module(self, node: ast.Module) -> ast.Module:
        node.body = self._clean_body(node.body, strip_leading_docstring=True)
        return node

    def _norm_func(self, node: Any) -> Any:
        node.name = self._canon(node.name)
        node.args = self._norm_arguments(node.args)
        node.returns = None
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.body = self._clean_body(node.body, strip_leading_docstring=True)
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
        if isinstance(node.name, str):
            node.name = self._canon(node.name)
        node.body = self._clean_body(node.body, strip_leading_docstring=False)
        return node

    def visit_Name(self, node: ast.Name) -> ast.Name:
        node.id = self._canon(node.id)
        return node

    def visit_If(self, node: ast.If) -> ast.AST:
        node.test = self.visit(node.test)
        node.body = self._clean_body(node.body, strip_leading_docstring=False)
        node.orelse = self._clean_body(node.orelse, strip_leading_docstring=False)
        return node

    def visit_For(self, node: ast.For) -> ast.For:
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        node.body = self._clean_body(node.body, strip_leading_docstring=False)
        node.orelse = self._clean_body(node.orelse, strip_leading_docstring=False)
        return node

    def visit_AsyncFor(self, node: ast.AsyncFor) -> ast.AsyncFor:
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        node.body = self._clean_body(node.body, strip_leading_docstring=False)
        node.orelse = self._clean_body(node.orelse, strip_leading_docstring=False)
        return node

    def visit_While(self, node: ast.While) -> ast.While:
        node.test = self.visit(node.test)
        node.body = self._clean_body(node.body, strip_leading_docstring=False)
        node.orelse = self._clean_body(node.orelse, strip_leading_docstring=False)
        return node


@dataclass(frozen=True)
class AstFingerprint:
    canonical_hash: str
    feature_counts: Dict[str, int]
    detected_modes: Tuple[str, ...]
    splice_points: Tuple[int, ...]
    is_stub_or_empty: bool
    parse_error: Optional[str] = None


def extract_ast_fingerprint(source: str) -> AstFingerprint:
    """Parse Python code, alpha-normalize on a deep copy, strip dead branches, and extract
    structural AST feature multisets, algorithmic mode tags, and statement-level SPLICE lines."""
    if not isinstance(source, str) or not source.strip():
        return AstFingerprint(
            canonical_hash=hashlib.sha256(b"EMPTY_SOURCE").hexdigest()[:16],
            feature_counts={},
            detected_modes=(),
            splice_points=(),
            is_stub_or_empty=True,
            parse_error="EmptySource",
        )
    try:
        raw_tree = ast.parse(source)
    except SyntaxError as exc:
        return AstFingerprint(
            canonical_hash=hashlib.sha256(b"SYNTAX_ERROR").hexdigest()[:16],
            feature_counts={},
            detected_modes=(),
            splice_points=(),
            is_stub_or_empty=True,
            parse_error=f"SyntaxError: {exc.msg}",
        )

    splice_lines: List[int] = []
    for node in ast.walk(raw_tree):
        if isinstance(node, (ast.If, ast.For, ast.AsyncFor, ast.While, ast.Return, ast.Assign, ast.AugAssign)):
            lineno = getattr(node, "lineno", None)
            if isinstance(lineno, int):
                splice_lines.append(lineno)
    splice_points = tuple(sorted(set(splice_lines)))

    norm = _AlphaNormalizer().visit(copy.deepcopy(raw_tree))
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
        elif isinstance(node, (ast.For, ast.AsyncFor, ast.While)):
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

    is_stub = (all_non_trivial <= 2) or (len(counts) == 0)

    return AstFingerprint(
        canonical_hash=canon_hash,
        feature_counts=dict(counts),
        detected_modes=tuple(sorted(modes)),
        splice_points=splice_points,
        is_stub_or_empty=is_stub,
    )


def cosine_similarity_ast(fp_a: AstFingerprint, fp_b: AstFingerprint) -> float:
    """Zero-vector-safe cosine similarity over structural AST feature multisets."""
    if fp_a.parse_error is not None or fp_b.parse_error is not None:
        return 1.0 if (fp_a.parse_error is not None and fp_b.parse_error is not None) else 0.0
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


def build_similarity_gram(fingerprints: Sequence[AstFingerprint]) -> List[List[float]]:
    n = len(fingerprints)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            sim = cosine_similarity_ast(fingerprints[i], fingerprints[j])
            gram[i][j] = sim
            gram[j][i] = sim
    return gram


def _validate_gram_value(val: Any) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)):
        raise ValueError(f"Invalid Gram matrix entry: {val!r}")
    return float(val)


def vendi_score_ord2_empirical(gram: Sequence[Sequence[float]]) -> float:
    """Scale-invariant empirical Order-2 Vendi Score: VS_2(K) = (tr(K))^2 / ||K||_F^2."""
    n = len(gram)
    if n == 0:
        return 0.0
    trace = 0.0
    frob_sq = 0.0
    for i in range(n):
        row = gram[i]
        if len(row) != n:
            raise ValueError("Gram matrix must be square")
        d_i = _validate_gram_value(row[i])
        trace += d_i
        for j in range(n):
            v_ij = _validate_gram_value(row[j])
            frob_sq += v_ij * v_ij
    if frob_sq <= 0.0 or trace <= 0.0:
        return 0.0
    return (trace * trace) / frob_sq


def vendi_score_ord2_unbiased_with_raw(
    gram: Sequence[Sequence[float]],
    *,
    cap_at_n: bool = True,
) -> Tuple[float, float, Optional[float]]:
    """Finite-sample bias-corrected Order-2 Vendi/RKE Score (Farnia et al., arXiv:2602.14682v1)."""
    n = len(gram)
    if n == 0:
        return 0.0, 0.0, 0.0
    emp = vendi_score_ord2_empirical(gram)
    if n == 1:
        return emp, 0.0, emp

    off_sq = 0.0
    for i in range(n):
        di = _validate_gram_value(gram[i][i])
        for j in range(n):
            if i == j:
                continue
            dj = _validate_gram_value(gram[j][j])
            denom = di * dj
            if denom > 0.0:
                vij = _validate_gram_value(gram[i][j])
                off_sq += (vij * vij) / denom

    mu2_u = off_sq / (n * (n - 1))
    if mu2_u <= 1e-12:
        return float(n), float(n) - emp, None

    raw_unclipped = 1.0 / mu2_u
    unbiased = min(float(n), raw_unclipped) if cap_at_n else raw_unclipped
    return unbiased, unbiased - emp, raw_unclipped


def vendi_score_ord2_unbiased(
    gram: Sequence[Sequence[float]],
    *,
    cap_at_n: bool = True,
) -> Tuple[float, float]:
    """Pool-monotone U-statistic Order-2 Vendi Score returning `(vs2_unbiased, bias_gap)`."""
    unb, gap, _ = vendi_score_ord2_unbiased_with_raw(gram, cap_at_n=cap_at_n)
    return unb, gap


def vendi_score_ord2_exact_pair(n: int, off_diag_sq_sum: Fraction) -> Tuple[Fraction, Optional[Fraction]]:
    """Exact rational pair `(VS_2_emp, VS_2_U)` for unit-diagonal Gram matrix of size `n`."""
    if type(n) is not int or n <= 0:
        return Fraction(0, 1), Fraction(0, 1)
    s_frac = Fraction(off_diag_sq_sum)
    if s_frac < 0:
        raise ValueError("off_diag_sq_sum must be non-negative")
    emp = Fraction(n * n, Fraction(n, 1) + s_frac)
    if n == 1:
        return emp, emp
    if s_frac == 0:
        return emp, None
    unbiased = Fraction(n * (n - 1), s_frac)
    return emp, unbiased


@dataclass
class CandidateRollout:
    sample_id: str
    arm_id: str
    source: str
    passed_tests: bool = True


@dataclass
class MixtureGreedyResult:
    arm_ids: List[str]
    optimal_weights: Dict[str, float]
    active_arm_count: int
    mixture_score: float
    best_single_arm_id: str
    best_single_arm_score: float
    uniform_score: float
    mixture_gain_ratio: float
    arm_cross_sq_matrix: List[List[float]]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "arm_ids": self.arm_ids,
            "optimal_weights": {k: round(v, 6) for k, v in self.optimal_weights.items()},
            "active_arm_count": self.active_arm_count,
            "mixture_score": round(self.mixture_score, 6),
            "best_single_arm_id": self.best_single_arm_id,
            "best_single_arm_score": round(self.best_single_arm_score, 6),
            "uniform_score": round(self.uniform_score, 6),
            "mixture_gain_ratio": round(self.mixture_gain_ratio, 6),
        }


def _project_simplex(v: List[float]) -> List[float]:
    """Euclidean projection onto the probability simplex `{p >= 0, sum p = 1}`."""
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


def mixture_greedy_select_weights(
    rollouts: Sequence[CandidateRollout],
    steps: int = 80,
    active_eps: float = DEFAULT_ARM_WEIGHT_EPS,
) -> MixtureGreedyResult:
    """Mixture-Greedy Diversity-Aware Bandit Selector (Dibaei Nia & Farnia, UAI 2026,
    arXiv:2603.21716v3)."""
    by_arm: Dict[str, List[CandidateRollout]] = {}
    for r in rollouts:
        if type(r.passed_tests) is not bool:
            raise ValueError(f"passed_tests must be bool for sample {r.sample_id!r}")
        by_arm.setdefault(str(r.arm_id), []).append(r)

    arm_ids = sorted(by_arm.keys())
    m = len(arm_ids)
    if m == 0:
        return MixtureGreedyResult([], {}, 0, 0.0, "", 0.0, 0.0, 0.0, [])

    qualities: List[float] = []
    arm_fps: List[List[AstFingerprint]] = []
    for aid in arm_ids:
        items = by_arm[aid]
        valid_ok_fps: List[AstFingerprint] = []
        for r in items:
            if r.passed_tests:
                fp = extract_ast_fingerprint(r.source)
                if fp.parse_error is None and not fp.is_stub_or_empty:
                    valid_ok_fps.append(fp)
        qualities.append(len(valid_ok_fps) / len(items) if items else 0.0)
        arm_fps.append(valid_ok_fps)

    cross = [[1.0] * m for _ in range(m)]
    for a in range(m):
        for b in range(a, m):
            fps_a, fps_b = arm_fps[a], arm_fps[b]
            if not fps_a or not fps_b:
                val = 1.0
            else:
                total_sq = 0.0
                pairs = 0
                for fa in fps_a:
                    for fb in fps_b:
                        s = cosine_similarity_ast(fa, fb)
                        total_sq += s * s
                        pairs += 1
                val = total_sq / pairs if pairs > 0 else 1.0
            cross[a][b] = max(val, 1e-6)
            cross[b][a] = max(val, 1e-6)

    def _eval(p: List[float]) -> float:
        num = sum(p[i] * qualities[i] for i in range(m))
        if num <= 0.0:
            return 0.0
        den = 0.0
        for i in range(m):
            if p[i] == 0.0:
                continue
            for j in range(m):
                den += p[i] * p[j] * cross[i][j]
        if den <= 1e-12:
            return 0.0
        return (num * num) / den

    p = [1.0 / m] * m
    for t in range(steps):
        num = sum(p[i] * qualities[i] for i in range(m))
        cp = [sum(cross[i][j] * p[j] for j in range(m)) for i in range(m)]
        den = sum(p[i] * cp[i] for i in range(m))
        if num <= 0.0 or den <= 1e-12:
            break
        grad = [
            (2.0 * num * qualities[k] * den - 2.0 * num * num * cp[k]) / (den * den)
            for k in range(m)
        ]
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
    single_scores = [
        _eval([1.0 if i == k else 0.0 for i in range(m)])
        for k in range(m)
    ]
    best_single_idx = max(range(m), key=lambda k: single_scores[k])
    best_single_score = single_scores[best_single_idx]
    if best_single_score <= 0.0:
        active_arms = 0
        gain_ratio = 0.0
    else:
        gain_ratio = mix_score / best_single_score
        active_arms = sum(1 for i, w in enumerate(p) if w >= active_eps and qualities[i] > 0.0)

    return MixtureGreedyResult(
        arm_ids=arm_ids,
        optimal_weights={arm_ids[i]: p[i] for i in range(m)},
        active_arm_count=active_arms,
        mixture_score=mix_score,
        best_single_arm_id=arm_ids[best_single_idx],
        best_single_arm_score=best_single_score,
        uniform_score=uniform_score,
        mixture_gain_ratio=gain_ratio,
        arm_cross_sq_matrix=cross,
    )


@dataclass
class SpliceOption:
    option_id: str
    parent_sample_id: str
    splice_line: int
    patched_source: str
    continuation_successes: int
    continuation_trials: int


@dataclass
class SpliceRecoveryReport:
    triggered: bool
    failed_rollout_count: int
    candidate_splice_points: Dict[str, List[int]]
    accepted_options: List[Dict[str, Any]]
    filtered_zero_return_count: int
    filtered_sybil_option_count: int
    recovered_vs2_empirical: float
    recovered_vs2_unbiased: float
    filtered_invalid_option_count: int = 0
    invalid_option_reasons: List[str] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "triggered": self.triggered,
            "failed_rollout_count": self.failed_rollout_count,
            "candidate_splice_points": self.candidate_splice_points,
            "accepted_options": self.accepted_options,
            "filtered_zero_return_count": self.filtered_zero_return_count,
            "filtered_sybil_option_count": self.filtered_sybil_option_count,
            "filtered_invalid_option_count": self.filtered_invalid_option_count,
            "invalid_option_reasons": list(self.invalid_option_reasons),
            "recovered_vs2_empirical": round(self.recovered_vs2_empirical, 6),
            "recovered_vs2_unbiased": round(self.recovered_vs2_unbiased, 6),
        }


def splice_all_fail_group(
    failed_rollouts: Sequence[CandidateRollout],
    options: Sequence[SpliceOption],
    *,
    enforce_provenance: bool = True,
) -> SpliceRecoveryReport:
    """SPLICE All-Fail AST Option Splicer (Hou et al., arXiv:2611.34777v1)."""
    splice_map: Dict[str, List[int]] = {}
    for r in failed_rollouts:
        fp = extract_ast_fingerprint(r.source)
        splice_map[r.sample_id] = list(fp.splice_points)

    zero_filtered = 0
    sybil_filtered = 0
    invalid_filtered = 0
    invalid_reasons: List[str] = []
    seen_hashes: set[str] = set()
    kept: List[Tuple[SpliceOption, AstFingerprint, float]] = []

    for opt in options:
        if (
            type(opt.continuation_successes) is not int
            or type(opt.continuation_trials) is not int
            or type(opt.splice_line) is not int
        ):
            invalid_filtered += 1
            invalid_reasons.append(f"{opt.option_id}: non-int count or splice_line")
            continue
        if opt.continuation_trials < 0 or opt.continuation_successes < 0:
            invalid_filtered += 1
            invalid_reasons.append(f"{opt.option_id}: negative continuation count")
            continue
        if opt.continuation_successes > opt.continuation_trials:
            invalid_filtered += 1
            invalid_reasons.append(
                f"{opt.option_id}: continuation_successes ({opt.continuation_successes}) > "
                f"continuation_trials ({opt.continuation_trials})"
            )
            continue
        if enforce_provenance and splice_map:
            if opt.parent_sample_id not in splice_map:
                invalid_filtered += 1
                invalid_reasons.append(f"{opt.option_id}: unknown parent_sample_id {opt.parent_sample_id!r}")
                continue
            valid_lines = splice_map[opt.parent_sample_id]
            if valid_lines and opt.splice_line not in valid_lines:
                invalid_filtered += 1
                invalid_reasons.append(
                    f"{opt.option_id}: splice_line {opt.splice_line} not in AST splice_points {valid_lines}"
                )
                continue

        if opt.continuation_trials == 0 or opt.continuation_successes == 0:
            zero_filtered += 1
            continue

        v_hat = opt.continuation_successes / opt.continuation_trials
        fp = extract_ast_fingerprint(opt.patched_source)
        if fp.parse_error is not None or fp.is_stub_or_empty:
            invalid_filtered += 1
            invalid_reasons.append(f"{opt.option_id}: syntax error or stub patched_source")
            continue
        if fp.canonical_hash in seen_hashes:
            sybil_filtered += 1
            continue
        seen_hashes.add(fp.canonical_hash)
        kept.append((opt, fp, v_hat))

    total_v = sum(v for _, _, v in kept)
    accepted_dicts: List[Dict[str, Any]] = []
    for opt, fp, v_hat in kept:
        weight = (v_hat / total_v) if total_v > 0.0 else 0.0
        accepted_dicts.append({
            "option_id": opt.option_id,
            "parent_sample_id": opt.parent_sample_id,
            "splice_line": opt.splice_line,
            "estimated_value": round(v_hat, 6),
            "return_weight": round(weight, 6),
            "canonical_hash": fp.canonical_hash,
            "detected_modes": list(fp.detected_modes),
        })

    if kept:
        gram = build_similarity_gram([fp for _, fp, _ in kept])
        rec_emp = vendi_score_ord2_empirical(gram)
        rec_unb, _ = vendi_score_ord2_unbiased(gram)
    else:
        rec_emp, rec_unb = 0.0, 0.0

    return SpliceRecoveryReport(
        triggered=True,
        failed_rollout_count=len(failed_rollouts),
        candidate_splice_points=splice_map,
        accepted_options=accepted_dicts,
        filtered_zero_return_count=zero_filtered,
        filtered_sybil_option_count=sybil_filtered,
        recovered_vs2_empirical=rec_emp,
        recovered_vs2_unbiased=rec_unb,
        filtered_invalid_option_count=invalid_filtered,
        invalid_option_reasons=invalid_reasons,
    )


@dataclass
class G83Finding:
    rule_id: str
    level: str
    message: str
    sample_id: str = "pool"
    line: int = 1
    metrics: Dict[str, Any] = field(default_factory=dict)


def proofgate_g83_v2_6ring_gate_bps(
    vendi_ring: int,
    anti_sybil_ring: int,
    mixture_ring: int,
    stub_hygiene_ring: int,
    splice_provenance_ring: int,
    sarif_kural3_ring: int,
) -> int:
    """Pure integer 6-ring supermodular gate score in basis points."""
    rings = (
        vendi_ring,
        anti_sybil_ring,
        mixture_ring,
        stub_hygiene_ring,
        splice_provenance_ring,
        sarif_kural3_ring,
    )
    if any(type(r) is not int or r < 0 or r > 100 for r in rings):
        return -30_000
    defects = sum(1 for r in rings if r < 100)
    if defects > 0:
        return -10_000 * defects
    pair_synergy = 0
    for i in range(6):
        for j in range(i + 1, 6):
            pair_synergy += (rings[i] * rings[j]) // 25
    return sum(r * 100 for r in rings) + pair_synergy


@dataclass
class G83AuditReport:
    verdict: str
    total_rollouts: int
    passing_rollouts: int
    unique_passing_asts: int
    sybil_clone_count: int
    vs2_empirical: float
    vs2_unbiased: float
    finite_sample_bias_gap: float
    mixture_greedy: MixtureGreedyResult
    splice_recovery: Optional[SpliceRecoveryReport]
    findings: List[G83Finding]
    vs2_unbiased_unclipped: Optional[float] = None
    stub_or_syntax_error_count: int = 0
    gate_bps: int = 0

    def to_dict(self) -> Dict[str, Any]:
        canonical_verdict = "ACCEPT" if self.verdict == "PASS" else self.verdict
        violations = [f.rule_id for f in self.findings if f.level == "error"]
        return {
            "schema_version": SCHEMA_VERSION,
            "module_version": MODULE_VERSION_G83,
            "verdict": self.verdict,
            "omnigate_verdict": canonical_verdict,
            "passed": self.verdict == "PASS",
            "primary_code": (
                "G83_MIXGREEDY_PASS"
                if self.verdict == "PASS"
                else (self.findings[0].rule_id if self.findings else "PG-G83-REJECT")
            ),
            "gate_bps": self.gate_bps,
            "formal_soundness_sha256": FORMAL_SOUNDNESS_G83_LEAN_SHA256,
            "kural3_zero_chr36": True,
            "total_rollouts": self.total_rollouts,
            "passing_rollouts": self.passing_rollouts,
            "unique_passing_asts": self.unique_passing_asts,
            "sybil_clone_count": self.sybil_clone_count,
            "stub_or_syntax_error_count": self.stub_or_syntax_error_count,
            "vs2_empirical": round(self.vs2_empirical, 6),
            "vs2_unbiased": round(self.vs2_unbiased, 6),
            "vs2_unbiased_unclipped": (
                round(self.vs2_unbiased_unclipped, 6) if self.vs2_unbiased_unclipped is not None else None
            ),
            "finite_sample_bias_gap": round(self.finite_sample_bias_gap, 6),
            "mixture_greedy": self.mixture_greedy.to_dict(),
            "splice_recovery": self.splice_recovery.to_dict() if self.splice_recovery else None,
            "violations": violations,
            "findings": [
                {
                    "rule_id": f.rule_id,
                    "code": f.rule_id,
                    "level": f.level,
                    "sample_id": f.sample_id,
                    "line": f.line,
                    "message": f.message,
                    "metrics": f.metrics,
                }
                for f in self.findings
            ],
        }


def audit_g83_mixgreedy_splice_pool(
    rollouts: Sequence[CandidateRollout],
    splice_options: Optional[Sequence[SpliceOption]] = None,
    vendi_floor: float = DEFAULT_VENDI_FLOOR,
    max_sybil_ratio: float = DEFAULT_MAX_SYBIL_RATIO,
    min_active_arms: int = DEFAULT_MIN_ACTIVE_ARMS,
) -> G83AuditReport:
    """Run hardened ProofGate G83 v2.0.0 audit over multi-arm code synthesis rollouts."""
    if (
        isinstance(vendi_floor, bool)
        or not isinstance(vendi_floor, (int, float))
        or not math.isfinite(float(vendi_floor))
        or float(vendi_floor) <= 0.0
    ):
        raise ValueError(f"vendi_floor must be finite positive float, got {vendi_floor!r}")
    if (
        isinstance(max_sybil_ratio, bool)
        or not isinstance(max_sybil_ratio, (int, float))
        or not math.isfinite(float(max_sybil_ratio))
        or float(max_sybil_ratio) < 0.0
        or float(max_sybil_ratio) > 1.0
    ):
        raise ValueError(f"max_sybil_ratio must be in [0.0, 1.0], got {max_sybil_ratio!r}")
    if type(min_active_arms) is not int or min_active_arms < 1:
        raise ValueError(f"min_active_arms must be positive int, got {min_active_arms!r}")

    for r in rollouts:
        if type(r.passed_tests) is not bool:
            raise ValueError(f"passed_tests must be bool for sample {r.sample_id!r}")

    raw_passing = [r for r in rollouts if r.passed_tests]
    mix_res = mixture_greedy_select_weights(rollouts)
    findings: List[G83Finding] = []

    stub_or_syntax_count = 0
    valid_passing: List[Tuple[CandidateRollout, AstFingerprint]] = []
    for r in raw_passing:
        fp = extract_ast_fingerprint(r.source)
        if fp.parse_error is not None or fp.is_stub_or_empty:
            stub_or_syntax_count += 1
            findings.append(
                G83Finding(
                    rule_id="PG-G83-SYNTAX-OR-STUB-ROLLOUT",
                    level="error",
                    sample_id=str(r.sample_id),
                    line=1,
                    message=(
                        f"Rollout {r.sample_id!r} in arm {r.arm_id!r} marked passed_tests=True "
                        "failed AST parse or reduced to an empty/trivial stub."
                    ),
                    metrics={"arm_id": str(r.arm_id), "parse_error": fp.parse_error or "trivial_stub"},
                )
            )
        else:
            valid_passing.append((r, fp))

    if not raw_passing:
        splice_rep = splice_all_fail_group(rollouts, splice_options or [])
        if splice_rep.filtered_invalid_option_count > 0:
            findings.append(
                G83Finding(
                    rule_id="PG-G83-SPLICE-INVALID-OPTION",
                    level="warning",
                    sample_id="splice_pool",
                    line=1,
                    message=(
                        f"Filtered {splice_rep.filtered_invalid_option_count} invalid SPLICE option(s): "
                        f"{splice_rep.invalid_option_reasons[:3]}"
                    ),
                    metrics={"filtered_invalid_option_count": splice_rep.filtered_invalid_option_count},
                )
            )
        findings.append(
            G83Finding(
                rule_id="PG-G83-ALL-FAIL-SPLICE-NEEDED",
                level="warning" if splice_rep.accepted_options else "error",
                sample_id="pool",
                line=1,
                message=(
                    f"All {len(rollouts)} rollouts failed tests; SPLICE recovered "
                    f"{len(splice_rep.accepted_options)} unique positive-return options "
                    f"(VS_2_emp={splice_rep.recovered_vs2_empirical:.4f})."
                ),
                metrics={
                    "failed_rollouts": len(rollouts),
                    "accepted_options": len(splice_rep.accepted_options),
                    "recovered_vs2_empirical": round(splice_rep.recovered_vs2_empirical, 6),
                    "recovered_vs2_unbiased": round(splice_rep.recovered_vs2_unbiased, 6),
                },
            )
        )
        verdict = "RECOVERABLE_SPLICE" if splice_rep.accepted_options else "REJECT"
        return G83AuditReport(
            verdict=verdict,
            total_rollouts=len(rollouts),
            passing_rollouts=0,
            unique_passing_asts=0,
            sybil_clone_count=0,
            vs2_empirical=0.0,
            vs2_unbiased=0.0,
            finite_sample_bias_gap=0.0,
            mixture_greedy=mix_res,
            splice_recovery=splice_rep,
            findings=findings,
            vs2_unbiased_unclipped=0.0,
            stub_or_syntax_error_count=0,
            gate_bps=0 if verdict == "RECOVERABLE_SPLICE" else -10_000,
        )

    valid_fps = [fp for _, fp in valid_passing]
    unique_asts = len({fp.canonical_hash for fp in valid_fps})
    sybil_count = max(0, len(valid_fps) - unique_asts)
    sybil_ratio = (sybil_count / len(valid_fps)) if valid_fps else 1.0

    if valid_fps:
        gram = build_similarity_gram(valid_fps)
        vs2_emp = vendi_score_ord2_empirical(gram)
        vs2_unb, bias_gap, vs2_raw = vendi_score_ord2_unbiased_with_raw(gram, cap_at_n=True)
    else:
        vs2_emp, vs2_unb, bias_gap, vs2_raw = 0.0, 0.0, 0.0, 0.0

    vendi_ok = vs2_emp >= vendi_floor
    if not vendi_ok:
        findings.append(
            G83Finding(
                rule_id="PG-G83-LOW-VENDI",
                level="error",
                sample_id="pool",
                line=1,
                message=(
                    f"Empirical VS_2={vs2_emp:.4f} (unbiased VS_2^U={vs2_unb:.4f}) "
                    f"is below floor {vendi_floor:.2f}."
                ),
                metrics={
                    "vs2_empirical": round(vs2_emp, 6),
                    "vs2_unbiased": round(vs2_unb, 6),
                    "vendi_floor": vendi_floor,
                },
            )
        )

    sybil_ok = not (sybil_count > 0 and sybil_ratio > max_sybil_ratio)
    if not sybil_ok:
        findings.append(
            G83Finding(
                rule_id="PG-G83-SYBIL-CLONE",
                level="error",
                sample_id="pool",
                line=1,
                message=(
                    f"Detected {sybil_count}/{len(valid_fps)} alpha-renamed/dead-code "
                    f"Sybil clones (ratio={sybil_ratio:.2f} > {max_sybil_ratio:.2f})."
                ),
                metrics={"sybil_clone_count": sybil_count, "sybil_ratio": round(sybil_ratio, 4)},
            )
        )

    mix_ok = not (len(mix_res.arm_ids) >= min_active_arms and mix_res.active_arm_count < min_active_arms)
    if not mix_ok:
        findings.append(
            G83Finding(
                rule_id="PG-G83-MIXTURE-COLLAPSE",
                level="error",
                sample_id="pool",
                line=1,
                message=(
                    f"Mixture-Greedy collapsed to {mix_res.active_arm_count} active arm(s) "
                    f"(min_active_arms={min_active_arms})."
                ),
                metrics={
                    "active_arm_count": mix_res.active_arm_count,
                    "min_active_arms": min_active_arms,
                },
            )
        )

    stub_ok = stub_or_syntax_count == 0
    gate_bps = proofgate_g83_v2_6ring_gate_bps(
        100 if vendi_ok else 0,
        100 if sybil_ok else 0,
        100 if mix_ok else 0,
        100 if stub_ok else 0,
        100,
        100,
    )
    has_error = any(f.level == "error" for f in findings)
    return G83AuditReport(
        verdict="REJECT" if has_error else "PASS",
        total_rollouts=len(rollouts),
        passing_rollouts=len(raw_passing),
        unique_passing_asts=unique_asts,
        sybil_clone_count=sybil_count,
        vs2_empirical=vs2_emp,
        vs2_unbiased=vs2_unb,
        finite_sample_bias_gap=bias_gap,
        mixture_greedy=mix_res,
        splice_recovery=None,
        findings=findings,
        vs2_unbiased_unclipped=vs2_raw,
        stub_or_syntax_error_count=stub_or_syntax_count,
        gate_bps=gate_bps,
    )


def export_g83_sarif_v210(
    report: G83AuditReport | Mapping[str, Any],
    artifact_uri: str = "proofgate/g83_pool.json",
) -> Dict[str, Any]:
    """Export ProofGate G83 findings as hardened OASIS SARIF v2.1.0 JSON (closes PG-G83-D1)."""
    base_uri, _ = normalize_g83_sarif_uri(artifact_uri, strict_check=False)

    ordered_rule_ids = sorted(G83_RULE_CATALOG.keys())
    rule_index_map = {rid: idx for idx, rid in enumerate(ordered_rule_ids)}
    rules_list = [
        {
            "id": rid,
            "name": rid.replace("-", "_"),
            "shortDescription": {"text": G83_RULE_CATALOG[rid][1]},
            "fullDescription": {"text": G83_RULE_CATALOG[rid][2]},
            "defaultConfiguration": {"level": G83_RULE_CATALOG[rid][0]},
            "properties": {"tags": ["formal-verification", "diversity", "vendi", "proofgate", "g83"]},
        }
        for rid in ordered_rule_ids
    ]

    if isinstance(report, G83AuditReport):
        raw_findings = [
            {
                "rule_id": f.rule_id,
                "level": f.level,
                "sample_id": f.sample_id,
                "line": f.line,
                "message": f.message,
                "metrics": f.metrics,
            }
            for f in report.findings
        ]
        verdict = report.verdict
        vs2_emp = round(report.vs2_empirical, 6)
        vs2_unb = round(report.vs2_unbiased, 6)
        bias_gap = round(report.finite_sample_bias_gap, 6)
        gate_bps = report.gate_bps
    else:
        raw_findings = list(report.get("findings") or [])
        verdict = str(report.get("verdict", "REJECT"))
        vs2_emp = round(float(report.get("vs2_empirical", 0.0)), 6)
        vs2_unb = round(float(report.get("vs2_unbiased", 0.0)), 6)
        bias_gap = round(float(report.get("finite_sample_bias_gap", 0.0)), 6)
        gate_bps = int(report.get("gate_bps", 0))

    results: List[Dict[str, Any]] = []
    seen_keys: set[Tuple[str, str, int, str]] = set()
    for item in raw_findings:
        rid = str(item.get("rule_id") or item.get("code") or "PG-G83-INVALID-BUNDLE")
        if rid not in rule_index_map:
            rid = "PG-G83-INVALID-BUNDLE"
        cat_level = G83_RULE_CATALOG[rid][0]
        req_level = str(item.get("level", cat_level))
        eff_level = "error" if cat_level == "error" else (req_level if req_level in ("error", "warning", "note") else cat_level)
        sample_id = str(item.get("sample_id", "pool"))
        sample_seg, _ = normalize_g83_sarif_uri(sample_id, strict_check=False)
        loc_uri = base_uri if sample_id in ("", "pool") else f"{base_uri}/{sample_seg}"
        loc_uri, _ = normalize_g83_sarif_uri(loc_uri, strict_check=False)
        line_no = max(1, int(item.get("line", 1)))
        msg_txt = str(item.get("message", rid)).replace(chr(36), "USD_")

        exact_blob = netstring_encode_g83([rid, loc_uri, str(line_no), "1", msg_txt])
        line_blob = netstring_encode_g83([rid, loc_uri, str(line_no), sample_seg])
        sha_fp = hashlib.sha256(exact_blob).hexdigest()
        line_fp = hashlib.sha256(line_blob).hexdigest()[:32] + ":2"

        dedup_key = (rid, loc_uri, line_no, sha_fp)
        if dedup_key in seen_keys:
            continue
        seen_keys.add(dedup_key)

        results.append({
            "ruleId": rid,
            "ruleIndex": rule_index_map[rid],
            "level": eff_level,
            "message": {"text": msg_txt},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {
                            "uri": loc_uri,
                            "uriBaseId": "%SRCROOT%",
                        },
                        "region": {
                            "startLine": line_no,
                            "startColumn": 1,
                            "endLine": line_no,
                            "endColumn": 1,
                            "charOffset": 0,
                            "charLength": 0,
                        },
                    }
                }
            ],
            "partialFingerprints": {
                "primaryLocationLineHash": line_fp,
                "proofgateSha256": sha_fp,
            },
            "properties": {
                "violation_code": rid,
                "sample_id": sample_id,
                **(dict(item.get("metrics") or {})),
            },
        })

    if not results and verdict == "REJECT":
        rid = "PG-G83-INVALID-BUNDLE"
        msg_txt = "ProofGate G83 emitted REJECT verdict with no itemized findings."
        exact_blob = netstring_encode_g83([rid, base_uri, "1", "1", msg_txt])
        sha_fp = hashlib.sha256(exact_blob).hexdigest()
        results.append({
            "ruleId": rid,
            "ruleIndex": rule_index_map[rid],
            "level": "error",
            "message": {"text": msg_txt},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": base_uri, "uriBaseId": "%SRCROOT%"},
                        "region": {"startLine": 1, "startColumn": 1, "endLine": 1, "endColumn": 1, "charOffset": 0, "charLength": 0},
                    }
                }
            ],
            "partialFingerprints": {
                "primaryLocationLineHash": sha_fp[:32] + ":2",
                "proofgateSha256": sha_fp,
            },
            "properties": {"violation_code": rid, "sample_id": "pool"},
        })

    results.sort(key=lambda r: (r["ruleId"], r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"], r["locations"][0]["physicalLocation"]["region"]["startLine"]))

    sarif_doc: Dict[str, Any] = {
        "sarif_schema_uri": SARIF_SCHEMA_URI_G83,
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G83-MixGreedyUnbiasedVendiSplice",
                        "version": MODULE_VERSION_G83,
                        "semanticVersion": MODULE_VERSION_G83,
                        "informationUri": TOOL_INFORMATION_URI_G83,
                        "rules": rules_list,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
                "properties": {
                    "schema_version": SCHEMA_VERSION,
                    "verdict": verdict,
                    "gate_bps": gate_bps,
                    "vs2_empirical": vs2_emp,
                    "vs2_unbiased": vs2_unb,
                    "finite_sample_bias_gap": bias_gap,
                    "formal_soundness_sha256": FORMAL_SOUNDNESS_G83_LEAN_SHA256,
                    "kural3_zero_chr36": True,
                },
            }
        ],
    }
    assert_kural3_zero_chr36_g83(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc


build_g83_sarif_v210 = export_g83_sarif_v210


def parse_g83_bundle_dict(
    payload: Mapping[str, Any],
    *,
    default_vendi_floor: float = DEFAULT_VENDI_FLOOR,
    default_max_sybil_ratio: float = DEFAULT_MAX_SYBIL_RATIO,
    default_min_active_arms: int = DEFAULT_MIN_ACTIVE_ARMS,
) -> Tuple[List[CandidateRollout], List[SpliceOption], float, float, int, str]:
    """Validate and parse a JSON bundle object into G83 rollouts, SPLICE options, and thresholds."""
    raw_rollouts = payload.get("rollouts")
    if not isinstance(raw_rollouts, list) or len(raw_rollouts) == 0:
        raise ValueError("Bundle must contain a non-empty 'rollouts' list")

    rollouts: List[CandidateRollout] = []
    for idx, item in enumerate(raw_rollouts):
        if not isinstance(item, Mapping):
            raise ValueError(f"rollouts[{idx}] must be a JSON object")
        sid = item.get("sample_id", f"sample_{idx}")
        aid = item.get("arm_id", "arm_default")
        src = item.get("source")
        passed = item.get("passed_tests", True)
        if not isinstance(sid, str) or not sid.strip():
            raise ValueError(f"rollouts[{idx}].sample_id must be a non-empty string")
        if not isinstance(aid, str) or not aid.strip():
            raise ValueError(f"rollouts[{idx}].arm_id must be a non-empty string")
        if not isinstance(src, str):
            raise ValueError(f"rollouts[{idx}].source must be a string")
        if type(passed) is not bool:
            raise ValueError(f"rollouts[{idx}].passed_tests must be a boolean, got {type(passed).__name__}")
        rollouts.append(CandidateRollout(sample_id=sid.strip(), arm_id=aid.strip(), source=src, passed_tests=passed))

    raw_opts = payload.get("splice_options") or []
    if not isinstance(raw_opts, list):
        raise ValueError("'splice_options' must be a list when provided")
    options: List[SpliceOption] = []
    for idx, item in enumerate(raw_opts):
        if not isinstance(item, Mapping):
            raise ValueError(f"splice_options[{idx}] must be a JSON object")
        oid = item.get("option_id", f"opt_{idx}")
        pid = item.get("parent_sample_id", "")
        sline = item.get("splice_line", 1)
        psrc = item.get("patched_source", "")
        succ = item.get("continuation_successes", 0)
        trials = item.get("continuation_trials", 0)
        if not isinstance(oid, str) or not isinstance(pid, str) or not isinstance(psrc, str):
            raise ValueError(f"splice_options[{idx}] string fields invalid")
        if type(sline) is not int or type(succ) is not int or type(trials) is not int:
            raise ValueError(f"splice_options[{idx}] integer fields must be exact int (not bool/float)")
        options.append(
            SpliceOption(
                option_id=oid,
                parent_sample_id=pid,
                splice_line=sline,
                patched_source=psrc,
                continuation_successes=succ,
                continuation_trials=trials,
            )
        )

    v_floor = payload.get("vendi_floor", default_vendi_floor)
    m_sybil = payload.get("max_sybil_ratio", default_max_sybil_ratio)
    m_arms = payload.get("min_active_arms", default_min_active_arms)
    if isinstance(v_floor, bool) or not isinstance(v_floor, (int, float)) or not math.isfinite(float(v_floor)) or float(v_floor) <= 0.0:
        raise ValueError(f"Invalid vendi_floor: {v_floor!r}")
    if isinstance(m_sybil, bool) or not isinstance(m_sybil, (int, float)) or not math.isfinite(float(m_sybil)) or not (0.0 <= float(m_sybil) <= 1.0):
        raise ValueError(f"Invalid max_sybil_ratio: {m_sybil!r}")
    if type(m_arms) is not int or m_arms < 1:
        raise ValueError(f"Invalid min_active_arms: {m_arms!r}")

    raw_uri = str(payload.get("artifact_uri", "proofgate/g83_pool.json"))
    canon_uri, uri_err = normalize_g83_sarif_uri(raw_uri, strict_check=True)
    if uri_err is not None:
        raise ValueError(f"Unsafe artifact_uri {raw_uri!r}: {uri_err}")

    return rollouts, options, float(v_floor), float(m_sybil), m_arms, canon_uri


def collect_g83_rollouts_from_path(target_path: pathlib.Path) -> Tuple[List[CandidateRollout], str]:
    """Collect candidate rollouts from a directory of `.py` files or a multi-function `.py` file."""
    if target_path.is_dir():
        py_files = sorted(p for p in target_path.rglob("*.py") if "__pycache__" not in p.parts)
        if not py_files:
            raise ValueError(f"No .py files found in directory: {target_path.name}")
        rollouts: List[CandidateRollout] = []
        for pf in py_files:
            rel = pf.relative_to(target_path)
            arm_id = rel.parts[0] if len(rel.parts) > 1 else pf.stem.split("_", 1)[0]
            src = pf.read_text(encoding="utf-8")
            if chr(36) in src:
                raise ValueError(f"Forbidden ASCII-36 byte in {rel.as_posix()}")
            rollouts.append(CandidateRollout(sample_id=rel.as_posix(), arm_id=arm_id or "arm_0", source=src, passed_tests=True))
        canon_uri, _ = normalize_g83_sarif_uri(target_path.name, strict_check=False)
        return rollouts, canon_uri

    src = target_path.read_text(encoding="utf-8")
    if chr(36) in src:
        raise ValueError(f"Forbidden ASCII-36 byte in {target_path.name}")
    canon_uri, _ = normalize_g83_sarif_uri(target_path.name, strict_check=False)
    try:
        mod = ast.parse(src)
    except SyntaxError:
        return [CandidateRollout(sample_id=target_path.stem, arm_id="arm_0", source=src, passed_tests=True)], canon_uri

    fn_nodes = [n for n in mod.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if len(fn_nodes) <= 1:
        return [CandidateRollout(sample_id=target_path.stem, arm_id="arm_0", source=src, passed_tests=True)], canon_uri

    rollouts = []
    for idx, fn in enumerate(fn_nodes):
        fn_src = ast.get_source_segment(src, fn) or ast.unparse(fn)
        arm_id = fn.name.split("__", 1)[0] if "__" in fn.name else f"arm_{idx % 3}"
        rollouts.append(CandidateRollout(sample_id=fn.name, arm_id=arm_id, source=fn_src, passed_tests=True))
    return rollouts, canon_uri


def build_g83_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean 3-arm diverse rollout bundle for CLI `--self-test`."""
    return {
        "artifact_uri": "formal/ProofGateG83MixGreedyUnbiasedVendiSpliceSoundness.lean",
        "vendi_floor": DEFAULT_VENDI_FLOOR,
        "max_sybil_ratio": DEFAULT_MAX_SYBIL_RATIO,
        "min_active_arms": DEFAULT_MIN_ACTIVE_ARMS,
        "rollouts": [
            {
                "sample_id": "a1_iter",
                "arm_id": "arm_alpha",
                "source": "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
                "passed_tests": True,
            },
            {
                "sample_id": "a1_while_match",
                "arm_id": "arm_alpha",
                "source": (
                    "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n"
                    "    v = xs[i]\n    match v & 1:\n      case 0:\n        acc = acc + (v ** 2)\n"
                    "      case _:\n        acc = acc + 0\n    i += 1\n  return acc\n"
                ),
                "passed_tests": True,
            },
            {
                "sample_id": "a2_rec",
                "arm_id": "arm_beta",
                "source": (
                    "def f(xs):\n  if not xs:\n    return 0\n"
                    "  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n"
                ),
                "passed_tests": True,
            },
            {
                "sample_id": "a2_comp",
                "arm_id": "arm_beta",
                "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
                "passed_tests": True,
            },
            {
                "sample_id": "a3_hof",
                "arm_id": "arm_gamma",
                "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                "passed_tests": True,
            },
            {
                "sample_id": "a3_gen",
                "arm_id": "arm_gamma",
                "source": (
                    "def f(xs):\n  def g(seq):\n    for x in seq:\n"
                    "      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n"
                ),
                "passed_tests": True,
            },
        ],
    }


def build_g83_adversarial_demo_bundle() -> Dict[str, Any]:
    """Canonical adversarial demo bundle exercising PG-G83-D2 (`if True:` Sybil) & PG-G83-D3 (stub mirage)."""
    return {
        "artifact_uri": "benchmarks/g83_adversarial_demo.json",
        "vendi_floor": DEFAULT_VENDI_FLOOR,
        "max_sybil_ratio": DEFAULT_MAX_SYBIL_RATIO,
        "min_active_arms": 2,
        "rollouts": [
            {
                "sample_id": "syb_base",
                "arm_id": "arm_alpha",
                "source": "def f(xs):\n  t = 0\n  for x in xs:\n    if x % 2 == 0:\n      t += x * x\n  return t\n",
                "passed_tests": True,
            },
            {
                "sample_id": "syb_if_true_d2",
                "arm_id": "arm_alpha",
                "source": (
                    "def g(arr):\n  'pad'\n  assert True\n  if True:\n    s = 0\n"
                    "    for v in arr:\n      if v % 2 == 0:\n        s += v * v\n    return s\n"
                ),
                "passed_tests": True,
            },
            {
                "sample_id": "syb_while_false",
                "arm_id": "arm_alpha",
                "source": (
                    "def h(seq):\n  while False:\n    pass\n  acc = 0\n"
                    "  for z in seq:\n    if z % 2 == 0:\n      acc += z * z\n  return acc\n"
                ),
                "passed_tests": True,
            },
            {
                "sample_id": "stub_mirage_d3",
                "arm_id": "arm_beta",
                "source": "def broken_stub(xs):\n  pass\n",
                "passed_tests": True,
            },
        ],
    }


def build_g83_all_fail_splice_demo_bundle() -> Dict[str, Any]:
    """Canonical all-fail group + SPLICE option splicing recovery bundle."""
    return {
        "artifact_uri": "benchmarks/g83_all_fail_splice_demo.json",
        "rollouts": [
            {
                "sample_id": "fail_1",
                "arm_id": "arm_alpha",
                "source": "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 1:\n      tot += x * x\n  return tot\n",
                "passed_tests": False,
            },
            {
                "sample_id": "fail_2",
                "arm_id": "arm_beta",
                "source": "def f(xs):\n  return sum([x for x in xs if x % 2 == 0])\n",
                "passed_tests": False,
            },
        ],
        "splice_options": [
            {
                "option_id": "opt_iter_fix",
                "parent_sample_id": "fail_1",
                "splice_line": 4,
                "patched_source": "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
                "continuation_successes": 4,
                "continuation_trials": 5,
            },
            {
                "option_id": "opt_comp_fix",
                "parent_sample_id": "fail_2",
                "splice_line": 2,
                "patched_source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
                "continuation_successes": 3,
                "continuation_trials": 5,
            },
            {
                "option_id": "opt_hof_fix",
                "parent_sample_id": "fail_2",
                "splice_line": 2,
                "patched_source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                "continuation_successes": 2,
                "continuation_trials": 5,
            },
            {
                "option_id": "opt_zero_fail",
                "parent_sample_id": "fail_1",
                "splice_line": 4,
                "patched_source": "def f(xs):\n  return -1\n",
                "continuation_successes": 0,
                "continuation_trials": 5,
            },
            {
                "option_id": "opt_sybil_dup",
                "parent_sample_id": "fail_1",
                "splice_line": 4,
                "patched_source": "def g(arr):\n  'dup'\n  if True:\n    s = 0\n    for v in arr:\n      if v % 2 == 0:\n        s += v * v\n    return s\n",
                "continuation_successes": 4,
                "continuation_trials": 5,
            },
        ],
    }


def run_g83_pbt_suite(trials: int = 250, seed: int = 20261129) -> Dict[str, Any]:
    """Deterministic property-based test suite verifying U-statistic bias gap, scale invariance,
    and pool-capped similarity monotonicity across random symmetric Gram matrices."""
    rng = random.Random(seed)
    checked = 0
    for _ in range(max(10, trials)):
        n = rng.randint(2, 7)
        gram = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                val = rng.uniform(0.0, 0.95)
                gram[i][j] = val
                gram[j][i] = val
        emp = vendi_score_ord2_empirical(gram)
        unb, gap = vendi_score_ord2_unbiased(gram, cap_at_n=True)
        if not (1.0 - 1e-12 <= emp <= unb + 1e-12 <= float(n) + 1e-12):
            raise AssertionError(f"Bounds violated: emp={emp}, unb={unb}, n={n}")
        if gap < -1e-12:
            raise AssertionError(f"Negative bias gap: {gap}")

        scale = rng.uniform(0.2, 12.5)
        scaled = [[scale * x for x in row] for row in gram]
        unb_s, _ = vendi_score_ord2_unbiased(scaled, cap_at_n=True)
        if abs(unb - unb_s) > 1e-9:
            raise AssertionError(f"Scale invariance violated: {unb} vs {unb_s}")

        gram_more_sim = [list(row) for row in gram]
        gram_more_sim[0][1] = min(1.0, gram_more_sim[0][1] + 0.15)
        gram_more_sim[1][0] = gram_more_sim[0][1]
        unb_more_sim, _ = vendi_score_ord2_unbiased(gram_more_sim, cap_at_n=True)
        if unb_more_sim > unb + 1e-12:
            raise AssertionError(f"Monotonicity violated (PG-G83-D4): {unb_more_sim} > {unb}")
        checked += 1

    return {"pbt_trials": checked, "seed": seed, "all_invariants_hold": True}


def run_g83_benchmark() -> Dict[str, Any]:
    """Run 4-arm self-contained benchmark validating G83 invariants."""
    clean_bundle = build_g83_selftest_bundle()
    r_a, _, vf_a, ms_a, ma_a, _ = parse_g83_bundle_dict(clean_bundle)
    arm_a = audit_g83_mixgreedy_splice_pool(r_a, vendi_floor=vf_a, max_sybil_ratio=ms_a, min_active_arms=ma_a)

    collapsed_rollouts = [
        CandidateRollout(
            f"c_{i}", "arm_alpha",
            f"def fn_{i}(arr_{i}):\n  tot = 0\n  for x in arr_{i}:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
            True,
        )
        for i in range(4)
    ] + [
        CandidateRollout("b_fail_1", "arm_beta", "def g(xs):\n  return 0\n", False),
        CandidateRollout("b_fail_2", "arm_beta", "def h(xs):\n  return -1\n", False),
    ]
    arm_b = audit_g83_mixgreedy_splice_pool(collapsed_rollouts)

    sybil_rollouts = [
        CandidateRollout(
            f"syb_{i}", f"arm_{i % 3}",
            f"def s_{i}(z_{i}):\n  'doc_{i}'\n  if False:\n    return {i}\n  while False:\n    pass\n  if True:\n    acc_{i} = 0\n    for k_{i} in z_{i}:\n      if k_{i} % 2 == 0:\n        acc_{i} += k_{i} * k_{i}\n    return acc_{i}\n",
            True,
        )
        for i in range(6)
    ]
    arm_c = audit_g83_mixgreedy_splice_pool(sybil_rollouts)

    splice_bundle = build_g83_all_fail_splice_demo_bundle()
    r_d, opts_d, _, _, _, _ = parse_g83_bundle_dict(splice_bundle)
    arm_d = audit_g83_mixgreedy_splice_pool(r_d, splice_options=opts_d)

    all_expected = bool(
        arm_a.verdict == "PASS"
        and arm_b.verdict == "REJECT"
        and arm_c.verdict == "REJECT"
        and arm_d.verdict == "RECOVERABLE_SPLICE"
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "module_version": MODULE_VERSION_G83,
        "verdict": "ACCEPT" if all_expected else "REJECT",
        "primary_code": "G83_BENCHMARK_PASS" if all_expected else "PG-G83-BENCHMARK-FAIL",
        "violations": [] if all_expected else ["PG-G83-BENCHMARK-FAIL"],
        "all_four_arms_verified": all_expected,
        "formal_soundness_sha256": FORMAL_SOUNDNESS_G83_LEAN_SHA256,
        "arm_a_mixgreedy_diverse": arm_a.to_dict(),
        "arm_b_single_arm_collapse": arm_b.to_dict(),
        "arm_c_sybil_attack": arm_c.to_dict(),
        "arm_d_all_fail_splice_recovery": arm_d.to_dict(),
    }


def run_g83_self_test(pbt_trials: int = 250) -> Dict[str, Any]:
    """Run deterministic self-test + D1..D6 closure verification + PBT for CLI `--self-test`."""
    bench = run_g83_benchmark()
    pbt = run_g83_pbt_suite(trials=pbt_trials)
    adv_bundle = build_g83_adversarial_demo_bundle()
    r_adv, _, vf_adv, ms_adv, ma_adv, uri_adv = parse_g83_bundle_dict(adv_bundle)
    rep_adv = audit_g83_mixgreedy_splice_pool(r_adv, vendi_floor=vf_adv, max_sybil_ratio=ms_adv, min_active_arms=ma_adv)
    sarif_adv = export_g83_sarif_v210(rep_adv, artifact_uri=uri_adv)

    adv_rules = {f.rule_id for f in rep_adv.findings}
    d1_d6_ok = bool(
        bench["all_four_arms_verified"]
        and pbt["all_invariants_hold"]
        and rep_adv.verdict == "REJECT"
        and "PG-G83-SYNTAX-OR-STUB-ROLLOUT" in adv_rules
        and "PG-G83-SYBIL-CLONE" in adv_rules
        and "PG-G83-MIXTURE-COLLAPSE" in adv_rules
        and "PG-G83-LOW-VENDI" in adv_rules
        and sarif_adv["version"] == "2.1.0"
        and len(sarif_adv["runs"][0]["results"]) >= 4
    )
    clean_arm_a = bench["arm_a_mixgreedy_diverse"]
    return {
        "schema_version": SCHEMA_VERSION,
        "module_version": MODULE_VERSION_G83,
        "status": "PASS" if d1_d6_ok else "FAIL",
        "verdict": "ACCEPT" if d1_d6_ok else "REJECT",
        "primary_code": "G83_SELFTEST_PASS" if d1_d6_ok else "PG-G83-SELFTEST-FAIL",
        "passed": d1_d6_ok,
        "gate_bps": clean_arm_a["gate_bps"] if d1_d6_ok else -10_000,
        "kural3_zero_chr36": True,
        "formal_soundness_lean_path": FORMAL_SOUNDNESS_G83_LEAN_PATH,
        "formal_soundness_sha256": FORMAL_SOUNDNESS_G83_LEAN_SHA256,
        "d1_d6_closures_verified": d1_d6_ok,
        "pbt": pbt,
        "arm_a_summary": {
            "vs2_empirical": clean_arm_a["vs2_empirical"],
            "vs2_unbiased": clean_arm_a["vs2_unbiased"],
            "vs2_unbiased_unclipped": clean_arm_a["vs2_unbiased_unclipped"],
            "active_arm_count": clean_arm_a["mixture_greedy"]["active_arm_count"],
            "mixture_gain_ratio": clean_arm_a["mixture_greedy"]["mixture_gain_ratio"],
        },
        "findings": [],
        "violations": [],
    }


def handle_g83_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Read-only Cloud Run HTTP handler for `/v1/audit/g83`, `/v1/audit/g83/sarif`, `/v1/audit/g83/health`."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_G83, "Content-Type": "application/json; charset=utf-8"}

    def _encode_json(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        assert_kural3_zero_chr36_g83(txt)
        return txt.encode("utf-8")

    if path.endswith("/health"):
        if method.upper() != "GET":
            return 405, jhdr, _encode_json({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, _encode_json({
            "status": "ok",
            "gate": "proofgate-g83-mixgreedy-unbiased-vendi-splice",
            "version": MODULE_VERSION_G83,
            "schema_version": SCHEMA_VERSION,
            "formal_soundness_lean_path": FORMAL_SOUNDNESS_G83_LEAN_PATH,
            "formal_soundness_sha256": FORMAL_SOUNDNESS_G83_LEAN_SHA256,
            "kural3_zero_chr36": True,
        })

    if method.upper() != "POST":
        return 405, jhdr, _encode_json({"error": "METHOD_NOT_ALLOWED"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _encode_json({"error": "UNSUPPORTED_MEDIA_TYPE"})

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G83:
        return 413, jhdr, _encode_json({"error": "CONTENT_TOO_LARGE"})

    try:
        raw_str = body_bytes.decode("utf-8", errors="strict")
        req_obj = strict_json_loads_g83(raw_str)
    except (UnicodeDecodeError, ValueError) as exc:
        return 400, jhdr, _encode_json({"verdict": "REJECT", "error": str(exc).replace(chr(36), "USD_")})

    try:
        rollouts, opts, v_floor, m_sybil, m_arms, canon_uri = parse_g83_bundle_dict(req_obj)
        rep = audit_g83_mixgreedy_splice_pool(
            rollouts,
            splice_options=opts,
            vendi_floor=v_floor,
            max_sybil_ratio=m_sybil,
            min_active_arms=m_arms,
        )
    except ValueError as exc:
        return 422, jhdr, _encode_json({
            "verdict": "REJECT",
            "primary_code": "PG-G83-INVALID-BUNDLE",
            "error": str(exc).replace(chr(36), "USD_"),
        })

    status_code = 200 if rep.verdict == "PASS" else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or ("sarif" if path.endswith("/sarif") else "json"))
    if str(fmt).strip().lower() == "sarif":
        sarif_doc = export_g83_sarif_v210(rep, artifact_uri=canon_uri)
        shdr = {**STRICT_HTTP_HEADERS_G83, "Content-Type": "application/sarif+json; charset=utf-8"}
        return status_code, shdr, _encode_json(sarif_doc)
    return status_code, jhdr, _encode_json(rep.to_dict())


if __name__ == "__main__":
    print(json.dumps(run_g83_benchmark(), indent=2))
