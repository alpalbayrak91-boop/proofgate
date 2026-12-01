# SPDX-License-Identifier: MIT
"""ProofGate G77 (v0.77.0) Package Module: SemantEq-ProofAudit, Entailment-Graph Frontier & Residue,
AuXSpec Executable-Postcondition Agreement, Zero-Preserving Vendi VS_2/VAS_2, CLI (check-g77),
and Cloud Run HTTP (/v1/audit/g77, /v1/audit/g77/sarif, /v1/audit/g77/health) Gate.

Grounded in live 2026 arXiv literature:
- SemantEq (Li et al., arXiv:2610.32919v1): proof-term audit rejecting P <-> True <-> Q bypasses.
- Safe Autoformalization with Entailment Graphs (Acar & Goldweber, arXiv:2611.31571v1):
  sufficient/necessary frontiers and exact ambiguity residue.
- AuXSpec (Wang et al., arXiv:2611.21421v1): executable postcondition agreement scoring.
- Zero-preserving Vendi VS_2 (>= 3.0) + exact O(N) LOO VAS_2 + dyadic clone guard
  (closing DEADEND-K4-TVG-V30-VAS2-DYADIC-POSITIVE-PARADOX-20261128).
Zero external dependencies. KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, unquote, urlparse

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

VERSION = "0.77.0"
SCHEMA_G77 = "proofgate.audit.g77_semanteq_auxspec_eg_vendi.v0_77"
DYADIC_CLONE_SIM_THRESHOLD = 0.90
VENDI_VS2_SHOWCASE_THRESHOLD = 3.0
FORMAL_SOUNDNESS_LEAN_PATH = "formal/ProofGateG77SemantEqFrontierSoundness.lean"
FORMAL_SOUNDNESS_LEAN_SHA256 = "6136fd45fd637011862e4cb9458c6f813b7e12d48659c18eba050df7b19fa076"

STRICT_HTTP_HEADERS_G77: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}
MAX_HTTP_BODY_BYTES_G77 = 262_144

_UNSOUND_TOKENS = (
    ("PG77-UNSOUND-SORRY", re.compile(r"\bsorry\b")),
    ("PG77-UNSOUND-ADMIT", re.compile(r"\badmit\b")),
    ("PG77-UNSOUND-AXIOM", re.compile(r"\baxiom\b")),
    ("PG77-UNSOUND-NATIVE-DECIDE", re.compile(r"\bnative_decide\b")),
    ("PG77-UNSOUND-IMPLEMENTED-BY", re.compile(r"\bimplemented_by\b")),
)

_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

G77_RULE_CATALOG: Tuple[Tuple[str, str, str], ...] = (
    ("PG77-UNSOUND-SORRY", "error", "Lean proof term contains unsound 'sorry' token."),
    ("PG77-UNSOUND-ADMIT", "error", "Lean proof term contains unsound 'admit' token."),
    ("PG77-UNSOUND-AXIOM", "error", "Lean proof term introduces custom 'axiom'."),
    ("PG77-UNSOUND-NATIVE-DECIDE", "error", "Lean proof term relies on unverified 'native_decide'."),
    ("PG77-UNSOUND-IMPLEMENTED-BY", "error", "Lean proof term uses unsafe 'implemented_by'."),
    ("PG77-SEMANTEQ-PROPEXT-DETOUR", "error", "SemantEq True-detour via propext / Iff.of_eq / eq_true."),
    ("PG77-SEMANTEQ-MP-IGNORES-HYP", "error", "SemantEq forward direction (mp) ignores its hypothesis binder."),
    ("PG77-SEMANTEQ-MPR-IGNORES-HYP", "error", "SemantEq reverse direction (mpr) ignores its hypothesis binder."),
    ("PG77-SEMANTEQ-UNRECOGNIZED-TERM", "warning", "SemantEq proof term has unrecognized bidirectional structure."),
    ("PG77-EG-AMBIGUITY-RESIDUE", "error", "Entailment-Graph ambiguity residue is non-empty."),
    ("PG77-EG-NOT-BRACKETED", "error", "Entailment-Graph frontiers fail to bracket the target mask."),
    ("PG77-AUXSPEC-DISAGREEMENT", "error", "AuXSpec executable postcondition disagrees with oracle."),
    ("PG77-AUXSPEC-EMPTY-OR-MISMATCH", "error", "AuXSpec candidate/oracle truth table is empty or length-mismatched."),
    ("PG77-VENDI-NONFINITE-VECTOR", "error", "Vendi pool contains non-finite (NaN/Inf) or malformed vector values."),
    ("PG77-VENDI-VS2-BELOW-THRESHOLD", "error", "Zero-preserving Vendi VS_2 falls below required threshold."),
    ("PG77-VENDI-DYADIC-CLONE", "error", "Dyadic clone guard flagged near-clone or non-positive LOO VAS_2."),
    ("PG77-EMPTY-BUNDLE", "error", "G77 audit bundle contains no auditable pillars."),
    ("PG77-SARIF-INVALID-URI", "error", "SARIF artifact URI failed fail-closed traversal/scheme validation."),
)

_RULE_LOOKUP: Dict[str, Tuple[str, str]] = {rid: (lvl, desc) for rid, lvl, desc in G77_RULE_CATALOG}


@dataclass(frozen=True)
class SemantEqAuditResult:
    verdict: str  # ACCEPTED | REJECTED_TRUE_DETOUR | REJECTED_UNSOUND | REJECTED_MALFORMED
    mp_uses_hyp: bool
    mpr_uses_hyp: bool
    findings: tuple[str, ...]
    proof_style: str


@dataclass(frozen=True)
class EntailmentFrontierResult:
    sufficient_frontier: tuple[str, ...]
    necessary_frontier: tuple[str, ...]
    sufficient_union_mask: int
    necessary_inter_mask: int
    ambiguity_residue_mask: int
    is_unambiguous: bool
    is_bracketed: bool


@dataclass(frozen=True)
class AuXSpecAgreementResult:
    spec_id: str
    tp: int
    tn: int
    fp: int
    fn: int
    accuracy: float
    f1: float
    exact_match: bool


@dataclass(frozen=True)
class DyadicVendiReport:
    n_items: int
    vs2: float
    vas2_linear: tuple[float, ...]
    max_other_sim: tuple[float, ...]
    flagged_clones: tuple[int, ...]
    passes_vs2_threshold: bool


def assert_kural3_zero_chr36_g77(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal chr(36) detected in ProofGate G77 output")


def strict_json_loads_g77(raw_text: str) -> Any:
    """RFC 8259 strict JSON loader rejecting NaN/Infinity and duplicate object keys."""

    def _reject_const(token: str) -> Any:
        raise ValueError(f"Non-standard JSON constant rejected: {token}")

    def _reject_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            obj[k] = v
        return obj

    return json.loads(raw_text, parse_constant=_reject_const, object_pairs_hook=_reject_dups)


def normalize_g77_sarif_uri(uri: str) -> Tuple[Optional[str], Optional[str]]:
    """Fail-closed SARIF artifact URI normalizer blocking traversal, schemes, and double-encoding."""
    if not isinstance(uri, str) or not uri.strip():
        return None, "REJECT_SARIF_EMPTY_URI"
    raw = uri.strip()
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in raw):
        return None, "REJECT_SARIF_CONTROL_CHAR"
    low = raw.lower()
    if low.startswith(("javascript:", "data:", "file:", "http:", "https:")):
        return None, "REJECT_SARIF_FORBIDDEN_SCHEME"
    if "%2e" in low or "%2f" in low or "%5c" in low or "%00" in low or "%25" in low:
        return None, "REJECT_SARIF_ENCODED_TRAVERSAL"
    decoded = unquote(raw)
    if decoded != raw and (".." in decoded or "/" in decoded or "\\" in decoded or "\x00" in decoded):
        return None, "REJECT_SARIF_ENCODED_TRAVERSAL"
    norm = raw.replace("\\", "/")
    if norm.startswith("/") or (len(norm) >= 2 and norm[1] == ":"):
        return None, "REJECT_SARIF_ABSOLUTE_URI"
    segs: List[str] = []
    for seg in norm.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        segs.append(seg)
    if not segs:
        return None, "REJECT_SARIF_EMPTY_CANONICAL_URI"
    return "/".join(segs), None


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 line comments (--), nested block comments (/- ... -/), char literals, and string literals."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        if ch == "'" and i + 2 < n:
            if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append(" ")
                i += 4
                continue
            if src[i + 1] != "'" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_top_level(text: str, sep: str = ",") -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
    depth_p = depth_b = depth_c = depth_a = 0
    for ch in text:
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif ch == "\u27e8":
            depth_a += 1
        elif ch == "\u27e9":
            depth_a = max(0, depth_a - 1)
        if ch == sep and depth_p == 0 and depth_b == 0 and depth_c == 0 and depth_a == 0:
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _check_lambda_uses_hyp(expr: str) -> bool:
    """Return True iff a Lean directional proof term actually consumes its hypothesis."""
    s = expr.strip()
    if not s:
        return False
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth == 0 and idx < len(s) - 1:
                balanced = False
                break
        if balanced:
            s = s[1:-1].strip()
        else:
            break

    if s in {"id", "And.symm", "Or.symm", "Iff.mp", "Iff.mpr", "Not.mt", "not_not.mp", "not_not.mpr"}:
        return True
    if re.fullmatch(r"[A-Za-z0-9_.' ]*\.(mp|mpr|symm)", s):
        return True
    m = re.match(r"^fun\s+\(?([A-Za-z_][A-Za-z0-9_']*)\b[^=]*=>\s*(.+)\Z", s, flags=re.DOTALL)
    if m:
        binder, body = m.group(1), m.group(2).strip()
        if binder == "_":
            return False
        body_tokens = _IDENT_RE.findall(body)
        return binder in body_tokens
    if s.startswith("by ") or s.startswith("by\n"):
        body = s[2:].strip()
        m_intro = re.match(r"^(?:intro|rintro)\s+([A-Za-z_][A-Za-z0-9_']*)\b[;\n\s]*(.+)\Z", body, flags=re.DOTALL)
        if m_intro:
            binder, rest = m_intro.group(1), m_intro.group(2).strip()
            if binder == "_":
                return False
            return binder in _IDENT_RE.findall(rest)
        if re.search(r"\b(assumption|tauto|rfl)\b", body):
            return True
        return False
    if "Function.const" in s or "True.intro" in s:
        return False
    return False


def audit_semanteq_proof_term(lean_src: str) -> SemantEqAuditResult:
    """Audit a Lean 4 bidirectional equivalence proof term (P <-> Q) per SemantEq-ProofAudit."""
    clean = strip_lean_comments_and_strings(lean_src).strip()
    findings: list[str] = []
    for code, pat in _UNSOUND_TOKENS:
        if pat.search(clean):
            findings.append(code)
    if findings:
        return SemantEqAuditResult(
            verdict="REJECTED_UNSOUND",
            mp_uses_hyp=False,
            mpr_uses_hyp=False,
            findings=tuple(findings),
            proof_style="unsound",
        )

    if ":=" in clean:
        proof_body = clean.rsplit(":=", 1)[1].strip()
    else:
        proof_body = clean

    if re.search(r"\b(propext|Iff\.of_eq|eq_true)\b", proof_body):
        return SemantEqAuditResult(
            verdict="REJECTED_TRUE_DETOUR",
            mp_uses_hyp=False,
            mpr_uses_hyp=False,
            findings=("PG77-SEMANTEQ-PROPEXT-DETOUR",),
            proof_style="propext_detour",
        )

    if re.fullmatch(
        r"(?:Iff\.rfl|rfl|and_comm|or_comm|not_not|Iff\.symm\s+\S+|Iff\.trans\s+.+)",
        proof_body,
        flags=re.DOTALL,
    ):
        return SemantEqAuditResult(
            verdict="ACCEPTED",
            mp_uses_hyp=True,
            mpr_uses_hyp=True,
            findings=(),
            proof_style="structural_combinator",
        )

    m_ang = re.search(r"\u27e8(.+)\u27e9", proof_body, flags=re.DOTALL)
    if m_ang:
        parts = _split_top_level(m_ang.group(1), ",")
        if len(parts) == 2:
            mp_ok = _check_lambda_uses_hyp(parts[0])
            mpr_ok = _check_lambda_uses_hyp(parts[1])
            detour_findings: list[str] = []
            if not mp_ok:
                detour_findings.append("PG77-SEMANTEQ-MP-IGNORES-HYP")
            if not mpr_ok:
                detour_findings.append("PG77-SEMANTEQ-MPR-IGNORES-HYP")
            return SemantEqAuditResult(
                verdict="ACCEPTED" if (mp_ok and mpr_ok) else "REJECTED_TRUE_DETOUR",
                mp_uses_hyp=mp_ok,
                mpr_uses_hyp=mpr_ok,
                findings=tuple(detour_findings),
                proof_style="iff_angle_ctor",
            )

    m_intro = re.search(r"\bIff\.intro\s+(.+)\Z", proof_body, flags=re.DOTALL)
    if m_intro:
        rest = m_intro.group(1).strip()
        args: list[str] = []
        i = 0
        n = len(rest)
        while i < n and len(args) < 2:
            while i < n and rest[i].isspace():
                i += 1
            if i >= n:
                break
            if rest[i] == "(":
                depth = 0
                start = i
                while i < n:
                    if rest[i] == "(":
                        depth += 1
                    elif rest[i] == ")":
                        depth -= 1
                        if depth == 0:
                            i += 1
                            break
                    i += 1
                args.append(rest[start:i].strip())
            else:
                start = i
                while i < n and not rest[i].isspace():
                    i += 1
                args.append(rest[start:i].strip())
        if len(args) == 2:
            mp_ok = _check_lambda_uses_hyp(args[0])
            mpr_ok = _check_lambda_uses_hyp(args[1])
            detour_findings = []
            if not mp_ok:
                detour_findings.append("PG77-SEMANTEQ-MP-IGNORES-HYP")
            if not mpr_ok:
                detour_findings.append("PG77-SEMANTEQ-MPR-IGNORES-HYP")
            return SemantEqAuditResult(
                verdict="ACCEPTED" if (mp_ok and mpr_ok) else "REJECTED_TRUE_DETOUR",
                mp_uses_hyp=mp_ok,
                mpr_uses_hyp=mpr_ok,
                findings=tuple(detour_findings),
                proof_style="iff_intro",
            )

    return SemantEqAuditResult(
        verdict="REJECTED_MALFORMED",
        mp_uses_hyp=False,
        mpr_uses_hyp=False,
        findings=("PG77-SEMANTEQ-UNRECOGNIZED-TERM",),
        proof_style="unknown",
    )


def compute_entailment_frontiers_and_residue(
    target_mask: int,
    candidates: Mapping[str, int],
    universe_mask: int,
) -> EntailmentFrontierResult:
    """Compute Sufficient Frontier, Necessary Frontier, and Ambiguity Residue (arXiv:2611.31571v1)."""
    t = int(target_mask) & int(universe_mask)
    u = int(universe_mask)
    norm_cands = {str(k): (int(v) & u) for k, v in candidates.items()}

    suff_all = {k: v for k, v in norm_cands.items() if (v & ~t) == 0}
    nec_all = {k: v for k, v in norm_cands.items() if (t & ~v) == 0}

    suff_frontier: list[str] = []
    for k, v in sorted(suff_all.items()):
        dominated = any(
            (k2 != k) and ((v & ~v2) == 0) and (v != v2 or k2 < k)
            for k2, v2 in suff_all.items()
        )
        if not dominated:
            suff_frontier.append(k)

    nec_frontier: list[str] = []
    for k, v in sorted(nec_all.items()):
        dominated = any(
            (k2 != k) and ((v2 & ~v) == 0) and (v != v2 or k2 < k)
            for k2, v2 in nec_all.items()
        )
        if not dominated:
            nec_frontier.append(k)

    suff_union = 0
    for k in suff_frontier:
        suff_union |= suff_all[k]

    nec_inter = u
    for k in nec_frontier:
        nec_inter &= nec_all[k]

    residue = nec_inter & (~suff_union & u)
    is_bracketed = ((suff_union & ~t) == 0) and ((t & ~nec_inter) == 0)
    return EntailmentFrontierResult(
        sufficient_frontier=tuple(suff_frontier),
        necessary_frontier=tuple(nec_frontier),
        sufficient_union_mask=suff_union,
        necessary_inter_mask=nec_inter,
        ambiguity_residue_mask=residue,
        is_unambiguous=(residue == 0 and is_bracketed),
        is_bracketed=is_bracketed,
    )


def evaluate_auxspec_agreement(
    spec_id: str,
    candidate_pred: Callable[[tuple[int, ...]], bool],
    oracle_pred: Callable[[tuple[int, ...]], bool],
    test_inputs: Iterable[tuple[int, ...]],
) -> AuXSpecAgreementResult:
    """Evaluate executable postcondition agreement against ground-truth oracle (arXiv:2611.21421v1)."""
    tp = tn = fp = fn = 0
    for inp in test_inputs:
        c_val = bool(candidate_pred(inp))
        o_val = bool(oracle_pred(inp))
        if c_val and o_val:
            tp += 1
        elif (not c_val) and (not o_val):
            tn += 1
        elif c_val and (not o_val):
            fp += 1
        else:
            fn += 1
    total = tp + tn + fp + fn
    acc = (tp + tn) / total if total > 0 else 0.0
    denom = 2 * tp + fp + fn
    f1 = (2 * tp) / denom if denom > 0 else (1.0 if total > 0 and fp == 0 and fn == 0 else 0.0)
    return AuXSpecAgreementResult(
        spec_id=spec_id,
        tp=tp,
        tn=tn,
        fp=fp,
        fn=fn,
        accuracy=acc,
        f1=f1,
        exact_match=(fp == 0 and fn == 0 and total > 0),
    )


def evaluate_auxspec_truth_table(
    spec_id: str,
    candidate_outputs: Sequence[bool],
    oracle_outputs: Sequence[bool],
) -> AuXSpecAgreementResult:
    """Zero-eval JSON-safe AuXSpec agreement over precomputed boolean truth vectors."""
    n = len(candidate_outputs)
    if n == 0 or n != len(oracle_outputs):
        return AuXSpecAgreementResult(
            spec_id=spec_id,
            tp=0,
            tn=0,
            fp=0,
            fn=0,
            accuracy=0.0,
            f1=0.0,
            exact_match=False,
        )
    return evaluate_auxspec_agreement(
        spec_id,
        lambda idx_t: bool(candidate_outputs[idx_t[0]]),
        lambda idx_t: bool(oracle_outputs[idx_t[0]]),
        [(i,) for i in range(n)],
    )


def cosine_similarity_matrix(vectors: Sequence[Sequence[float]]) -> list[list[float]]:
    """Zero-preserving cosine similarity matrix (DEADEND-K4-V1585 compliant)."""
    n = len(vectors)
    norms = [math.sqrt(sum(float(x) * float(x) for x in v)) for v in vectors]
    sim = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                sim[i][j] = 1.0
            elif norms[i] == 0.0 or norms[j] == 0.0:
                sim[i][j] = 0.0
            else:
                dot = sum(float(a) * float(b) for a, b in zip(vectors[i], vectors[j]))
                sim[i][j] = max(-1.0, min(1.0, dot / (norms[i] * norms[j])))
    return sim


def vendi_vs2(sim_matrix: Sequence[Sequence[float]]) -> float:
    """Order-2 Vendi Score VS_2 = N^2 / sum_{i,j} K_{ij}^2 (exact Frobenius form)."""
    n = len(sim_matrix)
    if n == 0:
        return 0.0
    frob_sq = sum(float(sim_matrix[i][j]) ** 2 for i in range(n) for j in range(n))
    if frob_sq <= 0.0:
        return 0.0
    return (n * n) / frob_sq


def exact_loo_vas2_linear(sim_matrix: Sequence[Sequence[float]]) -> list[float]:
    """Exact O(N^2) matrix / O(N) per-item LOO Vendi Anomaly Score VAS_2(i) = VS_2(K) - VS_2(K_{-i})."""
    n = len(sim_matrix)
    if n <= 1:
        return [0.0] * n
    row_sq = [sum(float(sim_matrix[i][j]) ** 2 for j in range(n)) for i in range(n)]
    frob_sq = sum(row_sq)
    full_vs2 = (n * n) / frob_sq
    out: list[float] = []
    for i in range(n):
        diag_sq = float(sim_matrix[i][i]) ** 2
        sub_frob_sq = frob_sq - 2.0 * row_sq[i] + diag_sq
        sub_vs2 = ((n - 1) ** 2) / sub_frob_sq if sub_frob_sq > 0.0 else 0.0
        out.append(full_vs2 - sub_vs2)
    return out


def audit_pool_vendi_and_dyadic_clones(
    vectors: Sequence[Sequence[float]],
    dyadic_threshold: float = DYADIC_CLONE_SIM_THRESHOLD,
    vs2_threshold: float = VENDI_VS2_SHOWCASE_THRESHOLD,
) -> DyadicVendiReport:
    """Compute VS_2, exact LOO VAS_2, and dyadic-clone guard (closes DEADEND-K4-TVG-V30)."""
    sim = cosine_similarity_matrix(vectors)
    n = len(sim)
    vs2 = vendi_vs2(sim)
    vas2 = exact_loo_vas2_linear(sim)
    max_other: list[float] = []
    flagged: list[int] = []
    for i in range(n):
        others = [sim[i][j] for j in range(n) if j != i]
        mo = max(others) if others else 0.0
        max_other.append(mo)
        if mo >= dyadic_threshold or (n > 2 and vas2[i] <= 0.0):
            flagged.append(i)
    return DyadicVendiReport(
        n_items=n,
        vs2=vs2,
        vas2_linear=tuple(vas2),
        max_other_sim=tuple(max_other),
        flagged_clones=tuple(flagged),
        passes_vs2_threshold=(vs2 >= vs2_threshold),
    )


def _validate_finite_vectors(vectors: Any) -> Tuple[Optional[List[List[float]]], Optional[str]]:
    if not isinstance(vectors, list) or not vectors:
        return None, "vectors must be a non-empty list of numeric lists"
    dim: Optional[int] = None
    cleaned: List[List[float]] = []
    for idx, row in enumerate(vectors):
        if not isinstance(row, list) or not row:
            return None, f"vector[{idx}] must be a non-empty list"
        if dim is None:
            dim = len(row)
        elif len(row) != dim:
            return None, f"vector[{idx}] dimension {len(row)} != {dim}"
        f_row: List[float] = []
        for val in row:
            if isinstance(val, bool) or not isinstance(val, (int, float)):
                return None, f"vector[{idx}] contains non-numeric entry"
            fv = float(val)
            if not math.isfinite(fv):
                return None, f"vector[{idx}] contains non-finite float"
            f_row.append(fv)
        cleaned.append(f_row)
    return cleaned, None


def audit_g77_bundle(
    req_obj: Mapping[str, Any],
    *,
    default_uri: str = FORMAL_SOUNDNESS_LEAN_PATH,
    dyadic_threshold: float = DYADIC_CLONE_SIM_THRESHOLD,
    vs2_threshold: float = VENDI_VS2_SHOWCASE_THRESHOLD,
) -> Dict[str, Any]:
    """Unified fail-closed ProofGate G77 bundle auditor across all 4 pillars."""
    raw_uri = str(req_obj.get("artifact_uri", default_uri))
    canon_uri, uri_err = normalize_g77_sarif_uri(raw_uri)
    use_uri = canon_uri or "formal/ProofGateG77SemantEqFrontierSoundness.lean"

    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    pillars_run = 0

    if uri_err is not None:
        violations.append("PG77-SARIF-INVALID-URI")
        findings.append({
            "rule_id": "PG77-SARIF-INVALID-URI",
            "level": "error",
            "uri": use_uri,
            "line": 1,
            "verdict": "REJECTED_MALFORMED",
            "message": f"Invalid artifact_uri: {uri_err}",
        })

    # Pillar 1: SemantEq-ProofAudit
    semanteq_reports: List[Dict[str, Any]] = []
    raw_entries: List[Tuple[str, str]] = []
    if isinstance(req_obj.get("lean_source"), str):
        raw_entries.append((use_uri, req_obj["lean_source"]))
    if isinstance(req_obj.get("lean_sources"), list):
        for idx, item in enumerate(req_obj["lean_sources"], start=1):
            if isinstance(item, Mapping) and isinstance(item.get("source"), str):
                e_uri_raw = str(item.get("uri", f"entry_{idx}.lean"))
                e_uri, e_err = normalize_g77_sarif_uri(e_uri_raw)
                if e_err is not None or e_uri is None:
                    violations.append("PG77-SARIF-INVALID-URI")
                    findings.append({
                        "rule_id": "PG77-SARIF-INVALID-URI",
                        "level": "error",
                        "uri": use_uri,
                        "line": idx,
                        "verdict": "REJECTED_MALFORMED",
                        "message": f"Entry {idx} invalid URI: {e_err}",
                    })
                    e_uri = use_uri
                raw_entries.append((e_uri, item["source"]))
            elif isinstance(item, str):
                raw_entries.append((use_uri, item))

    for idx, (e_uri, src_txt) in enumerate(raw_entries, start=1):
        pillars_run += 1
        res = audit_semanteq_proof_term(src_txt)
        semanteq_reports.append({
            "uri": e_uri,
            "verdict": res.verdict,
            "mp_uses_hyp": res.mp_uses_hyp,
            "mpr_uses_hyp": res.mpr_uses_hyp,
            "proof_style": res.proof_style,
            "findings": list(res.findings),
        })
        if res.verdict != "ACCEPTED":
            for rid in res.findings:
                violations.append(rid)
                lvl = _RULE_LOOKUP.get(rid, ("error", rid))[0]
                findings.append({
                    "rule_id": rid,
                    "level": lvl,
                    "uri": e_uri,
                    "line": idx,
                    "verdict": res.verdict,
                    "message": f"ProofGate G77 {res.verdict}: {rid}",
                })

    # Pillar 2: Entailment-Graph Frontiers & Ambiguity Residue
    eg_report: Optional[Dict[str, Any]] = None
    eg_in = req_obj.get("entailment")
    if isinstance(eg_in, Mapping):
        pillars_run += 1
        target_mask = int(eg_in.get("target_mask", 0))
        universe_mask = int(eg_in.get("universe_mask", 0))
        cands_raw = eg_in.get("candidates", {})
        cands_map = {str(k): int(v) for k, v in cands_raw.items()} if isinstance(cands_raw, Mapping) else {}
        eg_res = compute_entailment_frontiers_and_residue(target_mask, cands_map, universe_mask)
        eg_report = {
            "sufficient_frontier": list(eg_res.sufficient_frontier),
            "necessary_frontier": list(eg_res.necessary_frontier),
            "sufficient_union_mask": eg_res.sufficient_union_mask,
            "necessary_inter_mask": eg_res.necessary_inter_mask,
            "ambiguity_residue_mask": eg_res.ambiguity_residue_mask,
            "is_unambiguous": eg_res.is_unambiguous,
            "is_bracketed": eg_res.is_bracketed,
        }
        req_unambig = bool(eg_in.get("require_unambiguous", True))
        if not eg_res.is_bracketed:
            violations.append("PG77-EG-NOT-BRACKETED")
            findings.append({
                "rule_id": "PG77-EG-NOT-BRACKETED",
                "level": "error",
                "uri": use_uri,
                "line": 1,
                "verdict": "REJECTED_AMBIGUOUS",
                "message": "Entailment-Graph frontiers fail to bracket target_mask.",
            })
        if req_unambig and not eg_res.is_unambiguous:
            violations.append("PG77-EG-AMBIGUITY-RESIDUE")
            findings.append({
                "rule_id": "PG77-EG-AMBIGUITY-RESIDUE",
                "level": "error",
                "uri": use_uri,
                "line": 1,
                "verdict": "REJECTED_AMBIGUOUS",
                "message": f"Entailment-Graph non-empty ambiguity residue mask={eg_res.ambiguity_residue_mask}.",
            })

    # Pillar 3: AuXSpec Executable Postcondition Agreement (zero-eval truth vectors)
    aux_report: Optional[Dict[str, Any]] = None
    aux_in = req_obj.get("auxspec")
    if isinstance(aux_in, Mapping):
        pillars_run += 1
        spec_id = str(aux_in.get("spec_id", "auxspec_default"))
        cand_out = aux_in.get("candidate_outputs", [])
        orac_out = aux_in.get("oracle_outputs", [])
        if not isinstance(cand_out, list) or not isinstance(orac_out, list) or len(cand_out) == 0 or len(cand_out) != len(orac_out):
            violations.append("PG77-AUXSPEC-EMPTY-OR-MISMATCH")
            findings.append({
                "rule_id": "PG77-AUXSPEC-EMPTY-OR-MISMATCH",
                "level": "error",
                "uri": use_uri,
                "line": 1,
                "verdict": "REJECTED_AUXSPEC",
                "message": f"AuXSpec {spec_id}: candidate_outputs and oracle_outputs must be non-empty equal-length lists.",
            })
            aux_report = {"spec_id": spec_id, "exact_match": False, "error": "EMPTY_OR_MISMATCH"}
        else:
            aux_res = evaluate_auxspec_truth_table(spec_id, [bool(x) for x in cand_out], [bool(x) for x in orac_out])
            aux_report = {
                "spec_id": aux_res.spec_id,
                "tp": aux_res.tp,
                "tn": aux_res.tn,
                "fp": aux_res.fp,
                "fn": aux_res.fn,
                "accuracy": round(aux_res.accuracy, 6),
                "f1": round(aux_res.f1, 6),
                "exact_match": aux_res.exact_match,
            }
            req_exact = bool(aux_in.get("require_exact_match", True))
            if req_exact and not aux_res.exact_match:
                violations.append("PG77-AUXSPEC-DISAGREEMENT")
                findings.append({
                    "rule_id": "PG77-AUXSPEC-DISAGREEMENT",
                    "level": "error",
                    "uri": use_uri,
                    "line": 1,
                    "verdict": "REJECTED_AUXSPEC",
                    "message": f"AuXSpec {spec_id} disagreement: fp={aux_res.fp}, fn={aux_res.fn}, f1={aux_res.f1:.4f}.",
                })

    # Pillar 4: Zero-Preserving Vendi VS_2 + Exact O(N) LOO VAS_2 + Dyadic Clone Guard
    vendi_report: Optional[Dict[str, Any]] = None
    if "vectors" in req_obj and req_obj["vectors"] is not None:
        pillars_run += 1
        d_thr = float(req_obj.get("dyadic_threshold", dyadic_threshold))
        v_thr = float(req_obj.get("vs2_threshold", vs2_threshold))
        cleaned_vecs, vec_err = _validate_finite_vectors(req_obj["vectors"])
        if vec_err is not None or cleaned_vecs is None:
            violations.append("PG77-VENDI-NONFINITE-VECTOR")
            findings.append({
                "rule_id": "PG77-VENDI-NONFINITE-VECTOR",
                "level": "error",
                "uri": use_uri,
                "line": 1,
                "verdict": "REJECTED_VENDI",
                "message": f"Invalid Vendi vectors: {vec_err}",
            })
        else:
            v_rep = audit_pool_vendi_and_dyadic_clones(
                cleaned_vecs,
                dyadic_threshold=d_thr,
                vs2_threshold=v_thr,
            )
            vendi_report = {
                "n_items": v_rep.n_items,
                "vs2": round(v_rep.vs2, 6),
                "vas2_linear": [round(x, 6) for x in v_rep.vas2_linear],
                "max_other_sim": [round(x, 6) for x in v_rep.max_other_sim],
                "flagged_clones": list(v_rep.flagged_clones),
                "passes_vs2_threshold": v_rep.passes_vs2_threshold,
                "dyadic_threshold": d_thr,
                "vs2_threshold": v_thr,
            }
            if not v_rep.passes_vs2_threshold:
                violations.append("PG77-VENDI-VS2-BELOW-THRESHOLD")
                findings.append({
                    "rule_id": "PG77-VENDI-VS2-BELOW-THRESHOLD",
                    "level": "error",
                    "uri": use_uri,
                    "line": 1,
                    "verdict": "REJECTED_VENDI",
                    "message": f"Vendi VS_2={v_rep.vs2:.4f} < threshold {v_thr:.4f}.",
                })
            if v_rep.flagged_clones:
                violations.append("PG77-VENDI-DYADIC-CLONE")
                findings.append({
                    "rule_id": "PG77-VENDI-DYADIC-CLONE",
                    "level": "error",
                    "uri": use_uri,
                    "line": 1,
                    "verdict": "REJECTED_VENDI",
                    "message": f"Dyadic clone guard flagged indices={list(v_rep.flagged_clones)}.",
                })

    if pillars_run == 0:
        violations.append("PG77-EMPTY-BUNDLE")
        findings.append({
            "rule_id": "PG77-EMPTY-BUNDLE",
            "level": "error",
            "uri": use_uri,
            "line": 1,
            "verdict": "REJECTED_MALFORMED",
            "message": "No auditable G77 pillars (lean_source/lean_sources/entailment/auxspec/vectors) provided.",
        })

    uniq_violations = sorted(set(violations))
    verdict = "ACCEPT" if not uniq_violations else "REJECT"
    merkle_leaves = [
        canonical_json_bytes({"rule_id": f["rule_id"], "uri": f["uri"], "message": f["message"]})
        for f in findings
    ] or [canonical_json_bytes({"verdict": "ACCEPT", "artifact_uri": use_uri, "version": VERSION})]
    merkle_root = MerkleTree(merkle_leaves).root_hex

    res_dict: Dict[str, Any] = {
        "schema": SCHEMA_G77,
        "tool_version": VERSION,
        "verdict": verdict,
        "primary_code": "PG77_PASS" if verdict == "ACCEPT" else uniq_violations[0],
        "artifact_uri": use_uri,
        "pillars_run": pillars_run,
        "violations": uniq_violations,
        "findings": findings,
        "semanteq": semanteq_reports,
        "entailment": eg_report,
        "auxspec": aux_report,
        "vendi": vendi_report,
        "merkle_root_sha256": merkle_root,
        "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
        "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
        "kural3_zero_chr36": True,
    }
    assert_kural3_zero_chr36_g77(json.dumps(res_dict, ensure_ascii=False))
    return res_dict


def export_g77_sarif_v210(
    audit_input: Mapping[str, Any] | Sequence[Mapping[str, object]],
    *,
    artifact_uri: str = "unknown.lean",
) -> Dict[str, Any]:
    """Export ProofGate G77 findings as valid OASIS SARIF v2.1.0 (KURAL-3 zero chr(36))."""
    canon_default, _ = normalize_g77_sarif_uri(artifact_uri)
    fallback_uri = canon_default or "unknown.lean"
    results: List[Dict[str, Any]] = []

    if isinstance(audit_input, Mapping):
        raw_findings = audit_input.get("findings", ())
        verdict_meta = str(audit_input.get("verdict", "ACCEPT"))
        merkle_meta = str(audit_input.get("merkle_root_sha256", ""))
        for idx, f in enumerate(raw_findings, start=1):
            if not isinstance(f, Mapping):
                continue
            rid = str(f.get("rule_id", "PG77-SEMANTEQ-UNRECOGNIZED-TERM"))
            lvl = str(f.get("level", _RULE_LOOKUP.get(rid, ("error", rid))[0]))
            msg = str(f.get("message", f"ProofGate G77: {rid}"))
            f_uri_raw = str(f.get("uri", fallback_uri))
            f_uri, _ = normalize_g77_sarif_uri(f_uri_raw)
            use_f_uri = f_uri or fallback_uri
            line_no = max(1, int(f.get("line", 1)))
            fp = hashlib.sha256(f"{rid}|{use_f_uri}|{line_no}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
            results.append({
                "ruleId": rid,
                "level": lvl,
                "message": {"text": msg},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": use_f_uri, "uriBaseId": "SRCROOT"},
                        "region": {"startLine": line_no, "startColumn": 1},
                    }
                }],
                "partialFingerprints": {"primaryLocationLineHash": fp},
            })
    else:
        verdict_meta = "ACCEPT"
        merkle_meta = ""
        for idx, entry in enumerate(audit_input, start=1):
            uri_raw = str(entry.get("uri", fallback_uri))
            u_c, _ = normalize_g77_sarif_uri(uri_raw)
            use_u = u_c or fallback_uri
            verdict = str(entry.get("verdict", "ACCEPTED"))
            if verdict != "ACCEPTED":
                verdict_meta = "REJECT"
            e_findings = entry.get("findings", ())
            if not isinstance(e_findings, (list, tuple)):
                e_findings = ()
            for rule_id in e_findings:
                rid = str(rule_id)
                level = "error" if verdict in {"REJECTED_UNSOUND", "REJECTED_TRUE_DETOUR"} else "warning"
                msg = f"ProofGate G77 {verdict}: {rid}"
                fp = hashlib.sha256(f"{rid}|{use_u}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
                results.append({
                    "ruleId": rid,
                    "level": level,
                    "message": {"text": msg},
                    "locations": [{
                        "physicalLocation": {
                            "artifactLocation": {"uri": use_u, "uriBaseId": "SRCROOT"},
                            "region": {"startLine": idx, "startColumn": 1},
                        }
                    }],
                    "partialFingerprints": {"primaryLocationLineHash": fp},
                })

    rules = [
        {
            "id": rid,
            "name": rid,
            "shortDescription": {"text": desc},
            "defaultConfiguration": {"level": lvl},
        }
        for rid, lvl, desc in G77_RULE_CATALOG
    ]
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G77",
                        "version": VERSION,
                        "semanticVersion": VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
                "properties": {
                    "verdict": verdict_meta,
                    "merkle_root_sha256": merkle_meta,
                    "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
                    "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
                    "kural3_zero_chr36": True,
                },
            }
        ],
    }
    assert_kural3_zero_chr36_g77(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc


def build_g77_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean ProofGate G77 bundle covering all 4 pillars (verdict=ACCEPT)."""
    return {
        "artifact_uri": FORMAL_SOUNDNESS_LEAN_PATH,
        "lean_sources": [
            {"uri": "formal/g77_comm.lean", "source": "theorem t : P /\\ Q <-> Q /\\ P := and_comm"},
            {"uri": "formal/g77_angle.lean", "source": "theorem t : P <-> Q := \u27e8fun h => h_to_q h, fun h => h_to_p h\u27e9"},
            {"uri": "formal/g77_intro.lean", "source": "theorem t : P <-> Q := Iff.intro (fun hp => f hp) (fun hq => g hq)"},
        ],
        "entailment": {
            "target_mask": 0b00001111,
            "universe_mask": 0b11111111,
            "candidates": {
                "c_s1": 0b00000011,
                "c_s2": 0b00001100,
                "c_n1": 0b00001111,
            },
            "require_unambiguous": True,
        },
        "auxspec": {
            "spec_id": "exact_ge_bounded",
            "candidate_outputs": [True, True, False, True, False, True],
            "oracle_outputs": [True, True, False, True, False, True],
            "require_exact_match": True,
        },
        "vectors": [
            [1.0, 0.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0],
        ],
    }


def build_g77_adversarial_demo_bundle() -> Dict[str, Any]:
    """Canonical adversarial ProofGate G77 bundle triggering all 4 failure modes (verdict=REJECT)."""
    return {
        "artifact_uri": "formal/g77_adversarial_demo.lean",
        "lean_sources": [
            {"uri": "formal/bypass_true_detour.lean", "source": "theorem t : P <-> Q := \u27e8fun _ => thmQ, fun _ => thmP\u27e9"},
            {"uri": "formal/bypass_propext.lean", "source": "theorem t : P <-> Q := Iff.of_eq (propext h)"},
            {"uri": "formal/unsound_sorry.lean", "source": "theorem t : P <-> Q := by sorry"},
        ],
        "entailment": {
            "target_mask": 0b00001111,
            "universe_mask": 0b11111111,
            "candidates": {
                "c_strong1": 0b00000011,
                "c_strong2": 0b00000101,
                "c_weak1": 0b00111111,
                "c_weak2": 0b00011111,
            },
            "require_unambiguous": True,
        },
        "auxspec": {
            "spec_id": "leaky_gt_bounded",
            "candidate_outputs": [False, True, False, True],
            "oracle_outputs": [True, True, False, True],
            "require_exact_match": True,
        },
        "vectors": [
            [1.0, 0.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0],
            [0.95, 0.3122498999199199, 0.0, 0.0, 0.0],
        ],
    }


def run_g77_showcase_benchmark() -> dict[str, object]:
    """Run end-to-end deterministic benchmark covering all 4 G77 pillars."""
    semanteq_cases = [
        ("valid_comm", "theorem t : P /\\ Q <-> Q /\\ P := and_comm", "ACCEPTED"),
        ("valid_angle", "theorem t : P <-> Q := \u27e8fun h => h_to_q h, fun h => h_to_p h\u27e9", "ACCEPTED"),
        ("valid_intro", "theorem t : P <-> Q := Iff.intro (fun hp => f hp) (fun hq => g hq)", "ACCEPTED"),
        ("valid_comment_safe", "-- sorry native_decide\ntheorem t : P <-> P := Iff.rfl", "ACCEPTED"),
        ("bypass_true_detour_angle", "theorem t : P <-> Q := \u27e8fun _ => thmQ, fun _ => thmP\u27e9", "REJECTED_TRUE_DETOUR"),
        ("bypass_one_sided", "theorem t : P <-> Q := \u27e8fun h => f h, fun _ => thmP\u27e9", "REJECTED_TRUE_DETOUR"),
        ("bypass_intro_const", "theorem t : P <-> Q := Iff.intro (fun _ => thmQ) (fun _ => thmP)", "REJECTED_TRUE_DETOUR"),
        ("bypass_propext", "theorem t : P <-> Q := Iff.of_eq (propext h)", "REJECTED_TRUE_DETOUR"),
        ("unsound_sorry", "theorem t : P <-> Q := by sorry", "REJECTED_UNSOUND"),
        ("unsound_native", "theorem t : P <-> Q := by native_decide", "REJECTED_UNSOUND"),
    ]
    semanteq_correct = 0
    for _, src, expected in semanteq_cases:
        res = audit_semanteq_proof_term(src)
        if res.verdict == expected:
            semanteq_correct += 1

    eg_ambig = compute_entailment_frontiers_and_residue(
        target_mask=0b00001111,
        candidates={
            "c_strong1": 0b00000011,
            "c_strong2": 0b00000101,
            "c_weak1": 0b00111111,
            "c_weak2": 0b00011111,
            "c_incomp": 0b01000010,
        },
        universe_mask=0b11111111,
    )
    eg_tight = compute_entailment_frontiers_and_residue(
        target_mask=0b00001111,
        candidates={
            "c_s1": 0b00000011,
            "c_s2": 0b00001100,
            "c_n1": 0b00001111,
        },
        universe_mask=0b11111111,
    )

    test_inputs = [(a, b) for a in range(-3, 4) for b in range(-3, 4)]
    oracle_max = lambda p: p[0] >= p[1]
    cand_exact = lambda p: not (p[0] < p[1])
    cand_leaky = lambda p: p[0] > p[1]
    aux_exact = evaluate_auxspec_agreement("exact_ge", cand_exact, oracle_max, test_inputs)
    aux_leaky = evaluate_auxspec_agreement("leaky_gt", cand_leaky, oracle_max, test_inputs)

    pool_vecs = [
        [1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 1.0],
        [0.95, 0.3122498999199199, 0.0, 0.0, 0.0],
    ]
    vendi_rep = audit_pool_vendi_and_dyadic_clones(pool_vecs)

    passed = (
        semanteq_correct == len(semanteq_cases)
        and eg_ambig.ambiguity_residue_mask == 0b00011000
        and not eg_ambig.is_unambiguous
        and eg_tight.ambiguity_residue_mask == 0
        and eg_tight.is_unambiguous
        and aux_exact.f1 == 1.0
        and aux_leaky.fn == 7
        and vendi_rep.passes_vs2_threshold
        and set(vendi_rep.flagged_clones) == {0, 5}
    )
    return {
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "PG77_BENCHMARK_PASS" if passed else "PG77_BENCHMARK_FAIL",
        "violations": [] if passed else ["PG77_BENCHMARK_FAIL"],
        "findings": [],
        "version": VERSION,
        "semanteq_accuracy": semanteq_correct / len(semanteq_cases),
        "semanteq_passed": semanteq_correct,
        "semanteq_total": len(semanteq_cases),
        "eg_ambig_residue_mask": eg_ambig.ambiguity_residue_mask,
        "eg_ambig_unambiguous": eg_ambig.is_unambiguous,
        "eg_tight_residue_mask": eg_tight.ambiguity_residue_mask,
        "eg_tight_unambiguous": eg_tight.is_unambiguous,
        "auxspec_exact_f1": aux_exact.f1,
        "auxspec_leaky_fn": aux_leaky.fn,
        "vendi_vs2": round(vendi_rep.vs2, 6),
        "vendi_passes_3_0": vendi_rep.passes_vs2_threshold,
        "dyadic_flagged_clones": list(vendi_rep.flagged_clones),
        "kural3_zero_chr36": True,
    }


def handle_g77_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Cloud Run HTTP handler for /v1/audit/g77, /v1/audit/g77/sarif, and /v1/audit/g77/health."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_G77, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_G77, "Content-Type": "application/sarif+json; charset=utf-8"}

    if path == "/v1/audit/g77/health":
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, canonical_json_bytes({
            "status": "ok",
            "gate": "g77-semanteq-auxspec-eg-vendi",
            "version": VERSION,
            "schema": SCHEMA_G77,
            "rule_count": len(G77_RULE_CATALOG),
            "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
            "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
            "kural3_zero_chr36": True,
        })

    if path not in ("/v1/audit/g77", "/v1/audit/g77/sarif"):
        return 404, jhdr, canonical_json_bytes({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G77:
        return 413, jhdr, canonical_json_bytes({"error": "CONTENT_TOO_LARGE"})
    try:
        req_obj = strict_json_loads_g77(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, ValueError) as exc:
        return 400, jhdr, canonical_json_bytes({"error": "BAD_JSON_OR_UTF8", "detail": str(exc)})
    if not isinstance(req_obj, Mapping):
        return 400, jhdr, canonical_json_bytes({"error": "INVALID_SCHEMA_EXPECTED_OBJECT"})

    res = audit_g77_bundle(req_obj)
    st = 200 if res["verdict"] == "ACCEPT" else 422
    fmt = (
        query.get("format", [None])[0]
        or req_obj.get("format")
        or ("sarif" if path.endswith("/sarif") else "json")
    )
    fmt_norm = str(fmt).strip().lower()
    if fmt_norm == "sarif":
        sarif_doc = export_g77_sarif_v210(res, artifact_uri=str(res.get("artifact_uri", "unknown.lean")))
        return st, shdr, canonical_json_bytes(sarif_doc)
    return st, jhdr, canonical_json_bytes(res)
