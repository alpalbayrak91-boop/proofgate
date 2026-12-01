# SPDX-License-Identifier: MIT
"""ProofGate 3-Valued Epistemic Authorization + 2-Point Convex Mixture e-BH Admission Gate.

Implements anytime-valid skill/claim portfolio admission combining:
  - Completion-aware 3-valued epistemic gate (KABUL / BELIRSIZ / CELISKILI, arXiv:2611.39555)
  - 2-point convex mixture martingale 0.5*E(1/8) + 0.5*E(1/2) + Wang-Ramdas e-BH FDR (arXiv:2611.40028)

Zero external dependencies. Marginal API cost: 0.0000 USD.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

VALID_STANCES = frozenset({"SUPPORT", "REFUTE", "ABSTAIN"})


@dataclass(frozen=True)
class EpistemicClaim:
    agent_id: str
    claim_key: str
    stance: str
    completed: bool
    evidence_sha256: str = ""


@dataclass(frozen=True)
class CandidatePortfolioInput:
    candidate_id: str
    claims: Tuple[EpistemicClaim, ...]
    variant_passes: Tuple[bool, ...]
    baseline_pass_prob: Fraction = Fraction(1, 2)


def evaluate_epistemic_status(
    claims: Sequence[EpistemicClaim],
    min_supporters: int = 2,
) -> str:
    if not claims:
        return "BELIRSIZ"
    keys = {c.claim_key for c in claims}
    if len(keys) != 1 or "" in keys:
        return "CELISKILI"
    sup: set[str] = set()
    ref: set[str] = set()
    inc: set[str] = set()
    for c in claims:
        if c.stance not in VALID_STANCES or not c.completed:
            inc.add(c.agent_id)
            continue
        if c.stance in ("SUPPORT", "REFUTE"):
            if len(c.evidence_sha256) != 64 or any(ch not in "0123456789abcdefABCDEF" for ch in c.evidence_sha256):
                inc.add(c.agent_id)
                continue
        if c.stance == "SUPPORT":
            sup.add(c.agent_id)
        elif c.stance == "REFUTE":
            ref.add(c.agent_id)
        else:
            inc.add(c.agent_id)
    if ref:
        return "CELISKILI"
    if inc or len(sup) < min_supporters:
        return "BELIRSIZ"
    return "KABUL"


def convex_mixture_evalue(
    variant_passes: Sequence[bool],
    p0: Fraction = Fraction(1, 2),
    bet_low: Fraction = Fraction(1, 8),
    bet_high: Fraction = Fraction(1, 2),
    weight_low: Fraction = Fraction(1, 2),
) -> Fraction:
    e_low = Fraction(1, 1)
    e_high = Fraction(1, 1)
    for passed in variant_passes:
        if passed:
            e_low *= Fraction(1, 1) + bet_low * (Fraction(1, 1) - p0) / p0
            e_high *= Fraction(1, 1) + bet_high * (Fraction(1, 1) - p0) / p0
        else:
            e_low *= Fraction(1, 1) - bet_low
            e_high *= Fraction(1, 1) - bet_high
    return weight_low * e_low + (Fraction(1, 1) - weight_low) * e_high


def evaluate_portfolio_epistemic_ebh(
    candidates: Sequence[CandidatePortfolioInput],
    alpha: Fraction = Fraction(1, 20),
    min_variants: int = 6,
    min_supporters: int = 2,
) -> Dict[str, Any]:
    m = len(candidates)
    if m == 0:
        return {"admitted": [], "k_star": 0, "statuses": {}, "evalues": {}}
    statuses: Dict[str, str] = {}
    gated_scores: List[Tuple[Fraction, str]] = []
    raw_evalues: Dict[str, str] = {}
    for cand in candidates:
        st = evaluate_epistemic_status(cand.claims, min_supporters=min_supporters)
        statuses[cand.candidate_id] = st
        raw_e = (
            convex_mixture_evalue(cand.variant_passes, p0=cand.baseline_pass_prob)
            if len(cand.variant_passes) >= min_variants
            else Fraction(0, 1)
        )
        raw_evalues[cand.candidate_id] = f"{raw_e.numerator}/{raw_e.denominator}"
        eff_e = raw_e if st == "KABUL" else Fraction(0, 1)
        gated_scores.append((eff_e, cand.candidate_id))
    gated_scores.sort(key=lambda x: (x[0].numerator / x[0].denominator, x[1]), reverse=True)
    k_star = 0
    for k in range(1, m + 1):
        sc = gated_scores[k - 1][0]
        if sc.numerator * k * alpha.numerator >= m * alpha.denominator * sc.denominator:
            k_star = k
    return {
        "admitted": [gated_scores[i][1] for i in range(k_star)],
        "k_star": k_star,
        "statuses": statuses,
        "evalues": raw_evalues,
    }
