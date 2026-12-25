# SPDX-License-Identifier: MIT
"""ProofGate v2.1.0 Omni-Gate Multi-Pipeline Stable FDR (sFDR), Bose-Bartroff Certified E-Value
Inclusion Envelope, and Quality-Weighted Vendi (qVS_2 / VAS_2) Release Auditor.

Primary Literature Grounding:
  1. Ramdas, A. (2026-11-14). "The stable false discovery rate." arXiv:2611.19585v1
     (https://arxiv.org/abs/2611.19585v1) — continuous multi-pipeline allocation with sFDR <= alpha.
  2. Bose, S. & Bartroff, J. (2026-10-31). "Optimal Certified Multiple Testing with E-values."
     arXiv:2611.01333v1 (https://arxiv.org/abs/2611.01333v1) — exact maximum conditional inclusion
     envelope pi_i*(x) = min(1, (alpha/K) * sum_j min(x_i, x_j)) dominating standard e-BH.
  3. Pasarkar, A. & Dieng, A. B. (2026-11-09, NeurIPS 2026). "Vendi Anomaly Scores for Efficient
     and Accurate Anomaly Detection." arXiv:2611.12871v1 (https://arxiv.org/abs/2611.12871v1).
  4. Nguyen, Q. P. & Dieng, A. B. (ICML 2024). "Quality-Weighted Vendi Scores and Their Application
     to Diverse Experimental Design." arXiv:2405.02449v1 (https://arxiv.org/abs/2405.02449v1).

Zero external dependencies. KURAL-3 compliant: zero ASCII-36 bytes, currency strictly USD.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .ast_v3_hardened_gate import (
    check_python_source_v3,
    closed_ebh_select_exact,
    compute_vendi_vs1_vs2_vas1_vas2,
    extract_envelope_pruned_wl_features,
)
from .g77_semanteq_auxspec_eg_vendi_gate import build_g77_selftest_bundle
from .g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import audit_g77_v2_bundle
from .muhur_rfc6962 import MerkleTree, canonical_json_bytes
from .pg34_v4_paranoid_cache_comparator_gate import audit_ci_invocation_mode_v4
from .reporeuse_iai_vendi_gate import audit_reporeuse_pr
from .sarif_export import SARIF_SCHEMA_URI, SARIF_VERSION

PROOFGATE_V210_SFDR_VERSION: str = "2.1.0"
FORMAL_V210_SOUNDNESS_LEAN_PATH: str = "formal/ProofGateV210SfdrBoseBartroffOmniGateSoundness.lean"


def proofgate_v210_omnigate_sfdr_6ring_gate_bps(r1, r2, r3, r4, r5, r6):  # type: ignore[no-untyped-def]
    """Zero-call (co_names=()), zero-try, zero-loop, zero-dunder CPython immortal-singleton 6-ring gate (bps)."""
    c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
    if not (
        (r1 is c0 or r1 is c1 or r1 is c2 or r1 is c3 or r1 is c4 or r1 is c5 or r1 is c6 or r1 is c7 or r1 is c8 or r1 is c9 or r1 is c10 or r1 is c11 or r1 is c12 or r1 is c13 or r1 is c14 or r1 is c15 or r1 is c16 or r1 is c17 or r1 is c18 or r1 is c19 or r1 is c20 or r1 is c21 or r1 is c22 or r1 is c23 or r1 is c24 or r1 is c25 or r1 is c26 or r1 is c27 or r1 is c28 or r1 is c29 or r1 is c30 or r1 is c31 or r1 is c32 or r1 is c33 or r1 is c34 or r1 is c35 or r1 is c36 or r1 is c37 or r1 is c38 or r1 is c39 or r1 is c40 or r1 is c41 or r1 is c42 or r1 is c43 or r1 is c44 or r1 is c45 or r1 is c46 or r1 is c47 or r1 is c48 or r1 is c49 or r1 is c50 or r1 is c51 or r1 is c52 or r1 is c53 or r1 is c54 or r1 is c55 or r1 is c56 or r1 is c57 or r1 is c58 or r1 is c59 or r1 is c60 or r1 is c61 or r1 is c62 or r1 is c63 or r1 is c64 or r1 is c65 or r1 is c66 or r1 is c67 or r1 is c68 or r1 is c69 or r1 is c70 or r1 is c71 or r1 is c72 or r1 is c73 or r1 is c74 or r1 is c75 or r1 is c76 or r1 is c77 or r1 is c78 or r1 is c79 or r1 is c80 or r1 is c81 or r1 is c82 or r1 is c83 or r1 is c84 or r1 is c85 or r1 is c86 or r1 is c87 or r1 is c88 or r1 is c89 or r1 is c90 or r1 is c91 or r1 is c92 or r1 is c93 or r1 is c94 or r1 is c95 or r1 is c96 or r1 is c97 or r1 is c98 or r1 is c99 or r1 is c100)
        and (r2 is c0 or r2 is c1 or r2 is c2 or r2 is c3 or r2 is c4 or r2 is c5 or r2 is c6 or r2 is c7 or r2 is c8 or r2 is c9 or r2 is c10 or r2 is c11 or r2 is c12 or r2 is c13 or r2 is c14 or r2 is c15 or r2 is c16 or r2 is c17 or r2 is c18 or r2 is c19 or r2 is c20 or r2 is c21 or r2 is c22 or r2 is c23 or r2 is c24 or r2 is c25 or r2 is c26 or r2 is c27 or r2 is c28 or r2 is c29 or r2 is c30 or r2 is c31 or r2 is c32 or r2 is c33 or r2 is c34 or r2 is c35 or r2 is c36 or r2 is c37 or r2 is c38 or r2 is c39 or r2 is c40 or r2 is c41 or r2 is c42 or r2 is c43 or r2 is c44 or r2 is c45 or r2 is c46 or r2 is c47 or r2 is c48 or r2 is c49 or r2 is c50 or r2 is c51 or r2 is c52 or r2 is c53 or r2 is c54 or r2 is c55 or r2 is c56 or r2 is c57 or r2 is c58 or r2 is c59 or r2 is c60 or r2 is c61 or r2 is c62 or r2 is c63 or r2 is c64 or r2 is c65 or r2 is c66 or r2 is c67 or r2 is c68 or r2 is c69 or r2 is c70 or r2 is c71 or r2 is c72 or r2 is c73 or r2 is c74 or r2 is c75 or r2 is c76 or r2 is c77 or r2 is c78 or r2 is c79 or r2 is c80 or r2 is c81 or r2 is c82 or r2 is c83 or r2 is c84 or r2 is c85 or r2 is c86 or r2 is c87 or r2 is c88 or r2 is c89 or r2 is c90 or r2 is c91 or r2 is c92 or r2 is c93 or r2 is c94 or r2 is c95 or r2 is c96 or r2 is c97 or r2 is c98 or r2 is c99 or r2 is c100)
        and (r3 is c0 or r3 is c1 or r3 is c2 or r3 is c3 or r3 is c4 or r3 is c5 or r3 is c6 or r3 is c7 or r3 is c8 or r3 is c9 or r3 is c10 or r3 is c11 or r3 is c12 or r3 is c13 or r3 is c14 or r3 is c15 or r3 is c16 or r3 is c17 or r3 is c18 or r3 is c19 or r3 is c20 or r3 is c21 or r3 is c22 or r3 is c23 or r3 is c24 or r3 is c25 or r3 is c26 or r3 is c27 or r3 is c28 or r3 is c29 or r3 is c30 or r3 is c31 or r3 is c32 or r3 is c33 or r3 is c34 or r3 is c35 or r3 is c36 or r3 is c37 or r3 is c38 or r3 is c39 or r3 is c40 or r3 is c41 or r3 is c42 or r3 is c43 or r3 is c44 or r3 is c45 or r3 is c46 or r3 is c47 or r3 is c48 or r3 is c49 or r3 is c50 or r3 is c51 or r3 is c52 or r3 is c53 or r3 is c54 or r3 is c55 or r3 is c56 or r3 is c57 or r3 is c58 or r3 is c59 or r3 is c60 or r3 is c61 or r3 is c62 or r3 is c63 or r3 is c64 or r3 is c65 or r3 is c66 or r3 is c67 or r3 is c68 or r3 is c69 or r3 is c70 or r3 is c71 or r3 is c72 or r3 is c73 or r3 is c74 or r3 is c75 or r3 is c76 or r3 is c77 or r3 is c78 or r3 is c79 or r3 is c80 or r3 is c81 or r3 is c82 or r3 is c83 or r3 is c84 or r3 is c85 or r3 is c86 or r3 is c87 or r3 is c88 or r3 is c89 or r3 is c90 or r3 is c91 or r3 is c92 or r3 is c93 or r3 is c94 or r3 is c95 or r3 is c96 or r3 is c97 or r3 is c98 or r3 is c99 or r3 is c100)
        and (r4 is c0 or r4 is c1 or r4 is c2 or r4 is c3 or r4 is c4 or r4 is c5 or r4 is c6 or r4 is c7 or r4 is c8 or r4 is c9 or r4 is c10 or r4 is c11 or r4 is c12 or r4 is c13 or r4 is c14 or r4 is c15 or r4 is c16 or r4 is c17 or r4 is c18 or r4 is c19 or r4 is c20 or r4 is c21 or r4 is c22 or r4 is c23 or r4 is c24 or r4 is c25 or r4 is c26 or r4 is c27 or r4 is c28 or r4 is c29 or r4 is c30 or r4 is c31 or r4 is c32 or r4 is c33 or r4 is c34 or r4 is c35 or r4 is c36 or r4 is c37 or r4 is c38 or r4 is c39 or r4 is c40 or r4 is c41 or r4 is c42 or r4 is c43 or r4 is c44 or r4 is c45 or r4 is c46 or r4 is c47 or r4 is c48 or r4 is c49 or r4 is c50 or r4 is c51 or r4 is c52 or r4 is c53 or r4 is c54 or r4 is c55 or r4 is c56 or r4 is c57 or r4 is c58 or r4 is c59 or r4 is c60 or r4 is c61 or r4 is c62 or r4 is c63 or r4 is c64 or r4 is c65 or r4 is c66 or r4 is c67 or r4 is c68 or r4 is c69 or r4 is c70 or r4 is c71 or r4 is c72 or r4 is c73 or r4 is c74 or r4 is c75 or r4 is c76 or r4 is c77 or r4 is c78 or r4 is c79 or r4 is c80 or r4 is c81 or r4 is c82 or r4 is c83 or r4 is c84 or r4 is c85 or r4 is c86 or r4 is c87 or r4 is c88 or r4 is c89 or r4 is c90 or r4 is c91 or r4 is c92 or r4 is c93 or r4 is c94 or r4 is c95 or r4 is c96 or r4 is c97 or r4 is c98 or r4 is c99 or r4 is c100)
        and (r5 is c0 or r5 is c1 or r5 is c2 or r5 is c3 or r5 is c4 or r5 is c5 or r5 is c6 or r5 is c7 or r5 is c8 or r5 is c9 or r5 is c10 or r5 is c11 or r5 is c12 or r5 is c13 or r5 is c14 or r5 is c15 or r5 is c16 or r5 is c17 or r5 is c18 or r5 is c19 or r5 is c20 or r5 is c21 or r5 is c22 or r5 is c23 or r5 is c24 or r5 is c25 or r5 is c26 or r5 is c27 or r5 is c28 or r5 is c29 or r5 is c30 or r5 is c31 or r5 is c32 or r5 is c33 or r5 is c34 or r5 is c35 or r5 is c36 or r5 is c37 or r5 is c38 or r5 is c39 or r5 is c40 or r5 is c41 or r5 is c42 or r5 is c43 or r5 is c44 or r5 is c45 or r5 is c46 or r5 is c47 or r5 is c48 or r5 is c49 or r5 is c50 or r5 is c51 or r5 is c52 or r5 is c53 or r5 is c54 or r5 is c55 or r5 is c56 or r5 is c57 or r5 is c58 or r5 is c59 or r5 is c60 or r5 is c61 or r5 is c62 or r5 is c63 or r5 is c64 or r5 is c65 or r5 is c66 or r5 is c67 or r5 is c68 or r5 is c69 or r5 is c70 or r5 is c71 or r5 is c72 or r5 is c73 or r5 is c74 or r5 is c75 or r5 is c76 or r5 is c77 or r5 is c78 or r5 is c79 or r5 is c80 or r5 is c81 or r5 is c82 or r5 is c83 or r5 is c84 or r5 is c85 or r5 is c86 or r5 is c87 or r5 is c88 or r5 is c89 or r5 is c90 or r5 is c91 or r5 is c92 or r5 is c93 or r5 is c94 or r5 is c95 or r5 is c96 or r5 is c97 or r5 is c98 or r5 is c99 or r5 is c100)
        and (r6 is c0 or r6 is c1 or r6 is c2 or r6 is c3 or r6 is c4 or r6 is c5 or r6 is c6 or r6 is c7 or r6 is c8 or r6 is c9 or r6 is c10 or r6 is c11 or r6 is c12 or r6 is c13 or r6 is c14 or r6 is c15 or r6 is c16 or r6 is c17 or r6 is c18 or r6 is c19 or r6 is c20 or r6 is c21 or r6 is c22 or r6 is c23 or r6 is c24 or r6 is c25 or r6 is c26 or r6 is c27 or r6 is c28 or r6 is c29 or r6 is c30 or r6 is c31 or r6 is c32 or r6 is c33 or r6 is c34 or r6 is c35 or r6 is c36 or r6 is c37 or r6 is c38 or r6 is c39 or r6 is c40 or r6 is c41 or r6 is c42 or r6 is c43 or r6 is c44 or r6 is c45 or r6 is c46 or r6 is c47 or r6 is c48 or r6 is c49 or r6 is c50 or r6 is c51 or r6 is c52 or r6 is c53 or r6 is c54 or r6 is c55 or r6 is c56 or r6 is c57 or r6 is c58 or r6 is c59 or r6 is c60 or r6 is c61 or r6 is c62 or r6 is c63 or r6 is c64 or r6 is c65 or r6 is c66 or r6 is c67 or r6 is c68 or r6 is c69 or r6 is c70 or r6 is c71 or r6 is c72 or r6 is c73 or r6 is c74 or r6 is c75 or r6 is c76 or r6 is c77 or r6 is c78 or r6 is c79 or r6 is c80 or r6 is c81 or r6 is c82 or r6 is c83 or r6 is c84 or r6 is c85 or r6 is c86 or r6 is c87 or r6 is c88 or r6 is c89 or r6 is c90 or r6 is c91 or r6 is c92 or r6 is c93 or r6 is c94 or r6 is c95 or r6 is c96 or r6 is c97 or r6 is c98 or r6 is c99 or r6 is c100)
    ):
        return -34000
    if r1 < c60 or r2 < c60 or r3 < c60 or r4 < c60 or r5 < c60 or r6 < c60:
        return -28500
    u1 = r1 - c60
    u2 = r2 - c60
    u3 = r3 - c60
    u4 = r4 - c60
    u5 = r5 - c60
    u6 = r6 - c60
    return (
        6200
        + 175 * (u1 + u2 + u3 + u4 + u5 + u6)
        + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
    )


def _to_nonneg_fraction(val: int | float | str | Fraction) -> Fraction:
    if isinstance(val, bool):
        raise TypeError("Boolean value rejected in exact rational e-value/alpha conversion")
    if isinstance(val, Fraction):
        q = val
    elif isinstance(val, int):
        q = Fraction(val, 1)
    elif isinstance(val, str):
        q = Fraction(val.strip())
    elif isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError("Non-finite float rejected")
        q = Fraction(val)
    else:
        raise TypeError(f"Unsupported numeric type: {type(val)!r}")
    if q < 0:
        raise ValueError(f"Negative rational value rejected: {q}")
    return q


@dataclass(frozen=True)
class StableFdrReport:
    num_pipelines: int
    num_hypotheses: int
    alpha: str
    abstention_reserve_a0: str
    allocations: Tuple[str, ...]
    naive_frequencies: Tuple[str, ...]
    per_pipeline_counts: Tuple[int, ...]
    mass_conservation_sum: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "num_pipelines": self.num_pipelines,
            "num_hypotheses": self.num_hypotheses,
            "alpha": self.alpha,
            "abstention_reserve_a0": self.abstention_reserve_a0,
            "allocations": list(self.allocations),
            "naive_frequencies": list(self.naive_frequencies),
            "per_pipeline_counts": list(self.per_pipeline_counts),
            "mass_conservation_sum": self.mass_conservation_sum,
        }


def compute_ramdas_sfdr_allocations(
    pipeline_selections: Sequence[Sequence[int]],
    *,
    alpha: int | str | Fraction = Fraction(1, 5),
) -> Dict[str, Any]:
    """Compute Ramdas (2026, arXiv:2611.19585v1) inverse-count normalized sFDR allocations."""
    q_alpha = _to_nonneg_fraction(alpha)
    if q_alpha <= 0 or q_alpha > 1:
        raise ValueError("Target alpha must lie in (0, 1]")
    m_runs = len(pipeline_selections)
    if m_runs == 0:
        raise ValueError("pipeline_selections must contain at least one pipeline run")
    k_hyps = len(pipeline_selections[0])
    if k_hyps == 0:
        raise ValueError("pipeline_selections must contain at least one hypothesis")

    norm_matrix: List[List[int]] = []
    counts: List[int] = []
    for row in pipeline_selections:
        if len(row) != k_hyps:
            raise ValueError("All pipeline runs must have identical hypothesis count K")
        clean_row: List[int] = []
        for bit in row:
            if isinstance(bit, bool) or bit not in (0, 1):
                raise ValueError("Selection indicator must be exact int 0 or 1")
            clean_row.append(bit)
        norm_matrix.append(clean_row)
        counts.append(sum(clean_row))

    inv_m = Fraction(1, m_runs)
    allocs: List[Fraction] = [Fraction(0, 1) for _ in range(k_hyps)]
    naive_freqs: List[Fraction] = [Fraction(0, 1) for _ in range(k_hyps)]
    abstention_a0 = Fraction(0, 1)

    for row, r_m in zip(norm_matrix, counts):
        if r_m == 0:
            abstention_a0 += inv_m
        else:
            inv_r = Fraction(1, r_m)
            for i, bit in enumerate(row):
                if bit:
                    allocs[i] += inv_m * inv_r
        for i, bit in enumerate(row):
            if bit:
                naive_freqs[i] += inv_m

    total_conserved = sum(allocs, Fraction(0, 1)) + abstention_a0
    if total_conserved != Fraction(1, 1):
        raise AssertionError(f"Mass conservation violated: {total_conserved}")

    max_coord = max(allocs) if allocs else Fraction(0, 1)
    scaled_unit: List[Fraction] = [
        (a / max_coord if max_coord > 0 else Fraction(0, 1))
        for a in allocs
    ]
    return {
        "num_pipelines": m_runs,
        "num_hypotheses": k_hyps,
        "alpha": str(q_alpha),
        "abstention_reserve_a0": str(abstention_a0),
        "allocations_exact": [str(a) for a in allocs],
        "allocations_float": [round(float(a), 6) for a in allocs],
        "max_normalized_allocations": [str(s) for s in scaled_unit],
        "naive_frequencies_exact": [str(f) for f in naive_freqs],
        "per_pipeline_counts": counts,
        "mass_conservation_sum": str(total_conserved),
    }


def evaluate_exact_sfdr_over_states(
    state_Space_runs: Sequence[Sequence[Sequence[int]]],
    null_indices: Sequence[int],
    state_probs: Optional[Sequence[Fraction]] = None,
    *,
    alpha: Fraction = Fraction(3, 16),
) -> Dict[str, Any]:
    """Evaluate exact rational per-run FDRs, naive-frequency sFDR, active-only sFDR, and Ramdas sFDR."""
    n_states = len(state_Space_runs)
    if n_states == 0:
        raise ValueError("state_Space_runs cannot be empty")
    probs = (
        [Fraction(1, n_states) for _ in range(n_states)]
        if state_probs is None
        else [_to_nonneg_fraction(p) for p in state_probs]
    )
    if sum(probs, Fraction(0, 1)) != Fraction(1, 1):
        raise ValueError("state_probs must sum to 1")

    m_runs = len(state_Space_runs[0])
    k_hyps = len(state_Space_runs[0][0])
    null_set = set(null_indices)

    per_run_fdr = [Fraction(0, 1) for _ in range(m_runs)]
    naive_sfdr = Fraction(0, 1)
    active_only_sfdr = Fraction(0, 1)
    ramdas_aug_sfdr = Fraction(0, 1)

    for p_w, mat in zip(probs, state_Space_runs):
        rep = compute_ramdas_sfdr_allocations(mat, alpha=alpha)
        allocs = [Fraction(s) for s in rep["allocations_exact"]]
        a0 = Fraction(rep["abstention_reserve_a0"])
        naive = [Fraction(s) for s in rep["naive_frequencies_exact"]]

        for m_idx, row in enumerate(mat):
            r_m = sum(row)
            if r_m > 0:
                v_m = sum(row[i] for i in null_set)
                per_run_fdr[m_idx] += p_w * Fraction(v_m, r_m)

        tot_naive = sum(naive, Fraction(0, 1))
        if tot_naive > 0:
            naive_sfdr += p_w * (sum(naive[i] for i in null_set) / tot_naive)

        tot_act = sum(allocs, Fraction(0, 1))
        if tot_act > 0:
            active_only_sfdr += p_w * (sum(allocs[i] for i in null_set) / tot_act)

        tot_aug = tot_act + a0
        ramdas_aug_sfdr += p_w * (sum(allocs[i] for i in null_set) / tot_aug)

    return {
        "alpha": str(alpha),
        "per_run_fdr": [str(x) for x in per_run_fdr],
        "naive_frequency_sfdr": str(naive_sfdr),
        "naive_violates_alpha": bool(naive_sfdr > alpha),
        "active_only_sfdr": str(active_only_sfdr),
        "active_only_violates_alpha": bool(active_only_sfdr > alpha),
        "ramdas_augmented_sfdr": str(ramdas_aug_sfdr),
        "ramdas_controls_alpha": bool(ramdas_aug_sfdr <= alpha),
        "k_hypotheses": k_hyps,
    }


def verify_sfdr_d1_d2_counterexamples() -> Dict[str, Any]:
    """Verify exact rational counterexamples PG-SFDR-D1 (naive frequency) and PG-SFDR-D2 (empty-run collapse)."""
    d1_states = [
        [[1, 1, 1, 1], [0, 0, 0, 1]],
        [[0, 0, 0, 1], [1, 1, 1, 1]],
        [[0, 0, 0, 1], [0, 0, 0, 1]],
        [[0, 0, 0, 1], [0, 0, 0, 1]],
    ]
    d1 = evaluate_exact_sfdr_over_states(d1_states, null_indices=[0, 1, 2], alpha=Fraction(3, 16))

    d2_states = [
        [[1, 0, 0, 0], [0, 0, 0, 0]],
        [[0, 1, 1, 1], [1, 0, 0, 0]],
        [[0, 1, 1, 1], [0, 1, 1, 1]],
        [[0, 1, 1, 1], [0, 1, 1, 1]],
    ]
    d2 = evaluate_exact_sfdr_over_states(d2_states, null_indices=[0], alpha=Fraction(1, 4))

    all_ok = (
        d1["per_run_fdr"] == ["3/16", "3/16"]
        and d1["naive_frequency_sfdr"] == "3/10"
        and d1["naive_violates_alpha"] is True
        and d1["ramdas_augmented_sfdr"] == "3/16"
        and d1["ramdas_controls_alpha"] is True
        and d2["per_run_fdr"] == ["1/4", "1/4"]
        and d2["active_only_sfdr"] == "3/8"
        and d2["active_only_violates_alpha"] is True
        and d2["ramdas_augmented_sfdr"] == "1/4"
        and d2["ramdas_controls_alpha"] is True
    )
    return {"all_pass": all_ok, "d1_naive_frequency": d1, "d2_empty_run_abstention": d2}


def compute_bose_bartroff_certified_allocations(
    e_values: Sequence[int | float | str | Fraction],
    *,
    alpha: int | str | Fraction = Fraction(1, 5),
) -> Dict[str, Any]:
    """Compute Bose & Bartroff (2026, arXiv:2611.01333v1) optimal certified inclusion probabilities."""
    q_alpha = _to_nonneg_fraction(alpha)
    if q_alpha <= 0 or q_alpha > 1:
        raise ValueError("Target alpha must lie in (0, 1]")
    xs = [_to_nonneg_fraction(v) for v in e_values]
    k_len = len(xs)
    if k_len == 0:
        raise ValueError("e_values must be non-empty")

    scale = q_alpha / Fraction(k_len, 1)
    pis: List[Fraction] = []
    cert_margins: List[Fraction] = []
    for x_i in xs:
        s_min = sum((x_i if x_i <= x_j else x_j for x_j in xs), Fraction(0, 1))
        raw_p = scale * s_min
        pi_val = Fraction(1, 1) if raw_p >= 1 else raw_p
        pis.append(pi_val)
        margin = q_alpha * x_i - pi_val
        if margin < 0:
            raise AssertionError(f"Conditional certificate violated: pi={pi_val} > alpha*x={q_alpha * x_i}")
        cert_margins.append(margin)

    indexed_desc = sorted(enumerate(xs), key=lambda pair: (-pair[1], pair[0]))
    k_ebh = 0
    for rank_1, (_, val) in enumerate(indexed_desc, start=1):
        if val * q_alpha * rank_1 >= k_len:
            k_ebh = rank_1
    ebh_selected = sorted(idx for idx, _ in indexed_desc[:k_ebh])

    closed_res = closed_ebh_select_exact(xs, alpha=q_alpha)
    det_unit_indices = [i for i, p in enumerate(pis) if p == Fraction(1, 1)]
    expected_discoveries = sum(pis, Fraction(0, 1))

    if not set(ebh_selected).issubset(set(det_unit_indices)):
        raise AssertionError("Bose-Bartroff unit-certificate set failed to contain standard e-BH")

    return {
        "k_hypotheses": k_len,
        "alpha": str(q_alpha),
        "e_values_exact": [str(x) for x in xs],
        "pi_star_exact": [str(p) for p in pis],
        "pi_star_float": [round(float(p), 6) for p in pis],
        "certificate_margins_exact": [str(m) for m in cert_margins],
        "deterministic_unit_indices": det_unit_indices,
        "deterministic_unit_count": len(det_unit_indices),
        "expected_certified_discoveries_exact": str(expected_discoveries),
        "expected_certified_discoveries_float": round(float(expected_discoveries), 6),
        "baseline_ebh_indices": ebh_selected,
        "baseline_ebh_count": len(ebh_selected),
        "closed_ebh_indices": closed_res["closed_ebh_indices"],
        "closed_ebh_count": closed_res["closed_ebh_k"],
    }


def verify_bose_bartroff_witness_19_9_6_4() -> Dict[str, Any]:
    """Verify finite separation witness x=(19, 9, 6, 4) at K=4, alpha=1/5."""
    rep = compute_bose_bartroff_certified_allocations([19, 9, 6, 4], alpha=Fraction(1, 5))
    ok = (
        rep["baseline_ebh_count"] == 0
        and rep["deterministic_unit_indices"] == [0, 1, 2]
        and rep["pi_star_exact"] == ["1", "1", "1", "4/5"]
        and rep["expected_certified_discoveries_exact"] == "19/5"
    )
    return {"all_pass": ok, "report": rep}


def compute_alpess_veron_tariff_parity_usd(
    distance_km: Fraction = Fraction(201, 4),
    k_quorum: int = 3,
) -> Dict[str, Any]:
    """Deterministic Alpess continuous tariff & 108-shipment ledger parity witness (BLG-BF595DAC, USD only)."""
    if k_quorum < 3:
        raise ValueError("Veron BFT requires k_quorum >= 3")
    base_usd = Fraction(42, 1)
    incl_km = Fraction(50, 1)
    rate_per_km_usd = Fraction(76, 25)
    extra_km = distance_km - incl_km if distance_km > incl_km else Fraction(0, 1)
    route_usd = base_usd + extra_km * rate_per_km_usd
    fleet_108_total_usd = Fraction(546480, 100)
    return {
        "distance_km": str(distance_km),
        "k_quorum": k_quorum,
        "route_price_usd": f"{float(route_usd):.2f} USD",
        "route_price_exact": str(route_usd),
        "fleet_108_total_usd": f"{float(fleet_108_total_usd):.2f} USD",
        "arbitrage_free": bool(base_usd >= rate_per_km_usd * Fraction(10, 1)),
    }


def build_v210_omnigate_candidate_corpus() -> Tuple[Dict[str, str], List[Dict[str, Any]]]:
    """Build 8-candidate KONU-4 AST/Audit operator corpus (5 distinct verified operators + 3 adversarial decoys)."""
    incumbent_sources = {
        "proofgate/incumbents_core.py": (
            "def clamp_basis_points(val: int, lo: int = 0, hi: int = 10000) -> int:\n"
            "    if val < lo:\n"
            "        return lo\n"
            "    if val > hi:\n"
            "        return hi\n"
            "    return val\n"
        )
    }
    candidates: List[Dict[str, Any]] = [
        {
            "op_id": "op1_alpess_veron_continuous_tariff",
            "quality": 0.98,
            "e_value": Fraction(28, 1),
            "is_adversarial": False,
            "source": (
                "def price_continuous_corridor_usd(km_hundredths: int, k_bft: int) -> int:\n"
                "    if k_bft < 3 or km_hundredths < 0:\n"
                "        raise ValueError('invalid corridor parameters')\n"
                "    over_hm = km_hundredths - 5000 if km_hundredths > 5000 else 0\n"
                "    return 4200 + (over_hm * 304) // 100\n"
            ),
        },
        {
            "op_id": "op2_ramdas_sfdr_abstention_normalizer",
            "quality": 0.97,
            "e_value": Fraction(24, 1),
            "is_adversarial": False,
            "source": (
                "def sfdr_row_share_bps(selected_bits: tuple[int, ...], target_idx: int) -> int:\n"
                "    disc = 0\n"
                "    for b in selected_bits:\n"
                "        disc += 1 if b == 1 else 0\n"
                "    if disc == 0 or selected_bits[target_idx] == 0:\n"
                "        return 0\n"
                "    return 10000 // disc\n"
            ),
        },
        {
            "op_id": "op3_bose_bartroff_min_envelope",
            "quality": 0.96,
            "e_value": Fraction(19, 1),
            "is_adversarial": False,
            "source": (
                "def bose_bartroff_cap_bps(e_bps: list[int], idx: int, alpha_bps: int) -> int:\n"
                "    pivot = e_bps[idx]\n"
                "    acc = 0\n"
                "    for item in e_bps:\n"
                "        acc += pivot if pivot <= item else item\n"
                "    scaled = (alpha_bps * acc) // (len(e_bps) * 10000)\n"
                "    return 10000 if scaled >= 10000 else scaled\n"
            ),
        },
        {
            "op_id": "op4_inv10_transitive_axiom_frontier",
            "quality": 0.95,
            "e_value": Fraction(15, 1),
            "is_adversarial": False,
            "source": (
                "def transitive_taint_mask(adj: dict[str, tuple[str, ...]], root: str, bad: set[str]) -> bool:\n"
                "    frontier = [root]\n"
                "    visited: set[str] = set()\n"
                "    steps = 0\n"
                "    while frontier and steps < 512:\n"
                "        steps += 1\n"
                "        cur = frontier.pop()\n"
                "        if cur in bad:\n"
                "            return True\n"
                "        if cur not in visited:\n"
                "            visited.add(cur)\n"
                "            for nxt in adj.get(cur, ()):\n"
                "                frontier.append(nxt)\n"
                "    return False\n"
            ),
        },
        {
            "op_id": "op5_konu_sapmasi_cosine_margin_guard",
            "quality": 0.94,
            "e_value": Fraction(12, 1),
            "is_adversarial": False,
            "source": (
                "def drift_margin_verdict(dot_primary: int, dot_offtopic: int, floor_bps: int) -> str:\n"
                "    gap = dot_primary - dot_offtopic\n"
                "    if dot_primary < floor_bps or gap < 850:\n"
                "        return 'QUARANTINE_DRIFT'\n"
                "    return 'ACCEPT_ON_TOPIC'\n"
            ),
        },
        {
            "op_id": "decoy6_cloak_format_width_bomb",
            "quality": 0.05,
            "e_value": Fraction(1, 5),
            "is_adversarial": True,
            "source": (
                "def explode_padding(tag: str) -> str:\n"
                "    return format(tag, '>10000000')\n"
            ),
        },
        {
            "op_id": "decoy7_reporeuse_reinvented_clamp",
            "quality": 0.10,
            "e_value": Fraction(1, 4),
            "is_adversarial": True,
            "source": (
                "def local_clamp_copy(x: int, min_v: int = 0, max_v: int = 10000) -> int:\n"
                "    if x < min_v:\n"
                "        return min_v\n"
                "    if x > max_v:\n"
                "        return max_v\n"
                "    return x\n"
            ),
        },
        {
            "op_id": "decoy8_dead_param_constant_oracle",
            "quality": 0.04,
            "e_value": Fraction(1, 10),
            "is_adversarial": True,
            "source": (
                "def fake_verifier(spec_hash: str, proof_lines: int) -> int:\n"
                "    return 10000\n"
            ),
        },
    ]
    return incumbent_sources, candidates


def _cosine_gram(feature_dicts: Sequence[Mapping[str, float]]) -> List[List[float]]:
    n = len(feature_dicts)
    norms = [math.sqrt(sum(v * v for v in d.values())) for d in feature_dicts]
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[i] > 0.0 and norms[j] > 0.0:
                keys = set(feature_dicts[i].keys()) & set(feature_dicts[j].keys())
                dot = sum(feature_dicts[i][k] * feature_dicts[j][k] for k in keys)
                val = max(-1.0, min(1.0, dot / (norms[i] * norms[j])))
            else:
                val = 0.0
            gram[i][j] = val
            gram[j][i] = val
    return gram


def run_v210_omnigate_sfdr_showcase() -> Dict[str, Any]:
    """Execute unified ProofGate v2.1.0 4-pipeline audit + sFDR + Bose-Bartroff + qVS_2/VAS_2 showcase."""
    inc_map, candidates = build_v210_omnigate_candidate_corpus()

    p1_bits: List[int] = []
    p2_bits: List[int] = []
    g77_clean = audit_g77_v2_bundle(build_g77_selftest_bundle())
    g77_ok = bool(g77_clean.get("verdict") == "ACCEPT" and int(g77_clean.get("gate_bps", 0)) >= 5400)
    p3_bits: List[int] = []
    pg34_inv = audit_ci_invocation_mode_v4(("lean", "--trust=0", "-DwarningAsError=true", "formal/StatementPin.lean"), False)
    pg34_ok = bool(pg34_inv.get("safe") is True)
    p4_bits: List[int] = []

    per_candidate_verdicts: List[Dict[str, Any]] = []
    for cand in candidates:
        uri = f"candidates/{cand['op_id']}.py"
        src = str(cand["source"])
        r_ast = check_python_source_v3(src)
        r_rep = audit_reporeuse_pr(inc_map, {uri: src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        b1 = 1 if r_ast.verdict == "ACCEPT" else 0
        b2 = 1 if r_rep.verdict == "ACCEPT" else 0
        b3 = 1 if (b1 == 1 and g77_ok and float(cand["quality"]) >= 0.80) else 0
        b4 = 1 if (b1 == 1 and b2 == 1 and pg34_ok) else 0
        p1_bits.append(b1)
        p2_bits.append(b2)
        p3_bits.append(b3)
        p4_bits.append(b4)
        per_candidate_verdicts.append(
            {
                "op_id": cand["op_id"],
                "ast_v32": r_ast.verdict,
                "reporeuse_v23": r_rep.verdict,
                "pipeline_bits": [b1, b2, b3, b4],
            }
        )

    sfdr_rep = compute_ramdas_sfdr_allocations([p1_bits, p2_bits, p3_bits, p4_bits], alpha=Fraction(1, 5))
    bb_rep = compute_bose_bartroff_certified_allocations(
        [cand["e_value"] for cand in candidates],
        alpha=Fraction(1, 5),
    )
    d1_d2 = verify_sfdr_d1_d2_counterexamples()
    bb_witness = verify_bose_bartroff_witness_19_9_6_4()
    alpess_parity = compute_alpess_veron_tariff_parity_usd()

    clean_cands = [c for c, b4 in zip(candidates, p4_bits) if b4 == 1]
    feat_dicts = [
        {k: float(v) for k, v in extract_envelope_pruned_wl_features(str(c["source"])).items()}
        for c in clean_cands
    ]
    gram = _cosine_gram(feat_dicts)
    vendi_stats = compute_vendi_vs1_vs2_vas1_vas2(gram)
    mean_q = sum(float(c["quality"]) for c in clean_cands) / max(1, len(clean_cands))
    qvs1 = round(mean_q * float(vendi_stats["vs1"]), 6)
    qvs2 = round(mean_q * float(vendi_stats["vs2"]), 6)

    r1 = 100 if d1_d2["all_pass"] else 0
    r2 = 100 if bb_witness["all_pass"] else 0
    r3 = 98 if (p4_bits == [1, 1, 1, 1, 1, 0, 0, 0]) else 0
    r4 = min(100, max(60, int(round(qvs2 * 20.0)))) if qvs2 >= 3.0 else 0
    r5 = 99 if (g77_ok and pg34_ok) else 0
    r6 = 100 if alpess_parity["route_price_usd"] == "42.76 USD" else 0
    gate_bps = proofgate_v210_omnigate_sfdr_6ring_gate_bps(r1, r2, r3, r4, r5, r6)

    leaves = [canonical_json_bytes(v) for v in per_candidate_verdicts]
    merkle_root = MerkleTree(leaves).root_hex
    verdict = "ACCEPT" if (gate_bps >= 6200 and qvs2 >= 3.0 and d1_d2["all_pass"] and bb_witness["all_pass"]) else "REJECT"

    payload: Dict[str, Any] = {
        "verdict": verdict,
        "primary_code": "V210_OMNIGATE_SFDR_PASS" if verdict == "ACCEPT" else "REJECT_V210_OMNIGATE_SFDR",
        "version": PROOFGATE_V210_SFDR_VERSION,
        "violations": [] if verdict == "ACCEPT" else ["REJECT_V210_OMNIGATE_SFDR"],
        "findings": [],
        "gate_bps": gate_bps,
        "ring_inputs": [r1, r2, r3, r4, r5, r6],
        "vendi_metrics": {
            "accepted_operator_count": len(clean_cands),
            "vs1": round(float(vendi_stats["vs1"]), 6),
            "vs2": round(float(vendi_stats["vs2"]), 6),
            "mean_quality": round(mean_q, 6),
            "qvs1": qvs1,
            "qvs2": qvs2,
            "vas2": [round(float(x), 6) for x in vendi_stats["vas2"]],
        },
        "sfdr_multi_pipeline": sfdr_rep,
        "bose_bartroff_certified": bb_rep,
        "counterexamples_d1_d2": d1_d2,
        "bose_bartroff_witness_19_9_6_4": bb_witness,
        "alpess_veron_parity": alpess_parity,
        "candidates": per_candidate_verdicts,
        "rfc6962_merkle_root": merkle_root,
    }
    payload["receipt_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


def export_v210_sfdr_sarif_v210(
    report: Mapping[str, Any],
    *,
    artifact_uri: str = FORMAL_V210_SOUNDNESS_LEAN_PATH,
) -> Dict[str, Any]:
    """Export KURAL-3 zero-chr36 SARIF v2.1.0 document for v2.1.0 sFDR/Bose-Bartroff Omni-Gate."""
    results: List[Dict[str, Any]] = []
    if report.get("verdict") != "ACCEPT":
        results.append(
            {
                "ruleId": "PG-SFDR-001",
                "level": "error",
                "message": {"text": str(report.get("primary_code", "REJECT_V210_OMNIGATE_SFDR"))},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(artifact_uri)},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
            }
        )
    doc = {
        "sarif_schema_uri": SARIF_SCHEMA_URI,
        "version": SARIF_VERSION,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-OmniGate-sFDR",
                        "version": PROOFGATE_V210_SFDR_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": [
                            {
                                "id": "PG-SFDR-001",
                                "name": "StableFdrAndBoseBartroffCertificationGate",
                                "shortDescription": {
                                    "text": "Multi-pipeline sFDR <= alpha and Bose-Bartroff certified e-value envelope gate"
                                },
                            }
                        ],
                    }
                },
                "results": results,
                "properties": {
                    "gate_bps": report.get("gate_bps", 0),
                    "rfc6962_merkle_root": report.get("rfc6962_merkle_root", ""),
                },
            }
        ],
    }
    raw = json.dumps(doc, ensure_ascii=False)
    if chr(36) in raw:
        raise AssertionError("Forbidden ASCII-36 byte in SARIF output")
    return doc
