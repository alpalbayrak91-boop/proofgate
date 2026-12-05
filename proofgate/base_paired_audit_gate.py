# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""ProofGate Base-Aware Numeral, Paired-Condition Calibration & Resource-Fidelity Gate.

Integrates and hardens all three scientific audit guards from
tools/radar_20261205_bilimsel_veri_audit.py into ProofGate's fail-closed
verification and OASIS SARIF v2.1.0 pipeline:
1. arXiv:2612.00605: Strict requested-radix numeral parser, paired-condition
   calibration audit, and exact optimal-threshold sweep separating threshold
   miscalibration from irreducible score overlap.
2. arXiv:2612.00737: Cluster-deduplicated recall audit comparing raw recall,
   cluster-any recall, and unbiased cluster-mean recall.
3. arXiv:2612.04801: Multi-agent scientific exploration resource-fidelity
   trade-off audit (USD-only cost accounting, baseline gain check).

Zero external dependencies; zero ASCII-36 characters.
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

BASE_PAIRED_SARIF_RULES: Dict[str, Dict[str, str]] = {
    "PG-BASE-001": {
        "name": "RadixConflationOrParseFailure",
        "short": "Candidate numeral failed strict requested-radix parsing or differed from base-aware reference.",
        "level": "error",
    },
    "PG-CAL-002": {
        "name": "PairedConditionCalibrationGap",
        "short": "Verifier ranking accuracy exceeds thresholded both-correct accuracy on condition-changing pairs.",
        "level": "warning",
    },
    "PG-DEDUP-003": {
        "name": "SemanticDuplicationRecallInflation",
        "short": "Raw positive recall is inflated relative to cluster-weighted deduplicated recall.",
        "level": "warning",
    },
    "PG-RES-004": {
        "name": "ResourceFidelityBudgetViolation",
        "short": "Scientific exploration run failed fidelity gain target or exceeded USD cost-per-fidelity ceiling.",
        "level": "warning",
    },
}


def _require_strict_int(val: Any, field: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"STRICT_INT_REQUIRED:{field}")
    return val


def _require_finite_float(val: Any, field: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"STRICT_FLOAT_REQUIRED:{field}")
    fval = float(val)
    if not math.isfinite(fval):
        raise ValueError(f"NON_FINITE_FLOAT:{field}")
    return fval


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def parse_numeral_in_base_strict(token: Any, requested_base: Any) -> Optional[int]:
    """Parse an integer token strictly in requested_base in [2, 36].

    Hardening over radar_20261205_bilimsel_veri_audit.parse_numeral_in_base:
    - Rejects non-str tokens and non-int/bool/float requested_base (fail-closed).
    - Rejects Python underscore digit separators ('1_000').
    - Strips matching 0x/0b/0o prefixes only for bases 16/2/8 (including signed '-0x10').
    """
    base = _require_strict_int(requested_base, "requested_base")
    if not (2 <= base <= 36):
        raise ValueError("requested_base must be in [2, 36]")
    if not isinstance(token, str):
        return None
    cleaned = token.strip().lower()
    if not cleaned or "_" in cleaned:
        return None
    sign = ""
    if cleaned[0] in ("+", "-"):
        sign = cleaned[0]
        cleaned = cleaned[1:]
    if not cleaned:
        return None
    if base == 16 and cleaned.startswith("0x"):
        cleaned = cleaned[2:]
    elif base == 2 and cleaned.startswith("0b"):
        cleaned = cleaned[2:]
    elif base == 8 and cleaned.startswith("0o"):
        cleaned = cleaned[2:]
    if not cleaned:
        return None
    try:
        return int(sign + cleaned, base)
    except ValueError:
        return None


def compare_math_answers_base_aware_strict(
    candidate: Any, reference: Any, requested_base: Any
) -> Tuple[bool, Optional[int]]:
    """Return (is_equal, abs_diff_in_base_10) with strict radix enforcement."""
    c_val = parse_numeral_in_base_strict(candidate, requested_base)
    r_val = parse_numeral_in_base_strict(reference, requested_base)
    if c_val is None or r_val is None:
        return False, None
    diff = abs(c_val - r_val)
    return diff == 0, diff


def paired_condition_calibration_strict(
    pairs: Sequence[Tuple[Any, Any]], threshold: Any
) -> Dict[str, float]:
    """Measure ranking accuracy, thresholded both-correct accuracy, and calibration gap."""
    thr = _require_finite_float(threshold, "threshold")
    if not pairs:
        return {
            "n": 0.0,
            "ranking_acc": 0.0,
            "both_correct_acc": 0.0,
            "calibration_gap": 0.0,
        }
    rank_ok = 0
    both_ok = 0
    for idx, pair in enumerate(pairs):
        if not isinstance(pair, (tuple, list)) or len(pair) != 2:
            raise ValueError(f"INVALID_PAIR_TUPLE:{idx}")
        valid_s = _require_finite_float(pair[0], f"pairs[{idx}].valid")
        invalid_s = _require_finite_float(pair[1], f"pairs[{idx}].invalid")
        if valid_s > invalid_s:
            rank_ok += 1
        if valid_s >= thr and invalid_s < thr:
            both_ok += 1
    n = len(pairs)
    ranking_acc = round(rank_ok / n, 6)
    both_correct_acc = round(both_ok / n, 6)
    return {
        "n": float(n),
        "ranking_acc": ranking_acc,
        "both_correct_acc": both_correct_acc,
        "calibration_gap": round(ranking_acc - both_correct_acc, 6),
    }


def find_optimal_paired_threshold_strict(
    pairs: Sequence[Tuple[Any, Any]],
) -> Dict[str, float]:
    """Sweep exact candidate thresholds to separate miscalibration from score overlap.

    For each pair (valid_s, invalid_s), a threshold t classifies both correctly iff
    invalid_s < t <= valid_s. Evaluating midpoints and endpoints of all observed scores
    is exact for finite pair sets.
    """
    if not pairs:
        return {
            "n": 0.0,
            "optimal_threshold": 0.0,
            "ranking_acc": 0.0,
            "max_both_correct_acc": 0.0,
            "irreducible_overlap_gap": 0.0,
        }
    parsed: List[Tuple[float, float]] = []
    scores: List[float] = []
    for idx, pair in enumerate(pairs):
        if not isinstance(pair, (tuple, list)) or len(pair) != 2:
            raise ValueError(f"INVALID_PAIR_TUPLE:{idx}")
        v = _require_finite_float(pair[0], f"pairs[{idx}].valid")
        inv = _require_finite_float(pair[1], f"pairs[{idx}].invalid")
        parsed.append((v, inv))
        scores.append(v)
        scores.append(inv)
    uniq = sorted(set(scores))
    candidates: List[float] = list(uniq)
    for i in range(len(uniq) - 1):
        candidates.append((uniq[i] + uniq[i + 1]) / 2.0)
    best_thr = candidates[0]
    best_both = -1.0
    ranking_acc = 0.0
    for thr in candidates:
        res = paired_condition_calibration_strict(parsed, thr)
        ranking_acc = res["ranking_acc"]
        if res["both_correct_acc"] > best_both:
            best_both = res["both_correct_acc"]
            best_thr = thr
    return {
        "n": float(len(parsed)),
        "optimal_threshold": round(best_thr, 6),
        "ranking_acc": ranking_acc,
        "max_both_correct_acc": round(best_both, 6),
        "irreducible_overlap_gap": round(ranking_acc - best_both, 6),
    }


def deduplicated_recall_audit_strict(
    samples: Sequence[Tuple[Any, Any, Any]],
) -> Dict[str, float]:
    """Compare raw recall against cluster-any and unbiased cluster-mean recall."""
    positives: List[Tuple[str, bool]] = []
    for idx, item in enumerate(samples):
        if not isinstance(item, (tuple, list)) or len(item) != 3:
            raise ValueError(f"INVALID_SAMPLE_TUPLE:{idx}")
        cid, is_pos, pred = item
        if not isinstance(cid, str) or not cid.strip():
            raise ValueError(f"STRICT_STR_REQUIRED:samples[{idx}].cluster_id")
        if not isinstance(is_pos, bool) or not isinstance(pred, bool):
            raise ValueError(f"STRICT_BOOL_REQUIRED:samples[{idx}]")
        if is_pos:
            positives.append((cid, pred))
    if not positives:
        return {
            "raw_positives": 0.0,
            "unique_clusters": 0.0,
            "semantic_duplication_ratio": 0.0,
            "raw_recall": 0.0,
            "dedup_any_recall": 0.0,
            "dedup_mean_recall": 0.0,
            "recall_inflation_drop_any": 0.0,
            "recall_inflation_drop_mean": 0.0,
        }
    raw_recall = sum(1 for _, pred in positives if pred) / len(positives)
    clusters: Dict[str, List[bool]] = {}
    for cid, pred in positives:
        clusters.setdefault(cid, []).append(pred)
    n_clusters = len(clusters)
    dedup_any = sum(1 for preds in clusters.values() if any(preds)) / n_clusters
    dedup_mean = sum(sum(1 for p in preds if p) / len(preds) for preds in clusters.values()) / n_clusters
    dup_ratio = 1.0 - (n_clusters / len(positives))
    return {
        "raw_positives": float(len(positives)),
        "unique_clusters": float(n_clusters),
        "semantic_duplication_ratio": round(dup_ratio, 6),
        "raw_recall": round(raw_recall, 6),
        "dedup_any_recall": round(dedup_any, 6),
        "dedup_mean_recall": round(dedup_mean, 6),
        "recall_inflation_drop_any": round(raw_recall - dedup_any, 6),
        "recall_inflation_drop_mean": round(raw_recall - dedup_mean, 6),
    }


def resource_fidelity_tradeoff_audit_strict(
    runs: Sequence[Mapping[str, Any]],
    *,
    baseline_fidelity: float = 0.564,
    min_fidelity_gain: float = 0.05,
    max_cost_per_fidelity_usd: Optional[float] = None,
) -> Dict[str, Any]:
    """Audit multi-agent exploration fidelity vs USD spend (arXiv:2612.04801 guard).

    Each run mapping requires: run_id (non-empty str), fidelity (float in [0, 1]),
    cost_usd (finite float >= 0), and optional tokens (strict int >= 0).
    """
    base_f = _require_finite_float(baseline_fidelity, "baseline_fidelity")
    min_g = _require_finite_float(min_fidelity_gain, "min_fidelity_gain")
    if not (0.0 <= base_f <= 1.0):
        raise ValueError("OUT_OF_RANGE:baseline_fidelity")
    if max_cost_per_fidelity_usd is not None:
        max_cpf = _require_finite_float(max_cost_per_fidelity_usd, "max_cost_per_fidelity_usd")
        if max_cpf < 0.0:
            raise ValueError("NEGATIVE_COST_CEILING:max_cost_per_fidelity_usd")
    else:
        max_cpf = None
    if not runs:
        return {
            "n_runs": 0,
            "mean_fidelity": 0.0,
            "baseline_fidelity": round(base_f, 6),
            "fidelity_gain_vs_baseline": round(-base_f, 6),
            "total_cost_usd": 0.0,
            "total_tokens": 0,
            "cost_per_fidelity_usd": 0.0,
            "passed": False,
            "violations": ["EMPTY_RESOURCE_RUNS"],
        }
    total_f = 0.0
    total_cost = 0.0
    total_tokens = 0
    for idx, r in enumerate(runs):
        if not isinstance(r, Mapping):
            raise ValueError(f"INVALID_RUN_MAPPING:{idx}")
        rid = r.get("run_id")
        if not isinstance(rid, str) or not rid.strip():
            raise ValueError(f"STRICT_STR_REQUIRED:runs[{idx}].run_id")
        fid = _require_finite_float(r.get("fidelity"), f"runs[{idx}].fidelity")
        if not (0.0 <= fid <= 1.0):
            raise ValueError(f"OUT_OF_RANGE:runs[{idx}].fidelity")
        cost = _require_finite_float(r.get("cost_usd"), f"runs[{idx}].cost_usd")
        if cost < 0.0:
            raise ValueError(f"NEGATIVE_COST_USD:runs[{idx}].cost_usd")
        toks = r.get("tokens", 0)
        toks_i = _require_strict_int(toks, f"runs[{idx}].tokens")
        if toks_i < 0:
            raise ValueError(f"NEGATIVE_TOKENS:runs[{idx}].tokens")
        total_f += fid
        total_cost += cost
        total_tokens += toks_i
    n = len(runs)
    mean_f = total_f / n
    gain = mean_f - base_f
    cpf = (total_cost / mean_f) if mean_f > 0.0 else float("inf")
    violations: List[str] = []
    if gain < min_g:
        violations.append("FIDELITY_GAIN_BELOW_TARGET")
    if max_cpf is not None and (not math.isfinite(cpf) or cpf > max_cpf):
        violations.append("COST_PER_FIDELITY_EXCEEDED")
    return {
        "n_runs": n,
        "mean_fidelity": round(mean_f, 6),
        "baseline_fidelity": round(base_f, 6),
        "fidelity_gain_vs_baseline": round(gain, 6),
        "total_cost_usd": round(total_cost, 6),
        "total_tokens": total_tokens,
        "cost_per_fidelity_usd": round(cpf, 6) if math.isfinite(cpf) else -1.0,
        "passed": len(violations) == 0,
        "violations": violations,
    }


def proofgate_base_paired_audit_gate_bps(
    radix_acc_bps: int,
    paired_both_bps: int,
    cal_tight_bps: int,
    dedup_honest_bps: int,
) -> int:
    """Pure-AST zero-global 4-ring supermodular gate in [0..44000] bps."""
    if (
        radix_acc_bps < 0
        or radix_acc_bps > 10000
        or paired_both_bps < 0
        or paired_both_bps > 10000
        or cal_tight_bps < 0
        or cal_tight_bps > 10000
        or dedup_honest_bps < 0
        or dedup_honest_bps > 10000
    ):
        return -29800
    if (
        radix_acc_bps < 6000
        or paired_both_bps < 6000
        or cal_tight_bps < 6000
        or dedup_honest_bps < 6000
    ):
        return -26800
    linear = radix_acc_bps + paired_both_bps + cal_tight_bps + dedup_honest_bps
    coupling = (
        (radix_acc_bps * paired_both_bps)
        + (paired_both_bps * cal_tight_bps)
        + (cal_tight_bps * dedup_honest_bps)
        + (dedup_honest_bps * radix_acc_bps)
    ) // 100000
    return linear + coupling


def build_base_paired_sarif_v210(
    *, artifact_uri: str, findings: Sequence[Mapping[str, Any]]
) -> Dict[str, Any]:
    """Emit a deterministic OASIS SARIF v2.1.0 report for ProofGate base/paired audit findings."""
    rules_list = [
        {
            "id": rid,
            "name": meta["name"],
            "shortDescription": {"text": meta["short"]},
            "defaultConfiguration": {"level": meta["level"]},
        }
        for rid, meta in sorted(BASE_PAIRED_SARIF_RULES.items())
    ]
    results_list: List[Dict[str, Any]] = []
    for f in findings:
        rid = str(f.get("rule_id", "PG-BASE-001"))
        if rid not in BASE_PAIRED_SARIF_RULES:
            rid = "PG-BASE-001"
        results_list.append(
            {
                "ruleId": rid,
                "level": BASE_PAIRED_SARIF_RULES[rid]["level"],
                "message": {"text": str(f.get("message", ""))},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": artifact_uri},
                            "region": {"startLine": max(1, int(f.get("line", 1)))},
                        }
                    }
                ],
                "properties": dict(f.get("properties") or {}),
            }
        )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate",
                        "semanticVersion": "2.1.0",
                        "rules": rules_list,
                    }
                },
                "results": results_list,
            }
        ],
    }


def audit_base_paired_scientific_bundle(
    *,
    artifact_uri: str,
    numeral_checks: Sequence[Tuple[Any, Any, Any]],
    paired_scores: Sequence[Tuple[Any, Any]],
    threshold: float,
    recall_samples: Sequence[Tuple[Any, Any, Any]],
    resource_runs: Optional[Sequence[Mapping[str, Any]]] = None,
    max_calibration_gap: float = 0.25,
    max_recall_inflation_drop: float = 0.15,
    baseline_fidelity: float = 0.564,
    min_fidelity_gain: float = 0.05,
    max_cost_per_fidelity_usd: Optional[float] = None,
) -> Dict[str, Any]:
    """End-to-end fail-closed scientific audit bundle returning verdict, bps, SARIF, and receipt."""
    findings: List[Dict[str, Any]] = []
    num_ok = 0
    for idx, item in enumerate(numeral_checks):
        if not isinstance(item, (tuple, list)) or len(item) != 3:
            raise ValueError(f"INVALID_NUMERAL_CHECK:{idx}")
        cand, ref, base = item
        eq, diff = compare_math_answers_base_aware_strict(cand, ref, base)
        if eq:
            num_ok += 1
        else:
            findings.append(
                {
                    "rule_id": "PG-BASE-001",
                    "message": f"Base-{base} mismatch: candidate={cand!r}, reference={ref!r}, diff={diff}",
                    "line": idx + 1,
                    "properties": {"requested_base": base, "diff": diff},
                }
            )
    radix_acc = (num_ok / len(numeral_checks)) if numeral_checks else 0.0
    cal = paired_condition_calibration_strict(paired_scores, threshold)
    opt = find_optimal_paired_threshold_strict(paired_scores)
    if cal["calibration_gap"] > max_calibration_gap:
        findings.append(
            {
                "rule_id": "PG-CAL-002",
                "message": (
                    f"Calibration gap {cal['calibration_gap']} exceeds {max_calibration_gap} "
                    f"(optimal_threshold={opt['optimal_threshold']}, "
                    f"irreducible_overlap_gap={opt['irreducible_overlap_gap']})"
                ),
                "line": 1,
                "properties": {"calibration_gap": cal["calibration_gap"], "optimal_threshold": opt["optimal_threshold"]},
            }
        )
    dedup = deduplicated_recall_audit_strict(recall_samples)
    if dedup["recall_inflation_drop_mean"] > max_recall_inflation_drop:
        findings.append(
            {
                "rule_id": "PG-DEDUP-003",
                "message": (
                    f"Semantic duplication recall inflation {dedup['recall_inflation_drop_mean']} "
                    f"exceeds {max_recall_inflation_drop}"
                ),
                "line": 1,
                "properties": {"recall_inflation_drop_mean": dedup["recall_inflation_drop_mean"]},
            }
        )
    res_audit: Optional[Dict[str, Any]] = None
    if resource_runs is not None:
        res_audit = resource_fidelity_tradeoff_audit_strict(
            resource_runs,
            baseline_fidelity=baseline_fidelity,
            min_fidelity_gain=min_fidelity_gain,
            max_cost_per_fidelity_usd=max_cost_per_fidelity_usd,
        )
        if not res_audit["passed"]:
            findings.append(
                {
                    "rule_id": "PG-RES-004",
                    "message": f"Resource-fidelity audit failed: {','.join(res_audit['violations'])}",
                    "line": 1,
                    "properties": {"violations": res_audit["violations"], "total_cost_usd": res_audit["total_cost_usd"]},
                }
            )
    radix_bps = int(round(radix_acc * 10000))
    paired_bps = int(round(cal["both_correct_acc"] * 10000))
    cal_tight_bps = max(0, min(10000, int(round((1.0 - cal["calibration_gap"]) * 10000))))
    dedup_honest_bps = max(0, min(10000, int(round((1.0 - max(0.0, dedup["recall_inflation_drop_mean"])) * 10000))))
    gate_bps = proofgate_base_paired_audit_gate_bps(
        radix_bps, paired_bps, cal_tight_bps, dedup_honest_bps
    )
    sarif = build_base_paired_sarif_v210(artifact_uri=artifact_uri, findings=findings)
    verdict = "ACCEPT" if (gate_bps >= 25440 and len(findings) == 0) else "REJECT"
    summary = {
        "verdict": verdict,
        "gate_bps": gate_bps,
        "coords_bps": {
            "radix_acc_bps": radix_bps,
            "paired_both_bps": paired_bps,
            "cal_tight_bps": cal_tight_bps,
            "dedup_honest_bps": dedup_honest_bps,
        },
        "calibration": cal,
        "optimal_threshold_sweep": opt,
        "deduplicated_recall": dedup,
        "resource_fidelity": res_audit,
        "finding_count": len(findings),
        "sarif": sarif,
    }
    summary["jcs_sha256"] = _canonical_sha256(summary)
    return summary
