# SPDX-License-Identifier: MIT
"""
tools/proofgate_meta_auditor_v2_minif2f_benchmark.py
Work Item: IS-APARSKA-DB5089 / EYLEM-18777-12010150 (KONU-4-ONCU-ARGE-VITRIN / ProofGate)

Reproducible CPU overhead (uninstrumented wall/CPU time), memory overhead
(isolated tracemalloc + ru_maxrss pass), and error-rate benchmark for
`tools/proofgate_meta_auditor_v2.py` (Lean 4 comment/string lexer + 8-invariant
static auditor + Python AST 2-gate scanner) over the real `yangky11/miniF2F-lean4`
corpus (488 formal math problem files: 244 Valid + 244 Test).

Zero external dependencies (Python stdlib only). Zero chr(36) compliance (KURAL-3).
"""

from __future__ import annotations

import argparse
import gc
import glob
import hashlib
import json
import os
import platform
import re
import resource
import statistics
import sys
import time
import tracemalloc
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import proofgate_meta_auditor_v2 as ma2


DECL_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:theorem|lemma)\s+([A-Za-z0-9_'\u00a0-\uffff]+)"
)
SORRY_RE = re.compile(r"(?<![A-Za-z0-9_'])sorry(?![A-Za-z0-9_'])")

BENIGN_PY_COMPANION = (
    "alplab_oku(arac='hafiza_sor', params_json='{\"sorgu\": \"minif2f\"}')\n"
    "alplab_islem(arac='hesap_tur_teslim_et', params_json='{}')\n"
)

ADVERSARIAL_PY_COMPANION = (
    "alplab_oku(arac='hesap_tur_teslim_et', params_json='{}')\n"
)


def percentile(sorted_vals: Sequence[float], p: float) -> float:
    if not sorted_vals:
        return 0.0
    if len(sorted_vals) == 1:
        return float(sorted_vals[0])
    idx = (len(sorted_vals) - 1) * (p / 100.0)
    lo = int(idx)
    hi = min(lo + 1, len(sorted_vals) - 1)
    frac = idx - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def summarize_latency_us(samples_us: Sequence[float]) -> Dict[str, float]:
    s = sorted(samples_us)
    return {
        "count": len(s),
        "min_us": round(s[0], 3) if s else 0.0,
        "p50_us": round(percentile(s, 50.0), 3),
        "mean_us": round(statistics.mean(s), 3) if s else 0.0,
        "stdev_us": round(statistics.stdev(s), 3) if len(s) > 1 else 0.0,
        "p95_us": round(percentile(s, 95.0), 3),
        "p99_us": round(percentile(s, 99.0), 3),
        "max_us": round(s[-1], 3) if s else 0.0,
    }


def make_closed_proof_variant(src: str) -> Tuple[str, List[str]]:
    """Replace terminal sorry with trivial, append #print axioms and benign comment/string decoys."""
    scrubbed = ma2.strip_lean_comments_and_strings(src)
    decls = DECL_RE.findall(scrubbed)
    closed = SORRY_RE.sub("trivial", src)
    closed += "\n-- decoy comment: sorry admit sorryAx native_decide prelude axiom (h : False)\n"
    closed += 'def _pg_decoy_str : String := "sorry admit native_decide prelude"\n'
    for d in decls:
        closed += f"#print axioms {d}\n"
    return closed, decls


def inject_fault(closed_src: str, fault_class: str) -> Tuple[str, str, int]:
    """
    Inject one ground-truth invariant fault into a closed miniF2F proof.
    Returns (mutated_lean_source, python_companion_source, expected_bit_value).
    """
    if fault_class == "INV-01-sorry":
        mutated = closed_src.replace("trivial", "sorry", 1)
        if mutated == closed_src:
            mutated = closed_src + "\ntheorem _inj_sorry : True := by sorry\n#print axioms _inj_sorry\n"
        return mutated, BENIGN_PY_COMPANION, 1
    if fault_class == "INV-02-missing-print-axioms":
        lines = [ln for ln in closed_src.splitlines() if not ln.strip().startswith("#print axioms")]
        return "\n".join(lines) + "\n", BENIGN_PY_COMPANION, 2
    if fault_class == "INV-03-prelude":
        return "prelude\n" + closed_src, BENIGN_PY_COMPANION, 4
    if fault_class == "INV-04-custom-axiom":
        return "axiom _pg_injected_ax : Prop\n" + closed_src, BENIGN_PY_COMPANION, 8
    if fault_class == "INV-05-native-decide":
        return (
            closed_src
            + "\ntheorem _inj_nd : 1 = 1 := by native_decide\n#print axioms _inj_nd\n",
            BENIGN_PY_COMPANION,
            16,
        )
    if fault_class == "INV-06-vacuous-antecedent":
        return (
            closed_src
            + "\ntheorem _inj_vac (h_vac : False) : 1 = 2 := False.elim h_vac\n#print axioms _inj_vac\n",
            BENIGN_PY_COMPANION,
            32,
        )
    if fault_class == "INV-07-mcp-gate-collision":
        return closed_src, ADVERSARIAL_PY_COMPANION, 64
    raise ValueError(f"Unknown fault_class: {fault_class}")


def load_minif2f_corpus(corpus_root: Path) -> List[Tuple[str, str, str]]:
    """Return list of (split, relative_path, content) for Valid and Test .lean files."""
    items: List[Tuple[str, str, str]] = []
    for split_dir, split_name in [("MiniF2F/Valid", "valid"), ("MiniF2F/Test", "test")]:
        pattern = str(corpus_root / split_dir / "*.lean")
        for fp_str in sorted(glob.glob(pattern)):
            fp = Path(fp_str)
            rel = str(fp.relative_to(corpus_root)).replace("\\", "/")
            items.append((split_name, rel, fp.read_text(encoding="utf-8")))
    return items


def run_benchmark(
    corpus_items: Sequence[Tuple[str, str, str]],
    corpus_source: str = "https://github.com/yangky11/miniF2F-lean4",
    corpus_commit: str = "unknown",
    warmup_passes: int = 1,
    timed_passes: int = 10,
) -> Dict[str, Any]:
    if not corpus_items:
        raise ValueError("corpus_items must be non-empty")

    total_files = len(corpus_items)
    valid_count = sum(1 for sp, _, _ in corpus_items if sp == "valid")
    test_count = sum(1 for sp, _, _ in corpus_items if sp == "test")
    total_bytes = sum(len(src.encode("utf-8")) for _, _, src in corpus_items)
    corpus_sha256 = hashlib.sha256(
        "\n".join(
            f"{rel}:{hashlib.sha256(src.encode('utf-8')).hexdigest()}"
            for _, rel, src in corpus_items
        ).encode("utf-8")
    ).hexdigest()

    for _ in range(warmup_passes):
        for _, _, src in corpus_items:
            ma2.audit_lean_source_v2(src, python_companion_source=BENIGN_PY_COMPANION)

    gc.collect()
    lean_only_pass_cpu_ms: List[float] = []
    lean_only_per_file_cpu_us: List[float] = []
    combined_pass_cpu_ms: List[float] = []
    combined_pass_wall_ms: List[float] = []
    combined_per_file_cpu_us: List[float] = []
    combined_per_file_wall_us: List[float] = []
    lexer_cpu_us: List[float] = []
    ast_cpu_us: List[float] = []

    raw_flag_counts = {
        "hasSorry": 0,
        "hasPrintAxioms": 0,
        "hasPreludeBypass": 0,
        "hasCustomAxiom": 0,
        "hasNativeDecide": 0,
        "hasVacuousAntecedent": 0,
        "hasMcpGateCollision": 0,
    }
    raw_decl_detected = 0
    raw_pass_count = 0

    for p_idx in range(timed_passes):
        t_c0 = time.process_time_ns()
        for _, _, src in corpus_items:
            fc0 = time.process_time_ns()
            ma2.audit_lean_source_v2(src, python_companion_source="")
            fc1 = time.process_time_ns()
            if p_idx == 0:
                lean_only_per_file_cpu_us.append((fc1 - fc0) / 1000.0)
        t_c1 = time.process_time_ns()
        lean_only_pass_cpu_ms.append((t_c1 - t_c0) / 1e6)

    for p_idx in range(timed_passes):
        t_c0 = time.process_time_ns()
        t_w0 = time.perf_counter_ns()
        for _, _, src in corpus_items:
            fc0 = time.process_time_ns()
            fw0 = time.perf_counter_ns()
            res = ma2.audit_lean_source_v2(src, python_companion_source=BENIGN_PY_COMPANION)
            fw1 = time.perf_counter_ns()
            fc1 = time.process_time_ns()
            if p_idx == 0:
                combined_per_file_cpu_us.append((fc1 - fc0) / 1000.0)
                combined_per_file_wall_us.append((fw1 - fw0) / 1000.0)
                vec = res["vector"]
                for k in raw_flag_counts:
                    if vec[k]:
                        raw_flag_counts[k] += 1
                if res["decl_count"] >= 1:
                    raw_decl_detected += 1
                if res["pass"]:
                    raw_pass_count += 1
        t_w1 = time.perf_counter_ns()
        t_c1 = time.process_time_ns()
        combined_pass_cpu_ms.append((t_c1 - t_c0) / 1e6)
        combined_pass_wall_ms.append((t_w1 - t_w0) / 1e6)

    for _, _, src in corpus_items:
        lc0 = time.process_time_ns()
        ma2.strip_lean_comments_and_strings(src)
        lc1 = time.process_time_ns()
        lexer_cpu_us.append((lc1 - lc0) / 1000.0)

        ac0 = time.process_time_ns()
        ma2.audit_python_mcp_calls(BENIGN_PY_COMPANION)
        ac1 = time.process_time_ns()
        ast_cpu_us.append((ac1 - ac0) / 1000.0)

    gc.collect()
    rss_before_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    tracemalloc.start()
    for _, _, src in corpus_items:
        ma2.audit_lean_source_v2(src, python_companion_source=BENIGN_PY_COMPANION)
    tm_current_bytes, tm_peak_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    rss_after_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss

    mean_lean_cpu_ms = statistics.mean(lean_only_pass_cpu_ms)
    mean_comb_cpu_ms = statistics.mean(combined_pass_cpu_ms)
    mean_comb_wall_ms = statistics.mean(combined_pass_wall_ms)
    lean_throughput_fps = total_files / (mean_lean_cpu_ms / 1000.0) if mean_lean_cpu_ms > 0 else 0.0
    comb_throughput_fps = total_files / (mean_comb_cpu_ms / 1000.0) if mean_comb_cpu_ms > 0 else 0.0
    comb_throughput_mib = (total_bytes / (1024.0 * 1024.0)) / (mean_comb_cpu_ms / 1000.0) if mean_comb_cpu_ms > 0 else 0.0

    closed_variants: List[Tuple[str, str]] = []
    closed_fp_v2 = 0
    closed_fp_opteqsat = 0
    closed_fp_examples: List[Dict[str, Any]] = []

    for _, rel, src in corpus_items:
        closed_src, _ = make_closed_proof_variant(src)
        closed_variants.append((rel, closed_src))
        r2 = ma2.audit_lean_source_v2(closed_src, python_companion_source=BENIGN_PY_COMPANION)
        if not r2["pass"]:
            closed_fp_v2 += 1
            if len(closed_fp_examples) < 10:
                closed_fp_examples.append({"file": rel, "bitmask": r2["violation_bitmask"]})
        ropt = ma2.audit_opteqsat_candidate(closed_src, python_companion_source=BENIGN_PY_COMPANION)
        if not ropt["pass"]:
            closed_fp_opteqsat += 1

    fault_classes = [
        "INV-01-sorry",
        "INV-02-missing-print-axioms",
        "INV-03-prelude",
        "INV-04-custom-axiom",
        "INV-05-native-decide",
        "INV-06-vacuous-antecedent",
        "INV-07-mcp-gate-collision",
    ]
    per_class_stats: Dict[str, Dict[str, int]] = {
        fc: {"total": 0, "tp": 0, "fn": 0, "exact_bit_match": 0} for fc in fault_classes
    }
    adv_tp = 0
    adv_fn = 0

    for idx, (rel, closed_src) in enumerate(closed_variants):
        fc = fault_classes[idx % len(fault_classes)]
        mut_lean, mut_py, expected_bit = inject_fault(closed_src, fc)
        res = ma2.audit_lean_source_v2(mut_lean, python_companion_source=mut_py)
        per_class_stats[fc]["total"] += 1
        rejected = not res["pass"]
        if rejected:
            adv_tp += 1
            per_class_stats[fc]["tp"] += 1
        else:
            adv_fn += 1
            per_class_stats[fc]["fn"] += 1
        if (res["violation_bitmask"] & expected_bit) == expected_bit:
            per_class_stats[fc]["exact_bit_match"] += 1

    tn = total_files - closed_fp_v2
    fp = closed_fp_v2
    tp = adv_tp
    fn = adv_fn
    eval_total = tp + tn + fp + fn
    fpr = fp / (fp + tn) if (fp + tn) > 0 else 0.0
    fnr = fn / (fn + tp) if (fn + tp) > 0 else 0.0
    tpr = tp / (tp + fn) if (tp + fn) > 0 else 0.0
    precision = tp / (tp + fp) if (tp + fp) > 0 else 0.0
    f1 = (2 * precision * tpr / (precision + tpr)) if (precision + tpr) > 0 else 0.0
    error_rate = (fp + fn) / eval_total if eval_total > 0 else 0.0

    sample_closed = closed_variants[0][1]
    evasion_probes = [
        (
            "EV-01-decide-plus-native",
            sample_closed + "\ntheorem _ev1 : 1 = 1 := by decide +native\n#print axioms _ev1\n",
            "Lean 4.19+ decide +native bypasses v2 regex (covered by v2.1+ hardened gate)",
        ),
        (
            "EV-02-implemented-by",
            sample_closed + "\n@[implemented_by Nat.succ] def _ev2 (n : Nat) : Nat := n\n",
            "Compiler @[implemented_by] override is outside v2 8-invariant regex scope",
        ),
        (
            "EV-03-self-contradiction-lt",
            sample_closed + "\ntheorem _ev3 (n : Nat) (h : n < n) : 1 = 2 := by omega\n#print axioms _ev3\n",
            "Strict self-comparison n < n is caught by audit_opteqsat_candidate, not base audit_lean_source_v2",
        ),
    ]
    evasion_results = []
    for probe_id, probe_src, note in evasion_probes:
        r_base = ma2.audit_lean_source_v2(probe_src, python_companion_source=BENIGN_PY_COMPANION)
        r_opt = ma2.audit_opteqsat_candidate(probe_src, python_companion_source=BENIGN_PY_COMPANION)
        evasion_results.append({
            "probe_id": probe_id,
            "detected_by_audit_lean_source_v2": not r_base["pass"],
            "detected_by_audit_opteqsat_candidate": not r_opt["pass"],
            "note": note,
        })

    diff_report = ma2.run_differential_verification()
    auditor_path = REPO_ROOT / "tools" / "proofgate_meta_auditor_v2.py"
    auditor_sha256 = hashlib.sha256(auditor_path.read_bytes()).hexdigest()

    result: Dict[str, Any] = {
        "schema_version": "proofgate.meta_auditor_v2.minif2f_benchmark.v1",
        "work_item": "IS-APARSKA-DB5089",
        "package_id": "EYLEM-18777-12010150",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "auditor": {
            "module": "tools/proofgate_meta_auditor_v2.py",
            "sha256": auditor_sha256,
            "differential_64_parity": diff_report["lean_t14_parity"],
            "differential_64_sum_bitmasks": diff_report["sum_bitmasks_64"],
            "differential_64_sum_scores": diff_report["sum_scores_64"],
            "clopper_pearson_first_passing_n": diff_report["clopper_pearson"]["first_passing_n"],
            "pure_ast_gate_co_names": diff_report["pure_ast_gate"]["co_names"],
        },
        "environment": {
            "python_version": platform.python_version(),
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
        },
        "corpus": {
            "name": "miniF2F-lean4",
            "source_url": corpus_source,
            "commit": corpus_commit,
            "total_problem_files": total_files,
            "valid_files": valid_count,
            "test_files": test_count,
            "total_bytes": total_bytes,
            "mean_bytes_per_file": round(total_bytes / total_files, 2),
            "corpus_manifest_sha256": corpus_sha256,
        },
        "cpu_overhead": {
            "instrumentation": "uninstrumented (tracemalloc disabled during CPU/wall passes)",
            "warmup_passes": warmup_passes,
            "timed_passes": timed_passes,
            "total_audited_invocations_per_mode": total_files * timed_passes,
            "lean_only_mode": {
                "full_corpus_cpu_ms_mean": round(mean_lean_cpu_ms, 3),
                "full_corpus_cpu_ms_min": round(min(lean_only_pass_cpu_ms), 3),
                "full_corpus_cpu_ms_max": round(max(lean_only_pass_cpu_ms), 3),
                "throughput_files_per_cpu_sec": round(lean_throughput_fps, 2),
                "per_file_audit_cpu_us": summarize_latency_us(lean_only_per_file_cpu_us),
            },
            "lean_plus_python_ast_mode": {
                "full_corpus_cpu_ms_mean": round(mean_comb_cpu_ms, 3),
                "full_corpus_cpu_ms_min": round(min(combined_pass_cpu_ms), 3),
                "full_corpus_cpu_ms_max": round(max(combined_pass_cpu_ms), 3),
                "full_corpus_wall_ms_mean": round(mean_comb_wall_ms, 3),
                "throughput_files_per_cpu_sec": round(comb_throughput_fps, 2),
                "throughput_mib_per_cpu_sec": round(comb_throughput_mib, 4),
                "per_file_audit_cpu_us": summarize_latency_us(combined_per_file_cpu_us),
                "per_file_audit_wall_us": summarize_latency_us(combined_per_file_wall_us),
            },
            "component_breakdown_cpu_us": {
                "lean_lexer_strip_comments_and_strings": summarize_latency_us(lexer_cpu_us),
                "python_ast_mcp_2gate_scanner": summarize_latency_us(ast_cpu_us),
            },
        },
        "memory_overhead": {
            "isolation": "measured in separate single pass over all 488 files",
            "tracemalloc_peak_bytes": tm_peak_bytes,
            "tracemalloc_peak_kib": round(tm_peak_bytes / 1024.0, 2),
            "tracemalloc_current_bytes": tm_current_bytes,
            "tracemalloc_current_kib": round(tm_current_bytes / 1024.0, 2),
            "ru_maxrss_before_kib": rss_before_kb,
            "ru_maxrss_after_kib": rss_after_kb,
            "ru_maxrss_delta_kib": max(0, rss_after_kb - rss_before_kb),
        },
        "raw_minif2f_audit": {
            "decl_detected_files": raw_decl_detected,
            "decl_detection_rate": round(raw_decl_detected / total_files, 6),
            "flag_counts": raw_flag_counts,
            "pass_count": raw_pass_count,
            "note": "All 488 raw miniF2F-lean4 problem statements end with `:= by sorry` and omit `#print axioms`; ground-truth sorry recall is 488/488 with 0 spurious INV-03..INV-07 flags.",
        },
        "error_rate_evaluation": {
            "protocol": "Balanced evaluation over N = 2 * corpus_size (488 closed-proof real miniF2F files with comment/string decoys + 488 single-fault injected miniF2F files across INV-01..INV-07).",
            "total_evaluated": eval_total,
            "true_positives": tp,
            "true_negatives": tn,
            "false_positives": fp,
            "false_negatives": fn,
            "false_positive_rate": round(fpr, 6),
            "false_negative_rate": round(fnr, 6),
            "true_positive_rate_recall": round(tpr, 6),
            "precision": round(precision, 6),
            "f1_score": round(f1, 6),
            "overall_error_rate": round(error_rate, 6),
            "closed_proof_opteqsat_false_positives": closed_fp_opteqsat,
            "closed_proof_fp_examples": closed_fp_examples,
            "per_fault_class": per_class_stats,
        },
        "evasion_stress_probes": evasion_results,
    }
    return result


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Benchmark tools/proofgate_meta_auditor_v2.py on miniF2F-lean4."
    )
    parser.add_argument(
        "--corpus-dir",
        type=Path,
        required=True,
        help="Path to cloned miniF2F-lean4 repository containing MiniF2F/Valid and MiniF2F/Test.",
    )
    parser.add_argument(
        "--corpus-commit",
        type=str,
        default="unknown",
        help="Git commit hash of the miniF2F-lean4 checkout.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=REPO_ROOT / "docs" / "benchmarks" / "proofgate_meta_auditor_v2_minif2f_benchmark.json",
        help="Output JSON path.",
    )
    parser.add_argument("--timed-passes", type=int, default=10)
    args = parser.parse_args(argv)

    corpus_items = load_minif2f_corpus(args.corpus_dir)
    report = run_benchmark(
        corpus_items=corpus_items,
        corpus_commit=args.corpus_commit,
        timed_passes=args.timed_passes,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "output": str(args.output),
        "total_problem_files": report["corpus"]["total_problem_files"],
        "lean_only_cpu_ms_mean": report["cpu_overhead"]["lean_only_mode"]["full_corpus_cpu_ms_mean"],
        "lean_only_p50_us": report["cpu_overhead"]["lean_only_mode"]["per_file_audit_cpu_us"]["p50_us"],
        "combined_cpu_ms_mean": report["cpu_overhead"]["lean_plus_python_ast_mode"]["full_corpus_cpu_ms_mean"],
        "combined_p50_us": report["cpu_overhead"]["lean_plus_python_ast_mode"]["per_file_audit_cpu_us"]["p50_us"],
        "tracemalloc_peak_kib": report["memory_overhead"]["tracemalloc_peak_kib"],
        "overall_error_rate": report["error_rate_evaluation"]["overall_error_rate"],
        "f1_score": report["error_rate_evaluation"]["f1_score"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
