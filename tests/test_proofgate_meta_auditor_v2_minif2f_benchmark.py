# SPDX-License-Identifier: MIT
"""Unit tests for docs/benchmarks/proofgate_meta_auditor_v2_minif2f_benchmark.json and runner."""

from __future__ import annotations

import json
import unittest
from pathlib import Path

from tools import proofgate_meta_auditor_v2_minif2f_benchmark as bench


REPO_ROOT = Path(__file__).resolve().parent.parent
BENCH_JSON = REPO_ROOT / "docs" / "benchmarks" / "proofgate_meta_auditor_v2_minif2f_benchmark.json"


class TestMetaAuditorV2MiniF2FBenchmark(unittest.TestCase):
    def test_benchmark_json_artifact_exists_and_schema_valid(self) -> None:
        self.assertTrue(BENCH_JSON.is_file(), f"Missing benchmark artifact: {BENCH_JSON}")
        raw = BENCH_JSON.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw, "Benchmark JSON must not contain literal chr(36)")
        data = json.loads(raw)

        self.assertEqual(data["schema_version"], "proofgate.meta_auditor_v2.minif2f_benchmark.v1")
        self.assertEqual(data["work_item"], "IS-APARSKA-DB5089")
        self.assertEqual(data["package_id"], "EYLEM-18777-12010150")
        self.assertTrue(data["auditor"]["differential_64_parity"])
        self.assertEqual(data["auditor"]["clopper_pearson_first_passing_n"], 59)
        self.assertEqual(data["auditor"]["pure_ast_gate_co_names"], [])

        corpus = data["corpus"]
        self.assertEqual(corpus["name"], "miniF2F-lean4")
        self.assertEqual(corpus["total_problem_files"], 488)
        self.assertEqual(corpus["valid_files"], 244)
        self.assertEqual(corpus["test_files"], 244)
        self.assertGreater(corpus["total_bytes"], 100000)

        cpu = data["cpu_overhead"]
        self.assertGreater(cpu["lean_only_mode"]["full_corpus_cpu_ms_mean"], 0.0)
        self.assertGreater(cpu["lean_plus_python_ast_mode"]["full_corpus_cpu_ms_mean"], 0.0)
        self.assertGreater(cpu["lean_only_mode"]["throughput_files_per_cpu_sec"], 100.0)
        self.assertGreater(data["memory_overhead"]["tracemalloc_peak_bytes"], 0)

        err = data["error_rate_evaluation"]
        self.assertEqual(err["total_evaluated"], 976)
        self.assertEqual(err["true_positives"], 488)
        self.assertEqual(err["true_negatives"], 488)
        self.assertEqual(err["false_positives"], 0)
        self.assertEqual(err["false_negatives"], 0)
        self.assertEqual(err["overall_error_rate"], 0.0)
        self.assertEqual(err["f1_score"], 1.0)
        self.assertEqual(len(data["evasion_stress_probes"]), 3)

    def test_runner_deterministic_on_synthetic_minif2f_fixture(self) -> None:
        fixture = [
            (
                "valid",
                f"MiniF2F/Valid/sample_{i}.lean",
                f"import Mathlib\ntheorem sample_valid_{i} (x : Nat) : x = x := by sorry\n",
            )
            for i in range(7)
        ] + [
            (
                "test",
                f"MiniF2F/Test/sample_{i}.lean",
                f"import Mathlib\ntheorem sample_test_{i} (a b : Nat) : a + b = b + a := by sorry\n",
            )
            for i in range(7)
        ]
        report = bench.run_benchmark(
            corpus_items=fixture,
            corpus_commit="fixture",
            warmup_passes=1,
            timed_passes=2,
        )
        self.assertEqual(report["corpus"]["total_problem_files"], 14)
        self.assertEqual(report["raw_minif2f_audit"]["flag_counts"]["hasSorry"], 14)
        self.assertEqual(report["error_rate_evaluation"]["total_evaluated"], 28)
        self.assertEqual(report["error_rate_evaluation"]["overall_error_rate"], 0.0)
        self.assertEqual(report["error_rate_evaluation"]["f1_score"], 1.0)
        for cls_stats in report["error_rate_evaluation"]["per_fault_class"].values():
            self.assertEqual(cls_stats["fn"], 0)
            self.assertEqual(cls_stats["exact_bit_match"], cls_stats["total"])


if __name__ == "__main__":
    unittest.main()
