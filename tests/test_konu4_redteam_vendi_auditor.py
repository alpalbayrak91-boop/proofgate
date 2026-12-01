# SPDX-License-Identifier: MIT
"""Standalone unittest.TestCase regression and PBT suite for KONU-4 Kol-4 Red-Team Vendi Auditor.

Guarantees zero PG-CI-LOADER-BLINDNESS (no bare top-level test_* defs, zero pytest dependency),
zero host-path side-dependencies, and strict KURAL-3 zero ASCII-36 compliance.
"""
from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import random
import sys
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

try:
    from proofgate import konu4_redteam_vendi_auditor as aud
except ImportError:
    import konu4_redteam_vendi_auditor as aud


class TestKonu4RedTeamVendiAuditorStandalone(unittest.TestCase):
    """Hermetic unittest.TestCase suite verifying WL-(1,2) Schur-Hadamard Vendi, VAS_1/VAS_2, and GapScore."""

    def test_01_canonical_10_operator_portfolio_clears_all_gates(self) -> None:
        pool = aud.build_canonical_10_operator_portfolio()
        probe = "def bellman_step(edges, dist):\n    upd = False\n    for u, v, w in edges:\n        if dist[u] + w < dist[v]:\n            dist[v] = dist[u] + w\n            upd = True\n    return upd\n"
        res = aud.audit_konu4_ast_portfolio_hardened(pool, demand_sources=[c["source"] for c in pool] + [probe])
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertGreaterEqual(res["vs1"], 3.0)
        self.assertGreaterEqual(res["qvs2_schur"], 3.0)
        self.assertGreaterEqual(res["mean_gap_score"], 0.45)
        self.assertGreaterEqual(res["min_gap_score"], 0.15)
        self.assertGreaterEqual(res["min_eigenvalue"], -1e-12)
        self.assertIsNotNone(res["theorem_a2_unmet_demand_bound"])
        self.assertGreaterEqual(res["theorem_a2_z0_gap_score"] + 1e-9, res["theorem_a2_unmet_demand_bound"])

    def test_02_ce01_dead_expr_sybil_clones_collapsed_to_vs1_one(self) -> None:
        rep = aud.run_kol4_redteam_audit()
        ce01 = rep["counterexamples"][0]
        self.assertEqual(ce01["legacy_v32"]["verdict"], "ACCEPT")
        self.assertEqual(ce01["hardened_kol4"]["verdict"], "REJECT")
        self.assertAlmostEqual(ce01["hardened_kol4"]["vs1"], 1.0, places=6)
        self.assertAlmostEqual(ce01["hardened_kol4"]["qvs2_schur"], 1.0, places=6)
        self.assertAlmostEqual(ce01["hardened_kol4"]["collision"], 1.0, places=6)

    def test_03_ce02_specguard_v13_augassign_for_and_identity_padding_closed(self) -> None:
        rep = aud.run_kol4_redteam_audit()
        ce02 = rep["counterexamples"][1]
        self.assertEqual(ce02["hardened_kol4"]["verdict"], "REJECT")
        self.assertAlmostEqual(ce02["hardened_kol4"]["vs1"], 1.0, places=6)
        self.assertAlmostEqual(ce02["hardened_kol4"]["qvs2_schur"], 1.0, places=6)

    def test_04_ce03_unbounded_sibling_wl2_distinguishes_5th_child(self) -> None:
        s_a = "def f_a(x):\n    return (1, 2, 3, 4, ~x)\n"
        s_b = "def f_b(x):\n    return (1, 2, 3, 4, not x)\n"
        _, p2_a = aud.extract_wl12_operator_features(s_a)
        _, p2_b = aud.extract_wl12_operator_features(s_b)
        self.assertNotEqual(p2_a, p2_b)

    def test_05_ce04_ordered_debruijn_and_boolean_polarity_vs_alpha_clone(self) -> None:
        sub_pair = [
            {"id": "ab", "source": "def ab(a, b):\n    return a - b\n"},
            {"id": "ba", "source": "def ba(a, b):\n    return b - a\n"},
        ]
        res_sub = aud.audit_konu4_ast_portfolio_hardened(sub_pair, min_vs1=1.2, min_qvs2=1.2, min_mean_gap_score=0.2)
        self.assertEqual(res_sub["verdict"], "ACCEPT")
        self.assertLess(res_sub["max_offdiag_sim"][0], 0.90)

        bool_pair = [
            {"id": "t", "source": "def allow(u):\n    return True\n"},
            {"id": "f", "source": "def deny(u):\n    return False\n"},
        ]
        res_bool = aud.audit_konu4_ast_portfolio_hardened(bool_pair, min_vs1=1.2, min_qvs2=1.2, min_mean_gap_score=0.2)
        self.assertEqual(res_bool["verdict"], "ACCEPT")
        self.assertAlmostEqual(res_bool["vs1"], 2.0, places=6)

        alpha_pair = [
            {"id": "x1", "source": "def f1(a, b):\n    return (a - b) * a\n"},
            {"id": "x2", "source": "def f2(u, v):\n    return (u - v) * u\n"},
        ]
        res_alpha = aud.audit_konu4_ast_portfolio_hardened(alpha_pair)
        self.assertEqual(res_alpha["verdict"], "REJECT")
        self.assertIn("REJECT_DYADIC_CLONE", res_alpha["violations"])
        self.assertAlmostEqual(res_alpha["max_offdiag_sim"][0], 1.0, places=6)

    def test_06_ce05_strict_nan_inf_bool_and_deadweight_gap_guards(self) -> None:
        for bad in (True, False, float("nan"), float("inf"), -0.01, 1.01, "0.5"):
            with self.assertRaises((TypeError, ValueError)):
                aud.strict_unit_interval_float(bad, "probe")
        pool = aud.build_canonical_10_operator_portfolio()
        dw_pool = [dict(c, demand=(0.0 if idx == 3 else 0.95)) for idx, c in enumerate(pool)]
        res_dw = aud.audit_konu4_ast_portfolio_hardened(dw_pool)
        self.assertEqual(res_dw["verdict"], "REJECT")
        self.assertIn("REJECT_DEADWEIGHT_MIN_GAP_SCORE", res_dw["violations"])

    def test_07_ce06_schur_congruent_qvs2_blocks_low_quality_dilution(self) -> None:
        rep = aud.run_kol4_redteam_audit()
        ce06 = rep["counterexamples"][5]
        self.assertGreaterEqual(ce06["naive_uncoupled_qvs2"], 3.0)
        self.assertLess(ce06["hardened_qvs2_schur"], 3.0)
        self.assertEqual(ce06["hardened_verdict"], "REJECT")

    def test_08_pasarkar_dieng_vas_outlier_ranking_and_prop31_eq9_identities(self) -> None:
        rep = aud.run_kol4_redteam_audit()
        vp = rep["pasarkar_dieng_vas_contamination_probe"]
        self.assertEqual(vp["top_anomaly_index_vas1_loo"], 8)
        self.assertEqual(vp["top_anomaly_index_vas2_loo"], 8)
        self.assertAlmostEqual(vp["spearman_loo_vs_prop31_vas1"], 1.0, places=6)
        self.assertAlmostEqual(vp["spearman_loo_vs_prop31_vas2"], 1.0, places=6)

    def test_09_random_psd_gram_matrices_pbt_100_trials(self) -> None:
        rng = random.Random(20261130)
        for _ in range(100):
            n = rng.randint(3, 8)
            d = rng.randint(4, 10)
            vecs = []
            for _i in range(n):
                raw = [rng.uniform(0.0, 1.0) for _j in range(d)]
                nrm = math.sqrt(sum(x * x for x in raw)) or 1.0
                vecs.append([x / nrm for x in raw])
            k1 = aud.gram_from_unit_vectors(vecs)
            k2 = aud.gram_from_unit_vectors(vecs[::-1])
            k_sh = aud.schur_hadamard_kernel(k1, k2)
            quals = [rng.uniform(0.2, 1.0) for _i in range(n)]
            res = aud.compute_schur_vendi_and_pasarkar_dieng_vas(k_sh, qualities=quals)
            self.assertGreaterEqual(res["min_eigenvalue"], -1e-9)
            self.assertGreaterEqual(res["vs1"] + 1e-9, res["vs2"])
            self.assertLessEqual(res["vs1"], float(n) + 1e-9)
            self.assertLessEqual(res["qvs2_schur"], sum(quals) + 1e-9)

    def test_10_loader_parity_and_zero_chr36_hygiene_on_kol4_py_files(self) -> None:
        for py_f in [Path(aud.__file__), Path(__file__)]:
            raw = py_f.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {py_f.name}")
            tree = ast.parse(raw.decode("utf-8"))
            bare_tests = [n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test_")]
            self.assertEqual(bare_tests, [], f"Bare test_* found in {py_f.name}: {bare_tests}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
