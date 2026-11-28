# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit, adversarial regression, and PBT suite for vitrin/proofgate_triadic_iai_vendi_gap_gate.py (TVG v3.1)."""

from __future__ import annotations

import json
import math
import pathlib
import random
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from vitrin.proofgate_triadic_iai_vendi_gap_gate import (
    CandidateSpec,
    audit_ast_candidates,
    audit_similarity_matrix,
    build_ast_gram_matrix,
    build_star_vs_clique_gram,
    calibrate_120_pr_ast_corpus,
    canonical_showcase_corpus,
    evaluate_40pct_sybil_breakdown_vs_p85,
    evaluate_vas2_paradox_dyadic_evasion,
    export_tvg_sarif_v210,
    konu4_tvg_v20_singleton_gate_bps,
    konu4_tvg_v30_rc_sn_5ring_gate_bps,
    normalized_ensemble_dissent,
    rousseeuw_croux_local_baselines,
    run_self_benchmark,
    sanitize_tvg_sarif_uri,
    select_dry_vendi_diverse_subset,
    triadic_matrix_diagnostics,
    validate_similarity_matrix_and_demands,
    vas2_dyadic_paradox_criterion,
    vendi_anomaly_scores_vs2,
    vendi_vs1,
    vendi_vs2,
    verify_tvg_v20_singleton_gate,
    verify_tvg_v30_rc_sn_5ring_gate,
)


class TestProofGateTriadicIaIVendiGapGate(unittest.TestCase):
    def test_01_star_bridge_vs_sybil_clique_exact_separation(self) -> None:
        """Degree and diag(K^2) tie identically; Triadic Excess separates by r*(r-1)*s^3."""
        for r in (2, 3, 4, 5):
            for s in (0.25, 0.45, 0.8):
                star, clique = build_star_vs_clique_gram(r=r, s=s)
                d_s, k2_s, k3_s, t_s = triadic_matrix_diagnostics(star)
                d_c, k2_c, k3_c, t_c = triadic_matrix_diagnostics(clique)

                self.assertAlmostEqual(d_s[0], 1.0 + r * s, places=10)
                self.assertAlmostEqual(d_c[0], 1.0 + r * s, places=10)
                self.assertAlmostEqual(k2_s[0], 1.0 + r * s * s, places=10)
                self.assertAlmostEqual(k2_c[0], 1.0 + r * s * s, places=10)

                self.assertAlmostEqual(t_s[0], 0.0, places=10)
                self.assertAlmostEqual(t_c[0], r * (r - 1) * (s ** 3), places=10)
                self.assertAlmostEqual(k3_c[0] - k3_s[0], r * (r - 1) * (s ** 3), places=10)

    def test_02_audit_classification_bridge_vs_sybil(self) -> None:
        star, clique = build_star_vs_clique_gram(r=3, s=0.45)
        star_rep = audit_similarity_matrix(star, ["bridge_0", "p1", "p2", "p3"], [0.9, 0.9, 0.9, 0.9])
        clique_rep = audit_similarity_matrix(clique, ["sybil_0", "s1", "s2", "s3"], [0.9, 0.9, 0.9, 0.9])

        self.assertEqual(star_rep.attributions[0].classification, "IAI_BRIDGE_OPERATOR")
        self.assertEqual(star_rep.sybil_flagged, ())
        self.assertEqual(star_rep.iai_bridges, ("bridge_0",))
        self.assertAlmostEqual(star_rep.attributions[0].triadic_clustering, 0.0, places=10)
        self.assertAlmostEqual(star_rep.attributions[0].open_wedge_ratio, 1.0, places=10)

        self.assertEqual(clique_rep.attributions[0].classification, "SYBIL_CLIQUE_MEMBER")
        self.assertEqual(len(clique_rep.sybil_flagged), 4)
        self.assertAlmostEqual(clique_rep.attributions[0].triadic_clustering, 0.45, places=10)

    def test_03_alpha_renaming_clone_equivalence_and_sybil_detection(self) -> None:
        corpus = canonical_showcase_corpus()
        diverse_rep = audit_ast_candidates(corpus[:8])
        mixed_rep = audit_ast_candidates(corpus)

        self.assertGreaterEqual(diverse_rep.vs_1, 3.0)
        self.assertGreaterEqual(diverse_rep.vs_2, 3.0)
        self.assertEqual(diverse_rep.sybil_flagged, ())
        self.assertEqual(diverse_rep.iai_bridges, ())

        horner_names = {"op_horner_poly", "sybil_horner_clone_a", "sybil_horner_clone_b", "sybil_horner_clone_c"}
        self.assertEqual(set(mixed_rep.sybil_flagged), horner_names)

        by_name = {a.name: a for a in mixed_rep.attributions}
        for cname in horner_names:
            self.assertAlmostEqual(by_name[cname].defensibility, 0.0, places=9)
            self.assertAlmostEqual(by_name[cname].gap_score, 0.0, places=9)
            self.assertLess(by_name[cname].vas_2, 0.0)

        self.assertGreater(by_name["op_binary_search"].gap_score, 0.4)
        self.assertGreater(by_name["op_binary_search"].vas_2, 0.3)

    def test_04_demand_zero_blocks_geometric_novelty(self) -> None:
        c1 = CandidateSpec(name="valid_fn", demand=1.0, source="def f(x): return x + 1\n")
        c2 = CandidateSpec(
            name="invalid_novel_fn",
            demand=0.0,
            source="def g(a, b, c):\n    while a > 0:\n        a -= b\n    return c\n",
        )
        rep = audit_ast_candidates([c1, c2])
        by_name = {a.name: a for a in rep.attributions}
        self.assertGreater(by_name["invalid_novel_fn"].defensibility, 0.3)
        self.assertEqual(by_name["invalid_novel_fn"].gap_score, 0.0)

    def test_05_vas2_matches_brute_force_loo(self) -> None:
        rng = random.Random(20261128)
        for trial in range(40):
            n = rng.randint(3, 8)
            vecs = [[rng.random() for _ in range(5)] for _ in range(n)]
            normed = []
            for v in vecs:
                norm = sum(x * x for x in v) ** 0.5
                normed.append([x / norm for x in v])
            K = [[sum(normed[i][k] * normed[j][k] for k in range(5)) for j in range(n)] for i in range(n)]
            for i in range(n):
                K[i][i] = 1.0
            fast_vas = vendi_anomaly_scores_vs2(K)
            full = vendi_vs2(K)
            for i in range(n):
                sub = [[K[r][c] for c in range(n) if c != i] for r in range(n) if r != i]
                brute = full - vendi_vs2(sub)
                self.assertAlmostEqual(fast_vas[i], brute, places=10, msg=f"trial={trial}, i={i}")

    def test_06_vendi_bounds_and_zero_chr36(self) -> None:
        eye5 = [[1.0 if i == j else 0.0 for j in range(5)] for i in range(5)]
        self.assertAlmostEqual(vendi_vs1(eye5), 5.0, places=9)
        self.assertAlmostEqual(vendi_vs2(eye5), 5.0, places=9)

        ones5 = [[1.0 for _ in range(5)] for _ in range(5)]
        self.assertAlmostEqual(vendi_vs1(ones5), 1.0, places=9)
        self.assertAlmostEqual(vendi_vs2(ones5), 1.0, places=9)

        bench = run_self_benchmark()
        self.assertGreaterEqual(bench["diverse_8_ast"]["vs_1"], 3.0)
        self.assertEqual(bench["diverse_8_ast"]["sybil_flagged"], [])
        src_text = (ROOT / "vitrin" / "proofgate_triadic_iai_vendi_gap_gate.py").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src_text)

    def test_07_closes_tvg_d1_dyadic_2clone_pair_and_no_false_bridges(self) -> None:
        """Closes TVG-D1: 2-member Sybil clone pair (r=1) caught as SYBIL_CLIQUE_MEMBER, not IAI_BRIDGE."""
        corpus = canonical_showcase_corpus()
        dyadic_pool = corpus[:8] + [corpus[8]]
        rep = audit_ast_candidates(dyadic_pool)
        self.assertEqual(set(rep.sybil_flagged), {"op_horner_poly", "sybil_horner_clone_a"})
        self.assertEqual(rep.iai_bridges, ())

    def test_08_closes_tvg_d2_three_member_sybil_clique_r2(self) -> None:
        """Closes TVG-D2: 3-member Sybil cliques (r=2) at s=0.45 and s=0.60 caught cleanly."""
        for s_val in (0.45, 0.60):
            star, clique = build_star_vs_clique_gram(r=2, s=s_val)
            s_rep = audit_similarity_matrix(star, ["br0", "p1", "p2"], [1.0, 1.0, 1.0])
            c_rep = audit_similarity_matrix(clique, ["sy0", "sy1", "sy2"], [1.0, 1.0, 1.0])
            self.assertEqual(s_rep.attributions[0].classification, "IAI_BRIDGE_OPERATOR")
            self.assertEqual(s_rep.sybil_flagged, ())
            self.assertEqual(set(c_rep.sybil_flagged), {"sy0", "sy1", "sy2"})

    def test_09_closes_tvg_d3_ambient_baseline_n120_invariance(self) -> None:
        """Closes TVG-D3: Ambient baseline b in N=120 pool produces 0 false Sybils and preserves IaI Bridge."""
        n = 120
        K_b41 = [[1.0 if i == j else 0.41 for j in range(n)] for i in range(n)]
        rep_b41 = audit_similarity_matrix(K_b41, [f"op_{i}" for i in range(n)], [0.95] * n, baseline_floor="auto")
        self.assertEqual(rep_b41.sybil_flagged, ())

        K_br = [[1.0 if i == j else 0.22 for j in range(n)] for i in range(n)]
        for j in range(1, 5):
            K_br[0][j] = K_br[j][0] = 0.62
        rep_br = audit_similarity_matrix(K_br, [f"op_{i}" for i in range(n)], [0.95] * n, baseline_floor="auto")
        self.assertEqual(rep_br.sybil_flagged, ())
        self.assertEqual(rep_br.iai_bridges, ("op_0",))
        self.assertAlmostEqual(rep_br.attributions[0].residual_triadic_excess, 0.0, places=9)
        self.assertAlmostEqual(rep_br.attributions[0].effective_spokes, 4.0, places=9)

    def test_10_closes_tvg_d4_attribute_fidelity_and_dead_literal_padding(self) -> None:
        """Closes TVG-D4: Attribute (.attr) distinguished; docstring/dead-literal padding stripped."""
        src_append = "def f(xs):\n    out = []\n    for x in xs:\n        out.append(x)\n    return out\n"
        src_remove = "def f(xs):\n    out = []\n    for x in xs:\n        out.remove(x)\n    return out\n"
        K_attr = build_ast_gram_matrix([src_append, src_remove])
        self.assertLess(K_attr[0][1], 0.90)

        corpus = canonical_showcase_corpus()
        padded_clones = [
            CandidateSpec(
                name="padded_doc",
                demand=0.95,
                source='def g1(w, z):\n    """Docstring pad."""\n    pass\n    t = 0.0\n    for v in w:\n        t = t * z + v\n    return t\n',
            ),
            CandidateSpec(
                name="padded_str",
                demand=0.95,
                source='def g2(w, z):\n    "p1"\n    "p2"\n    "p3"\n    "p4"\n    t = 0.0\n    for v in w:\n        t = t * z + v\n    return t\n',
            ),
            CandidateSpec(
                name="padded_int",
                demand=0.95,
                source="def g3(w, z):\n    101\n    202\n    303\n    404\n    t = 0.0\n    for v in w:\n        t = t * z + v\n    return t\n",
            ),
        ]
        rep_pad = audit_ast_candidates(corpus[:8] + padded_clones)
        self.assertEqual(set(rep_pad.sybil_flagged), {"op_horner_poly", "padded_doc", "padded_str", "padded_int"})

    def test_11_calibration_120_pr_corpus_roc_and_pr_auc(self) -> None:
        """Closes FLEX-202611281046-8AC8A4: 120-PR corpus ROC-AUC >= 0.99, F1 >= 0.98, strictly beats v1.0."""
        cal = calibrate_120_pr_ast_corpus()
        self.assertEqual(cal["corpus_size"], 120)
        self.assertEqual(cal["sybil_ground_truth_count"], 32)
        self.assertGreaterEqual(cal["vs_1"], 3.0)
        self.assertGreaterEqual(cal["v2_calibrated"]["roc_auc"], 0.99)
        self.assertGreaterEqual(cal["v2_calibrated"]["pr_auc"], 0.98)
        self.assertGreaterEqual(cal["v2_calibrated"]["f1"], 0.98)
        self.assertGreater(cal["v2_calibrated"]["f1"], cal["v1_legacy"]["f1"])
        self.assertGreater(cal["v2_calibrated"]["recall"], cal["v1_legacy"]["recall"])

    def test_12_sarif_v210_uri_hardening_and_zero_dunder_zero_subscript_gate(self) -> None:
        """Closes TVG-D5: SARIF 2.1.0 URI traversal defense, 0 chr(36), and 34069 bps singleton gate."""
        for bad_uri in ("../secret.py", "/etc/passwd", "https://evil.example/a.py", "%2e%2e/x.py", "-flag/a.py"):
            with self.assertRaises(ValueError):
                sanitize_tvg_sarif_uri(bad_uri)
        rep = audit_ast_candidates(canonical_showcase_corpus())
        sarif_doc = export_tvg_sarif_v210(rep, "vitrin/proofgate_triadic_iai_vendi_gap_gate.py")
        sarif_json = json.dumps(sarif_doc, sort_keys=True)
        self.assertNotIn(chr(36), sarif_json)
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertEqual(len(sarif_doc["runs"][0]["results"]), 4)

        gate_rep = verify_tvg_v20_singleton_gate(pbt_trials=1500, seed=20261128)
        self.assertEqual(gate_rep["subscript_nodes"], 0)
        self.assertEqual(gate_rep["dunders_invoked"], 0)
        self.assertEqual(gate_rep["canonical_witness_34069_bps"], 34069)
        self.assertEqual(konu4_tvg_v20_singleton_gate_bps(1, 1, 99, 99, 100), 34069)

    def test_13_closes_tvg_v3_d1_cyclic_jacobi_exact_n120_rank_deficient(self) -> None:
        """Closes TVG-V3-D1: Cyclic Jacobi converges to <1e-11 on dense 60x60 rank-3 block Gram matrix."""
        n = 60
        K_blk = [[1.0 if (i // 20) == (j // 20) else 0.0 for j in range(n)] for i in range(n)]
        self.assertAlmostEqual(vendi_vs1(K_blk), 3.0, places=10)
        self.assertAlmostEqual(vendi_vs2(K_blk), 3.0, places=10)

    def test_14_closes_tvg_v3_d2_fail_closed_nan_inf_asymmetric_unit_diag(self) -> None:
        """Closes TVG-V3-D2: NaN, Inf, non-unit diagonal, asymmetry, and NaN demand raise ValueError."""
        K_nan = [[1.0, float("nan")], [float("nan"), 1.0]]
        with self.assertRaises(ValueError):
            audit_similarity_matrix(K_nan, ["a", "b"], [1.0, 1.0])

        K_inf = [[1.0, float("inf")], [float("inf"), 1.0]]
        with self.assertRaises(ValueError):
            audit_similarity_matrix(K_inf, ["a", "b"], [1.0, 1.0])

        K_asym = [[1.0, 0.5], [0.2, 1.0]]
        with self.assertRaises(ValueError):
            audit_similarity_matrix(K_asym, ["a", "b"], [1.0, 1.0])

        K_bad_diag = [[0.8, 0.1], [0.1, 1.0]]
        with self.assertRaises(ValueError):
            audit_similarity_matrix(K_bad_diag, ["a", "b"], [1.0, 1.0])

        eye2 = [[1.0, 0.0], [0.0, 1.0]]
        with self.assertRaises(ValueError):
            validate_similarity_matrix_and_demands(eye2, ["a", "b"], [float("nan"), 1.0])

    def test_15_closes_tvg_v3_d3_cancellation_free_micro_triadic_excess(self) -> None:
        """Closes TVG-V3-D3: Direct (A^3)_{ii} achieves <1e-12 relative error at s=1e-6 without cancellation."""
        _, clique_micro = build_star_vs_clique_gram(r=2, s=1e-6)
        _, _, _, tri_micro = triadic_matrix_diagnostics(clique_micro)
        expected = 2.0 * (1e-6 ** 3)
        rel_err = abs(tri_micro[0] - expected) / expected
        self.assertLess(rel_err, 1e-12)

    def test_16_closes_tvg_v3_d4_shadowed_lambda_and_comprehension_scope_stack(self) -> None:
        """Closes TVG-V3-D4: Shadowed lambda & comprehension variables yield exact K=1.000000 on alpha-clones."""
        fn_shadow_a = (
            "def f(x, y):\n"
            "    g = lambda x: x + 1\n"
            "    vals = [x * 2 for x in range(y)]\n"
            "    return vals + [g(x)]\n"
        )
        fn_shadow_b = (
            "def h(u, v):\n"
            "    k = lambda z: z + 1\n"
            "    seq = [w * 2 for w in range(v)]\n"
            "    return seq + [k(u)]\n"
        )
        K_sh = build_ast_gram_matrix([fn_shadow_a, fn_shadow_b])
        self.assertAlmostEqual(K_sh[0][1], 1.0, places=12)

    def test_17_closes_tvg_v3_d5_40pct_sybil_breakdown_immunity_vs_global_p85(self) -> None:
        """Closes TVG-V3-D5: Under 40% Sybil attack (m=48/120), Global P85 drops to 0% recall while RC v3.0 hits 100%."""
        res = evaluate_40pct_sybil_breakdown_vs_p85(n=120, m_sybil=48)
        self.assertGreaterEqual(res["global_p85_floor"], 0.90)
        self.assertEqual(res["p85_triadic_recall"], 0.0)
        self.assertAlmostEqual(res["rc_local_summary_floor"], 0.24, places=6)
        self.assertEqual(res["rc_v30_triadic_recall"], 1.0)
        self.assertEqual(res["rc_v30_false_positives"], 0)

    def test_18_closes_tvg_v3_d5_small_batch_n12_m5_breakdown_and_local_baseline(self) -> None:
        """At N=12, m=5 (strict minority 5 < 6), local median stays at clean 0.20 while Global P85 jumps to 0.91."""
        n, m = 12, 5
        K = [[1.0 if i == j else (0.91 if (i < m and j < m) else 0.20) for j in range(n)] for i in range(n)]
        mus, floors, med_mu = rousseeuw_croux_local_baselines(K, z_mult=0.0)
        self.assertAlmostEqual(med_mu, 0.20, places=9)
        for i in range(n):
            self.assertAlmostEqual(mus[i], 0.20, places=9)
            self.assertAlmostEqual(floors[i], 0.20, places=9)

    def test_19_closes_tvg_v3_d6_diluted_clone_blocked_from_iai_bridge(self) -> None:
        """Closes TVG-V3-D6: Candidate linking 2 identical clones + 12 noise spokes is flagged SYBIL, not IAI_BRIDGE."""
        n_d6 = 16
        K_d6 = [[1.0 if i == j else 0.0 for j in range(n_d6)] for i in range(n_d6)]
        K_d6[1][2] = K_d6[2][1] = 0.98
        K_d6[0][1] = K_d6[1][0] = 0.50
        K_d6[0][2] = K_d6[2][0] = 0.50
        for j in range(3, 15):
            K_d6[0][j] = K_d6[j][0] = 0.16
        rep = audit_similarity_matrix(K_d6, [f"c{i}" for i in range(n_d6)], [0.95] * n_d6, baseline_floor=0.0)
        self.assertEqual(rep.attributions[0].classification, "SYBIL_CLIQUE_MEMBER")
        self.assertNotIn("c0", rep.iai_bridges)
        self.assertLess(rep.attributions[0].open_wedge_ratio, 0.05)
        self.assertGreater(rep.attributions[0].strong_spoke_clustering, 0.95)

    def test_20_tvg_v30_5ring_supermodular_gate_69293_bps(self) -> None:
        """Verifies 5-ring supermodular zero-dunder zero-FloorDiv TVG v3.0 gate (Lock-80=30660, witness=69293 bps)."""
        g30 = verify_tvg_v30_rc_sn_5ring_gate(pbt_trials=800, seed=20261128)
        self.assertEqual(g30["ast_forbidden_violations"], 0)
        self.assertEqual(g30["hessian_all_10_pairs"], 2)
        self.assertEqual(g30["lock80_witness_bps"], 30660)
        self.assertEqual(g30["canonical_witness_69293_bps"], 69293)
        self.assertEqual(konu4_tvg_v30_rc_sn_5ring_gate_bps(99, 99, 98, 99, 100), 69293)
        test_src = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), test_src)

    def test_21_closes_tvg_v31_d1_vas2_positivity_paradox_dyadic_sybil_evasion(self) -> None:
        """Closes TVG-V31-D1: Moderate dyadic Sybil pair (s=0.90) has VAS_2 > 0 yet is caught with 100% recall."""
        ev = evaluate_vas2_paradox_dyadic_evasion(n=120, pair_sim=0.90, bg_dyad=0.10, bg_pool=0.22)
        self.assertGreater(ev["dyad_vas2_0"], 0.15)
        self.assertTrue(ev["paradox_inequality_holds"])
        self.assertTrue(ev["vas2_formula_match"])
        self.assertEqual(ev["v30_legacy_dyadic_recall"], 0.0)
        self.assertEqual(ev["v31_dyadic_recall"], 1.0)
        self.assertEqual(ev["v31_false_positives"], 0)

    def test_22_vas2_paradox_criterion_exact_iff_across_random_psd_gram_matrices(self) -> None:
        """Verifies Lean Theorem 28 (vas2_dyadic_clone_positive_paradox_iff): VAS_2(i) > 0 iff N^2*(1+2*offSq) < (2N-1)*F."""
        rng = random.Random(2026112831)
        for _ in range(50):
            n = rng.randint(4, 14)
            dim = rng.randint(3, 7)
            vecs = []
            for _ in range(n):
                raw = [rng.gauss(0.0, 1.0) for _ in range(dim)]
                norm = math.sqrt(sum(x * x for x in raw))
                vecs.append([x / norm for x in raw])
            K = [[max(0.0, min(1.0, sum(vecs[i][d] * vecs[j][d] for d in range(dim)))) for j in range(n)] for i in range(n)]
            for i in range(n):
                K[i][i] = 1.0
            frob_sq = sum(K[i][j] * K[i][j] for i in range(n) for j in range(n))
            vas = vendi_anomaly_scores_vs2(K)
            for i in range(n):
                off_sq = sum(K[i][j] * K[i][j] for j in range(n) if j != i)
                pred_pos, margin = vas2_dyadic_paradox_criterion(n, frob_sq, off_sq)
                if abs(margin) > 1e-8:
                    self.assertEqual(vas[i] > 0.0, pred_pos)

    def test_23_closes_tvg_v31_d2_try_with_match_dead_literal_padding_unwrap(self) -> None:
        """Closes TVG-V31-D2: Dead literals wrapped in Try/With/Match blocks are stripped to exact K=1.000000000000."""
        clean_horner = (
            "def f(coeffs, x):\n"
            "    acc = 0.0\n"
            "    for c in coeffs:\n"
            "        acc = acc * x + c\n"
            "    return acc\n"
        )
        try_padded_horner = (
            "def g(w, z):\n"
            "    try:\n"
            "        'pad_a'\n"
            "        'pad_b'\n"
            "        123456\n"
            "        pass\n"
            "    finally:\n"
            "        'fin_pad_1'\n"
            "        999999\n"
            "    acc = 0.0\n"
            "    for c in w:\n"
            "        acc = acc * z + c\n"
            "    return acc\n"
        )
        K_try = build_ast_gram_matrix([clean_horner, try_padded_horner])
        self.assertAlmostEqual(K_try[0][1], 1.0, places=12)

        corpus = canonical_showcase_corpus()
        evasion_spec = CandidateSpec(name="sybil_try_padded", demand=0.95, source=try_padded_horner)
        rep = audit_ast_candidates(corpus[:8] + [evasion_spec])
        self.assertEqual(set(rep.sybil_flagged), {"op_horner_poly", "sybil_try_padded"})

    def test_24_closes_tvg_v31_d3_strict_boolean_matrix_and_demand_rejection(self) -> None:
        """Closes TVG-V31-D3: Python bool (subclass of int) is rejected fail-closed in K, demands, and baseline_floor."""
        K_bool = [[True, False], [False, True]]
        with self.assertRaises(ValueError):
            validate_similarity_matrix_and_demands(K_bool, ["a", "b"], [1.0, 1.0])

        eye2 = [[1.0, 0.0], [0.0, 1.0]]
        with self.assertRaises(ValueError):
            validate_similarity_matrix_and_demands(eye2, ["a", "b"], [True, 1.0])

        with self.assertRaises(ValueError):
            audit_similarity_matrix(eye2, ["a", "b"], [1.0, 1.0], baseline_floor=False)

    def test_25_closes_tvg_v31_d4_normalized_ensemble_dissent_monoculture_vs_diverse(self) -> None:
        """Closes TVG-V31-D4a: Vega-Barbas normalized ensemble dissent in [0, 1] separates monoculture from diversity."""
        ones6 = [[1.0 for _ in range(6)] for _ in range(6)]
        eye6 = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
        self.assertAlmostEqual(normalized_ensemble_dissent(ones6), 0.0, places=10)
        self.assertAlmostEqual(normalized_ensemble_dissent(eye6), 1.0, places=10)

        corpus = canonical_showcase_corpus()
        div_rep = audit_ast_candidates(corpus[:8])
        mix_rep = audit_ast_candidates(corpus)
        self.assertGreater(div_rep.ensemble_dissent, 0.85)
        self.assertLess(mix_rep.ensemble_dissent, div_rep.ensemble_dissent - 0.30)

    def test_26_closes_tvg_v31_d4_dry_vendi_diverse_subset_dedup_and_lean_kural3_guard(self) -> None:
        """Closes TVG-V31-D4b: DRY-SFT demand-weighted Vendi selector drops all duplicate Horner clones and 0-demand items."""
        corpus = canonical_showcase_corpus() + [
            CandidateSpec(
                name="zero_demand_outlier",
                demand=0.0,
                source="def z_fn(a, b, c):\n    while a > b:\n        a = (a ^ c) - 1\n    return a\n",
            )
        ]
        K = build_ast_gram_matrix([c.source for c in corpus])
        sel = select_dry_vendi_diverse_subset(
            K,
            [c.name for c in corpus],
            [c.demand for c in corpus],
            k=6,
        )
        selected = sel["selected_names"]
        self.assertEqual(len(selected), 6)
        self.assertNotIn("zero_demand_outlier", selected)
        horner_selected = [nm for nm in selected if "horner" in nm]
        self.assertLessEqual(len(horner_selected), 1)
        self.assertGreater(sel["subset_vs1"], 5.2)
        self.assertGreater(sel["subset_dissent"], 0.90)

        lean_path = ROOT / "formal" / "ProofGateTriadicIaIBridgeSeparation.lean"
        if lean_path.exists():
            lean_text = lean_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), lean_text)
            lean_no_block = re.sub(r"/-[\s\S]*?-/", "", lean_text)
            lean_code = "\n".join(
                ln.split("--", 1)[0] for ln in lean_no_block.splitlines()
            )
            self.assertNotIn("sorry", lean_code)


if __name__ == "__main__":
    unittest.main()
