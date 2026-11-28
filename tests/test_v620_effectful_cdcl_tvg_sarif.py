# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit & property-based test suite for alplab-vendi-ast-synth v6.2.0 Effectful CDCL + TVG + SARIF
(compatible with standalone proofgate, alplab-vendi-ast-synth, unittest and pytest, 0 ASCII-36 bytes).
"""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
SRC_ROOT = next(
    (
        cand
        for cand in (
            HERE.parent / src / alplab_vendi_ast_synth,
            HERE.parent / alplab_vendi_ast_synth,
            HERE.parent / proofgate,
        )
        if (cand / v620_effectful_cdcl_tvg_sarif.py).exists()
    ),
    HERE.parent / src / alplab_vendi_ast_synth,
)
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from _v620_effectful_tvg_singleton_gate import (
    assert_kural3_zero_chr36_v62_eff,
    konu4_v62_effectful_cdcl_tvg_126op_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v62_eff,
)
from v620_effectful_cdcl_tvg_sarif import (
    EffectfulRegionDagExtractorV36,
    ExtractionGymZeroDepJsonAdapterV36,
    GitBlobSha1VsRawSha256DistinguisherV62,
    ProofGateLiveSarifBridgeV62,
    Tvg120PrCorpusRocCalibratorV62,
    build_alpess_veron_lock80_effectful_egraph,
    build_phantom_cost_defect_egraph_v62,
    compute_exact_dag_cost_and_safety,
    compute_v62_operator_vendi_spectrum,
    run_50_random_cyclic_effectful_cdcl_benchmark,
    run_full_v620_effectful_cdcl_verification,
    upstream_faster_greedy_dag_extract,
    veron_lock80_split_cents,
)


class TestV620EffectfulCdclTvgSarif(unittest.TestCase):
    def test_01_extraction_gym_json_roundtrip_and_nid_to_cid(self) -> None:
        raw = {
            "nodes": {
                "0.0": {"op": "x", "children": [], "eclass": "0", "cost": 2.0, "subsumed": False},
                "1.0": {"op": "mul", "children": ["0.0", "0.0"], "eclass": "1", "cost": 4.0, "subsumed": False},
                "2.0": {"op": "add", "children": ["1.0", "1.0"], "eclass": "2", "cost": 3.0, "subsumed": False},
            },
            "root_eclasses": ["2"],
            "class_data": {"2": {"region_id": "r0"}},
        }
        eg = ExtractionGymZeroDepJsonAdapterV36.loads(json.dumps(raw))
        ext = EffectfulRegionDagExtractorV36(eg)
        tree_res = ext.extract_tree_cost_baseline(["2"])
        dag_res = ext.extract_effect_safe_dag(["2"])
        self.assertEqual(tree_res["tree_cost"], 19.0)
        self.assertEqual(dag_res["dag_cost"], 9.0)
        self.assertTrue(dag_res["effect_safe"])
        dumped = ExtractionGymZeroDepJsonAdapterV36.to_dict(eg)
        self.assertEqual(set(dumped["nodes"].keys()), {"0.0", "1.0", "2.0"})

    def test_02_upstream_faster_greedy_dag_phantom_cost_defect_and_repair(self) -> None:
        eg = build_phantom_cost_defect_egraph_v62()
        up_choices, up_rep = upstream_faster_greedy_dag_extract(eg)
        up_aud = compute_exact_dag_cost_and_safety(eg, up_choices, ["R"])
        self.assertEqual(up_rep["R"], 302.0)
        self.assertEqual(up_aud["true_dag_cost"], 493.0)
        repaired = EffectfulRegionDagExtractorV36(eg).extract_effect_safe_dag(["R"])
        self.assertEqual(repaired["dag_cost"], 302.0)
        self.assertEqual(repaired["choices"]["K"], "K.0")
        self.assertTrue(repaired["effect_safe"])

    def test_03_veron_lock80_effectful_statewalk_rejects_state_fork(self) -> None:
        eg = build_alpess_veron_lock80_effectful_egraph()
        up_choices, _ = upstream_faster_greedy_dag_extract(eg)
        up_aud = compute_exact_dag_cost_and_safety(eg, up_choices, ["ROOT"])
        self.assertFalse(up_aud["effect_safe"])
        self.assertEqual(up_aud["state_fork_count"], 1)

        safe = EffectfulRegionDagExtractorV36(eg).extract_effect_safe_dag(["ROOT"])
        self.assertTrue(safe["effect_safe"])
        self.assertEqual(safe["state_fork_count"], 0)
        self.assertEqual(safe["dag_cost"], 46.0)
        l80, r20 = veron_lock80_split_cents(4276)
        self.assertEqual((l80, r20, l80 + r20), (3420, 856, 4276))

    def test_04_lazy_cdcl_50_cyclic_exact_optimality(self) -> None:
        bench = run_50_random_cyclic_effectful_cdcl_benchmark()
        self.assertEqual(bench["exact_optimum_matches"], 50)
        self.assertGreater(bench["clause_reduction_pct"], 95.0)

    def test_05_tvg_120_pr_roc_pr_calibration(self) -> None:
        cal = Tvg120PrCorpusRocCalibratorV62.calibrate_120_corpus()
        self.assertEqual(cal["corpus_size"], 120)
        self.assertGreaterEqual(cal["excess_clustering_c_roc_auc"], 0.99)
        self.assertEqual(cal["calibrated_operating_point"]["iai_false_flags"], 0)
        self.assertGreater(cal["excess_clustering_c_pr_auc"], cal["raw_unthresholded_c_pr_auc"])
        self.assertGreater(cal["excess_clustering_c_pr_auc"], cal["vas2_only_pr_auc"])

    def test_06_git_blob_sha1_vs_sha256_and_sarif_v210(self) -> None:
        data = b"proofgate deterministic blob verification payload"
        bsha = GitBlobSha1VsRawSha256DistinguisherV62.compute_git_blob_sha1(data)
        rsha = GitBlobSha1VsRawSha256DistinguisherV62.compute_raw_sha256(data)
        r1 = GitBlobSha1VsRawSha256DistinguisherV62.verify_claimed_digest(data, f"git_blob_sha={bsha}")
        r2 = GitBlobSha1VsRawSha256DistinguisherV62.verify_claimed_digest(data, rsha)
        r3 = GitBlobSha1VsRawSha256DistinguisherV62.verify_claimed_digest(data, "a" * 40, explicit_kind="commit_sha1")
        self.assertTrue(r1["matched"] and r1["false_positive_prevented"])
        self.assertTrue(r2["matched"])
        self.assertEqual(r3["verdict"], "UNVERIFIABLE_WITHOUT_COMMIT_OBJECT")
        sarif = ProofGateLiveSarifBridgeV62.build_sarif_report(
            [{"rule_id": "PG-TVG-SYBIL-CLIQUE", "message": "Sybil clone clique flagged", "line": 12}]
        )
        assert_kural3_zero_chr36_v62_eff(json.dumps(sarif))

    def test_07_vendi_spectrum_and_pure_ast_34099_gate(self) -> None:
        spec = compute_v62_operator_vendi_spectrum()
        self.assertGreaterEqual(spec["new_4_ops_vs_1"], 3.20)
        gate = verify_pure_ast_and_zero_dunder_gate_v62_eff(pbt_trials=1000)
        self.assertEqual(gate["canonical_witness_34099_bps"], 34099)
        self.assertEqual(gate["lock80_witness_bps"], 17390)
        self.assertEqual(konu4_v62_effectful_cdcl_tvg_126op_gate_bps(1, 1, 99, 99, 100), 34099)

    def test_08_full_end_to_end_verification_and_zero_chr36_files(self) -> None:
        rep = run_full_v620_effectful_cdcl_verification()
        self.assertEqual(rep["module_version"], "6.2.0")
        pkg_src = SRC_DIR / "alplab_vendi_ast_synth"
        for p in [
            pkg_src / "_v620_effectful_tvg_singleton_gate.py",
            pkg_src / "v620_effectful_cdcl_tvg_sarif.py",
            pathlib.Path(__file__).resolve(),
        ]:
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Forbidden ASCII-36 byte in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
