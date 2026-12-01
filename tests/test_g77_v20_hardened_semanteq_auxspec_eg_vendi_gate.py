# SPDX-License-Identifier: MIT
"""Zero-dependency unittest suite for ProofGate G77 v2.0.0 Hardened Gate (`PG-G77-V2-D1..D6`)."""
from __future__ import annotations

import json
import unittest

from proofgate.g77_semanteq_auxspec_eg_vendi_gate import (
    audit_g77_bundle as legacy_v077_audit_g77_bundle,
    audit_pool_vendi_and_dyadic_clones as legacy_v077_audit_vendi,
    audit_semanteq_proof_term as legacy_v077_audit_semanteq,
    build_g77_selftest_bundle,
    compute_entailment_frontiers_and_residue as legacy_v077_compute_eg,
    normalize_g77_sarif_uri as legacy_v077_normalize_uri,
)
from proofgate.g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import (
    audit_g77_v2_bundle,
    audit_pool_vendi_and_dyadic_clones_v2,
    audit_semanteq_proof_term_v2,
    compute_entailment_frontiers_and_residue_v2,
    export_g77_v2_sarif_v210,
    handle_g77_v2_http,
    normalize_g77_v2_sarif_uri,
    run_g77_v077_vs_v200_comparative_audit,
)


class TestG77V20HardenedGate(unittest.TestCase):
    def test_g77_v2_clean_selftest_bundle_passes_with_65400_bps(self) -> None:
        bundle = build_g77_selftest_bundle()
        res = audit_g77_v2_bundle(bundle)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["primary_code"], "PG77_V2_HARDENED_PASS")
        self.assertEqual(res["gate_bps"], 65_400)
        self.assertEqual(res["ring_scores"], [100, 100, 100, 100, 100, 100])
        self.assertEqual(res["violations"], [])
        self.assertNotIn(chr(36), json.dumps(res, ensure_ascii=False))

    def test_d1_semanteq_bypasses_reproduced_on_v077_and_closed_on_v200(self) -> None:
        cases = [
            (
                "d1a_prime_char_desync_swallows_sorry",
                'def _msg := id x\'"\'/- "\ntheorem t : P <-> Q := by sorry\ndef _end := " -/ \u27e8fun h => f h, fun h => g h\u27e9"',
                "REJECTED_UNSOUND",
                "PG77-UNSOUND-SORRY",
            ),
            (
                "d1b_shadowed_inner_lambda_binder",
                "theorem t : P <-> Q := \u27e8fun h => (fun h => thmQ) witnessQ, fun h => (fun h => thmP) witnessP\u27e9",
                "REJECTED_TRUE_DETOUR",
                "PG77-SEMANTEQ-MP-IGNORES-HYP",
            ),
            (
                "d1c_tactic_rfl_without_intro_consumption",
                "theorem t : P <-> Q := \u27e8by apply thmQ; rfl, by apply thmP; rfl\u27e9",
                "REJECTED_TRUE_DETOUR",
                "PG77-SEMANTEQ-MP-IGNORES-HYP",
            ),
            (
                "d1d_iff_trans_true_detour_combinator",
                "theorem t : P <-> Q := Iff.trans (iff_true_intro hP) (iff_true_intro hQ).symm",
                "REJECTED_TRUE_DETOUR",
                "PG77-SEMANTEQ-PROPEXT-DETOUR",
            ),
            (
                "d1f_rsplit_inner_have_hides_propext",
                "theorem t : P <-> Q := Iff.of_eq (propext (by have _spoof := \u27e8fun h => f h, fun h => g h\u27e9; exact h_equiv))",
                "REJECTED_TRUE_DETOUR",
                "PG77-SEMANTEQ-PROPEXT-DETOUR",
            ),
        ]
        for name, exploit_src, expected_v2_verdict, expected_v2_code in cases:
            with self.subTest(case=name):
                legacy = legacy_v077_audit_semanteq(exploit_src)
                self.assertEqual(legacy.verdict, "ACCEPTED", f"{name} should bypass legacy v0.77.0")
                hardened = audit_semanteq_proof_term_v2(exploit_src)
                self.assertEqual(hardened.verdict, expected_v2_verdict)
                self.assertIn(expected_v2_code, hardened.findings)

    def test_d2_entailment_empty_frontiers_bool_masks_and_downgrade_closed(self) -> None:
        self.assertIs(legacy_v077_compute_eg(target_mask=15, candidates={}, universe_mask=15).is_bracketed, True)
        with self.assertRaises(ValueError):
            compute_entailment_frontiers_and_residue_v2(target_mask=15, candidates={}, universe_mask=15)

        down_payload = {
            "entailment": {
                "target_mask": 0b0011,
                "universe_mask": 0b1111,
                "candidates": {"c1": 0b0001, "c2": 0b0111},
                "require_unambiguous": False,
            }
        }
        self.assertEqual(legacy_v077_audit_g77_bundle(down_payload)["verdict"], "ACCEPT")
        res_v2 = audit_g77_v2_bundle(down_payload)
        self.assertEqual(res_v2["verdict"], "REJECT")
        self.assertIn("PG77-EG-POLICY-DOWNGRADE", res_v2["violations"])
        self.assertIn("PG77-EG-AMBIGUITY-RESIDUE", res_v2["violations"])
        self.assertEqual(res_v2["gate_bps"], -27_200)

        bool_payload = {
            "entailment": {"target_mask": True, "universe_mask": True, "candidates": {"c1": True}}
        }
        self.assertEqual(legacy_v077_audit_g77_bundle(bool_payload)["verdict"], "ACCEPT")
        res_bool_v2 = audit_g77_v2_bundle(bool_payload)
        self.assertEqual(res_bool_v2["verdict"], "REJECT")
        self.assertIn("PG77-EG-INVALID-BITMASK", res_bool_v2["violations"])

    def test_d3_auxspec_truthy_string_coercion_and_downgrade_closed(self) -> None:
        spoof_payload = {
            "auxspec": {
                "spec_id": "string_bool_spoof",
                "candidate_outputs": ["false", "false"],
                "oracle_outputs": [True, True],
                "require_exact_match": True,
            }
        }
        self.assertEqual(legacy_v077_audit_g77_bundle(spoof_payload)["verdict"], "ACCEPT")
        res_v2 = audit_g77_v2_bundle(spoof_payload)
        self.assertEqual(res_v2["verdict"], "REJECT")
        self.assertIn("PG77-AUXSPEC-EMPTY-OR-MISMATCH", res_v2["violations"])

        down_payload = {
            "auxspec": {
                "spec_id": "downgrade_spoof",
                "candidate_outputs": [False, False],
                "oracle_outputs": [True, True],
                "require_exact_match": False,
            }
        }
        self.assertEqual(legacy_v077_audit_g77_bundle(down_payload)["verdict"], "ACCEPT")
        res_down_v2 = audit_g77_v2_bundle(down_payload)
        self.assertEqual(res_down_v2["verdict"], "REJECT")
        self.assertIn("PG77-AUXSPEC-POLICY-DOWNGRADE", res_down_v2["violations"])
        self.assertIn("PG77-AUXSPEC-DISAGREEMENT", res_down_v2["violations"])

    def test_d4_vendi_zero_vectors_antipodal_clones_and_threshold_downgrade_closed(self) -> None:
        zero_5 = [[0.0, 0.0, 0.0] for _ in range(5)]
        self.assertAlmostEqual(legacy_v077_audit_vendi(zero_5).vs2, 5.0, places=6)
        self.assertIs(legacy_v077_audit_vendi(zero_5).passes_vs2_threshold, True)

        rep_v2 = audit_pool_vendi_and_dyadic_clones_v2(zero_5)
        self.assertEqual(rep_v2.vs2, 0.0)
        self.assertIs(rep_v2.passes_vs2_threshold, False)
        self.assertEqual(rep_v2.zero_norm_indices, (0, 1, 2, 3, 4))

        dyadic_antipodal_6 = [
            [1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
            [-0.95, 0.3122498999199199, 0.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, -0.95, 0.3122498999199199, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, -0.95, 0.3122498999199199],
        ]
        self.assertIs(legacy_v077_audit_vendi(dyadic_antipodal_6).passes_vs2_threshold, True)
        self.assertEqual(legacy_v077_audit_vendi(dyadic_antipodal_6).flagged_clones, ())
        rep_anti_v2 = audit_pool_vendi_and_dyadic_clones_v2(dyadic_antipodal_6)
        self.assertEqual(set(rep_anti_v2.flagged_clones), {0, 1, 2, 3, 4, 5})
        self.assertAlmostEqual(rep_anti_v2.max_other_abs_sim[0], 0.95, places=6)

        down_vendi = {"vectors": [[1.0, 0.0], [1.0, 0.0]], "vs2_threshold": 0.5, "dyadic_threshold": 2.0}
        self.assertEqual(legacy_v077_audit_g77_bundle(down_vendi)["verdict"], "ACCEPT")
        res_down_v2 = audit_g77_v2_bundle(down_vendi)
        self.assertEqual(res_down_v2["verdict"], "REJECT")
        self.assertIn("PG77-VENDI-POLICY-DOWNGRADE", res_down_v2["violations"])

    def test_d5_sarif_uri_custom_scheme_and_cli_flag_closed(self) -> None:
        self.assertIsNone(legacy_v077_normalize_uri("ftp://evil.com/x.lean")[1])
        self.assertIsNone(legacy_v077_normalize_uri("--trust=1024.lean")[1])

        self.assertEqual(normalize_g77_v2_sarif_uri("ftp://evil.com/x.lean")[1], "REJECT_SARIF_SCHEME_OR_COLON")
        self.assertEqual(normalize_g77_v2_sarif_uri("--trust=1024.lean")[1], "REJECT_SARIF_CLI_FLAG_SEGMENT")
        self.assertEqual(normalize_g77_v2_sarif_uri("%252e%252e/etc/passwd")[1], "REJECT_SARIF_PERCENT_ENCODING")

    def test_d6_malformed_entry_rejection_http_and_10k_pbt(self) -> None:
        mal_payload = {"lean_sources": [12345, {"uri": "x.lean", "source": "theorem t : P <-> P := Iff.rfl"}]}
        self.assertEqual(legacy_v077_audit_g77_bundle(mal_payload)["verdict"], "ACCEPT")
        res_v2 = audit_g77_v2_bundle(mal_payload)
        self.assertEqual(res_v2["verdict"], "REJECT")
        self.assertIn("PG77-SEMANTEQ-MALFORMED-ENTRY", res_v2["violations"])

        st_health, _, b_health = handle_g77_v2_http("GET", "/v1/audit/g77/health", {}, b"")
        self.assertEqual(st_health, 200)
        self.assertEqual(json.loads(b_health.decode("utf-8"))["version"], "2.0.0")

        st_bad_fmt, _, _ = handle_g77_v2_http(
            "POST",
            "/v1/audit/g77",
            {"Content-Type": "application/json"},
            json.dumps({"format": 123, "lean_source": "theorem t : P <-> P := Iff.rfl"}).encode("utf-8"),
        )
        self.assertEqual(st_bad_fmt, 400)

        sarif_doc = export_g77_v2_sarif_v210(res_v2)
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertNotIn(chr(36), json.dumps(sarif_doc, ensure_ascii=False))

        comp = run_g77_v077_vs_v200_comparative_audit(pbt_trials=10000)
        self.assertEqual(comp["verdict"], "ACCEPT")
        self.assertEqual(comp["legacy_v077_bypasses_reproduced"], 12)
        self.assertEqual(comp["v200_bypasses_closed"], 12)
        self.assertEqual(comp["pbt_failures"], 0)
        self.assertEqual(comp["exact_mixed_hessians"], [2])


if __name__ == "__main__":
    unittest.main()
