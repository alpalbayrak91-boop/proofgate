# SPDX-License-Identifier: MIT
"""End-to-end regression suite for ProofGate-Live G77 v2.0.0 & HRD v2.1.1 Cloud Run Sync
and 20-theorem Lean 4.36.0 soundness certificate (`SAAT-fsporkulubu9-202611290335`)."""
from __future__ import annotations

import json
import pathlib
import re
import unittest

from proofgate.g77_semanteq_auxspec_eg_vendi_gate import build_g77_selftest_bundle
from proofgate.g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import (
    dispatch_g77_v2_get,
    dispatch_g77_v2_post,
)
from proofgate.inventa_jevrsi_autoqs_durable_gate import (
    build_hrd_v2_selftest_bundle,
    dispatch_hrd_v21_get,
    dispatch_hrd_v21_post,
    handle_harness_rpc_durable_http_v2,
    jcs_canonical_bytes,
    verify_21op_single_clone_v20_escape_closed,
)
from proofgate.lean_gate import check_lean_source
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestProofGateLiveG77V2HrdV211CloudRunSync(unittest.TestCase):
    def test_pglive_d2_21op_single_sybil_clone_v20_escape_closed_by_rank1_loo_vas2(self) -> None:
        rep = verify_21op_single_clone_v20_escape_closed()
        self.assertTrue(rep["pglive_d2_closed"], rep)
        self.assertEqual(rep["clean_20_verdict"], "ACCEPT")
        self.assertEqual(rep["n_21_with_1_clone"], 21)
        self.assertTrue(rep["v20_false_accept"])
        self.assertEqual(rep["v211_verdict"], "REJECT")
        self.assertLess(rep["v211_min_loo_log_vas2"], 0.0)

    def test_pglive_d3a_hrd_health_and_sarif_routes(self) -> None:
        g_res = dispatch_hrd_v21_get("/v1/audit/harness-rpc-durable/health")
        self.assertIsNotNone(g_res)
        assert g_res is not None
        self.assertEqual(g_res[0], 200)
        self.assertEqual(g_res[1]["version"], "2.1.1")

        clean_b = build_hrd_v2_selftest_bundle()
        p_sarif = dispatch_hrd_v21_post("/v1/audit/harness-rpc-durable/sarif", clean_b)
        self.assertIsNotNone(p_sarif)
        assert p_sarif is not None
        self.assertEqual(p_sarif[0], 200)
        self.assertIn("application/sarif+json", p_sarif[1])
        self.assertEqual(p_sarif[2]["version"], "2.1.0")

    def test_pglive_d3b_cwe436_dup_key_nonfinite_and_kural3_chr36_fail_closed(self) -> None:
        clean_runs_json = json.dumps(build_hrd_v2_selftest_bundle()["runs"])
        dup_body = ('{"runs": [{"bad": 1}], "runs": ' + clean_runs_json + '}').encode("utf-8")
        st_dup, _, _ = handle_harness_rpc_durable_http_v2(
            "POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, dup_body
        )
        self.assertEqual(st_dup, 400)

        nan_uninspected = ('{"runs": ' + clean_runs_json + ', "uninspected_meta": Infinity}').encode("utf-8")
        st_nan, _, _ = handle_harness_rpc_durable_http_v2(
            "POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, nan_uninspected
        )
        self.assertEqual(st_nan, 400)

        chr36_body = ('{"runs": [], "note": "10 ' + chr(36) + '"}').encode("utf-8")
        st_36, _, raw_36 = handle_harness_rpc_durable_http_v2(
            "POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, chr36_body
        )
        self.assertEqual(st_36, 422)
        self.assertNotIn(36, raw_36)

    def test_pglive_d3c_ast_evidence_downgrade_rejected_even_on_clean_fleet(self) -> None:
        clean_b = build_hrd_v2_selftest_bundle()
        clean_b["require_ast_evidence"] = False
        st_down, _, raw_down = handle_harness_rpc_durable_http_v2(
            "POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, jcs_canonical_bytes(clean_b)
        )
        self.assertEqual(st_down, 422)
        obj_down = json.loads(raw_down.decode("utf-8"))
        self.assertEqual(obj_down["primary_code"], "PG-HRD-012_AST_EVIDENCE_DOWNGRADE_REJECTED")

    def test_g77_v2_cloudrun_dispatchers_and_creativedc_qvs_showcase(self) -> None:
        g_h = dispatch_g77_v2_get("/v2/audit/g77/health")
        assert g_h is not None
        self.assertEqual(g_h[0], 200)
        self.assertEqual(g_h[1]["version"], "2.0.0")

        g_sc = dispatch_g77_v2_get("/v2/audit/g77/creativedc-qvs-showcase")
        assert g_sc is not None
        self.assertEqual(g_sc[0], 200)
        self.assertEqual(g_sc[1]["verdict"], "ACCEPT")
        self.assertGreaterEqual(g_sc[1]["pruned_wl_qvs2"], 3.0)

        p_v2 = dispatch_g77_v2_post("/v2/audit/g77", build_g77_selftest_bundle())
        assert p_v2 is not None
        self.assertEqual(p_v2[0], 200)
        self.assertEqual(p_v2[2]["gate_bps"], 65_400)

        p_sarif = dispatch_g77_v2_post("/v2/audit/g77/sarif", build_g77_selftest_bundle())
        assert p_sarif is not None
        self.assertEqual(p_sarif[0], 200)
        self.assertIn("application/sarif+json", p_sarif[1])

    def test_formal_lean436_pglive_sync_20_substantive_theorems(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateLiveG77HrdV21CloudRunSyncSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        self.assertNotIn("sorry", src.lower())
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", src)
        self.assertEqual(len(theorems), 20)
        g_res = check_lean_source(src, strict=True)
        self.assertEqual(g_res.verdict, "ACCEPT")
        self.assertEqual(g_res.theorem_count, 20)
        s_res = audit_lean_substance(src, min_substance_bps=10000, strict=True)
        self.assertEqual(s_res["verdict"], "ACCEPT")
        self.assertEqual(s_res["substance_bps"], 10000)


if __name__ == "__main__":
    unittest.main()
