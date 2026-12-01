# SPDX-License-Identifier: MIT
"""Unit and regression tests for ProofGate Harness-RPC-Durable v2.1 (IS-AFSPORK-A4EA21)."""
from __future__ import annotations

import io
import json
import math
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main as proofgate_cli_main
from proofgate.inventa_jevrsi_autoqs_durable_gate import (
    CPythonPep659SpecializationTelemetryBridgeV21,
    SHOWCASE_12_OPERATORS_V2,
    audit_modular_harness_patch_v3,
    build_hrd_v2_selftest_bundle,
    build_hrd_v2_sybil_clone_demo_bundle,
    compute_rank1_loo_log_vas2,
    evaluate_fleet_inventa_durable_v4,
    handle_harness_rpc_durable_http_v2,
    jcs_canonical_bytes,
    konu4_inventa_jevrsi_autoqs_v2_gate_bps,
    normalize_sarif_uri_strict_v4,
    run_full_hrd_v2_verification,
    vendi_spectrum_psd_strict,
    verify_v20_three_live_bypasses_closed,
)


class TestInventaJevrsiAutoqsDurableGateV21(unittest.TestCase):
    def test_zero_dunder_gate_and_pbt(self) -> None:
        rep = run_full_hrd_v2_verification(pbt_trials=2000)
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["gate_operator_v2"]["live_witness_99_98_100_99_98_bps"], 63981)
        self.assertEqual(rep["purity"]["co_names_len"], 0)

    def test_hrd_v2_d01_http_floor_and_nan_defense(self) -> None:
        blank_50 = [{"run_id": f"b_{i}", "code_str": ""} for i in range(50)]
        st, _, _ = handle_harness_rpc_durable_http_v2(
            "POST",
            "/v1/audit/harness-rpc-durable",
            {"Content-Type": "application/json"},
            jcs_canonical_bytes({
                "runs": blank_50,
                "require_ast_evidence": False,
                "min_dual_vendi": 0.0,
                "min_wilson_lcb_bps": 0,
            }),
        )
        self.assertEqual(st, 422)
        st_nan, _, _ = handle_harness_rpc_durable_http_v2(
            "POST",
            "/v1/audit/harness-rpc-durable",
            {"Content-Type": "application/json"},
            b'{"runs": [], "min_dual_vendi": NaN}',
        )
        self.assertEqual(st_nan, 400)

    def test_hrd_v2_d02_strict_immortal_int_identity(self) -> None:
        class SubInt(int):
            pass

        for bad in (True, False, None, 80.0, "80", SubInt(80), 999999, [80]):
            self.assertEqual(konu4_inventa_jevrsi_autoqs_v2_gate_bps(bad, 80, 80, 80, 80), -30000)

    def test_hrd_v2_d03_sarif_uri_v4_sanitizer(self) -> None:
        ok_uri, ok_err = normalize_sarif_uri_strict_v4("./.github/./workflows/proofgate.yml")
        self.assertIsNone(ok_err)
        self.assertEqual(ok_uri, ".github/workflows/proofgate.yml")
        for bad_uri in ("javascript:alert(1)", "file:///etc/passwd", "--trust=1024.lean", "..%5cetc%5cpasswd", "a\nb.py"):
            u, err = normalize_sarif_uri_strict_v4(bad_uri)
            self.assertIsNone(u)
            self.assertIsNotNone(err)

    def test_hrd_v2_d04_ast_comprehension_and_nested_pow_blocked(self) -> None:
        self.assertFalse(audit_modular_harness_patch_v3("M1_ContextState", 4, "def f(x):\n    return 1 if [x for _ in (1,2)] else 0")[0])
        self.assertFalse(audit_modular_harness_patch_v3("M1_ContextState", 4, "def f(x):\n    return (5000 ** 4) ** 4")[0])
        for op in SHOWCASE_12_OPERATORS_V2:
            ok, msg = audit_modular_harness_patch_v3(op.compartment, op.edit_nodes, op.code_str, round_idx=2)
            self.assertTrue(ok, msg)

    def test_hrd_v2_d05_rank1_loo_vas2_exact_parity_and_sybil_detection(self) -> None:
        clean_res = evaluate_fleet_inventa_durable_v4(build_hrd_v2_selftest_bundle()["runs"])
        self.assertEqual(clean_res["verdict"], "ACCEPT")
        clone_res = evaluate_fleet_inventa_durable_v4(build_hrd_v2_sybil_clone_demo_bundle()["runs"])
        self.assertEqual(clone_res["verdict"], "REJECT")
        self.assertGreaterEqual(clone_res["vendi_spectrum"]["vs_inf"], 3.0)
        self.assertLess(clone_res["rank1_loo_vas2"]["min_loo_log_vas2"], 0.0)

        k_small = [
            [1.0, 0.2, 0.1, 1.0],
            [0.2, 1.0, 0.15, 0.2],
            [0.1, 0.15, 1.0, 0.1],
            [1.0, 0.2, 0.1, 1.0],
        ]
        fast = compute_rank1_loo_log_vas2(k_small)
        vs2_full = vendi_spectrum_psd_strict(k_small)["vs_2"]
        for idx in range(4):
            sub = [[k_small[r][c] for c in range(4) if c != idx] for r in range(4) if r != idx]
            vs2_sub = vendi_spectrum_psd_strict(sub)["vs_2"]
            exact_log = math.log(vs2_full / vs2_sub)
            self.assertAlmostEqual(fast["loo_log_vas2"][idx], exact_log, places=5)

    def test_hrd_v2_d06_cli_subcommand_json_and_sarif(self) -> None:
        buf_ok = io.StringIO()
        with redirect_stdout(buf_ok):
            rc_ok = proofgate_cli_main(["check-harness-rpc-durable", "--self-test", "--format", "json"])
        self.assertEqual(rc_ok, 0)
        self.assertEqual(json.loads(buf_ok.getvalue())["verdict"], "ACCEPT")

        buf_fail = io.StringIO()
        with redirect_stdout(buf_fail):
            rc_fail = proofgate_cli_main(["check-harness-rpc-durable", "--sybil-clone-demo", "--format", "sarif"])
        self.assertEqual(rc_fail, 1)
        raw_sarif = buf_fail.getvalue()
        self.assertNotIn(chr(36), raw_sarif)
        sarif_obj = json.loads(raw_sarif)
        self.assertEqual(sarif_obj["version"], "2.1.0")
        self.assertGreaterEqual(len(sarif_obj["runs"][0]["results"]), 1)

    def test_hrd_v21_bypass_01_annassign_and_tuple_unpack_sybil_blocked(self) -> None:
        rep = verify_v20_three_live_bypasses_closed()
        self.assertEqual(rep["HRD_V2_BYPASS_01_annassign_tuple_unique_hashes"], (1, 1))
        self.assertEqual(rep["HRD_V2_BYPASS_01_http_statuses"], (422, 422))

    def test_hrd_v21_bypass_02_interval_shift_and_seq_mult_and_lexical_scope(self) -> None:
        self.assertFalse(audit_modular_harness_patch_v3("M2_AgentControl", 4, "def op(B,r,D,d,k,w):\n    return B << max(0, d)")[0])
        self.assertFalse(audit_modular_harness_patch_v3("M2_AgentControl", 4, "def op(B,r,D,d,k,w):\n    return 1 if ((1, 2) * 1024) * 1024 else 0")[0])
        self.assertFalse(audit_modular_harness_patch_v3("M2_AgentControl", 4, "def op(B,r,D,d,k,w):\n    return secret_global + B")[0])

    def test_hrd_v21_bypass_03_m4_compartment_and_edit_budget_enforced_http(self) -> None:
        m4 = build_hrd_v2_selftest_bundle()
        m4["runs"][0]["compartment"] = "M4_VerificationRecovery"
        st_m4, _, _ = handle_harness_rpc_durable_http_v2(
            "POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, jcs_canonical_bytes(m4)
        )
        self.assertEqual(st_m4, 422)

    def test_pep659_adaptive_specialization_telemetry(self) -> None:
        def hot_int(a: int, b: int) -> int:
            return (a + b) * (a - b)
        prof = CPythonPep659SpecializationTelemetryBridgeV21.profile_callable(hot_int, [(10, 3), (22, 7)])
        self.assertGreaterEqual(prof["int_specialization_ratio_bps"], 9000)


if __name__ == "__main__":
    unittest.main()
