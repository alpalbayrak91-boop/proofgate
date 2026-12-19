# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""LSCI-V2-D11 fail-closed regression tests for LeakSpec OptEqSat v2.0 CI bridge."""
from __future__ import annotations

import ast
import pathlib
import unittest
from unittest import mock

import proofgate.leakspec_opteqsat_v20_hardened_ci_bridge as bridge

CLEAN_LEAN = (
    "set_option autoImplicit false\n"
    "theorem clean_ok (i h s : Nat) (hp : i + h < s) : i < s := by omega\n"
    "#print axioms clean_ok\n"
)
KEY_32B = b"proofgate-lsci-v20-d11-test-key!"


class TestLeakSpecOptEqSatFailOpenD11(unittest.TestCase):
    def test_01_parsegap_malformed_ir_fails_closed(self) -> None:
        with mock.patch.object(bridge, "compile_lean_spec_plan_v2", return_value=None):
            res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                {"lean_source": CLEAN_LEAN},
                hmac_key=KEY_32B,
                require_explicit_key=True,
            )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertTrue(any(v.startswith("REJECT_SUBAUDITOR_ERROR:parsegap_v20:") for v in res["lean_gate"]["violations"]))

    def test_02_g61_hard_metrics_and_malformed_verdict_fail_closed(self) -> None:
        cases = {
            "g61_tsum_junk_hit": {
                "verdict": "REJECT",
                "metrics": {"div_inv_zpow_hits": 0, "dbm_vacuity_hits": 0, "vacuous_goal_hits": 0, "tsum_junk_hits": 1},
                "violations": ["REJECT_G61_TsumJunkGuard"],
            },
            "g61_poly_zero_hit": {
                "verdict": "REJECT",
                "metrics": {"div_inv_zpow_hits": 0, "dbm_vacuity_hits": 0, "vacuous_goal_hits": 0, "poly_zero_hits": 1},
                "violations": ["REJECT_G61_PolyZeroGuard"],
            },
            "g61_log_strict_pos_hit": {
                "verdict": "REJECT",
                "metrics": {"div_inv_zpow_hits": 0, "dbm_vacuity_hits": 0, "vacuous_goal_hits": 0, "log_strict_pos_hits": 1},
                "violations": ["REJECT_G61_LogStrictPosGuard"],
            },
            "g61_unknown_verdict": {
                "verdict": "FAIL",
                "metrics": {"div_inv_zpow_hits": 0, "dbm_vacuity_hits": 0, "vacuous_goal_hits": 0},
                "violations": [],
            },
            "g61_negative_metric_malformed": {
                "verdict": "ACCEPT",
                "metrics": {"div_inv_zpow_hits": -1, "dbm_vacuity_hits": 0, "vacuous_goal_hits": 0},
                "violations": [],
            },
            "g61_bool_metric_malformed": {
                "verdict": "ACCEPT",
                "metrics": {"div_inv_zpow_hits": False, "dbm_vacuity_hits": 0, "vacuous_goal_hits": 0},
                "violations": [],
            },
        }
        for label, fake_g61 in cases.items():
            with self.subTest(case=label):
                with mock.patch.object(bridge, "audit_g61_dbm_source", return_value=fake_g61):
                    res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                        {"lean_source": CLEAN_LEAN},
                        hmac_key=KEY_32B,
                        require_explicit_key=True,
                    )
                self.assertEqual(res["verdict"], "REJECT")
                self.assertEqual(res["lean_gate"]["verdict"], "REJECT")

    def test_03_solver_stderr_and_lean_error_fail_closed_and_bind_merkle(self) -> None:
        base = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            {"lean_source": CLEAN_LEAN},
            hmac_key=KEY_32B,
            require_explicit_key=True,
        )
        self.assertEqual(base["verdict"], "ACCEPT")
        cases = [
            ("solver_stderr_str", {"lean_source": CLEAN_LEAN, "solver_stderr": "PANIC: e-graph OOM"}, "PG-SOLVER-016"),
            ("solver_stderr_non_str", {"lean_source": CLEAN_LEAN, "solver_stderr": 500}, "PG-SOLVER-016"),
            ("lean_error_str", {"lean_source": CLEAN_LEAN, "lean_error": "lake build failed"}, "PG-SOLVER-017"),
            ("lean_error_non_str", {"lean_source": CLEAN_LEAN, "lean_error": {"err": 1}}, "PG-SOLVER-017"),
        ]
        for label, payload, expected_rule in cases:
            with self.subTest(case=label):
                res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                    payload,
                    hmac_key=KEY_32B,
                    require_explicit_key=True,
                )
                self.assertEqual(res["verdict"], "REJECT")
                self.assertEqual(res["solver_gate"]["verdict"], "REJECT")
                rule_ids = {f["rule_id"] for f in res["solver_gate"]["findings"]}
                self.assertIn(expected_rule, rule_ids)
                self.assertNotEqual(
                    res["input_hashes"]["solver_telemetry_sha256"],
                    base["input_hashes"]["solver_telemetry_sha256"],
                )

    def test_04_non_bytes_hmac_key_fails_closed_without_type_error(self) -> None:
        for label, bad_key in [("str_32", "a" * 32), ("int_12345", 12345), ("list_key", [1, 2, 3])]:
            with self.subTest(case=label):
                res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                    {"lean_source": CLEAN_LEAN},
                    hmac_key=bad_key,  # type: ignore[arg-type]
                    require_explicit_key=True,
                )
                self.assertEqual(res["verdict"], "REJECT")
                rule_ids = {f["rule_id"] for f in res["proofgate_findings"]}
                self.assertIn("PG-CRYPTO-002", rule_ids)

    def test_05_clean_controls_accept_and_file_hygiene(self) -> None:
        clean_bundle = {
            "lean_source": CLEAN_LEAN,
            "solver_stderr": "",
            "lean_error": None,
        }
        res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            clean_bundle,
            hmac_key=KEY_32B,
            require_explicit_key=True,
        )
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["solver_gate"]["verdict"], "ACCEPT")
        self_txt = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(self_txt.count(chr(36)), 0)
        n_assert = sum(1 for n in ast.walk(ast.parse(self_txt)) if isinstance(n, ast.Assert))
        self.assertEqual(n_assert, 0)


if __name__ == "__main__":
    unittest.main()
