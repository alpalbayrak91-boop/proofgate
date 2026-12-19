# SPDX-License-Identifier: MIT
"""Regression tests for fail-closed solver error handling in LeakSpec OptEqSat CI bridge (LSCI-V2-D8)."""
from __future__ import annotations

import json
import unittest
from unittest import mock

import proofgate.leakspec_opteqsat_v20_hardened_ci_bridge as bridge


KEY_32B = b"0123456789abcdef0123456789abcdef"
CLEAN_LEAN = (
    "set_option autoImplicit false" + chr(10)
    + "theorem clean_ok (n : Nat) : n = n := rfl" + chr(10)
)


class TestLeakSpecOptEqSatCISolverFailClosed(unittest.TestCase):
    def test_lean_and_solver_error_cases_fail_closed(self) -> None:
        error_cases = {
            "lean_nonzero_exit": {"lean_source": CLEAN_LEAN, "lean_exit_code": 1},
            "lean_bool_exit_code": {"lean_source": CLEAN_LEAN, "lean_exit_code": False},
            "lean_str_exit_code": {"lean_source": CLEAN_LEAN, "lean_exit_code": "0"},
            "lean_timeout": {"lean_source": CLEAN_LEAN, "lean_timed_out": True},
            "lean_bad_timeout_flag": {"lean_source": CLEAN_LEAN, "lean_timed_out": "false"},
            "lean_stderr_error": {"lean_source": CLEAN_LEAN, "lean_stderr": "error: type mismatch"},
            "lean_stderr_non_str": {"lean_source": CLEAN_LEAN, "lean_stderr": 404},
            "lean_stdout_sorryAx": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "'clean_ok' depends on axioms: [sorryAx]" + chr(10),
                "lean_exit_code": 0,
            },
            "lean_stdout_ofReduceBool": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "'clean_ok' depends on axioms: [Lean.ofReduceBool]" + chr(10),
                "lean_exit_code": 0,
            },
            "lean_stdout_nonstd_axiom": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "'clean_ok' depends on axioms: [Evil.cheat]" + chr(10),
                "lean_exit_code": 0,
            },
            "lean_stdout_compiler_error": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "Main.lean:2:0: error: unknown identifier 'foo'" + chr(10),
            },
            "missing_expected_theorem": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "",
                "lean_exit_code": 0,
                "expected_theorems": ["clean_ok"],
            },
            "empty_expected_theorems": {
                "lean_source": CLEAN_LEAN,
                "expected_theorems": [],
            },
            "missing_required_artifact": {
                "lean_source": CLEAN_LEAN,
                "required_artifacts": {"olean": None},
            },
            "empty_required_artifact": {
                "lean_source": CLEAN_LEAN,
                "required_artifacts": {"olean": b""},
            },
            "solver_exit_code_1": {"lean_source": CLEAN_LEAN, "solver_exit_code": 1},
            "solver_timeout": {"lean_source": CLEAN_LEAN, "solver_timed_out": True},
            "solver_error_msg": {"lean_source": CLEAN_LEAN, "solver_error": "z3 timeout"},
            "solver_status_error": {"lean_source": CLEAN_LEAN, "solver_status": "ERROR"},
            "solver_status_unknown": {"lean_source": CLEAN_LEAN, "solver_status": "unknown"},
            "solver_status_empty": {"lean_source": CLEAN_LEAN, "solver_status": ""},
        }
        for label, bundle in error_cases.items():
            with self.subTest(case=label):
                res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                    bundle, hmac_key=KEY_32B, require_explicit_key=True
                )
                self.assertEqual(res["verdict"], "REJECT")
                self.assertEqual(res["gate_score_bps"], -26000)
                self.assertEqual(res["solver_gate"]["verdict"], "REJECT")
                self.assertGreaterEqual(len(res["proofgate_findings"]), 1)
                sarif = bridge.export_joint_multi_run_sarif_v210_v2(res)
                total_sarif = len(sarif["runs"][0]["results"]) + len(sarif["runs"][1]["results"])
                self.assertGreaterEqual(total_sarif, 1)
                self.assertNotIn(chr(36), json.dumps(sarif))

    def test_clean_controls_with_valid_solver_telemetry_accept(self) -> None:
        clean_bundle = {
            "lean_source": CLEAN_LEAN,
            "lean_exit_code": 0,
            "lean_timed_out": False,
            "lean_stderr": "",
            "lean_stdout": "'clean_ok' does not depend on any axioms" + chr(10),
            "expected_theorems": ["clean_ok"],
            "required_artifacts": {"olean": b"LEAN4_OLEAN_BYTES"},
            "solver_exit_code": 0,
            "solver_timed_out": False,
            "solver_error": None,
            "solver_status": "OK",
        }
        res1 = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            clean_bundle, hmac_key=KEY_32B, require_explicit_key=True
        )
        self.assertEqual(res1["verdict"], "ACCEPT")
        self.assertGreaterEqual(res1["gate_score_bps"], 5200)
        self.assertEqual(res1["solver_gate"]["verdict"], "ACCEPT")
        self.assertEqual(res1["solver_gate"]["verified_theorem_count"], 1)
        self.assertIn("olean", res1["solver_gate"]["artifact_hashes"])

        std_ax_bundle = dict(clean_bundle)
        std_ax_bundle["lean_stdout"] = (
            "'clean_ok' depends on axioms: [propext, Classical.choice, Quot.sound]" + chr(10)
        )
        res2 = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            std_ax_bundle, hmac_key=KEY_32B, require_explicit_key=True
        )
        self.assertEqual(res2["verdict"], "ACCEPT")
        self.assertNotEqual(res1["rfc6962_merkle_root"], res2["rfc6962_merkle_root"])

    def test_subauditor_missing_or_exception_fails_closed(self) -> None:
        with mock.patch.object(bridge, "audit_g61_dbm_source", None):
            r_missing = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                {"lean_source": CLEAN_LEAN}, hmac_key=KEY_32B, require_explicit_key=True
            )
            self.assertEqual(r_missing["verdict"], "REJECT")
            self.assertIn("REJECT_SUBAUDITOR_UNAVAILABLE:g61_dbm", r_missing["lean_gate"]["violations"])

        with mock.patch.object(bridge, "audit_g61_dbm_source", side_effect=RuntimeError("g61 crashed")):
            r_exc = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                {"lean_source": CLEAN_LEAN}, hmac_key=KEY_32B, require_explicit_key=True
            )
            self.assertEqual(r_exc["verdict"], "REJECT")
            self.assertIn("REJECT_SUBAUDITOR_ERROR:g61_dbm:RuntimeError", r_exc["lean_gate"]["violations"])

        with mock.patch.object(bridge, "compile_lean_spec_plan_v2", side_effect=RuntimeError("parsegap crashed")):
            r_pg_exc = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                {"lean_source": CLEAN_LEAN}, hmac_key=KEY_32B, require_explicit_key=True
            )
            self.assertEqual(r_pg_exc["verdict"], "REJECT")
            self.assertIn("REJECT_SUBAUDITOR_ERROR:parsegap_v20:RuntimeError", r_pg_exc["lean_gate"]["violations"])

    def test_jacobi_solver_and_nan_split_fail_closed(self) -> None:
        with self.assertRaises(ValueError):
            bridge._jacobi_eigenvalues_sym([[1.0, float("nan")], [float("nan"), 1.0]])
        with self.assertRaises(ValueError):
            bridge._jacobi_eigenvalues_sym([[1.0, float("inf")], [float("inf"), 1.0]])
        with self.assertRaises(ValueError):
            bridge._jacobi_eigenvalues_sym([[1.0, 0.0]])
        with self.assertRaises(ValueError):
            bridge._jacobi_eigenvalues_sym([[1.0, 0.2], [0.2, 1.0]], max_sweeps=0)

        with mock.patch.object(bridge, "_jacobi_eigenvalues_sym", side_effect=ValueError("REJECT_JACOBI_NONCONVERGENT")):
            v_res = bridge.compute_orthogonal_ast_dual_vendi_v2(bridge.DEFAULT_ORTHOGONAL_OPERATORS_V2)
            self.assertEqual(v_res["verdict"], "REJECT")
            self.assertEqual(v_res["findings"][0]["code"], "REJECT_VENDI_SOLVER_ERROR")

        r_nan_split = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            {"splits": [([float("nan")], [10])]}, hmac_key=KEY_32B, require_explicit_key=True
        )
        self.assertEqual(r_nan_split["verdict"], "REJECT")
        self.assertEqual(r_nan_split["gate_score_bps"], -26000)


if __name__ == "__main__":
    unittest.main()
