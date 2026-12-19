# SPDX-License-Identifier: MIT
"""Independent mutation-boundary regression tests for solver absence, exceptions, and exit-code fail-closed hardening (LSCI-V2-D9)."""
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


class TestLeakSpecOptEqSatCISolverMutationHardening(unittest.TestCase):
    def test_solver_absence_exception_and_exit_code_mutations_reject(self) -> None:
        mutations = {
            "expected_theorems_none": {"lean_source": CLEAN_LEAN, "expected_theorems": None},
            "required_artifacts_none": {"lean_source": CLEAN_LEAN, "required_artifacts": None},
            "solver_available_false": {"lean_source": CLEAN_LEAN, "solver_available": False},
            "solver_available_nonbool": {"lean_source": CLEAN_LEAN, "solver_available": 1},
            "lean_available_false": {"lean_source": CLEAN_LEAN, "lean_available": False},
            "solver_returncode_1": {"lean_source": CLEAN_LEAN, "solver_returncode": 1},
            "returncode_127": {"lean_source": CLEAN_LEAN, "returncode": 127},
            "exit_code_2": {"lean_source": CLEAN_LEAN, "exit_code": 2},
            "exit_code_bool_false": {"lean_source": CLEAN_LEAN, "exit_code": False},
            "solver_exception_str": {"lean_source": CLEAN_LEAN, "solver_exception": "FileNotFoundError: lean"},
            "lean_exception_str": {"lean_source": CLEAN_LEAN, "lean_exception": "TimeoutExpired"},
            "lean_stdout_warning_sorry": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "Main.lean:2:0: warning: declaration uses 'sorry'" + chr(10),
            },
            "lean_stdout_upper_error": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "ERROR: solver crashed" + chr(10),
            },
            "lean_stdout_panic": {
                "lean_source": CLEAN_LEAN,
                "lean_stdout": "PANIC at Lean.Elab.Command: unreachable" + chr(10),
            },
            "splits_non_iterable_int": {"lean_source": CLEAN_LEAN, "splits": 123},
            "alpess_non_iterable_int": {"lean_source": CLEAN_LEAN, "alpess_rows": 123},
            "required_artifacts_mixed_keys": {
                "lean_source": CLEAN_LEAN,
                "required_artifacts": {1: "a", "b": "c"},
            },
        }
        bad_accept = 0
        for label, bundle in mutations.items():
            with self.subTest(mutation=label):
                res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                    bundle, hmac_key=KEY_32B, require_explicit_key=True
                )
                if res["verdict"] == "ACCEPT":
                    bad_accept += 1
                self.assertEqual(res["verdict"], "REJECT")
                self.assertEqual(res["gate_score_bps"], -26000)
                sarif = bridge.export_joint_multi_run_sarif_v210_v2(res)
                total_sarif = len(sarif["runs"][0]["results"]) + len(sarif["runs"][1]["results"])
                self.assertGreaterEqual(total_sarif, 1)
                self.assertNotIn(chr(36), json.dumps(sarif))
        self.assertEqual(bad_accept, 0)

    def test_malformed_or_error_g61_subauditor_fails_closed(self) -> None:
        for fake_ret in ({}, {"verdict": "ERROR", "error": "solver failed"}, {"metrics": None}):
            with self.subTest(fake_ret=fake_ret):
                with mock.patch.object(bridge, "audit_g61_dbm_source", return_value=fake_ret):
                    res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                        {"lean_source": CLEAN_LEAN}, hmac_key=KEY_32B, require_explicit_key=True
                    )
                    self.assertEqual(res["verdict"], "REJECT")
                    self.assertIn("REJECT_SUBAUDITOR_MALFORMED:g61_dbm", res["lean_gate"]["violations"])

    def test_clean_controls_accept_with_distinct_merkle_roots(self) -> None:
        clean_controls = [
            {"lean_source": CLEAN_LEAN},
            {
                "lean_source": CLEAN_LEAN,
                "solver_available": True,
                "lean_available": True,
                "solver_returncode": 0,
                "returncode": 0,
                "exit_code": 0,
                "solver_exception": None,
                "lean_exception": None,
            },
            {
                "lean_source": CLEAN_LEAN,
                "lean_exit_code": 0,
                "lean_timed_out": False,
                "lean_stderr": "",
                "lean_stdout": "'clean_ok' does not depend on any axioms" + chr(10),
                "expected_theorems": ["clean_ok"],
                "required_artifacts": {"olean": b"OK"},
            },
            {
                "lean_source": CLEAN_LEAN,
                "lean_exit_code": 0,
                "lean_stdout": "'clean_ok' depends on axioms: [propext, Classical.choice, Quot.sound]" + chr(10),
                "solver_status": "VERIFIED",
            },
        ]
        roots = set()
        for idx, bundle in enumerate(clean_controls):
            with self.subTest(control=idx):
                res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                    bundle, hmac_key=KEY_32B, require_explicit_key=True
                )
                self.assertEqual(res["verdict"], "ACCEPT")
                self.assertGreaterEqual(res["gate_score_bps"], 5200)
                roots.add(res["rfc6962_merkle_root"])
        self.assertEqual(len(roots), len(clean_controls))


if __name__ == "__main__":
    unittest.main()
