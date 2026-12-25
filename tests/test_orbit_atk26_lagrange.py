# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate ATK-26 fail-closed Lagrange stabilizer guard."""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any

from proofgate import orbit_exhaustion_gate as gate

REPO_ROOT = Path(__file__).resolve().parent.parent
GATE_PATH = REPO_ROOT / "proofgate" / "orbit_exhaustion_gate.py"


def _make_receipt(
    *,
    group_order: int = 32,
    reps: list[int] | None = None,
    declared_orbit_count: int | None = None,
    declared_labeled_count: int = 32,
) -> dict[str, Any]:
    masks = [1] if reps is None else reps
    return {
        "schema_version": "proofgate.precheck.v2.2",
        "claim_id": "ATK-26-LAGRANGE-REGRESSION",
        "status": "NO_COUNTEREXAMPLE",
        "qed_accept_allowed": False,
        "trust_boundary": {
            "drat_lrat_proves_cnf_unsat_only": True,
            "semantic_encoding_verified": False,
            "scope_note": gate.TRUST_BOUNDARY_NOTE,
        },
        "domain_spec": {
            "kind": "finite_orbit_exhaustion",
            "group_order": group_order,
            "coverage_mode": "exhaustive",
            "generation_method": "direct_exact",
            "hereditary_closure_proved": True,
            "declared_orbit_count": len(masks) if declared_orbit_count is None else declared_orbit_count,
            "declared_labeled_count": declared_labeled_count,
            "canonical_orbit_masks": masks,
        },
    }


class TestOrbitAtk26Lagrange(unittest.TestCase):
    def _assert_lagrange_rejected(self, res: dict[str, Any], expected_stab_repr: str) -> None:
        self.assertEqual(res["outcome"], "REJECTED", res)
        self.assertEqual(res["exit_code"], 2, res)
        self.assertIs(res["qed_accept_allowed"], False, res)
        self.assertEqual(res["orbit_stabilizer_sum"], 0, res)
        self.assertTrue(
            any(
                r.startswith("LAGRANGE_STABILIZER_VIOLATION:")
                and f"stab={expected_stab_repr}" in r
                for r in res["reasons"]
            ),
            res["reasons"],
        )

    def test_atk26a_non_divisor_stabilizer_rejected(self) -> None:
        rec = _make_receipt(group_order=32, reps=[1], declared_orbit_count=1, declared_labeled_count=10)
        res = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=32,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (1, 3),
            expected_full_orbits={1},
        )
        self._assert_lagrange_rejected(res, "3")

    def test_atk26b_zero_stabilizer_fail_closed_no_zerodivision(self) -> None:
        rec = _make_receipt(group_order=32, reps=[1], declared_orbit_count=1, declared_labeled_count=32)
        res = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=32,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (1, 0),
            expected_full_orbits={1},
        )
        self._assert_lagrange_rejected(res, "0")

    def test_atk26c_negative_stabilizer_rejected(self) -> None:
        for declared_labeled in (1, -16):
            rec = _make_receipt(
                group_order=32,
                reps=[1],
                declared_orbit_count=1,
                declared_labeled_count=declared_labeled,
            )
            res = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=32,
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m: (1, -2),
                expected_full_orbits={1},
            )
            self._assert_lagrange_rejected(res, "-2")

    def test_atk26d_bool_stabilizer_rejected(self) -> None:
        for bad_bool in (True, False):
            rec = _make_receipt(group_order=32, reps=[1], declared_orbit_count=1, declared_labeled_count=32)
            res = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=32,
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m, b=bad_bool: (1, b),  # type: ignore[misc,return-value]
                expected_full_orbits={1},
            )
            self._assert_lagrange_rejected(res, repr(bad_bool))

    def test_atk26_additional_malformed_stabilizers_and_group_order_fail_closed(self) -> None:
        for bad_stab in (2.0, None, "2", 64):
            rec = _make_receipt(group_order=32, reps=[1], declared_orbit_count=1, declared_labeled_count=16)
            res = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=32,
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m, s=bad_stab: (1, s),  # type: ignore[misc,return-value]
                expected_full_orbits={1},
            )
            self._assert_lagrange_rejected(res, str(bad_stab))

        for bad_go in (0, -4, True):
            rec = _make_receipt(group_order=32, reps=[1], declared_orbit_count=1, declared_labeled_count=32)
            res = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=bad_go,  # type: ignore[arg-type]
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m: (1, 1),
                expected_full_orbits={1},
            )
            self.assertEqual(res["outcome"], "REJECTED", res)
            self.assertEqual(res["exit_code"], 2, res)
            self.assertIs(res["qed_accept_allowed"], False, res)
            self.assertTrue(
                any(r.startswith("INVALID_GROUP_ORDER_EXPECTED:") for r in res["reasons"]),
                res["reasons"],
            )
            self.assertTrue(
                any(r.startswith("LAGRANGE_STABILIZER_VIOLATION:") for r in res["reasons"]),
                res["reasons"],
            )

    def test_atk26_valid_lagrange_divisors_still_verified(self) -> None:
        # Divisors of 32: 1, 2, 4, 8, 16, 32 -> orbit sizes 32+16+8+4+2+1 = 63
        stab_by_mask = {1: 1, 2: 2, 3: 4, 4: 8, 5: 16, 6: 32}
        reps = list(stab_by_mask.keys())
        rec = _make_receipt(
            group_order=32,
            reps=reps,
            declared_orbit_count=len(reps),
            declared_labeled_count=63,
        )
        res = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=32,
            is_valid_fn=lambda m: m in stab_by_mask,
            canonical_and_stab_fn=lambda m: (m, stab_by_mask[m]),
            expected_full_orbits=set(reps),
        )
        self.assertEqual(res["outcome"], "VERIFIED", res)
        self.assertEqual(res["exit_code"], 0, res)
        self.assertIs(res["qed_accept_allowed"], False, res)
        self.assertEqual(res["orbit_stabilizer_sum"], 63, res)

    def test_zero_assert_and_optimized_isolated_self_test_compat(self) -> None:
        tree = ast.parse(GATE_PATH.read_text(encoding="utf-8"), filename=str(GATE_PATH))
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(assert_nodes, [], "orbit_exhaustion_gate.py must remain zero-assert")

        proc = subprocess.run(
            [sys.executable, "-O", "-IB", "-W", "error", str(GATE_PATH), "self-test"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        out = json.loads(proc.stdout)
        self.assertIs(out["all_pass"], True)
        self.assertIs(out["qed_accept_allowed"], False)


if __name__ == "__main__":
    unittest.main()
