# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate RSE pre-edit invariant pinning and circularity probe (v2 Hardened)."""
from __future__ import annotations

from fractions import Fraction
import io
import json
import pathlib
import tempfile
import unittest
from unittest import mock

from proofgate import cli
from proofgate.rse_pin_circularity_gate import (
    SARIF_VERSION,
    build_rse_pin_manifest,
    extract_rse_tolerance_pins,
    generate_scientific_ast_mutants,
    probe_rse_circularity,
    run_rse_circularity_self_test,
    run_rse_pin_self_test,
    verify_rse_pin_diff,
)

PINNED_TEST_SOURCE = """
import math
import unittest

class TestHarmonicIntegrator(unittest.TestCase):
    def test_energy_conservation(self):
        e0 = 1.0
        e1 = 1.0 + 1e-11
        if not math.isclose(e0, e1, rel_tol=1e-10, abs_tol=1e-12):
            self.fail('energy drift exceeded tolerance')
        self.assertAlmostEqual(e0, e1, places=9)
        if not (abs(e0 - e1) <= 1e-10):
            self.fail('bound violated')
"""

SOLVER_IMPL = """
def midpoint_step(x0, v0, dt, k):
    a0 = -k * x0
    x_mid = x0 + 0.5 * dt * v0
    v_mid = v0 + 0.5 * dt * a0
    a_mid = -k * x_mid
    x1 = x0 + dt * v_mid
    v1 = v0 + dt * a_mid
    return (x1, v1)

def integrate_energy_drift(steps, dt, k, x0, v0):
    x = x0
    v = v0
    e_init = 0.5 * k * x * x + 0.5 * v * v
    for _ in range(steps):
        pair = midpoint_step(x, v, dt, k)
        x = pair[0]
        v = pair[1]
    e_final = 0.5 * k * x * x + 0.5 * v * v
    return abs(e_final - e_init)
"""

RUBBER_STAMP_TEST = """
import unittest

class TestCircularRubberStamp(unittest.TestCase):
    def test_types_only(self):
        drift = integrate_energy_drift(10, 0.01, 2.0, 1.0, 0.5)
        self.assertIsInstance(drift, float)
        self.assertGreaterEqual(drift, 0.0)
"""

GENUINE_INVARIANT_TEST = """
import unittest

class TestScientificInvariants(unittest.TestCase):
    def test_exact_midpoint_kinematics_and_energy(self):
        x1, v1 = midpoint_step(1.0, 0.5, 0.1, 4.0)
        self.assertAlmostEqual(x1, 1.03, places=12)
        self.assertAlmostEqual(v1, 0.09, places=12)
        drift_1 = integrate_energy_drift(1, 0.1, 4.0, 1.0, 0.5)
        self.assertAlmostEqual(drift_1, 0.00085, places=12)
        drift_2 = integrate_energy_drift(2, 0.1, 4.0, 1.0, 0.5)
        self.assertAlmostEqual(drift_2, 0.00170034, places=10)
"""

OOP_AUGASSIGN_IMPL = """
class SymplecticIntegrator:
    def advance(self, x0, v0, dt, k):
        x = x0
        v = v0
        half_dt = dt / 2.0
        v -= half_dt * k * x
        x += dt * v
        v -= half_dt * k * x
        return (x, v)
"""

OOP_GENUINE_TEST = """
import unittest

class TestSymplectic(unittest.TestCase):
    def test_velocity_verlet_step(self):
        x1, v1 = SymplecticIntegrator().advance(1.0, 0.5, 0.1, 4.0)
        # v_half = 0.5 - 0.05*4*1 = 0.3; x1 = 1 + 0.1*0.3 = 1.03; v1 = 0.3 - 0.05*4*1.03 = 0.094
        self.assertAlmostEqual(x1, 1.03, places=12)
        self.assertAlmostEqual(v1, 0.094, places=12)
"""


class TestRsePinCircularityGate(unittest.TestCase):
    def test_extracts_exact_rational_tolerances_and_places(self) -> None:
        extracted = extract_rse_tolerance_pins(PINNED_TEST_SOURCE)
        fn_info = extracted["functions"]["TestHarmonicIntegrator.test_energy_conservation"]
        tols = fn_info["tolerance_pins"]
        self.assertEqual(len(tols), 3)
        self.assertEqual(Fraction(tols[0]["num"], tols[0]["den"]), Fraction(1, 10**10))
        self.assertEqual(Fraction(tols[1]["num"], tols[1]["den"]), Fraction(1, 10**12))
        self.assertEqual(Fraction(tols[2]["num"], tols[2]["den"]), Fraction(1, 10**10))
        self.assertEqual(fn_info["places_pins"][0]["places"], 9)

    def test_identical_or_tighter_tolerance_passes(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        tighter = PINNED_TEST_SOURCE.replace("rel_tol=1e-10", "rel_tol=1e-11").replace("places=9", "places=11")
        verdict = verify_rse_pin_diff(manifest, tighter)
        self.assertTrue(verdict["passed"])
        self.assertEqual(verdict["violation_count"], 0)
        self.assertEqual(len(verdict["sarif"]["runs"][0]["results"]), 0)

    def test_tolerance_widening_triggers_rse_pin_001(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        widened = PINNED_TEST_SOURCE.replace("rel_tol=1e-10", "rel_tol=1e-2")
        verdict = verify_rse_pin_diff(manifest, widened)
        self.assertFalse(verdict["passed"])
        rule_ids = [v["rule_id"] for v in verdict["violations"]]
        self.assertIn("RSE-PIN-001", rule_ids)

    def test_b1_implicit_abs_tol_slack_injection_rejected(self) -> None:
        implicit_abs_src = (
            "import math\n"
            "import unittest\n"
            "class TestImplicitAbs(unittest.TestCase):\n"
            "    def test_rel_only(self):\n"
            "        if not math.isclose(1.0, 1.0, rel_tol=1e-10):\n"
            "            self.fail('rel')\n"
        )
        manifest = build_rse_pin_manifest(implicit_abs_src)
        attacked = implicit_abs_src.replace("rel_tol=1e-10", "rel_tol=1e-10, abs_tol=100.0")
        verdict = verify_rse_pin_diff(manifest, attacked)
        self.assertFalse(verdict["passed"])
        self.assertIn("RSE-PIN-001", [v["rule_id"] for v in verdict["violations"]])

    def test_b1_implicit_default_places_to_delta_swap_rejected(self) -> None:
        implicit_places_src = (
            "import unittest\n"
            "class TestDefaultPlaces(unittest.TestCase):\n"
            "    def test_default_places(self):\n"
            "        self.assertAlmostEqual(1.0, 1.0)\n"
        )
        manifest = build_rse_pin_manifest(implicit_places_src)
        attacked = implicit_places_src.replace("assertAlmostEqual(1.0, 1.0)", "assertAlmostEqual(1.0, 1.0, delta=0.5)")
        verdict = verify_rse_pin_diff(manifest, attacked)
        self.assertFalse(verdict["passed"])
        self.assertIn("RSE-PIN-001", [v["rule_id"] for v in verdict["violations"]])

    def test_b2_dummy_tight_prefix_shift_rejected(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        shifted = PINNED_TEST_SOURCE.replace(
            "        if not (abs(e0 - e1) <= 1e-10):\n",
            "        if not (abs(0.0) <= 1e-15):\n            self.fail('dummy')\n"
            "        if not (abs(e0 - e1) <= 1000.0):\n",
        )
        verdict = verify_rse_pin_diff(manifest, shifted)
        self.assertFalse(verdict["passed"])
        self.assertIn("RSE-PIN-001", [v["rule_id"] for v in verdict["violations"]])

    def test_b2_cross_kind_swap_rejected(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        swapped = PINNED_TEST_SOURCE.replace(
            "math.isclose(e0, e1, rel_tol=1e-10, abs_tol=1e-12)",
            "abs(e0 - e1) <= 1e-15",
        )
        verdict = verify_rse_pin_diff(manifest, swapped)
        self.assertFalse(verdict["passed"])
        self.assertIn("RSE-PIN-001", [v["rule_id"] for v in verdict["violations"]])

    def test_adding_separate_new_test_function_allowed(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        extended = PINNED_TEST_SOURCE + (
            "\nclass TestExtraEdgeCase(unittest.TestCase):\n"
            "    def test_zero_amplitude(self):\n"
            "        self.assertAlmostEqual(0.0, 0.0, places=12)\n"
        )
        verdict = verify_rse_pin_diff(manifest, extended)
        self.assertTrue(verdict["passed"])

    def test_places_reduction_triggers_rse_pin_001(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        reduced = PINNED_TEST_SOURCE.replace("places=9", "places=3")
        verdict = verify_rse_pin_diff(manifest, reduced)
        self.assertFalse(verdict["passed"])
        self.assertEqual(verdict["violations"][0]["rule_id"], "RSE-PIN-001")

    def test_deleted_pinned_test_triggers_rse_pin_002(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        deleted = "import unittest\nclass TestHarmonicIntegrator(unittest.TestCase):\n    pass\n"
        verdict = verify_rse_pin_diff(manifest, deleted)
        self.assertFalse(verdict["passed"])
        self.assertEqual(verdict["violations"][0]["rule_id"], "RSE-PIN-002")

    def test_bare_assert_triggers_rse_pin_003(self) -> None:
        manifest = build_rse_pin_manifest(PINNED_TEST_SOURCE)
        with_assert = PINNED_TEST_SOURCE + "\ndef test_bad_assert():\n    assert 1 + 1 == 2\n"
        verdict = verify_rse_pin_diff(manifest, with_assert)
        self.assertFalse(verdict["passed"])
        rule_ids = [v["rule_id"] for v in verdict["violations"]]
        self.assertIn("RSE-PIN-003", rule_ids)

    def test_manifest_sha256_is_deterministic(self) -> None:
        m1 = build_rse_pin_manifest(PINNED_TEST_SOURCE, source_path="tests/test_h.py")
        m2 = build_rse_pin_manifest(PINNED_TEST_SOURCE, source_path="tests/test_h.py")
        self.assertEqual(m1["manifest_sha256"], m2["manifest_sha256"])
        self.assertEqual(len(m1["manifest_sha256"]), 64)

    def test_circular_rubber_stamp_test_fails_mutation_probe(self) -> None:
        report = probe_rse_circularity(SOLVER_IMPL, RUBBER_STAMP_TEST)
        self.assertTrue(report["baseline_passed"])
        self.assertFalse(report["passed"])
        self.assertGreater(report["survived_count"], 0)
        self.assertLess(report["non_circularity_score"], Fraction(1, 1))
        sarif_results = report["sarif"]["runs"][0]["results"]
        self.assertGreater(len(sarif_results), 0)
        self.assertEqual(sarif_results[0]["ruleId"], "RSE-CIRC-001")

    def test_genuine_invariant_test_kills_all_scientific_mutants(self) -> None:
        report = probe_rse_circularity(SOLVER_IMPL, GENUINE_INVARIANT_TEST)
        self.assertTrue(report["baseline_passed"])
        self.assertTrue(report["passed"], msg=f"Survived mutants: {report['survived_mutants']}")
        self.assertGreaterEqual(report["total_mutants"], 20)
        self.assertEqual(report["killed_mutants"], report["total_mutants"])
        self.assertEqual(report["non_circularity_score"], Fraction(1, 1))
        self.assertEqual(report["sarif"]["version"], SARIF_VERSION)

    def test_b3_oop_class_methods_and_augassign_div_mutated(self) -> None:
        muts = generate_scientific_ast_mutants(OOP_AUGASSIGN_IMPL)
        ops = {m["operator"] for m in muts}
        self.assertIn("OP_AUGASSIGN_SIGN_FLIP", ops)
        self.assertIn("OP_DIV_RECIPROCAL_PERTURB", ops)
        report = probe_rse_circularity(OOP_AUGASSIGN_IMPL, OOP_GENUINE_TEST)
        self.assertTrue(report["passed"], msg=f"Survived OOP mutants: {report['survived_mutants']}")
        self.assertEqual(report["non_circularity_score"], Fraction(1, 1))

    def test_failing_baseline_rejected_cleanly(self) -> None:
        broken_test = "def test_fail():\n    raise RuntimeError('boom')\n"
        report = probe_rse_circularity(SOLVER_IMPL, broken_test)
        self.assertFalse(report["baseline_passed"])
        self.assertFalse(report["passed"])
        self.assertEqual(report["non_circularity_score"], Fraction(0, 1))

    def test_self_test_helpers_accept(self) -> None:
        st_pin = run_rse_pin_self_test()
        st_circ = run_rse_circularity_self_test()
        self.assertEqual(st_pin["verdict"], "ACCEPT")
        self.assertEqual(st_circ["verdict"], "ACCEPT")

    def test_cli_rse_pin_and_check_circularity_commands(self) -> None:
        buf = io.StringIO()
        with mock.patch("sys.stdout", buf):
            rc_pin = cli.main(["rse-pin", "--self-test", "--format", "json"])
        self.assertEqual(rc_pin, 0)
        self.assertEqual(json.loads(buf.getvalue())["verdict"], "ACCEPT")

        buf2 = io.StringIO()
        with mock.patch("sys.stdout", buf2):
            rc_circ = cli.main(["check-circularity", "--self-test", "--format", "json"])
        self.assertEqual(rc_circ, 0)
        self.assertEqual(json.loads(buf2.getvalue())["verdict"], "ACCEPT")

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = pathlib.Path(tmpdir)
            test_file = tmp / "test_inv.py"
            manifest_file = tmp / "pin.json"
            sarif_file = tmp / "pin.sarif.json"
            test_file.write_text(PINNED_TEST_SOURCE, encoding="utf-8")

            buf3 = io.StringIO()
            with mock.patch("sys.stdout", buf3):
                rc_build = cli.main(["rse-pin", "--pin", str(test_file), "--out", str(manifest_file)])
            self.assertEqual(rc_build, 0)
            self.assertTrue(manifest_file.is_file())

            test_file.write_text(PINNED_TEST_SOURCE.replace("rel_tol=1e-10", "rel_tol=1e-2"), encoding="utf-8")
            buf4 = io.StringIO()
            with mock.patch("sys.stdout", buf4):
                rc_ver = cli.main([
                    "rse-pin",
                    "--verify",
                    str(manifest_file),
                    "--candidate",
                    str(test_file),
                    "--sarif-out",
                    str(sarif_file),
                ])
            self.assertEqual(rc_ver, 1)
            self.assertTrue(sarif_file.is_file())


if __name__ == "__main__":
    unittest.main()
