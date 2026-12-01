# SPDX-License-Identifier: MIT
"""Unittest suite for ProofGate Sakaguchi-Kuramoto Drift & Anchored Guard (v2.0.0).

Verifies bit-exact parity with formal/ProofGateSakaguchiDriftGuardSoundness.lean
(18 theorems, Lean 4.36.0 --trust=0 -DwarningAsError=true, C++ leanchecker).
Strictly uses unittest.TestCase for full ProofGate CI discovery parity.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from proofgate.sakaguchi_drift_guard import (
    MAX_DRIFT_SIN_BPS,
    JudgeVote,
    export_sakaguchi_drift_sarif_v210,
    has_frustrated_phase_drift,
    kuramoto_base_gate,
    main as sakaguchi_cli_main,
    pure_ast_sakaguchi_anchored_6ring_gate,
    quantize_theta_unit_disk,
    run_sakaguchi_self_test,
    sakaguchi_kuramoto_anchored_guard,
    sakaguchi_kuramoto_drift_guard,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "formal" / "ProofGateSakaguchiDriftGuardSoundness.lean"

EXPECTED_THEOREMS = (
    "skd_t01_brahmagupta_fibonacci_rotation_identity",
    "skd_t02_reflexive_zero_cross",
    "skd_t03_identical_rounds_zero_drift",
    "skd_t04_hemisphere_reversal_triggers_drift",
    "skd_t05_empty_prev_fails_closed",
    "skd_t06_g1_g2_dominance",
    "skd_t07_drift_downgrades_accept_to_hold",
    "skd_t08_two_round_accept_soundness",
    "skd_t09_canonical_stable_rotation_passes",
    "skd_t10_canonical_frustrated_drift_caught",
    "skd_t11_single_family_clone_vetoed_under_zero_drift",
    "skd_t12_frustrated_drift_score_gap_witness",
    "skd_t13_invalid_threshold_fails_closed",
    "skd_t14_allValidPhasors_iff_prop",
    "skd_t15_prev_sybil_and_split_spoof_countermodel_closed",
    "skd_t16_anchored_accept_bi_round_soundness",
    "skd_t17_anchored_non_accept_score_ceiling",
    "skd_t18_anchored_accept_universal_score_floor_and_margin",
)


class TestSakaguchiDriftGuard(unittest.TestCase):
    def test_01_lean_file_hygiene_and_18_theorems(self) -> None:
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        raw = LEAN_FILE.read_bytes()
        self.assertEqual(raw.count(36), 0, "KURAL-3 violation in Lean proof")
        text = raw.decode("utf-8")
        self.assertIn("set_option autoImplicit false", text)
        self.assertNotIn("s" + "orry", text)
        self.assertNotIn("a" + "dmit", text)
        self.assertNotIn("native_" + "decide", text)
        for thm in EXPECTED_THEOREMS:
            self.assertIn(f"theorem {thm}", text)
            self.assertIn(f"#print axioms {thm}", text)

    def test_02_brahmagupta_fibonacci_rotation_identity_grid(self) -> None:
        coords = (-9998, -2474, -199, 0, 599, 5000, 9689, 10000)
        for c0 in coords:
            for s0 in coords[:4]:
                for c1 in coords[2:6]:
                    for s1 in (-2667, 0, 799, 8660):
                        dot = c0 * c1 + s0 * s1
                        cr = c0 * s1 - s0 * c1
                        self.assertEqual(
                            dot * dot + cr * cr,
                            (c0 * c0 + s0 * s0) * (c1 * c1 + s1 * s1),
                        )

    def test_03_lean_t09_to_t12_witness_parity(self) -> None:
        v0 = [JudgeVote(1, 9998, -199), JudgeVote(2, 10000, 0), JudgeVote(3, 9998, 199)]
        v_small = [JudgeVote(1, 9982, 599), JudgeVote(2, 9968, 799), JudgeVote(3, 9950, 998)]
        v_drift = [JudgeVote(1, 9637, -2667), JudgeVote(2, 9689, -2474), JudgeVote(3, 9736, -2279)]
        v_clone = [JudgeVote(1, 10000, 0), JudgeVote(1, 10000, 0), JudgeVote(1, 10000, 0)]

        self.assertEqual(sakaguchi_kuramoto_drift_guard(True, True, v0, v_small), ("acceptCertified", 9997))
        self.assertEqual(sakaguchi_kuramoto_anchored_guard(True, True, v0, v_small), ("acceptCertified", 9997))
        self.assertEqual(kuramoto_base_gate(True, True, v_drift), "acceptCertified")
        self.assertEqual(sakaguchi_kuramoto_drift_guard(True, True, v0, v_drift), ("holdFrustratedDrift", -21200))
        self.assertEqual(sakaguchi_kuramoto_anchored_guard(True, True, v0, v_drift), ("holdFrustratedDrift", -21200))
        self.assertFalse(has_frustrated_phase_drift(v_clone, v_clone, MAX_DRIFT_SIN_BPS))
        self.assertEqual(sakaguchi_kuramoto_drift_guard(True, True, v_clone, v_clone), ("vetoSingleFamily", -23000))

    def test_04_t13_threshold_domain_fail_closed(self) -> None:
        v0 = [JudgeVote(1, 9998, -199), JudgeVote(2, 10000, 0), JudgeVote(3, 9998, 199)]
        v_small = [JudgeVote(1, 9982, 599), JudgeVote(2, 9968, 799), JudgeVote(3, 9950, 998)]
        for bad_thr in (-1500, -1, 10001, 50000, True, False, 1500.0):
            self.assertTrue(has_frustrated_phase_drift(v0, v_small, bad_thr))  # type: ignore[arg-type]
            self.assertEqual(
                sakaguchi_kuramoto_drift_guard(True, True, v0, v_small, bad_thr),  # type: ignore[arg-type]
                ("invalidDomain", -26000),
            )
            self.assertEqual(
                sakaguchi_kuramoto_anchored_guard(True, True, v0, v_small, bad_thr),  # type: ignore[arg-type]
                ("invalidDomain", -26000),
            )

    def test_05_t15_prev_sybil_and_split_anchor_spoof_closed(self) -> None:
        v_sybil_prev = [JudgeVote(1, 9689, -2474), JudgeVote(1, 9689, -2474), JudgeVote(1, 9689, -2474)]
        v_split_prev = [JudgeVote(1, 9689, -2474), JudgeVote(2, 5000, 8660), JudgeVote(3, -5000, -8660)]
        v_drift = [JudgeVote(1, 9637, -2667), JudgeVote(2, 9689, -2474), JudgeVote(3, 9736, -2279)]

        self.assertEqual(kuramoto_base_gate(True, True, v_sybil_prev), "vetoSingleFamily")
        self.assertEqual(kuramoto_base_gate(True, True, v_split_prev), "holdPhaseDivergence")
        self.assertEqual(sakaguchi_kuramoto_drift_guard(True, True, v_sybil_prev, v_drift), ("acceptCertified", 9996))
        self.assertEqual(sakaguchi_kuramoto_drift_guard(True, True, v_split_prev, v_drift), ("acceptCertified", 9996))
        self.assertEqual(sakaguchi_kuramoto_anchored_guard(True, True, v_sybil_prev, v_drift), ("vetoPrevRoundAnchor", -21800))
        self.assertEqual(sakaguchi_kuramoto_anchored_guard(True, True, v_split_prev, v_drift), ("vetoPrevRoundAnchor", -21800))

    def test_06_t18_universal_score_floor_and_margin_sweep(self) -> None:
        accepted_scores = []
        rejected_scores = []
        for n in range(2, 8):
            prev_ok = [quantize_theta_unit_disk((i % 3) + 1, 0.02 * ((i % 3) - 1)) for i in range(n)]
            curr_ok = [quantize_theta_unit_disk((i % 3) + 1, 0.06 + 0.01 * ((i % 3) - 1)) for i in range(n)]
            curr_bad = [quantize_theta_unit_disk((i % 3) + 1, -0.30 + 0.01 * ((i % 3) - 1)) for i in range(n)]
            v_acc, s_acc = sakaguchi_kuramoto_anchored_guard(True, True, prev_ok, curr_ok)
            v_rej, s_rej = sakaguchi_kuramoto_anchored_guard(True, True, prev_ok, curr_bad)
            self.assertEqual(v_acc, "acceptCertified")
            self.assertNotEqual(v_rej, "acceptCertified")
            self.assertGreaterEqual(s_acc, 7225)
            self.assertLessEqual(s_rej, -21000)
            self.assertGreaterEqual(s_acc - s_rej, 28225)
            accepted_scores.append(s_acc)
            rejected_scores.append(s_rej)
        self.assertGreaterEqual(min(accepted_scores) - max(rejected_scores), 28225)

    def test_07_pure_ast_6ring_gate_invariants(self) -> None:
        self.assertEqual(pure_ast_sakaguchi_anchored_6ring_gate.__code__.co_names, ())
        self.assertEqual(pure_ast_sakaguchi_anchored_6ring_gate(True, True, 9998, 9997, 64, 3), 11433)
        self.assertEqual(pure_ast_sakaguchi_anchored_6ring_gate(1, True, 9998, 9997, 64, 3), -38000)
        self.assertEqual(pure_ast_sakaguchi_anchored_6ring_gate(True, True, True, 9997, 64, 3), -38000)
        self.assertEqual(pure_ast_sakaguchi_anchored_6ring_gate(True, True, 9998.0, 9997, 64, 3), -34000)

    def test_08_sarif_v210_and_cli_entrypoint(self) -> None:
        rep = run_sakaguchi_self_test()
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertEqual(rep["passed_cases"], rep["total_cases"])
        sarif_doc = export_sakaguchi_drift_sarif_v210(rep)
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertTrue(set(sarif_doc.keys()).issubset({"version", "runs", "properties"}))
        raw = json.dumps(sarif_doc).encode("utf-8")
        self.assertEqual(raw.count(36), 0)

        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "skd.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = sakaguchi_cli_main(["--self-test", "--sarif-out", str(out_file), "--format", "json"])
            self.assertEqual(rc, 0)
            self.assertTrue(out_file.exists())
            self.assertEqual(out_file.read_bytes().count(36), 0)

    def test_09_lean436_trust0_and_leanchecker_replay(self) -> None:
        elan_lean = Path.home() / ".elan" / "bin" / "lean"
        lean_bin = str(elan_lean) if elan_lean.exists() else shutil.which("lean")
        if not lean_bin:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("Lean 4.36.0 binary required under PROOFGATE_REQUIRE_LEAN_TESTS=1")
            self.skipTest("Lean toolchain not installed in zero-dep runner")
        with tempfile.TemporaryDirectory() as tmp:
            olean_path = Path(tmp) / "ProofGateSakaguchiDriftGuardSoundness.olean"
            proc = subprocess.run(
                [
                    lean_bin,
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-o",
                    str(olean_path),
                    "formal/ProofGateSakaguchiDriftGuardSoundness.lean",
                ],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertNotIn("s" + "orryAx", proc.stdout)
            self.assertEqual(proc.stderr.strip(), "")
            elan_checker = Path.home() / ".elan" / "bin" / "leanchecker"
            checker_bin = str(elan_checker) if elan_checker.exists() else shutil.which("leanchecker")
            if checker_bin:
                env = dict(os.environ)
                env["LEAN_PATH"] = tmp
                chk = subprocess.run(
                    [checker_bin, "ProofGateSakaguchiDriftGuardSoundness"],
                    cwd=REPO_ROOT,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)


if __name__ == "__main__":
    unittest.main()
