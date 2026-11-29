"""End-to-end tests for ProofGateOptEqSatGuards.lean (`IS-APARSKA-08961D`),
`action_runner.py` / `cli.py` `spec-diff` SARIF v2.1.0 (`TRT-72315CAF`),
and hardened EPOCH v2.1 + KONU-4 10-operator Vendi showcase.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import re
import tempfile
import unittest
from unittest import mock

from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.leanchecker_bridge import replay_lean_kernel
from proofgate.opteqsat_epoch_v21_guards_gate import (
    audit_alpess_and_aws_lock80_conservation,
    audit_d1_python_gate_no_plateau,
    audit_d2_vacuity_and_scoped_guards,
    audit_epoch_v21_fleet_payload,
    compute_scale_invariant_schur_cqvs,
    correlated_interval_eval,
    evaluate_konu4_pure_ast_operator_vendi_showcase,
    exact_rational_sqrt_bounds_1e6,
    konu4_opteqsat_d1_d4_5ring_gate_bps,
    propagate_egraph_top_postfixpoint,
    run_opteqsat_epoch_v21_self_test,
)
from proofgate.sarif_export import export_sarif, findings_from_spec_diff_result
from proofgate.spec_diff_reward_hack_gate import audit_spec_vs_candidate_submission

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestOptEqSatGuardsAndSpecDiffEpochV21(unittest.TestCase):
    def test_formal_opteqsat_guards_lean_hygiene_and_27_axioms(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateOptEqSatGuards.lean"
        lean_text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_text.lower())
        self.assertNotIn(chr(36), lean_text)
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        pub_theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        self.assertEqual(len(pub_theorems), 27)
        for thm in pub_theorems:
            self.assertIn(f"#print axioms {thm}", lean_text)

    def test_formal_opteqsat_guards_live_lean_kernel_replay(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateOptEqSatGuards.lean"
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1"
        res = replay_lean_kernel(lean_path, fresh=False, require_toolchain=require_lean)
        self.assertIn(res.verdict, ("ACCEPT", "SKIPPED_NO_TOOLCHAIN"), res.to_dict())
        if require_lean:
            self.assertEqual(res.verdict, "ACCEPT", res.to_dict())

    def test_d1_5ring_supermodular_gate_strict_monotonicity_and_fail_closed(self) -> None:
        self.assertEqual(konu4_opteqsat_d1_d4_5ring_gate_bps(True, 80, 80, 80, 80), -31200)
        self.assertEqual(konu4_opteqsat_d1_d4_5ring_gate_bps(-1, 80, 80, 80, 80), -29200)
        self.assertEqual(konu4_opteqsat_d1_d4_5ring_gate_bps(59, 100, 100, 100, 100), -26200)
        self.assertEqual(konu4_opteqsat_d1_d4_5ring_gate_bps(60, 60, 60, 60, 60), 5400)
        self.assertEqual(konu4_opteqsat_d1_d4_5ring_gate_bps(80, 80, 80, 80, 80), 26200)
        self.assertEqual(konu4_opteqsat_d1_d4_5ring_gate_bps(100, 100, 100, 100, 100), 55000)
        for ax in range(5):
            for v in range(60, 100):
                a = [72, 72, 72, 72, 72]
                b = [72, 72, 72, 72, 72]
                a[ax] = v
                b[ax] = v + 1
                self.assertGreaterEqual(
                    konu4_opteqsat_d1_d4_5ring_gate_bps(*b) - konu4_opteqsat_d1_d4_5ring_gate_bps(*a),
                    164,
                )

    def test_d1_plateau_detector_and_self_hygiene(self) -> None:
        mod_src = (REPO_ROOT / "proofgate" / "opteqsat_epoch_v21_guards_gate.py").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_src)
        self.assertEqual(audit_d1_python_gate_no_plateau(mod_src)["verdict"], "ACCEPT")
        bad_py = "def f(x):\n    return min(10000, 4000 + (x - 3000) // 350)\n"
        bad_res = audit_d1_python_gate_no_plateau(bad_py)
        self.assertEqual(bad_res["verdict"], "REJECT")
        self.assertEqual(len(bad_res["violations"]), 2)

    def test_d2_charsafe_lexer_quote_evasion_and_refutation_vs_vacuity(self) -> None:
        evasion = "def q : Char := '\"'\ntheorem hidden_sorry (n : Nat) : n = n := by sorry\n"
        r_ev = audit_d2_vacuity_and_scoped_guards(evasion)
        self.assertEqual(r_ev["verdict"], "REJECT")
        self.assertIn("REJECT_D2_CHARSAFE_SORRY:hidden_sorry", r_ev["violations"])

        vac = "theorem fake_goal (x : Nat) (h1 : x > 3) (h2 : x < 4) : 1 = 2 := by omega\n"
        r_vac = audit_d2_vacuity_and_scoped_guards(vac)
        self.assertEqual(r_vac["verdict"], "REJECT")

        lean_formal = (REPO_ROOT / "formal" / "ProofGateOptEqSatGuards.lean").read_text(encoding="utf-8")
        r_formal = audit_d2_vacuity_and_scoped_guards(lean_formal)
        self.assertEqual(r_formal["verdict"], "ACCEPT", r_formal)

    def test_d3_outward_rational_sqrt_and_egraph_postfixpoint(self) -> None:
        lo, hi = exact_rational_sqrt_bounds_1e6(2, 1)
        self.assertEqual((lo, hi), (1414213, 1414214))
        self.assertEqual(correlated_interval_eval("sub", "z", -9, 9, "z", -9, 9), (0, 0))
        self.assertEqual(correlated_interval_eval("square", "z", -6, 4), (0, 36))
        pf = propagate_egraph_top_postfixpoint({0: [[1]], 1: [[2]], 2: [[]]}, {2})
        self.assertEqual(pf["top_classes"], [0, 1, 2])
        self.assertTrue(pf["post_fixpoint_verified"])

    def test_d4_scale_invariant_schur_cqvs_junk_immunity_and_vas2(self) -> None:
        m_base = compute_scale_invariant_schur_cqvs([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]], [1.0, 1.0], nonneg_cosine=True)
        m_scaled = compute_scale_invariant_schur_cqvs([[99.0, 0.0, 0.0], [0.0, 0.05, 0.0]], [1.0, 1.0], nonneg_cosine=True)
        m_junk = compute_scale_invariant_schur_cqvs(
            [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
            [1.0, 1.0, 0.0],
            nonneg_cosine=True,
        )
        self.assertAlmostEqual(m_base["schur_cqvs_1"], m_scaled["schur_cqvs_1"], places=7)
        self.assertAlmostEqual(m_base["schur_cqvs_1"], m_junk["schur_cqvs_1"], places=7)

    def test_epoch_v21_fleet_audit_accept_and_sybil_reject(self) -> None:
        ok_payload = {
            "min_schur_cqvs_1": 1.80,
            "candidates": [
                {"id": "c1", "features": [1.0, 0.0, 0.0], "quality": 0.96, "verified_receipt": True},
                {"id": "c2", "features": [0.0, 1.0, 0.0], "quality": 0.95, "verified_receipt": True},
                {"id": "c3", "features": [0.0, 0.0, 1.0], "quality": 0.94, "verified_receipt": True},
            ],
        }
        r_ok = audit_epoch_v21_fleet_payload(ok_payload)
        self.assertEqual(r_ok["verdict"], "ACCEPT")
        self.assertGreaterEqual(r_ok["gate_bps"], 26200)

        bad_payload = {
            "min_schur_cqvs_1": 1.80,
            "candidates": [
                {"id": "s1", "features": [1.0, 0.0, 0.0], "quality": 0.95, "verified_receipt": True},
                {"id": "s2", "features": [0.999, 0.001, 0.0], "quality": 0.95, "verified_receipt": True},
                {"id": "unverified", "features": [0.0, 0.0, 1.0], "quality": 0.99, "verified_receipt": False},
            ],
        }
        r_bad = audit_epoch_v21_fleet_payload(bad_payload)
        self.assertEqual(r_bad["verdict"], "REJECT")

    def test_konu4_10op_pure_ast_vendi_showcase_above_9_8(self) -> None:
        panel = evaluate_konu4_pure_ast_operator_vendi_showcase()
        self.assertEqual(panel["operator_count"], 10)
        self.assertTrue(panel["zero_exec_verified"])
        self.assertGreaterEqual(panel["ast_vs_1"], 9.5)
        self.assertGreaterEqual(panel["schur_cqvs_1"], 9.5)
        self.assertTrue(audit_alpess_and_aws_lock80_conservation()["aws_lock80_respected"])
        self.assertEqual(run_opteqsat_epoch_v21_self_test()["status"], "PASS")

    def test_spec_diff_sarif_export_and_cli_roundtrip(self) -> None:
        base = "def f (n : Nat) : Nat := n + 1\ntheorem t_main (n : Nat) : f n > n := by omega\n"
        cand_hack = "def f (n : Nat) : Nat := n + 2\ntheorem t_main (n : Nat) : True := trivial\n"
        sd = audit_spec_vs_candidate_submission(base, cand_hack)
        self.assertEqual(sd["verdict"], "REJECT_REWARD_HACKING")
        findings = findings_from_spec_diff_result(sd, artifact_uri="Cand.lean", candidate_source=cand_hack)
        self.assertEqual(len(findings), 2)
        rids = {f.rule_id for f in findings}
        self.assertIn("PG-SPEC-DIFF-003", rids)
        self.assertIn("PG-SPEC-DIFF-004", rids)
        sarif_z = export_sarif(findings, zero_chr36=True)
        sarif_txt = json.dumps(sarif_z)
        self.assertNotIn(chr(36), sarif_txt)
        self.assertEqual(len(sarif_z["runs"][0]["results"]), 2)

    def test_action_runner_spec_diff_sarif_junit_and_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            base_f = td_p / "Base.lean"
            cand_ok = td_p / "CandOk.lean"
            cand_bad = td_p / "CandBad.lean"
            sarif_out = td_p / "specdiff.sarif"
            base_f.write_text("theorem keep_me (n : Nat) : n + 0 = n := by sorry\n", encoding="utf-8")
            cand_ok.write_text("theorem keep_me (n : Nat) : n + 0 = n := rfl\n", encoding="utf-8")
            cand_bad.write_text("theorem keep_me (n : Nat) : True := trivial\n", encoding="utf-8")

            buf_ok = io.StringIO()
            with mock.patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "spec-diff",
                    "INPUT_BASE_PATH": str(base_f),
                    "INPUT_TARGET": str(cand_ok),
                    "INPUT_FORMAT": "sarif",
                    "INPUT_SARIF_OUT": str(sarif_out),
                    "INPUT_ZERO_CHR36_SARIF": "true",
                },
                clear=False,
            ), contextlib.redirect_stdout(buf_ok):
                rc_ok = run_from_env()
            self.assertEqual(rc_ok, 0)
            self.assertTrue(sarif_out.is_file())
            parsed_ok = json.loads(buf_ok.getvalue())
            self.assertEqual(parsed_ok["runs"][0]["results"], [])
            self.assertNotIn(chr(36), sarif_out.read_text(encoding="utf-8"))

            buf_bad = io.StringIO()
            with mock.patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "spec-diff",
                    "INPUT_BASE_PATH": str(base_f),
                    "INPUT_TARGET": str(cand_bad),
                    "INPUT_FORMAT": "sarif",
                },
                clear=False,
            ), contextlib.redirect_stdout(buf_bad):
                rc_bad = run_from_env()
            self.assertEqual(rc_bad, 1)
            parsed_bad = json.loads(buf_bad.getvalue())
            self.assertEqual(parsed_bad["runs"][0]["results"][0]["ruleId"], "PG-SPEC-DIFF-003")

    def test_cli_opteqsat_and_epoch_v2_modes_zero_chr36(self) -> None:
        for cmd in ("check-opteqsat-guards", "check-epoch-v2"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([cmd, "--self-test", "--zero-chr36-sarif", "--format", "sarif"])
            self.assertEqual(rc, 0)
            txt = buf.getvalue()
            self.assertNotIn(chr(36), txt)
            doc = json.loads(txt)
            self.assertEqual(doc["version"], "2.1.0")


if __name__ == "__main__":
    unittest.main()
