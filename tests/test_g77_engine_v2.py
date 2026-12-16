# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and CLI subprocess test suite for ProofGate G77 v2.0.0 Core Engine.

Guarantees:
- Zero ast.Assert nodes in both engine and test modules.
- Zero ASCII-36 (chr(36)) bytes in both modules and all runtime outputs.
- Full compatibility with `python3 -O -W error::DeprecationWarning`.
"""

from __future__ import annotations

import ast
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
ENGINE_PATH = REPO_ROOT / "proofgate" / "g77_engine_v2.py"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate import g77_engine_v2 as eng


class TestG77V2StaticHygiene(unittest.TestCase):
    def test_zero_ast_assert_and_zero_chr36(self) -> None:
        for fpath in (ENGINE_PATH, HERE / "test_g77_engine_v2.py"):
            fname = fpath.name
            src = fpath.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"chr(36) detected in {fname}")
            tree = ast.parse(src, filename=str(fpath))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {fname}")


class TestG77V2D1SemantEq(unittest.TestCase):
    def test_clean_iff_intro_passes(self) -> None:
        src = (
            "theorem ok (P Q : Prop) (f : P -> Q) (g : Q -> P) : P <-> Q :=\n"
            "  Iff.intro (fun h' => f h') (fun k' => g k')\n"
        )
        res = eng.audit_semanteq_proof_term_v2(src)
        self.assertTrue(res["passed"])
        self.assertEqual(res["ring_score"], 100)
        self.assertEqual(res["violations"], [])

    def test_constructor_branches_pass(self) -> None:
        src = (
            "theorem ok_ctor (P Q : Prop) (f : P -> Q) (g : Q -> P) : P <-> Q := by\n"
            "  constructor\n"
            "  · intro hp; exact f hp\n"
            "  · intro hq; exact g hq\n"
        )
        res = eng.audit_semanteq_proof_term_v2(src)
        self.assertTrue(res["passed"])
        self.assertEqual(res["ring_score"], 100)

    def test_rejects_sorry_propext_shadow_and_interp(self) -> None:
        bad_cases = [
            ("PG77-UNSOUND-SORRY", "theorem b : P <-> Q := Iff.intro (fun h => by sorry) (fun h => h)"),
            ("PG77-SEMANTEQ-PROPEXT-DETOUR", "theorem b : P <-> Q := Iff.intro (fun h => by have x := propext; exact h) (fun h => h)"),
            ("PG77-SEMANTEQ-MP-IGNORES-HYP", "theorem b : P <-> Q := Iff.intro (fun h => by rfl) (fun h => h)"),
            ("PG77-LET-OR-CLEAR-SHADOW", "theorem b : P <-> Q := Iff.intro (fun h => by let h := 0; exact h) (fun h => h)"),
            ("PG77-LET-OR-CLEAR-SHADOW", "theorem b : P <-> Q := Iff.intro (fun h => by clear h; exact id) (fun h => h)"),
            ("PG77-INTERP-HOLE-UNSOUND", 'theorem b : P <-> Q := by let s := s!"{sorry}"; exact Iff.intro (fun h => h) (fun h => h)'),
            ("PG77-LEXER-DESYNC", "theorem b : P <-> Q := /- unclosed comment Iff.intro (fun h => h) (fun h => h)"),
        ]
        for expected_code, code in bad_cases:
            res = eng.audit_semanteq_proof_term_v2(code)
            self.assertFalse(res["passed"], f"Should reject: {expected_code}")
            self.assertIn(expected_code, res["violations"])


class TestG77V2D2EntailmentGraph(unittest.TestCase):
    def test_empty_candidates_raises_value_error(self) -> None:
        with self.assertRaises(ValueError):
            eng.compute_entailment_frontiers_and_residue_v2(0b0110, [], 0b1111)

    def test_clean_bracketed_zero_residue(self) -> None:
        res = eng.compute_entailment_frontiers_and_residue_v2(
            0b0110, [0b0010, 0b0100, 0b0110, 0b1110], 0b1111
        )
        self.assertTrue(res["passed"])
        self.assertEqual(res["ambiguity_residue_mask"], 0)
        self.assertEqual(res["ring_score"], 100)

    def test_rejects_bool_mask_and_policy_downgrade(self) -> None:
        r_bool = eng.compute_entailment_frontiers_and_residue_v2(True, [1, 3], 3)
        self.assertFalse(r_bool["passed"])
        self.assertIn("PG77-EG-INVALID-BITMASK", r_bool["violations"])

        r_down = eng.compute_entailment_frontiers_and_residue_v2(
            0b0110, [0b0110, 0b1110], 0b1111, require_unambiguous=False
        )
        self.assertFalse(r_down["passed"])
        self.assertIn("PG77-EG-POLICY-DOWNGRADE", r_down["violations"])

    def test_rejects_nonzero_residue(self) -> None:
        r_amb = eng.compute_entailment_frontiers_and_residue_v2(
            0b0110, [0b0010, 0b1110], 0b1111
        )
        self.assertFalse(r_amb["passed"])
        self.assertGreater(r_amb["ambiguity_residue_mask"], 0)
        self.assertIn("PG77-EG-NONZERO-AMBIGUITY-RESIDUE", r_amb["violations"])


class TestG77V2D3AuXSpec(unittest.TestCase):
    def test_strict_bool_exact_match(self) -> None:
        ok = eng.evaluate_auxspec_truth_table_v2([True, False, True], [True, False, True])
        self.assertTrue(ok["passed"])
        self.assertEqual(ok["tp"], 2)
        self.assertEqual(ok["tn"], 1)
        self.assertEqual(ok["fp"], 0)
        self.assertEqual(ok["fn"], 0)

    def test_rejects_string_false_and_downgrade(self) -> None:
        bad_str = eng.evaluate_auxspec_truth_table_v2([True, False], [True, "false"])
        self.assertFalse(bad_str["passed"])
        self.assertIn("PG77-AUXSPEC-EMPTY-OR-MISMATCH", bad_str["violations"])

        bad_int = eng.evaluate_auxspec_truth_table_v2([True, False], [1, 0])
        self.assertFalse(bad_int["passed"])

        bad_pol = eng.evaluate_auxspec_truth_table_v2([True], [True], require_exact_match=False)
        self.assertFalse(bad_pol["passed"])
        self.assertIn("PG77-AUXSPEC-POLICY-DOWNGRADE", bad_pol["violations"])


class TestG77V2D4VendiAndD7cQvs2(unittest.TestCase):
    def test_orthogonal_pool_passes(self) -> None:
        vecs = [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]
        res = eng.audit_pool_vendi_and_dyadic_clones_v2(vecs, quality_scores=[1.0, 1.0, 1.0, 1.0])
        self.assertTrue(res["passed"])
        self.assertAlmostEqual(res["vs2"], 4.0, places=5)
        self.assertAlmostEqual(res["qvs2"], 4.0, places=5)
        self.assertEqual(res["zero_norm_indices"], ())
        self.assertEqual(res["flagged_clones"], [])

    def test_zero_norm_antipodal_and_qvs2_low_quality(self) -> None:
        r_zero = eng.audit_pool_vendi_and_dyadic_clones_v2([[0.0, 0.0], [1.0, 0.0]])
        self.assertFalse(r_zero["passed"])
        self.assertEqual(r_zero["vs2"], 0.0)
        self.assertFalse(r_zero["passes_vs2_threshold"])
        self.assertEqual(r_zero["zero_norm_indices"], (0,))

        r_anti = eng.audit_pool_vendi_and_dyadic_clones_v2(
            [[1.0, 0.0, 0.0], [-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
        )
        self.assertFalse(r_anti["passed"])
        self.assertGreaterEqual(len(r_anti["flagged_clones"]), 1)
        self.assertTrue(r_anti["flagged_clones"][0]["antipodal"])
        self.assertGreaterEqual(r_anti["max_other_abs_sim"], 0.90)

        # D7c: low-quality mutant inflation (mean quality 0.40, vs2=4.0 -> qvs2=1.6 < 3.0)
        vecs4 = [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]
        r_qlow = eng.audit_pool_vendi_and_dyadic_clones_v2(vecs4, quality_scores=[0.4, 0.4, 0.4, 0.4])
        self.assertFalse(r_qlow["passed"])
        self.assertFalse(r_qlow["passes_qvs2_threshold"])
        self.assertIn("PG77-VENDI-LOW-QVS2", r_qlow["violations"])

        # Policy downgrade attempt
        r_down = eng.audit_pool_vendi_and_dyadic_clones_v2(vecs4, vs2_threshold=1.5)
        self.assertFalse(r_down["passed"])
        self.assertIn("PG77-VENDI-POLICY-DOWNGRADE", r_down["violations"])

        # Exact rational dyadic antipodal VAS2 numerator theorem check
        for m in (2, 3, 5, 10):
            for c_sq in (0, 5000, 10000):
                self.assertGreaterEqual(eng.dyadic_antipodal_vas2_num(m, c_sq), 20000)


class TestG77V2D5SarifAndD6Gate(unittest.TestCase):
    def test_sarif_uri_guards(self) -> None:
        self.assertEqual(
            eng.normalize_g77_v2_sarif_uri("formal/ProofGateG77V2HardenedSoundness.lean"),
            "formal/ProofGateG77V2HardenedSoundness.lean",
        )
        for bad_uri, err_code in [
            ("file:///etc/passwd", "REJECT_SARIF_SCHEME_OR_COLON"),
            ("formal/--exec/a.lean", "REJECT_SARIF_CLI_FLAG_SEGMENT"),
            ("formal/a%20b.lean", "REJECT_SARIF_PERCENT_ENCODING"),
            ("formal/../secret.lean", "REJECT_SARIF_PATH_TRAVERSAL"),
        ]:
            with self.assertRaises(ValueError) as ctx:
                eng.normalize_g77_v2_sarif_uri(bad_uri)
            self.assertEqual(str(ctx.exception), err_code)

    def test_d6_gate_anchors_and_hessian(self) -> None:
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(False, 100, 100, 100, 100, 100, 100), -31200)
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(True, True, 100, 100, 100, 100, 100), -31200)
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(True, 101, 80, 80, 80, 80, 80), -29200)
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(True, 59, 100, 100, 100, 100, 100), -27200)
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(True, 60, 60, 60, 60, 60, 60), 5400)
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(True, 80, 80, 80, 80, 80, 80), 30600)
        self.assertEqual(eng.proofgate_g77_v2_hardened_gate_bps(True, 100, 100, 100, 100, 100, 100), 65400)


class TestG77V2BundleHttpComparativeAndCli(unittest.TestCase):
    def test_selftest_and_adversarial_bundles(self) -> None:
        clean = eng.audit_g77_v2_bundle(eng.build_g77_selftest_bundle())
        self.assertEqual(clean["verdict"], "ACCEPT")
        self.assertEqual(clean["primary_code"], "PG77_V2_HARDENED_PASS")
        self.assertEqual(clean["gate_bps"], 65400)
        self.assertEqual(clean["ring_scores"], [100, 100, 100, 100, 100, 100])
        self.assertEqual(clean["violations"], [])
        self.assertNotIn(chr(36), json.dumps(clean))

        adv = eng.audit_g77_v2_bundle(eng.build_g77_adversarial_demo_bundle())
        self.assertEqual(adv["verdict"], "REJECT")
        self.assertEqual(adv["gate_bps"], -27200)
        self.assertGreaterEqual(len(adv["violations"]), 5)

    def test_http_handler(self) -> None:
        code, h = eng.handle_g77_v2_http("GET", "/v1/audit/g77/health")
        self.assertEqual(code, 200)
        self.assertEqual(h["version"], "2.0.0")

        bad_code, _ = eng.handle_g77_v2_http("POST", "/v1/audit/g77", body={"format": 123})
        self.assertEqual(bad_code, 400)

        ok_code, ok_body = eng.handle_g77_v2_http("POST", "/v1/audit/g77", body=eng.build_g77_selftest_bundle())
        self.assertEqual(ok_code, 200)
        self.assertEqual(ok_body["verdict"], "ACCEPT")

    def test_comparative_audit(self) -> None:
        comp = eng.run_g77_v077_vs_v200_comparative_audit(pbt_trials=1000)
        self.assertEqual(comp["verdict"], "ACCEPT")
        self.assertEqual(comp["legacy_v077_bypasses_reproduced"], 12)
        self.assertEqual(comp["v200_bypasses_closed"], 12)
        self.assertEqual(comp["pbt_failures"], 0)
        self.assertEqual(comp["exact_mixed_hessians"], [2])

    def _run_cli(self, *args: str) -> subprocess.CompletedProcess:
        cmd = [sys.executable, "-O", "-W", "error::DeprecationWarning", str(ENGINE_PATH), *args]
        return subprocess.run(cmd, capture_output=True, text=True, check=False)

    def test_cli_subprocesses(self) -> None:
        # 1. health
        p_h = self._run_cli("health")
        self.assertEqual(p_h.returncode, 0, p_h.stderr)
        self.assertEqual(json.loads(p_h.stdout)["version"], "2.0.0")

        # 2. check-g77 --self-test
        p_ok = self._run_cli("check-g77", "--self-test")
        self.assertEqual(p_ok.returncode, 0, p_ok.stderr)
        self.assertNotIn(chr(36), p_ok.stdout)
        d_ok = json.loads(p_ok.stdout)
        self.assertEqual(d_ok["verdict"], "ACCEPT")
        self.assertEqual(d_ok["gate_bps"], 65400)

        # 3. check-g77 --adversarial-demo -> exit 1
        p_adv = self._run_cli("check-g77", "--adversarial-demo")
        self.assertEqual(p_adv.returncode, 1, p_adv.stderr)
        self.assertEqual(json.loads(p_adv.stdout)["verdict"], "REJECT")

        # 4. check-g77 --comparative-audit --pbt-trials 500 -> exit 0
        p_cmp = self._run_cli("check-g77", "--comparative-audit", "--pbt-trials", "500")
        self.assertEqual(p_cmp.returncode, 0, p_cmp.stderr)
        d_cmp = json.loads(p_cmp.stdout)
        self.assertEqual(d_cmp["v200_bypasses_closed"], 12)
        self.assertEqual(d_cmp["pbt_failures"], 0)

        # 5. SARIF + JUnit + JSON file + missing file (exit 2) + policy downgrade (exit 1)
        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_path = pathlib.Path(tmpdir) / "g77.sarif"
            p_sarif = self._run_cli("check-g77", "--self-test", "--format", "sarif", "--sarif-out", str(sarif_path))
            self.assertEqual(p_sarif.returncode, 0, p_sarif.stderr)
            self.assertTrue(sarif_path.exists())
            sarif_txt = sarif_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_txt)
            self.assertEqual(json.loads(sarif_txt)["version"], "2.1.0")

            p_junit = self._run_cli("check-g77", "--self-test", "--format", "junit")
            self.assertEqual(p_junit.returncode, 0, p_junit.stderr)
            self.assertIn("<testsuite", p_junit.stdout)
            self.assertNotIn(chr(36), p_junit.stdout)

            bundle_path = pathlib.Path(tmpdir) / "clean.json"
            bundle_path.write_text(json.dumps(eng.build_g77_selftest_bundle()), encoding="utf-8")
            p_file = self._run_cli("check-g77", str(bundle_path))
            self.assertEqual(p_file.returncode, 0, p_file.stderr)

            p_miss = self._run_cli("check-g77", str(pathlib.Path(tmpdir) / "missing.json"))
            self.assertEqual(p_miss.returncode, 2, p_miss.stderr)
            self.assertEqual(json.loads(p_miss.stdout)["primary_code"], "REJECT_FILE_READ_ERROR")

            p_down = self._run_cli("check-g77", "--self-test", "--vs2-threshold", "1.0")
            self.assertEqual(p_down.returncode, 1, p_down.stderr)
            self.assertIn("PG77-VENDI-POLICY-DOWNGRADE", json.loads(p_down.stdout)["violations"])




class TestProofGateCliG77V2Wiring(unittest.TestCase):
    """End-to-end tests for proofgate.cli check-g77-v2 and --engine v2 wiring."""

    def _run_proofgate_cli(self, *args: str) -> subprocess.CompletedProcess:
        cmd = [sys.executable, "-O", "-W", "error::DeprecationWarning", "-m", "proofgate.cli", *args]
        return subprocess.run(cmd, cwd=str(REPO_ROOT), capture_output=True, text=True, check=False)

    def test_cli_check_g77_v2_selftest_and_adversarial(self) -> None:
        p_ok = self._run_proofgate_cli("check-g77-v2", "--self-test")
        self.assertEqual(p_ok.returncode, 0, p_ok.stderr)
        self.assertNotIn(chr(36), p_ok.stdout)
        d_ok = json.loads(p_ok.stdout)
        self.assertEqual(d_ok["verdict"], "ACCEPT")
        self.assertEqual(d_ok["gate_bps"], 65400)
        self.assertEqual(d_ok["violations"], [])

        p_adv = self._run_proofgate_cli("check-g77-v2", "--adversarial-demo")
        self.assertEqual(p_adv.returncode, 1, p_adv.stderr)
        d_adv = json.loads(p_adv.stdout)
        self.assertEqual(d_adv["verdict"], "REJECT")
        self.assertEqual(d_adv["gate_bps"], -27200)

    def test_cli_check_g77_engine_v2_comparative_audit_and_formats(self) -> None:
        p_cmp = self._run_proofgate_cli("check-g77", "--engine", "v2", "--comparative-audit", "--pbt-trials", "200")
        self.assertEqual(p_cmp.returncode, 0, p_cmp.stderr)
        d_cmp = json.loads(p_cmp.stdout)
        self.assertEqual(d_cmp["verdict"], "ACCEPT")
        self.assertEqual(d_cmp["legacy_v077_bypasses_reproduced"], 12)
        self.assertEqual(d_cmp["v200_bypasses_closed"], 12)
        self.assertEqual(d_cmp["pbt_failures"], 0)

        p_sarif = self._run_proofgate_cli("check-g77-v2", "--self-test", "--format", "sarif")
        self.assertEqual(p_sarif.returncode, 0, p_sarif.stderr)
        self.assertNotIn(chr(36), p_sarif.stdout)
        self.assertEqual(json.loads(p_sarif.stdout)["version"], "2.1.0")

        p_junit = self._run_proofgate_cli("check-g77-v2", "--self-test", "--format", "junit")
        self.assertEqual(p_junit.returncode, 0, p_junit.stderr)
        self.assertIn("<testsuite", p_junit.stdout)
        self.assertNotIn(chr(36), p_junit.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
