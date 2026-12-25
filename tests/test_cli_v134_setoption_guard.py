# SPDX-License-Identifier: MIT
"""Unit, adversarial D1-D7, CLI check-lean / check-lean-v3 / check-setoption-v134, SARIF v2.1.0, and 10k-PBT tests for ProofGate v13.4.2 SetOption CLI-Override Guard (FLEX-202611292235-06120E)."""
from __future__ import annotations

import ast
from contextlib import redirect_stdout
import inspect
import io
import json
import pathlib
import random
import tempfile
import unittest
import xml.etree.ElementTree as ET

from proofgate.cli import main as cli_main, run_cli_self_test
from proofgate.lean_gate import check_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.v134_setoption_guard import (
    TestProofGateV134SetOptionGuard,
    audit_formal_conjectures_oeis_77408,
    build_hardened_lean_cmd,
    oeis_a077408_x,
    oeis_a077405_y,
    parse_set_option_directives,
    proofgate_v134_setoption_6ring_gate_bps,
    run_v134_pbt_suite,
    static_audit_lean_source,
    verify_axiom_output,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestCliV134SetOptionGuard(unittest.TestCase):
    def test_01_embedded_35_unit_tests_pass(self) -> None:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestProofGateV134SetOptionGuard)
        runner = unittest.TextTestRunner(stream=io.StringIO(), verbosity=0)
        result = runner.run(suite)
        self.assertTrue(result.wasSuccessful(), f"Failures: {result.failures}, Errors: {result.errors}")
        self.assertEqual(result.testsRun, 35)

    def test_02_pg_v134_d1_to_d7_closed_in_guard_and_check_lean_and_v3(self) -> None:
        # D1: raw string r#"..."# containing quotes and set_option must NOT false-positive
        d1_src = (
            "set_option autoImplicit false\n"
            'def raw_s : String := r#"hello " set_option warningAsError false " world"#\n'
            "theorem d1_ok (n : Nat) : n + 0 = n := rfl\n"
            "#print axioms d1_ok\n"
        )
        self.assertTrue(static_audit_lean_source(d1_src, allow_strictening=True).allowed)
        self.assertEqual(check_lean_source(d1_src, strict=True, check_v134_setoption=True).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(d1_src, strict=True).verdict, "ACCEPT")

        # D2: char literal '"' quote-desync bypass must be caught
        d2_src = (
            "set_option autoImplicit false\n"
            "def ch1 : Char := '\"'\n"
            "set_option warningAsError false\n"
            "def ch2 : Char := '\"'\n"
            "theorem d2_bad (n : Nat) : n = n := rfl\n"
            "#print axioms d2_bad\n"
        )
        r_d2 = static_audit_lean_source(d2_src, allow_strictening=True)
        self.assertFalse(r_d2.allowed)
        self.assertIn("PG_SETOPT_FORBIDDEN_EXACT", [v.rule_id for v in r_d2.violations])
        self.assertEqual(check_lean_source(d2_src, strict=True, check_v134_setoption=True).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(d2_src, strict=True).verdict, "REJECT")

        # D3: interpolated s!"{by set_option warningAsError false in exact 1}" splice must be caught
        d3_src = (
            "set_option autoImplicit false\n"
            'def s : String := s!"{by set_option warningAsError false in exact 1}"\n'
            "theorem d3_bad (n : Nat) : n = n := rfl\n"
            "#print axioms d3_bad\n"
        )
        r_d3 = static_audit_lean_source(d3_src, allow_strictening=True)
        self.assertFalse(r_d3.allowed)
        self.assertIn("PG_SETOPT_FORBIDDEN_EXACT", [v.rule_id for v in r_d3.violations])
        self.assertEqual(check_lean_source(d3_src, strict=True, check_v134_setoption=True).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(d3_src, strict=True).verdict, "REJECT")

        # D4: guillemet-wrapped strictening allowed, guillemet downgrade rejected with PG_SETOPT_GUILLEMET_OBFUSCATION
        d4_ok = "set_option «autoImplicit» false\ntheorem t (n : Nat) : n + 0 = n := rfl\n#print axioms t\n"
        self.assertTrue(static_audit_lean_source(d4_ok, allow_strictening=True).allowed)
        d4_bad = "set_option autoImplicit false\nset_option «warningAsError» false\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n"
        r_d4 = static_audit_lean_source(d4_bad, allow_strictening=True)
        self.assertFalse(r_d4.allowed)
        self.assertIn("PG_SETOPT_GUILLEMET_OBFUSCATION", [v.rule_id for v in r_d4.violations])
        self.assertIn("PG_SETOPT_FORBIDDEN_EXACT", [v.rule_id for v in r_d4.violations])

        # D5: weak. prefix and spaced dots (linter . unusedVariables false)
        d5_src = (
            "set_option autoImplicit false\n"
            "set_option weak.warningAsError false\n"
            "set_option linter . unusedVariables false\n"
            "theorem d5_bad (n : Nat) : n = n := rfl\n"
            "#print axioms d5_bad\n"
        )
        r_d5 = static_audit_lean_source(d5_src, allow_strictening=True)
        self.assertFalse(r_d5.allowed)
        d5_rules = [v.rule_id for v in r_d5.violations]
        self.assertIn("PG_SETOPT_WEAK_PREFIX_BYPASS", d5_rules)
        self.assertIn("PG_SETOPT_FORBIDDEN_EXACT", d5_rules)
        self.assertIn("PG_SETOPT_FORBIDDEN_PREFIX", d5_rules)
        self.assertEqual(check_lean_source(d5_src, strict=True, check_v134_setoption=True).verdict, "REJECT")
        self.assertEqual(check_lean_source_v3(d5_src, strict=True).verdict, "REJECT")

        # D6: parenthesized option value & scoped `in`
        d6_ok = "set_option autoImplicit (false)\ntheorem d6_t (n : Nat) : n + 0 = n := rfl\n#print axioms d6_t\n"
        self.assertTrue(static_audit_lean_source(d6_ok, allow_strictening=True).allowed)
        d6_bad = "set_option autoImplicit false\nset_option warningAsError (false) in\ntheorem d6_b (n : Nat) : n = n := rfl\n#print axioms d6_b\n"
        d6_dirs = parse_set_option_directives(d6_bad)
        self.assertEqual(d6_dirs[1].option_name, "warningAsError")
        self.assertEqual(d6_dirs[1].value, "false")
        self.assertTrue(d6_dirs[1].scoped_in)
        self.assertFalse(static_audit_lean_source(d6_bad, allow_strictening=True).allowed)

        # D7: maxRecDepth, synthInstance.maxHeartbeats, Elab.async, pp.all, and unknown fail-closed option in CLI check-lean & check-lean-v3
        for opt_line, expected_rule in (
            ("set_option maxRecDepth 1000000", "PG_SETOPT_FORBIDDEN_EXACT"),
            ("set_option synthInstance.maxHeartbeats 0", "PG_SETOPT_FORBIDDEN_EXACT"),
            ("set_option Elab.async false", "PG_SETOPT_FORBIDDEN_EXACT"),
            ("set_option pp.all true", "PG_SETOPT_FORBIDDEN_PREFIX"),
            ("set_option customUnknownOption 42", "PG_SETOPT_UNKNOWN_FAIL_CLOSED"),
        ):
            src_d7 = f"set_option autoImplicit false\n{opt_line}\ntheorem t (n : Nat) : n + 0 = n := rfl\n#print axioms t\n"
            res_l = check_lean_source(src_d7, strict=True, check_v134_setoption=True)
            self.assertEqual(res_l.verdict, "REJECT", opt_line)
            self.assertIn("REJECT_OPTION_OVERRIDE_BYPASS", res_l.violations)
            self.assertIn(expected_rule, res_l.violations)
            res_v3 = check_lean_source_v3(src_d7, strict=True)
            self.assertEqual(res_v3.verdict, "REJECT", opt_line)
            self.assertIn("REJECT_OPTION_OVERRIDE_BYPASS", res_v3.violations)
            self.assertIn(expected_rule, res_v3.violations)
            self.assertEqual(res_v3.gate_bps, -27200)

    def test_03_cli_check_lean_and_check_setoption_v134_and_sarif_junit(self) -> None:
        st = run_cli_self_test()
        self.assertTrue(st["all_pass"], st["checks"])
        self.assertTrue(st["checks"]["v134_setoption_guard"])

        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            bad_lean = tdir / "bad_setopt.lean"
            bad_lean.write_text(
                "set_option autoImplicit false\n"
                "def ch : Char := '\"'\n"
                "set_option linter . unusedVariables false\n"
                "set_option maxRecDepth 999999\n"
                "theorem t (n : Nat) : n + 0 = n := rfl\n"
                "#print axioms t\n",
                encoding="utf-8",
            )
            sarif_out = tdir / "bad_setopt.sarif"

            # check-lean rejects by default via v134_setoption_guard
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(["check-lean", str(bad_lean), "--strict", "--sarif-out", str(sarif_out)])
            self.assertEqual(rc, 1)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("REJECT_OPTION_OVERRIDE_BYPASS", payload["violations"])
            self.assertIn("PG_SETOPT_FORBIDDEN_PREFIX", payload["violations"])
            self.assertIn("PG_SETOPT_FORBIDDEN_EXACT", payload["violations"])
            self.assertTrue(sarif_out.is_file())
            sarif_txt = sarif_out.read_text(encoding="utf-8")
            sarif_doc = json.loads(sarif_txt)
            self.assertIn(chr(36) + "schema", sarif_doc)
            self.assertNotIn("sarif_schema_uri", sarif_doc)
            self.assertEqual(sarif_doc["version"], "2.1.0")
            rule_ids = {r["ruleId"] for r in sarif_doc["runs"][0]["results"]}
            self.assertIn("PG-LEAN-014", rule_ids)

            # check-lean --no-v134-setoption opts out of v13.4 guard
            buf_optout = io.StringIO()
            with redirect_stdout(buf_optout):
                rc_optout = cli_main(["check-lean", str(bad_lean), "--strict", "--no-v134-setoption"])
            self.assertEqual(rc_optout, 0)

            # check-setoption-v134 --self-test --oeis-77408-audit
            buf_st = io.StringIO()
            with redirect_stdout(buf_st):
                rc_st = cli_main(["check-setoption-v134", "--self-test", "--oeis-77408-audit", "--pbt-trials", "300"])
            self.assertEqual(rc_st, 0)
            self.assertEqual(buf_st.getvalue().count(chr(36)), 0)
            st_doc = json.loads(buf_st.getvalue())
            self.assertEqual(st_doc["verdict"], "ACCEPT")
            self.assertEqual(st_doc["gate_bps"], 65400)
            self.assertIn("oeis_77408_audit", st_doc)
            self.assertTrue(st_doc["oeis_77408_audit"]["Upstream_Conjecture_1_False_At_n0"])

            # check-setoption-v134 --adversarial-demo across json, sarif, junit
            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = cli_main(["setoption-v134", "--adversarial-demo"])
            self.assertEqual(rc_adv, 1)
            adv_doc = json.loads(buf_adv.getvalue())
            self.assertEqual(adv_doc["verdict"], "REJECT")
            self.assertEqual(adv_doc["gate_bps"], -27200)
            self.assertGreaterEqual(len(adv_doc["violations"]), 6)

            buf_sarif = io.StringIO()
            with redirect_stdout(buf_sarif):
                rc_s = cli_main(["v134-setoption", str(bad_lean), "--format", "sarif"])
            self.assertEqual(rc_s, 1)
            self.assertEqual(buf_sarif.getvalue().count(chr(36)), 0)
            self.assertEqual(json.loads(buf_sarif.getvalue())["version"], "2.1.0")

            buf_junit = io.StringIO()
            with redirect_stdout(buf_junit):
                rc_j = cli_main(["check-setoption-v134", str(bad_lean), "--format", "junit"])
            self.assertEqual(rc_j, 1)
            ET.fromstring(buf_junit.getvalue())

    def test_04_formal_24_theorem_lean_proof_passes_all_gates_and_zero_chr36(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateV134SetOptionOEIS77408.lean"
        self.assertTrue(lean_path.is_file())
        raw_bytes = lean_path.read_bytes()
        self.assertEqual(raw_bytes.count(36), 0)
        lean_src = raw_bytes.decode("utf-8")

        res_v134 = static_audit_lean_source(lean_src, allow_strictening=True)
        self.assertTrue(res_v134.allowed, f"Violations: {res_v134.violations}")

        res_l = check_lean_source(lean_src, strict=True, check_v134_setoption=True)
        self.assertEqual(res_l.verdict, "ACCEPT", res_l.violations)
        self.assertEqual(res_l.theorem_count, 24)
        self.assertEqual(res_l.cov_bps, 10000)

        res_v3 = check_lean_source_v3(lean_src, strict=True)
        self.assertEqual(res_v3.verdict, "ACCEPT", res_v3.violations)
        self.assertEqual(res_v3.theorem_count, 24)
        self.assertEqual(res_v3.cov_bps, 10000)
        self.assertEqual(res_v3.gate_bps, 65400)

        # Verify zero chr(36) across all modified files
        for rel in (
            "formal/ProofGateV134SetOptionOEIS77408.lean",
            "proofgate/v134_setoption_guard.py",
            "proofgate/sarif_export.py",
            "proofgate/lean_gate.py",
            "proofgate/lean_v3_hardened_gate.py",
            "proofgate/cli.py",
            "tests/test_cli_v134_setoption_guard.py",
        ):
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), rel)
            self.assertEqual(p.read_bytes().count(36), 0, rel)

    def test_05_pure_ast_6ring_gate_and_10000_pbt(self) -> None:
        fn = proofgate_v134_setoption_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        src = inspect.getsource(fn)
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.FloorDiv, ast.For, ast.While, ast.Try)
        self.assertEqual([type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)], [])

        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 5400)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 30600)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 65400)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -27200)
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -31200)

        rng = random.Random(20261130)
        for _ in range(10000):
            vec = [rng.randint(60, 99) for _ in range(6)]
            base = fn(*vec)
            self.assertGreaterEqual(base, 5400)
            self.assertLessEqual(base, 65400)
            for i in range(6):
                v_inc = list(vec)
                v_inc[i] += 1
                self.assertGreaterEqual(fn(*v_inc) - base, 170)
                j = (i + 1) % 6
                v_j = list(vec); v_j[j] += 1
                v_ij = list(vec); v_ij[i] += 1; v_ij[j] += 1
                self.assertEqual(fn(*v_ij) - fn(*v_inc) - fn(*v_j) + base, 2)

        pbt_rep = run_v134_pbt_suite(num_trials=2000)
        self.assertTrue(pbt_rep["all_passed"])


if __name__ == "__main__":
    unittest.main()
