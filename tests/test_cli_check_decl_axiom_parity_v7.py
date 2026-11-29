"""CLI tests for check-decl-axiom-parity-v7 (alias: decl-axiom-parity-v7) in ProofGate."""
from __future__ import annotations

import io
import json
import pathlib
import tempfile
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main


class TestCliCheckDeclAxiomParityV7(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = main(argv)
        return rc, buf.getvalue()

    def test_self_test_accept_and_zero_chr36(self) -> None:
        rc, out = self._run_cli(["check-decl-axiom-parity-v7", "--self-test"])
        self.assertEqual(rc, 0)
        self.assertNotIn(chr(36), out)
        data = json.loads(out)
        self.assertEqual(data["verdict"], "ACCEPT")
        self.assertTrue(data["passed"])
        self.assertEqual(data["score_bps"], 20000)
        self.assertEqual(data["self_test"]["status"], "PASS")
        self.assertTrue(data["self_test"]["d29_to_d34_closed"])

    def test_alias_adversarial_demo_always_rejects(self) -> None:
        rc, out = self._run_cli(["decl-axiom-parity-v7", "--adversarial-demo"])
        self.assertEqual(rc, 1)
        self.assertNotIn(chr(36), out)
        data = json.loads(out)
        self.assertEqual(data["verdict"], "REJECT")
        self.assertFalse(data["passed"])
        self.assertEqual(data["actual_theorem_count"], 2)

    def test_fail_closed_missing_path_and_axioms_and_expected_count(self) -> None:
        rc1, out1 = self._run_cli(["check-decl-axiom-parity-v7"])
        self.assertEqual(rc1, 1)
        self.assertEqual(json.loads(out1)["error_code"], "REJECT_MISSING_LEAN_PATH")

        with tempfile.TemporaryDirectory() as td:
            lean_p = pathlib.Path(td) / "T.lean"
            lean_p.write_text("theorem t1 : True := trivial\n", encoding="utf-8")
            rc2, out2 = self._run_cli(["check-decl-axiom-parity-v7", str(lean_p)])
            self.assertEqual(rc2, 1)
            self.assertEqual(json.loads(out2)["error_code"], "REJECT_MISSING_AXIOMS_STDOUT")

            ax_p = pathlib.Path(td) / "ax.txt"
            ax_p.write_text("'t1' does not depend on any axioms\n", encoding="utf-8")
            rc3, out3 = self._run_cli(
                ["check-decl-axiom-parity-v7", str(lean_p), "--axioms-stdout", str(ax_p), "--expected-count", "0"]
            )
            self.assertEqual(rc3, 1)
            self.assertEqual(json.loads(out3)["error_code"], "REJECT_INVALID_EXPECTED_COUNT")

    def test_fail_closed_missing_file_io_error(self) -> None:
        rc, out = self._run_cli([
            "check-decl-axiom-parity-v7",
            "/nonexistent/path/missing.lean",
            "--axioms-stdout",
            "/nonexistent/path/ax.txt",
            "--expected-count",
            "1",
        ])
        self.assertEqual(rc, 1)
        self.assertEqual(json.loads(out)["error_code"], "REJECT_FILE_READ_ERROR")

    def test_d29_d30_d34_accept_and_sarif_and_junit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lean_p = pathlib.Path(td) / "My Proof.lean"
            ax_p = pathlib.Path(td) / "axioms.txt"
            sarif_p = pathlib.Path(td) / "out.sarif.json"
            lean_p.write_text(
                "namespace D293034\n"
                "theorem u_poly.{u} (a : Type u) (x : a) : x = x := rfl\n"
                "private theorem p_priv : True := trivial\n"
                "end D293034\n",
                encoding="utf-8",
            )
            ax_p.write_text(
                "/tmp/my dir/My Proof.lean:2:0: info: 'D293034.u_poly' does not depend on any axioms\n"
                "/tmp/my dir/My Proof.lean:3:0: info: '_private.tmp.Job.0.D293034.p_priv' does not depend on any axioms\n",
                encoding="utf-8",
            )
            rc, out = self._run_cli([
                "check-decl-axiom-parity-v7",
                str(lean_p),
                "--axioms-stdout",
                str(ax_p),
                "--expected-count",
                "2",
                "--sarif-out",
                str(sarif_p),
            ])
            self.assertEqual(rc, 0)
            data = json.loads(out)
            self.assertEqual(data["verdict"], "ACCEPT")
            self.assertEqual(data["score_bps"], 20000)
            self.assertTrue(sarif_p.exists())
            sarif_obj = json.loads(sarif_p.read_text(encoding="utf-8"))
            self.assertEqual(sarif_obj["version"], "2.1.0")
            self.assertEqual(sarif_obj["runs"][0]["results"], [])

            rc_j, out_j = self._run_cli([
                "check-decl-axiom-parity-v7",
                str(lean_p),
                "--axioms-stdout",
                str(ax_p),
                "--expected-count",
                "2",
                "--format",
                "junit",
            ])
            self.assertEqual(rc_j, 0)
            self.assertIn("ProofGate.DeclAxiomParityV7", out_j)
            self.assertNotIn(chr(36), out_j)

    def test_no_classical_rejects_classical_choice(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lean_p = pathlib.Path(td) / "Cls.lean"
            ax_p = pathlib.Path(td) / "ax.txt"
            lean_p.write_text("theorem t_cls : True := trivial\n", encoding="utf-8")
            ax_p.write_text("'t_cls' depends on axioms: [Classical.choice]\n", encoding="utf-8")
            rc_allow, _ = self._run_cli([
                "check-decl-axiom-parity-v7", str(lean_p), "--axioms-stdout", str(ax_p), "--expected-count", "1"
            ])
            self.assertEqual(rc_allow, 0)
            rc_deny, out_deny = self._run_cli([
                "check-decl-axiom-parity-v7", str(lean_p), "--axioms-stdout", str(ax_p), "--expected-count", "1",
                "--no-classical", "--format", "sarif",
            ])
            self.assertEqual(rc_deny, 1)
            sarif_obj = json.loads(out_deny)
            self.assertGreaterEqual(len(sarif_obj["runs"][0]["results"]), 1)


if __name__ == "__main__":
    unittest.main()
