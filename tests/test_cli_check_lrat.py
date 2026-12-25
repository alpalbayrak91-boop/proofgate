# SPDX-License-Identifier: MIT
"""End-to-end CLI, SARIF v2.1.0, and fail-closed security tests for `proofgate check-lrat`."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from proofgate import cli as pg_cli
from proofgate import lrat_checker as lc

REPO_ROOT = Path(__file__).resolve().parents[1]
EX_DIR = REPO_ROOT / "examples" / "builtin_lrat_quickstart"
EX_CNF = EX_DIR / "c4_missing_orbit.cnf"
EX_LRAT = EX_DIR / "c4_missing_orbit.lrat"
EX_RECEIPT = EX_DIR / "c4_orbit_builtin_lrat_receipt.json"
EX_ADAPTER = EX_DIR / "c4_orbit_adapter.py"
EX_UPSTREAM = EX_DIR / "c4_upstream_anchor.json"


def _run_cli(argv: list[str]) -> tuple[int, str]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = pg_cli.main(argv)
    return rc, buf.getvalue()


class TestCliCheckLrat(unittest.TestCase):
    def test_01_self_test_via_cli_and_module_entrypoint_under_dash_O(self) -> None:
        rc, out = _run_cli(["check-lrat", "--self-test"])
        self.assertEqual(rc, 0, out)
        self.assertNotIn(chr(36), out)
        obj = json.loads(out)
        self.assertEqual(obj["verdict"], "ACCEPT")
        self.assertTrue(obj["all_pass"])
        self.assertFalse(obj["qed_accept_allowed"])

        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-W", "error", "-m", "proofgate.lrat_checker", "--self-test"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        self.assertTrue(json.loads(proc.stdout)["all_pass"])

    def test_02_bundled_quickstart_cnf_and_lrat_verify_with_pins_and_formats(self) -> None:
        cnf_sha = hashlib.sha256(EX_CNF.read_bytes()).hexdigest()
        lrat_sha = hashlib.sha256(EX_LRAT.read_bytes()).hexdigest()

        rc, out = _run_cli([
            "check-lrat",
            "--cnf", str(EX_CNF),
            "--proof", str(EX_LRAT),
            "--require-pure-rup",
            "--expected-add-steps", "9",
            "--cnf-sha256", cnf_sha,
            "--proof-sha256", lrat_sha,
        ])
        self.assertEqual(rc, 0, out)
        obj = json.loads(out)
        self.assertEqual(obj["verdict"], "VERIFIED")
        self.assertTrue(obj["verified"])
        self.assertTrue(obj["pure_rup_verified"])
        self.assertFalse(obj["extension_vars_used"])
        self.assertEqual(obj["add_steps"], 9)
        self.assertEqual(obj["delete_steps"], 1)
        self.assertEqual(obj["rat_steps"], 0)
        self.assertEqual(obj["cnf_sha256"], cnf_sha)
        self.assertEqual(obj["proof_sha256"], lrat_sha)
        self.assertFalse(obj["qed_accept_allowed"])

        rc_txt, out_txt = _run_cli([
            "check-lrat",
            "--cnf", str(EX_CNF),
            "--proof", str(EX_LRAT),
            "--format", "text",
        ])
        self.assertEqual(rc_txt, 0, out_txt)
        self.assertIn("verdict: VERIFIED", out_txt)
        self.assertNotIn(chr(36), out_txt)

    def test_03_bundled_quickstart_orbit_receipt_reaches_upstream_and_policy_verified_zero_binaries(self) -> None:
        rc_sch, out_sch = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(EX_RECEIPT)])
        self.assertEqual(rc_sch, 0, out_sch)
        self.assertTrue(json.loads(out_sch)["schema_valid"])

        rc, out = _run_cli([
            "check-orbit",
            "--verify",
            "--receipt", str(EX_RECEIPT),
            "--adapter", str(EX_ADAPTER),
            "--cnf", str(EX_CNF),
            "--proof", str(EX_LRAT),
            "--require-pure-rup",
            "--expected-add-steps", "9",
            "--upstream-artifact", str(EX_UPSTREAM),
        ])
        self.assertEqual(rc, 0, out)
        res = json.loads(out)
        self.assertEqual(res["outcome"], "VERIFIED")
        self.assertEqual(res["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")
        self.assertTrue(res["cert_meta"]["builtin_lrat"])
        self.assertTrue(res["cert_meta"]["pure_rup_verified"])
        self.assertEqual(res["cert_meta"]["lrat_add_steps"], 9)
        self.assertFalse(res["qed_accept_allowed"])

    def test_04_sarif_output_and_symlink_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sarif_ok = root / "ok.sarif"
            rc_ok, out_ok = _run_cli([
                "check-lrat",
                "--cnf", str(EX_CNF),
                "--proof", str(EX_LRAT),
                "--format", "sarif",
                "--sarif-out", str(sarif_ok),
            ])
            self.assertEqual(rc_ok, 0, out_ok)
            self.assertNotIn(chr(36), out_ok)
            doc_ok = json.loads(sarif_ok.read_text(encoding="utf-8"))
            self.assertEqual(doc_ok["version"], "2.1.0")
            self.assertEqual(doc_ok["runs"][0]["results"], [])

            bad_lrat = root / "bad.lrat"
            bad_lrat.write_text("15 -1 -2 0 1 2 9 0\n", encoding="utf-8")
            sarif_bad = root / "bad.sarif"
            rc_bad, out_bad = _run_cli([
                "check-lrat",
                "--cnf", str(EX_CNF),
                "--proof", str(bad_lrat),
                "--format", "sarif",
                "--sarif-out", str(sarif_bad),
            ])
            self.assertEqual(rc_bad, 2, out_bad)
            doc_bad = json.loads(out_bad)
            self.assertEqual(doc_bad["runs"][0]["results"][0]["ruleId"], "PG-LRAT-001")
            self.assertIn("LRAT_NO_EMPTY_CLAUSE_DERIVED", doc_bad["runs"][0]["results"][0]["message"]["text"])

            real_target = root / "real.txt"
            real_target.write_text("keep", encoding="utf-8")
            sym_out = root / "sym.sarif"
            sym_out.symlink_to(real_target)
            rc_sym, out_sym = _run_cli([
                "check-lrat",
                "--cnf", str(EX_CNF),
                "--proof", str(EX_LRAT),
                "--sarif-out", str(sym_out),
            ])
            self.assertEqual(rc_sym, 2, out_sym)
            self.assertEqual(real_target.read_text(encoding="utf-8"), "keep")

    def test_05_extension_var_tautology_pure_rup_equivalence_and_early_policy_guard(self) -> None:
        cnf = "p cnf 1 2\n1 0\n-1 0\n"
        lrat_ext = "3 50 -50 0 0\n4 0 1 2 0\n"
        r_default = lc.verify_lrat_text(cnf, lrat_ext, require_pure_rup=False)
        r_strict = lc.verify_lrat_text(cnf, lrat_ext, require_pure_rup=True)
        self.assertTrue(r_default["verified"])
        self.assertTrue(r_default["extension_vars_used"])
        self.assertFalse(r_default["pure_rup_verified"])
        self.assertFalse(r_strict["verified"])
        self.assertIn("LRAT_LITERAL_OUT_OF_RANGE", r_strict["reason"])

        r_bad_policy = lc.verify_lrat_text("not even dimacs", "broken", expected_add_steps=0)
        self.assertFalse(r_bad_policy["verified"])
        self.assertEqual(r_bad_policy["reason"], "INVALID_EXPECTED_ADD_STEPS_POLICY:0")

    def test_06_fail_closed_cli_argument_and_filesystem_guards(self) -> None:
        self.assertEqual(_run_cli(["check-lrat"])[0], 2)
        self.assertEqual(_run_cli(["check-lrat", "--cnf", str(EX_CNF)])[0], 2)
        self.assertEqual(_run_cli(["check-lrat", "--self-test", "--cnf", str(EX_CNF)])[0], 2)
        self.assertEqual(_run_cli(["check-lrat", "--self-test", "--require-pure-rup"])[0], 2)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # Symlink CNF rejected
            sym_cnf = root / "sym.cnf"
            sym_cnf.symlink_to(EX_CNF)
            rc_sym, out_sym = _run_cli(["check-lrat", "--cnf", str(sym_cnf), "--proof", str(EX_LRAT)])
            self.assertEqual(rc_sym, 2)
            self.assertIn("CNF_OPEN_FAILED", json.loads(out_sym)["reason"])

            # Directory rejected
            rc_dir, out_dir = _run_cli(["check-lrat", "--cnf", str(root), "--proof", str(EX_LRAT)])
            self.assertEqual(rc_dir, 2)
            self.assertIn("CNF_NOT_REGULAR_FILE", json.loads(out_dir)["reason"])

            # UTF-8 BOM rejected
            bom_proof = root / "bom.lrat"
            bom_proof.write_bytes(bytes([0xEF, 0xBB, 0xBF]) + EX_LRAT.read_bytes())
            rc_bom, out_bom = _run_cli(["check-lrat", "--cnf", str(EX_CNF), "--proof", str(bom_proof)])
            self.assertEqual(rc_bom, 2)
            self.assertEqual(json.loads(out_bom)["reason"], "PROOF_UTF8_BOM_FORBIDDEN")

            # Invalid UTF-8 rejected
            bin_proof = root / "bin.lrat"
            bin_proof.write_bytes(b"\xff\xfeinvalid")
            rc_bin, out_bin = _run_cli(["check-lrat", "--cnf", str(EX_CNF), "--proof", str(bin_proof)])
            self.assertEqual(rc_bin, 2)
            self.assertIn("PROOF_INVALID_UTF8", json.loads(out_bin)["reason"])

            # Max-bytes cap enforced
            rc_cap, out_cap = _run_cli([
                "check-lrat", "--cnf", str(EX_CNF), "--proof", str(EX_LRAT), "--max-bytes", "16",
            ])
            self.assertEqual(rc_cap, 2)
            self.assertIn("CNF_TOO_LARGE", json.loads(out_cap)["reason"])

            # Invalid & mismatched SHA-256 pins rejected
            rc_bad_pin, out_bad_pin = _run_cli([
                "check-lrat", "--cnf", str(EX_CNF), "--proof", str(EX_LRAT), "--cnf-sha256", "ABCD",
            ])
            self.assertEqual(rc_bad_pin, 2)
            self.assertEqual(json.loads(out_bad_pin)["reason"], "INVALID_CNF_SHA256_PIN_FORMAT")

            rc_mis_pin, out_mis_pin = _run_cli([
                "check-lrat", "--cnf", str(EX_CNF), "--proof", str(EX_LRAT), "--proof-sha256", "0" * 64,
            ])
            self.assertEqual(rc_mis_pin, 2)
            self.assertIn("PROOF_SHA256_PIN_MISMATCH", json.loads(out_mis_pin)["reason"])

            # FIFO rejected when supported by OS
            if hasattr(os, "mkfifo"):
                fifo_p = root / "pipe.lrat"
                os.mkfifo(fifo_p)
                rc_fifo, out_fifo = _run_cli(["check-lrat", "--cnf", str(EX_CNF), "--proof", str(fifo_p)])
                self.assertEqual(rc_fifo, 2)
                self.assertIn("PROOF_NOT_REGULAR_FILE", json.loads(out_fifo)["reason"])

    def test_07_differential_mutation_regressions_undefined_delete_and_strict_boundaries(self) -> None:
        base_cnf = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"
        # B12a: Out-of-bounds undefined deletion CID (crashes C lrat-check with SIGSEGV) must reject fail-closed
        r_b12a = lc.verify_lrat_text(base_cnf, "5 1 0 1 2 0\n5 d 999999 0\n6 -1 0 3 4 0\n7 0 5 6 0\n")
        self.assertFalse(r_b12a["verified"])
        self.assertEqual(r_b12a["reason"], "LRAT_DELETE_UNDEFINED_CLAUSE_ID:line=2,cid=999999")

        # B12b: Unallocated gap CID < max_id must also reject fail-closed
        r_b12b = lc.verify_lrat_text(base_cnf, "100 1 0 1 2 0\n100 d 50 0\n101 -1 0 3 4 0\n102 0 100 101 0\n")
        self.assertFalse(r_b12b["verified"])
        self.assertEqual(r_b12b["reason"], "LRAT_DELETE_UNDEFINED_CLAUSE_ID:line=2,cid=50")

        # B13: Idempotent re-deletion of an already-defined CID (emitted by drat-trim -L) remains valid
        r_b13 = lc.verify_lrat_text(base_cnf, "5 1 0 1 2 0\n5 d 1 1 0\n5 d 1 0\n6 -1 0 3 4 0\n7 0 5 6 0\n")
        self.assertTrue(r_b13["verified"])

        # A15: Trailing malformed line after derived empty clause must reject
        r_a15 = lc.verify_lrat_text(base_cnf, "5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\ntrailing_garbage\n")
        self.assertFalse(r_a15["verified"])
        self.assertIn("LRAT_MISSING_ZERO_TERMINATOR", r_a15["reason"])

        # C02: Contradictory fresh BVA units (5) then (-5) on SAT CNF must reject
        r_c02 = lc.verify_lrat_text("p cnf 1 1\n1 0\n", "2 5 0 0\n3 -5 0 0\n4 0 2 3 0\n")
        self.assertFalse(r_c02["verified"])
        self.assertEqual(r_c02["reason"], "LRAT_RUP_NO_CONFLICT:step=3")

        # C18: RAT step with conflicting rup_prefix that omits an active -pivot resolvent must reject
        rat_cnf6 = "p cnf 3 6\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n1 -3 0\n2 -3 0\n"
        r_c18 = lc.verify_lrat_text(rat_cnf6, "7 1 3 0 1 2 -5 0\n8 1 0 1 2 0\n9 -1 0 3 4 0\n10 0 8 9 0\n")
        self.assertFalse(r_c18["verified"])
        self.assertIn("LRAT_RAT_MISSING_RESOLVENT", r_c18["reason"])

        # D01 & D05: Empty clause in CNF with empty LRAT, and SAT p cnf 0 0 with fake empty step must reject
        self.assertEqual(lc.verify_lrat_text("p cnf 1 1\n0\n", "")["reason"], "LRAT_NO_EMPTY_CLAUSE_DERIVED")
        self.assertIn("LRAT_RUP_NO_CONFLICT", lc.verify_lrat_text("p cnf 0 0\n", "1 0 0\n")["reason"])

        # E11..E14: Control-character comment smuggling must reject
        for ctrl in (chr(0), chr(11), chr(12), chr(0x2028)):
            r_ctrl = lc.verify_lrat_text(base_cnf, f"c ctrl{ctrl}5 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n")
            self.assertFalse(r_ctrl["verified"])
            self.assertIn("LRAT_FORBIDDEN_CONTROL_CHAR", r_ctrl["reason"])


if __name__ == "__main__":
    unittest.main()
