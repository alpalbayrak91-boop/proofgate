# SPDX-License-Identifier: MIT
"""Unit tests for `proofgate check-g72` CLI subcommand (G72 v2.1.0 SpecGuard + SARIF 2.1.0 + RFC 6962 receipt)."""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from proofgate.action_runner import run_from_env
from proofgate.cli import main
from proofgate.muhur_rfc6962 import (
    MerkleTree,
    canonical_json_bytes,
    verify_consistency_proof,
    verify_inclusion_proof,
)
from vitrin.proofgate_g72_specguard_exact_vas2_lev import (
    G72_VERSION,
    build_g72_sarif_and_rfc6962_receipt,
    check_all_spec_test_conflicts,
    check_spec_test_conflict,
    jcs_canonical_bytes,
    select_diverse_frontier,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _strict_rfc8259_loads(raw: str) -> object:
    def _reject_const(tok: str) -> object:
        raise ValueError(f"Non-RFC-8259 constant forbidden: {tok}")

    return json.loads(raw, parse_constant=_reject_const)


class TestCliCheckG72(unittest.TestCase):
    def test_01_cli_check_g72_clean_subprocess_sarif_and_rfc6962_inclusion_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            spec_p = td_path / "spec.txt"
            test_p = td_path / "test_sample.py"
            sarif_p = td_path / "out.sarif"
            spec_p.write_text("@ensures result >= 0\n", encoding="utf-8")
            test_p.write_text("assert clamp_pos(-5) == 0\nassert clamp_pos(3) == 3\n", encoding="utf-8")

            env = dict(os.environ)
            env["PYTHONPATH"] = str(REPO_ROOT) + (
                os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else ""
            )
            proc = subprocess.run(
                [
                    sys.executable,
                    "-W",
                    "error::DeprecationWarning",
                    "-m",
                    "proofgate",
                    "check-g72",
                    "--spec",
                    str(spec_p),
                    "--test",
                    str(test_p),
                    "--sarif-out",
                    str(sarif_p),
                ],
                cwd=str(REPO_ROOT),
                env=env,
                capture_output=True,
                text=True,
                check=False,
                timeout=30,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = _strict_rfc8259_loads(proc.stdout)
            assert isinstance(out, dict)
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertEqual(out["func_name"], "clamp_pos")
            self.assertFalse(out["is_conflicted"])
            self.assertEqual(len(out["rfc6962_merkle_root"]), 64)
            self.assertEqual(len(out["leaf_hashes"]), 4)

            self.assertTrue(sarif_p.is_file())
            sarif_bytes = sarif_p.read_bytes()
            self.assertEqual(sarif_bytes.count(36), 0)
            sarif = _strict_rfc8259_loads(sarif_bytes.decode("utf-8"))
            assert isinstance(sarif, dict)
            self.assertEqual(sarif["version"], "2.1.0")
            run0 = sarif["runs"][0]
            self.assertEqual(run0["columnKind"], "utf16CodeUnits")
            self.assertEqual(run0["tool"]["driver"]["version"], G72_VERSION)
            self.assertEqual(len(run0["tool"]["driver"]["rules"]), 4)
            self.assertEqual(run0["results"], [])

            receipt = run0["properties"]["rfc6962_receipt"]
            self.assertEqual(receipt["protocol"], "RFC-6962-SHA256")
            self.assertEqual(receipt["canonicalization"], "RFC-8785-JCS")
            self.assertEqual(receipt["merkle_root"], out["rfc6962_merkle_root"])
            self.assertEqual(receipt["leaf_hashes"], out["leaf_hashes"])
            self.assertEqual(receipt["tree_size"], 4)
            self.assertEqual(len(receipt["inclusion_proofs"]), 4)

            c_proof = receipt["consistency_proof_2_to_4"]
            self.assertTrue(
                verify_consistency_proof(
                    old_size=c_proof["old_size"],
                    new_size=c_proof["new_size"],
                    consistency_path_hex=c_proof["consistency_path"],
                    old_root_hex=c_proof["old_root"],
                    new_root_hex=c_proof["new_root"],
                )
            )

    def test_02_cli_check_g72_conflict_reject_jcs_parity_and_uri_sanitization(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            spec_p = td_path / "spec_conflict.txt"
            test_p = td_path / "test_conflict.py"
            sarif_p = td_path / "conflict.sarif"
            spec_p.write_text("@ensures result >= 10\n@ensures fee(2) == 20\n", encoding="utf-8")
            test_p.write_text("# header comment\nassert fee(1) == 5\n", encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main([
                    "check-g72",
                    "--spec",
                    str(spec_p),
                    "--test",
                    str(test_p),
                    "--sarif-out",
                    str(sarif_p),
                ])
            self.assertEqual(rc, 1)
            out = _strict_rfc8259_loads(buf.getvalue())
            assert isinstance(out, dict)
            self.assertEqual(out["verdict"], "REJECT")
            self.assertTrue(out["is_conflicted"])
            self.assertEqual(out["func_name"], "fee")
            self.assertIn("PG-G72-TEST_OUTSIDE_INTENT_RANGE", out["violations"])
            self.assertIsNone(out["conflicts"][0]["intent_high"])

            sarif = _strict_rfc8259_loads(sarif_p.read_text(encoding="utf-8"))
            assert isinstance(sarif, dict)
            res0 = sarif["runs"][0]["results"][0]
            self.assertEqual(res0["ruleId"], "PG-G72-TEST_OUTSIDE_INTENT_RANGE")
            self.assertEqual(res0["ruleIndex"], 3)
            loc0 = res0["locations"][0]["physicalLocation"]
            self.assertFalse(loc0["artifactLocation"]["uri"].startswith("/"))
            self.assertEqual(loc0["region"]["startLine"], 2)

            rep = check_spec_test_conflict(spec_p.read_text(encoding="utf-8"), test_p.read_text(encoding="utf-8"), "fee")
            fr = select_diverse_frontier([test_p.read_text(encoding="utf-8")], [1.0], target_k=1)
            bundle = build_g72_sarif_and_rfc6962_receipt(rep, fr, artifact_uri=str(test_p))
            leaf_records = [
                {"conflicts": rep.conflicts},
                {"selected": fr["selected_indices"]},
                {"vs2_after": fr["vs2_after"]},
                {"vas2": fr["vas2"]},
            ]
            mt = MerkleTree.from_json_records(leaf_records)
            self.assertEqual(mt.root_hex, bundle["rfc6962_merkle_root"])
            for idx, rec in enumerate(leaf_records):
                pb = canonical_json_bytes(rec)
                self.assertEqual(pb, jcs_canonical_bytes(rec))
                inc = bundle["rfc6962_receipt"]["inclusion_proofs"][idx]
                self.assertTrue(
                    verify_inclusion_proof(
                        pb,
                        leaf_index=idx,
                        tree_size=4,
                        audit_path_hex=inc["audit_path"],
                        expected_root_hex=bundle["rfc6962_merkle_root"],
                    )
                )

    def test_03_cli_check_g72_self_test_formats_and_error_handling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            sarif_p = td_path / "selftest.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-g72", "--self-test", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 0)
            out = _strict_rfc8259_loads(buf.getvalue())
            assert isinstance(out, dict)
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertEqual(len(out["rfc6962_merkle_root"]), 64)
            self.assertTrue(sarif_p.is_file())

            buf_sarif = io.StringIO()
            with redirect_stdout(buf_sarif):
                rc_s = main(["check-g72", "--self-test", "--format", "sarif"])
            self.assertEqual(rc_s, 0)
            sarif_stdout = _strict_rfc8259_loads(buf_sarif.getvalue())
            assert isinstance(sarif_stdout, dict)
            self.assertEqual(sarif_stdout["version"], "2.1.0")

            buf_junit = io.StringIO()
            with redirect_stdout(buf_junit):
                rc_j = main(["check-g72", "--self-test", "--format", "junit"])
            self.assertEqual(rc_j, 0)
            self.assertIn("<testsuite", buf_junit.getvalue())

            buf_err = io.StringIO()
            with redirect_stdout(buf_err):
                rc_err = main(["check-g72"])
            self.assertEqual(rc_err, 1)
            err_out = _strict_rfc8259_loads(buf_err.getvalue())
            assert isinstance(err_out, dict)
            self.assertEqual(err_out["primary_code"], "REJECT_G72_MISSING_INPUT")

            bad_py = td_path / "broken.py"
            spec_ok = td_path / "spec.txt"
            bad_py.write_text("def broken(:\n", encoding="utf-8")
            spec_ok.write_text("@ensures result >= 0\n", encoding="utf-8")
            buf_syn = io.StringIO()
            with redirect_stdout(buf_syn):
                rc_syn = main(["check-g72", "--spec", str(spec_ok), "--test", str(bad_py)])
            self.assertEqual(rc_syn, 1)
            syn_out = _strict_rfc8259_loads(buf_syn.getvalue())
            assert isinstance(syn_out, dict)
            self.assertEqual(syn_out["primary_code"], "REJECT_G72_TEST_SYNTAX_ERROR")

    def test_04_ce1_strict_and_fractional_lean4_certificate_soundness(self) -> None:
        r_gt = check_spec_test_conflict("@ensures result > 10", "assert fee(1) == 10", "fee")
        self.assertTrue(r_gt.is_conflicted)
        self.assertIn("10 < y ∧ y = 10", r_gt.lean4_certificate_skeleton)
        self.assertNotIn("y >= 10 ∧ y = 10", r_gt.lean4_certificate_skeleton)

        r_lt = check_spec_test_conflict("@ensures result < 10", "assert fee(1) == 10", "fee")
        self.assertTrue(r_lt.is_conflicted)
        self.assertIn("y < 10 ∧ y = 10", r_lt.lean4_certificate_skeleton)

        r_frac = check_spec_test_conflict("@ensures result >= 10.5", "assert fee(1) == 10.2", "fee")
        self.assertTrue(r_frac.is_conflicted)
        self.assertIn("105 <= yScaled ∧ yScaled = 102", r_frac.lean4_certificate_skeleton)

        r_rng = check_spec_test_conflict("@ensures result >= 10", "assert fee(1) <= 5", "fee")
        self.assertTrue(r_rng.is_conflicted)
        self.assertIn("10 <= y ∧ y <= 5", r_rng.lean4_certificate_skeleton)

        r_pt = check_spec_test_conflict("@ensures fee(2) == 20", "assert fee(2) == 12", "fee")
        self.assertTrue(r_pt.is_conflicted)
        self.assertIn("y = 20 ∧ y = 12", r_pt.lean4_certificate_skeleton)

    def test_05_ce3_raises_and_dead_branch_false_positive_suppression(self) -> None:
        test_src = (
            "import pytest\n"
            "def test_invalid_inputs(self):\n"
            "    with pytest.raises(ValueError):\n"
            "        assert fee(-1) == 5\n"
            "    with self.assertRaises(ValueError):\n"
            "        self.assertEqual(fee(-2), 0)\n"
            "    if False:\n"
            "        assert fee(0) == 1\n"
            "    while 0:\n"
            "        assert fee(0) == 2\n"
            "    assert fee(3) == 15\n"
        )
        rep = check_spec_test_conflict("@ensures result >= 10", test_src, "fee")
        self.assertFalse(rep.is_conflicted, f"Unexpected conflicts: {rep.conflicts}")

    def test_06_ce4_qualified_keyword_chained_negated_and_unittest_relational(self) -> None:
        r_kw = check_spec_test_conflict("@ensures fee(km=1) == 20", "assert pricing.fee(km=1) == 5", "fee")
        self.assertTrue(r_kw.is_conflicted)
        self.assertEqual(r_kw.conflicts[0]["kind"], "POINT_VALUE_CONFLICT")

        r_chain = check_spec_test_conflict("@ensures result >= 10", "assert 0 <= pricing.fee(km=1) <= 5", "fee")
        self.assertTrue(r_chain.is_conflicted)
        self.assertEqual(r_chain.conflicts[0]["kind"], "TEST_OUTSIDE_INTENT_RANGE")

        r_and = check_spec_test_conflict("@ensures result >= 10", "assert fee(1) >= 0 and fee(1) <= 5", "fee")
        self.assertTrue(r_and.is_conflicted)

        r_neg = check_spec_test_conflict("@ensures result >= 10", "assert not (fee(1) >= 10)", "fee")
        self.assertTrue(r_neg.is_conflicted)

        r_ut = check_spec_test_conflict("@ensures result >= 10", "self.assertLess(fee(1), 5)", "fee")
        self.assertTrue(r_ut.is_conflicted)

    def test_07_multi_function_inference_and_action_runner_dispatch(self) -> None:
        spec_multi = "@ensures alpha(1) == 10\n@ensures beta(2) >= 50\n"
        test_multi = "assert alpha(1) == 10\nassert beta(2) == 20\n"
        primary_fn, rep = check_all_spec_test_conflicts(spec_multi, test_multi, func_name=None)
        self.assertEqual(primary_fn, "alpha")
        self.assertTrue(rep.is_conflicted)
        self.assertEqual(rep.conflicts[0]["func"], "beta")

        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            sp = td_p / "spec.txt"
            tp = td_p / "test_b.py"
            so = td_p / "act.sarif"
            sp.write_text(spec_multi, encoding="utf-8")
            tp.write_text(test_multi, encoding="utf-8")
            with patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "check-g72",
                    "INPUT_BASE_PATH": str(sp),
                    "INPUT_TARGET": str(tp),
                    "INPUT_SARIF_OUT": str(so),
                    "INPUT_FORMAT": "json",
                },
                clear=False,
            ):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = run_from_env()
            self.assertEqual(rc, 1)
            self.assertTrue(so.is_file())


if __name__ == "__main__":
    unittest.main()
