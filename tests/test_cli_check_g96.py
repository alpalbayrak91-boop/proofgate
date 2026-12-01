# SPDX-License-Identifier: MIT
"""Unit & subprocess CLI tests for `proofgate check-g96` (G96 v1.1.0 ProofVMM + Recursor + BW-Vendi + SARIF + RFC 6962)."""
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

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate.action_runner import run_from_env  # noqa: E402
from proofgate.cli import main, run_cli_self_test  # noqa: E402
from proofgate.g96_proofvmm_recursor_bwvendi_gate import (  # noqa: E402
    GATE_ID,
    GATE_VERSION,
    audit_g96_bundle,
    audit_g96_lean_source,
    build_g96_adversarial_demo_bundle,
    build_g96_selftest_bundle,
    find_forbidden_lean_tokens,
    strip_lean_comments_and_strings,
)
from proofgate.muhur_rfc6962 import canonical_json_bytes, verify_inclusion_proof  # noqa: E402


def _strict_rfc8259_loads(raw: str) -> object:
    def _reject_const(tok: str) -> object:
        raise ValueError(f"Non-RFC-8259 constant forbidden: {tok}")

    return json.loads(raw, parse_constant=_reject_const)


class TestCliCheckG96(unittest.TestCase):
    def test_01_cli_selftest_subprocess_sarif_and_rfc6962_inclusion_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "g96_selftest.sarif"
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
                    "check-g96",
                    "--self-test",
                    "--sarif-out",
                    str(sarif_p),
                ],
                cwd=str(REPO_ROOT),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = _strict_rfc8259_loads(proc.stdout)
            assert isinstance(out, dict)
            self.assertEqual(out["gate_id"], GATE_ID)
            self.assertEqual(out["version"], GATE_VERSION)
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertEqual(len(out["rfc6962_merkle_root"]), 64)

            self.assertTrue(sarif_p.is_file())
            sarif_bytes = sarif_p.read_bytes()
            self.assertEqual(sarif_bytes.count(36), 0)
            sarif = _strict_rfc8259_loads(sarif_bytes.decode("utf-8"))
            assert isinstance(sarif, dict)
            self.assertEqual(sarif["version"], "2.1.0")
            run0 = sarif["runs"][0]
            self.assertEqual(run0["columnKind"], "utf16CodeUnits")
            self.assertGreaterEqual(len(run0["tool"]["driver"]["rules"]), 15)
            self.assertEqual(run0["results"], [])

            receipt = run0["properties"]["rfc6962_receipt"]
            self.assertEqual(receipt["protocol"], "RFC-6962-SHA256")
            self.assertEqual(receipt["tree_size"], 4)
            for idx, rec in enumerate(receipt["leaf_records"]):
                inc = receipt["inclusion_proofs"][idx]
                self.assertTrue(
                    verify_inclusion_proof(
                        canonical_json_bytes(rec),
                        leaf_index=idx,
                        tree_size=4,
                        audit_path_hex=inc["audit_path"],
                        expected_root_hex=receipt["merkle_root"],
                    )
                )

    def test_02_cli_adversarial_demo_rejects_with_all_three_rings(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "adv.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-g96", "--adversarial-demo", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 1)
            out = _strict_rfc8259_loads(buf.getvalue())
            assert isinstance(out, dict)
            self.assertEqual(out["verdict"], "REJECT")
            self.assertIn("PG96-R1-FIXED-CONST-SPECIAL-CASE", out["violations"])
            self.assertIn("PG96-R2-TRANSPORT-ONLY", out["violations"])
            self.assertIn("PG96-R3-BW-VENDI-SHIFT", out["violations"])
            self.assertTrue(sarif_p.is_file())
            self.assertEqual(sarif_p.read_bytes().count(36), 0)

    def test_03_comment_and_string_stripped_forbidden_token_hardening(self) -> None:
        clean_with_comments = (
            "set_option autoImplicit false\n"
            "-- no sorry or admit or axiom here\n"
            "/- nested /- unsafe implemented_by -/ sorry -/\n"
            'def doc : String := "native_decide sorry"\n'
            "theorem ok_thm (n : Nat) : n = n := rfl\n"
        )
        self.assertEqual(find_forbidden_lean_tokens(clean_with_comments), [])
        self.assertNotIn("sorry", strip_lean_comments_and_strings(clean_with_comments))

        evasive_tab = "set_option autoImplicit false\naxiom\tbad_ax : False\n"
        self.assertEqual(find_forbidden_lean_tokens(evasive_tab), ["axiom"])

        evasive_newline = "set_option autoImplicit false\nunsafe\ndef evil : Nat := 0\n"
        self.assertEqual(find_forbidden_lean_tokens(evasive_newline), ["unsafe"])

    def test_04_live_lean_file_audit_accept_vs_transport_only_reject(self) -> None:
        clean_lean = (
            "set_option autoImplicit false\n"
            "inductive GeoCert where | mk (w : Nat) (h : w > 0) : GeoCert\n"
            "theorem eliminated_ok (c : GeoCert) : Exists (fun n => n > 0) :=\n"
            "  GeoCert.casesOn c (fun w hw => Exists.intro w hw)\n"
        )
        res_ok = audit_g96_lean_source(clean_lean, certificate_types=["GeoCert"])
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertTrue(res_ok["has_auto_implicit_false"])

        live_exp_path = REPO_ROOT / "formal/ProofGateG96LiveRecursorExperiment.lean"
        self.assertTrue(live_exp_path.is_file())
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = main([
                "check-g96",
                str(live_exp_path),
                "--cert-type",
                "GeoCert",
                "--trivial-pred",
                "anyGeometry",
            ])
        # Live experiment intentionally includes transport_only_claim + anyGeometry -> must REJECT
        self.assertEqual(rc, 1)
        out = _strict_rfc8259_loads(buf.getvalue())
        assert isinstance(out, dict)
        self.assertEqual(out["verdict"], "REJECT")
        self.assertIn("PG96-R2-TRIVIAL-TRUE-PREDICATE", out["violations"])

    def test_05_json_bundle_ast_snippets_and_strict_error_handling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            bundle_p = td_p / "clean_ast_bundle.json"
            bundle = build_g96_selftest_bundle()
            bundle.pop("bw_ref_operator")
            bundle.pop("bw_cur_operator")
            bundle["ast_snippets"] = [
                "def f(x):\n    return x + 1\n",
                "class C:\n    def m(self, a):\n        for i in range(a):\n            if i > 0:\n                yield i\n",
                "try:\n    xs = [k * 2 for k in range(5)]\nexcept ValueError:\n    xs = []\n",
                "import math\nwith open('x') as fh:\n    val = math.sqrt(len(fh.read()))\n",
            ]
            bundle_p.write_text(json.dumps(bundle), encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-g96", str(bundle_p), "--min-vendi", "2.0"])
            self.assertEqual(rc, 0)
            out = _strict_rfc8259_loads(buf.getvalue())
            assert isinstance(out, dict)
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertGreater(out["bw_vendi"]["vendi_cur"], 2.0)

            bad_json = td_p / "bad.json"
            bad_json.write_text('{"vmm_nodes": [], "x": NaN}', encoding="utf-8")
            buf_bad = io.StringIO()
            with redirect_stdout(buf_bad):
                rc_bad = main(["check-g96", str(bad_json)])
            self.assertEqual(rc_bad, 1)
            err_out = _strict_rfc8259_loads(buf_bad.getvalue())
            assert isinstance(err_out, dict)
            self.assertEqual(err_out["primary_code"], "REJECT_G96_INVALID_JSON")

    def test_06_formats_action_runner_and_global_cli_selftest(self) -> None:
        buf_s = io.StringIO()
        with redirect_stdout(buf_s):
            rc_s = main(["check-g96", "--self-test", "--format", "sarif"])
        self.assertEqual(rc_s, 0)
        sarif_obj = _strict_rfc8259_loads(buf_s.getvalue())
        assert isinstance(sarif_obj, dict)
        self.assertEqual(sarif_obj["version"], "2.1.0")

        buf_j = io.StringIO()
        with redirect_stdout(buf_j):
            rc_j = main(["check-g96", "--self-test", "--format", "junit"])
        self.assertEqual(rc_j, 0)
        self.assertIn("<testsuite", buf_j.getvalue())

        with tempfile.TemporaryDirectory() as td:
            so = pathlib.Path(td) / "act_g96.sarif"
            with patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "check-g96",
                    "INPUT_TARGET": "--self-test",
                    "INPUT_SARIF_OUT": str(so),
                    "INPUT_FORMAT": "json",
                },
                clear=False,
            ):
                buf_act = io.StringIO()
                with redirect_stdout(buf_act):
                    rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertTrue(so.is_file())
            self.assertEqual(so.read_bytes().count(36), 0)

        st = run_cli_self_test()
        self.assertTrue(st["checks"].get("g96_proofvmm_recursor_bwvendi_gate"))
        self.assertTrue(st["all_pass"])

    def test_07_zero_chr36_hygiene(self) -> None:
        for rel in (
            "proofgate/g96_proofvmm_recursor_bwvendi_gate.py",
            "formal/ProofGateG96LiveRecursorExperiment.lean",
            "tests/test_cli_check_g96.py",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"Found chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main()
