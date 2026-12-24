# SPDX-License-Identifier: MIT
"""End-to-end CLI and fail-closed security tests for `proofgate check-orbit`."""

from __future__ import annotations

import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from proofgate import cli as pg_cli
from proofgate import orbit_exhaustion_gate as gate

REPO_ROOT = Path(__file__).resolve().parent.parent
EX_DIR = REPO_ROOT / "examples" / "orbit_exhaustion_e643"
RECEIPT_PATH = EX_DIR / "e643_c0_a00_ref05_receipt.json"
PR86_PARTIAL_PATH = EX_DIR / "pr86_s11_ext_ge11_partial_lrat_receipt.json"
ADAPTER_PATH = EX_DIR / "e643_c0_a00_adapter.py"


def _run_cli(argv: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = pg_cli.main(argv)
    return rc, json.loads(buf.getvalue())


class TestCliCheckOrbit(unittest.TestCase):
    def test_self_test_mode_passes_and_preserves_trust_boundary(self) -> None:
        rc, out = _run_cli(["check-orbit", "--self-test"])
        self.assertEqual(rc, 0)
        self.assertTrue(out["all_pass"])
        self.assertIs(out["qed_accept_allowed"], False)
        self.assertEqual(len(out["checks"]), 3)
        self.assertTrue(all(c["passed"] for c in out["checks"]))

    def test_validate_schema_on_bundled_examples(self) -> None:
        rc1, out1 = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(RECEIPT_PATH)])
        self.assertEqual(rc1, 0)
        self.assertTrue(out1["schema_valid"])
        self.assertEqual(out1["errors"], [])
        self.assertIs(out1["qed_accept_allowed"], False)

        rc2, out2 = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(PR86_PARTIAL_PATH)])
        self.assertEqual(rc2, 0)
        self.assertTrue(out2["schema_valid"])

    def test_verify_with_adapter_and_bounded_replay(self) -> None:
        rc, out = _run_cli([
            "check-orbit",
            "--verify",
            "--receipt",
            str(RECEIPT_PATH),
            "--adapter",
            str(ADAPTER_PATH),
            "--replay-from-adapter",
        ])
        self.assertEqual(rc, 0)
        self.assertEqual(out["outcome"], "VERIFIED")
        self.assertIs(out["qed_accept_allowed"], False)
        self.assertEqual(out["completeness_proof"], "independent_bounded_replay")

    def test_mode_and_required_argument_guards_fail_closed(self) -> None:
        rc_none, out_none = _run_cli(["check-orbit"])
        self.assertEqual(rc_none, 2)
        self.assertIn("error", out_none)

        rc_both, out_both = _run_cli(["check-orbit", "--self-test", "--validate-schema"])
        self.assertEqual(rc_both, 2)
        self.assertIn("error", out_both)

        rc_no_rcpt, out_no_rcpt = _run_cli(["check-orbit", "--validate-schema"])
        self.assertEqual(rc_no_rcpt, 2)
        self.assertIn("error", out_no_rcpt)

        rc_no_adp, out_no_adp = _run_cli(["check-orbit", "--verify", "--receipt", str(RECEIPT_PATH)])
        self.assertEqual(rc_no_adp, 2)
        self.assertIn("error", out_no_adp)

    def test_fail_closed_receipt_loader_rejects_symlink_bom_dup_nan_binary_dir_and_oversize(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            td = Path(tmpdir)

            # 1. Symlink rejected (O_NOFOLLOW)
            target = td / "real.json"
            target.write_text(RECEIPT_PATH.read_text(encoding="utf-8"), encoding="utf-8")
            link = td / "link.json"
            os.symlink(target, link)
            rc_sym, out_sym = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(link)])
            self.assertEqual(rc_sym, 2)
            self.assertIn("RECEIPT_OPEN_FAILED", out_sym["error"])

            # 2. UTF-8 BOM rejected
            bom = td / "bom.json"
            bom.write_bytes(bytes([0xEF, 0xBB, 0xBF]) + b"{}")
            rc_bom, out_bom = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(bom)])
            self.assertEqual(rc_bom, 2)
            self.assertIn("RECEIPT_UTF8_BOM_FORBIDDEN", out_bom["error"])

            # 3. Duplicate JSON keys rejected
            dup = td / "dup.json"
            dup.write_text('{"status": "NO_COUNTEREXAMPLE", "status": "INCOMPLETE"}', encoding='utf-8')
            rc_dup, out_dup = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(dup)])
            self.assertEqual(rc_dup, 2)
            self.assertIn("DUPLICATE_JSON_KEY", out_dup["error"])

            # 4. Non-finite NaN constant rejected
            nan_f = td / "nan.json"
            nan_f.write_text('{"x": NaN}', encoding='utf-8')
            rc_nan, out_nan = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(nan_f)])
            self.assertEqual(rc_nan, 2)
            self.assertIn("NONFINITE_JSON_CONSTANT", out_nan["error"])

            # 5. Raw binary file rejected cleanly (zero UnicodeDecodeError traceback)
            bin_f = td / "raw.bin"
            bin_f.write_bytes(bytes([0xFF, 0xFE, 0x00, 0x81]))
            rc_bin, out_bin = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(bin_f)])
            self.assertEqual(rc_bin, 2)
            self.assertIn("RECEIPT_INVALID_UTF8", out_bin["error"])

            # 6. Directory path rejected cleanly
            rc_dir, out_dir = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(td)])
            self.assertEqual(rc_dir, 2)
            self.assertIn("RECEIPT_NOT_REGULAR_FILE", out_dir["error"])

            # 7. Missing file rejected cleanly
            rc_miss, out_miss = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(td / "missing.json")])
            self.assertEqual(rc_miss, 2)
            self.assertIn("RECEIPT_OPEN_FAILED", out_miss["error"])

            # 8. Oversize file rejected by load_orbit_receipt_json
            big_f = td / "big.json"
            big_f.write_text('{"a":"' + ('x' * 256) + '"}', encoding='utf-8')
            with self.assertRaises(ValueError) as ctx:
                gate.load_orbit_receipt_json(big_f, max_bytes=64)
            self.assertIn("RECEIPT_TOO_LARGE", str(ctx.exception))

    def test_subprocess_cli_and_standalone_module_self_test(self) -> None:
        p1 = subprocess.run(
            [sys.executable, "-O", "-B", "-m", "proofgate.cli", "check-orbit", "--self-test"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(p1.returncode, 0, msg=p1.stderr)
        self.assertTrue(json.loads(p1.stdout)["all_pass"])

        p2 = subprocess.run(
            [sys.executable, "-O", "-B", "-m", "proofgate.orbit_exhaustion_gate", "self-test"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(p2.returncode, 0, msg=p2.stderr)
        self.assertTrue(json.loads(p2.stdout)["all_pass"])


    def test_fail_closed_fifo_and_deep_json_recursion_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            td = Path(tmpdir)
            deep = td / "deep.json"
            deep.write_text('{"a":' * 2500 + '1' + '}' * 2500, encoding='utf-8')
            rc_deep, out_deep = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(deep)])
            self.assertEqual(rc_deep, 2)
            self.assertIn("RECEIPT_JSON_DEPTH_EXCEEDED", out_deep["error"])
            self.assertIs(out_deep["qed_accept_allowed"], False)

            if hasattr(os, "mkfifo"):
                fifo = td / "pipe.json"
                os.mkfifo(fifo)
                rc_fifo, out_fifo = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(fifo)])
                self.assertEqual(rc_fifo, 2)
                self.assertIn("RECEIPT_NOT_REGULAR_FILE", out_fifo["error"])
                self.assertIs(out_fifo["qed_accept_allowed"], False)

    def test_fail_closed_broken_adapters_never_leak_tracebacks(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            td = Path(tmpdir)
            nl = chr(10)
            cases = [
                ("bad_syntax.py", "def broken(:" + nl + "    pass" + nl, "SyntaxError"),
                ("bad_import.py", "import nonexistent_pkg_xyz_99999" + nl, "ModuleNotFoundError"),
                ("missing_entry.py", "X = 1" + nl, "AttributeError"),
                ("boom.py", "def build_domain_adapter():" + nl + "    return 1 // 0" + nl, "ZeroDivisionError"),
            ]
            for fname, src, expected_err in cases:
                adp = td / fname
                adp.write_text(src, encoding="utf-8")
                rc, out = _run_cli([
                    "check-orbit",
                    "--verify",
                    "--receipt",
                    str(RECEIPT_PATH),
                    "--adapter",
                    str(adp),
                ])
                self.assertEqual(rc, 2, msg=fname)
                self.assertIn(expected_err, out["error"], msg=fname)
                self.assertIs(out["qed_accept_allowed"], False, msg=fname)


if __name__ == "__main__":
    unittest.main()
