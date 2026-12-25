# SPDX-License-Identifier: MIT
"""End-to-end signed kernel-receipt adapter and fail-closed verification tests."""
from __future__ import annotations

import base64
import contextlib
import io
import json
import os
import pathlib
import stat
import sys
import tempfile
import unittest

from proofgate.cli import main as cli_main
from proofgate.signed_receipt import (
    build_lean_trust0_receipt,
    check_openssl_ed25519_available,
    generate_ed25519_keypair,
    sign_receipt_file,
    write_lean_trust0_receipt,
)


_STANDALONE_LEAN = """set_option autoImplicit false

theorem sample_receipt_ok (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

#print axioms sample_receipt_ok
"""

_OTHER_LEAN = """set_option autoImplicit false

theorem sample_other_ok (n : Nat) : 0 + n = n := by
  exact Nat.zero_add n

#print axioms sample_other_ok
"""


def _make_fake_lean_bin(directory: pathlib.Path, theorem_name: str) -> pathlib.Path:
    script = directory / "fake_lean.py"
    script.write_text(
        f"#!{sys.executable}\n"
        "import sys\n"
        "assert '--trust=0' in sys.argv, 'missing --trust=0'\n"
        f"print(\"'" + theorem_name + "' depends on axioms: [propext, Classical.choice, Quot.sound]\")\n",
        encoding="utf-8",
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    return script


def _run_cli(*argv: str) -> tuple[int, dict]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cli_main(list(argv))
    return rc, json.loads(buf.getvalue())


class TestLeanSignedKernelReceipt(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        ok, reason = check_openssl_ed25519_available()
        if not ok:
            raise unittest.SkipTest(f"OpenSSL Ed25519 unavailable: {reason}")

    def test_build_receipt_requires_trust0_flag(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = pathlib.Path(td) / "Demo.lean"
            lp.write_text(_STANDALONE_LEAN, encoding="utf-8")
            with self.assertRaises(ValueError):
                build_lean_trust0_receipt(
                    lp,
                    exit_code=0,
                    lean_cmd=["lean", "-DwarningAsError=true", str(lp)],
                )

    def test_build_receipt_nonzero_exit_emits_reject(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = pathlib.Path(td) / "Demo.lean"
            lp.write_text(_STANDALONE_LEAN, encoding="utf-8")
            rcpt = build_lean_trust0_receipt(
                lp,
                exit_code=1,
                timed_out=False,
                lean_cmd=["lean", "--trust=0", "-DwarningAsError=true", str(lp)],
                stderr_text="error: unused simp arg",
            )
            self.assertEqual(rcpt["verdict"], "REJECT")
            self.assertEqual(rcpt["exit_code"], 1)
            self.assertEqual(rcpt["canon_version"], 2)

    def test_cli_receipt_out_requires_compile(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lp = pathlib.Path(td) / "Demo.lean"
            lp.write_text(_STANDALONE_LEAN, encoding="utf-8")
            out_rcpt = pathlib.Path(td) / "rcpt.json"
            rc, payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt-out",
                str(out_rcpt),
                "--format",
                "json",
            )
            self.assertEqual(rc, 1)
            self.assertEqual(payload["primary_code"], "REJECT_RECEIPT_REQUIRES_COMPILE")
            self.assertFalse(out_rcpt.exists())

    def test_end_to_end_signed_receipt_and_fail_closed_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            lp = root / "Demo.lean"
            other_lp = root / "Other.lean"
            lp.write_text(_STANDALONE_LEAN, encoding="utf-8")
            other_lp.write_text(_OTHER_LEAN, encoding="utf-8")
            fake_lean = _make_fake_lean_bin(root, "sample_receipt_ok")

            priv = root / "priv.pem"
            pub = root / "pub.pem"
            generate_ed25519_keypair(priv, pub)

            # 1. Emit receipt via check-lean --compile --receipt-out
            unsigned_rcpt = root / "demo.unsigned.json"
            signed_rcpt = root / "demo.signed.json"
            rc_comp, comp_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--compile",
                "--lean-bin",
                str(fake_lean),
                "--receipt-out",
                str(unsigned_rcpt),
                "--format",
                "json",
            )
            self.assertEqual(rc_comp, 0, msg=str(comp_payload))
            self.assertTrue(unsigned_rcpt.is_file())
            self.assertEqual(comp_payload["verdict"], "ACCEPT")

            # Sign with existing PR #148 sign-receipt CLI
            rc_sign, sign_payload = _run_cli(
                "sign-receipt",
                str(unsigned_rcpt),
                "--privkey",
                str(priv),
                "--out",
                str(signed_rcpt),
            )
            self.assertEqual(rc_sign, 0, msg=str(sign_payload))
            self.assertTrue(signed_rcpt.is_file())

            # 2. Valid signed receipt -> RC=0, SIGNED_KERNEL_VERIFIED, kernel_checked=True
            rc_ok, ok_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt",
                str(signed_rcpt),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_ok, 0, msg=str(ok_payload))
            self.assertEqual(ok_payload["verdict"], "ACCEPT")
            self.assertEqual(ok_payload["primary_code"], "QED_ACCEPT")
            self.assertTrue(ok_payload["kernel_checked"])
            self.assertEqual(ok_payload["evidence_level"], "SIGNED_KERNEL_VERIFIED")

            # 3. Fail-closed: unsigned receipt with --require-signed-receipt
            rc_unsig, unsig_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt",
                str(unsigned_rcpt),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_unsig, 1)
            self.assertEqual(unsig_payload["verdict"], "REJECT")
            self.assertIn("REJECT_SIGNATURE_MISSING", unsig_payload["violations"])
            self.assertFalse(unsig_payload["kernel_checked"])

            # 4. Fail-closed: corrupted signature
            bad_sig_rcpt = root / "demo.badsig.json"
            signed_obj = json.loads(signed_rcpt.read_text(encoding="utf-8"))
            sig_raw = bytearray(base64.b64decode(signed_obj["signature_b64"]))
            sig_raw[0] ^= 0xFF
            signed_obj["signature_b64"] = base64.b64encode(bytes(sig_raw)).decode("ascii")
            bad_sig_rcpt.write_text(json.dumps(signed_obj, indent=2) + "\n", encoding="utf-8")
            rc_badsig, badsig_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt",
                str(bad_sig_rcpt),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_badsig, 1)
            self.assertEqual(badsig_payload["verdict"], "REJECT")
            self.assertIn("REJECT_SIGNATURE_INVALID", badsig_payload["violations"])

            # 5. Fail-closed: wrong SHA-256 (re-signed receipt with wrong file_sha256)
            wrong_sha_unsigned = root / "demo.wrongsha.unsigned.json"
            wrong_sha_signed = root / "demo.wrongsha.signed.json"
            wrong_obj = json.loads(unsigned_rcpt.read_text(encoding="utf-8"))
            wrong_obj["file_sha256"] = "0" * 64
            write_lean_trust0_receipt(wrong_obj, wrong_sha_unsigned)
            sign_receipt_file(wrong_sha_unsigned, priv, out_path=wrong_sha_signed)
            rc_wsha, wsha_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt",
                str(wrong_sha_signed),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_wsha, 1)
            self.assertEqual(wsha_payload["verdict"], "REJECT")
            self.assertIn("REJECT_RECEIPT_UNBOUND", wsha_payload["violations"])

            # 6. Fail-closed: valid signed receipt belonging to a different source file
            other_unsigned = root / "other.unsigned.json"
            other_signed = root / "other.signed.json"
            other_rcpt = build_lean_trust0_receipt(
                other_lp,
                exit_code=0,
                timed_out=False,
                lean_cmd=["lean", "--trust=0", "-DwarningAsError=true", str(other_lp)],
                stdout_text="'sample_other_ok' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
            )
            write_lean_trust0_receipt(other_rcpt, other_unsigned)
            sign_receipt_file(other_unsigned, priv, out_path=other_signed)
            rc_other, other_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt",
                str(other_signed),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_other, 1)
            self.assertEqual(other_payload["verdict"], "REJECT")
            self.assertIn("REJECT_RECEIPT_UNBOUND", other_payload["violations"])


if __name__ == "__main__":
    unittest.main()
