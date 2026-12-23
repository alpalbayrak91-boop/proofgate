# SPDX-License-Identifier: MIT
"""Zero-dependency CLI integration tests for `proofgate check-lean-v3` (and alias `lean-v3`)."""
from __future__ import annotations

import io
import json
import pathlib
import tempfile
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main
from tests.test_lean_v3_hardened_gate import (
    D1_MULTILINE_THEOREM,
    D2A_GUILLEMET_WARNING,
    D2B_GUILLEMET_SKIP_KERNEL,
    D3_SECTION_VARIABLE_VACUOUS,
    D4_ABBREV_ALIAS_VACUOUS,
    D5_METAPROG_MACRO,
    D6_G30_PREFIX_NAT_DIV_ZERO,
)


CLEAN_LEAN_V3 = """set_option autoImplicit false
abbrev MyNat := Nat
section
variable (k : MyNat)
theorem
  clean_add_zero (n : Nat) : n + 0 = n := Nat.add_zero n
theorem clean_guarded_div (x y : Nat) (hy : y ≠ 0) : Nat.div x y ≤ x := Nat.div_le_self x y
end
#print axioms clean_add_zero
#print axioms clean_guarded_div
"""


class TestCliCheckLeanV3(unittest.TestCase):
    def test_cli_check_lean_v3_selftest_json_sarif_junit(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_file = pathlib.Path(tmpdir) / "selftest.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-lean-v3", "--self-test", "--sarif-out", str(sarif_file)])
            out = buf.getvalue()
            self.assertEqual(rc, 0)
            self.assertNotIn(chr(36), out)
            payload = json.loads(out)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["primary_code"], "STATIC_ACCEPT_NOT_COMPILED")
            self.assertFalse(payload["kernel_checked"])
            self.assertEqual(payload["evidence_level"], "STATIC_ONLY")
            self.assertEqual(payload["gate_bps"], 65_400)
            self.assertEqual(payload["theorem_count"], 2)
            self.assertTrue(sarif_file.exists())
            sarif_text = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_text)
            sarif_obj = json.loads(sarif_text)
            self.assertEqual(sarif_obj["version"], "2.1.0")

            buf_s = io.StringIO()
            with redirect_stdout(buf_s):
                rc_s = main(["lean-v3", "--self-test", "--format", "sarif"])
            out_s = buf_s.getvalue()
            self.assertEqual(rc_s, 0)
            self.assertNotIn(chr(36), out_s)
            self.assertEqual(json.loads(out_s)["version"], "2.1.0")

            buf_j = io.StringIO()
            with redirect_stdout(buf_j):
                rc_j = main(["check-lean-v3", "--self-test", "--format", "junit"])
            out_j = buf_j.getvalue()
            self.assertEqual(rc_j, 0)
            self.assertIn("ProofGate.LeanGateV3", out_j)

    def test_cli_check_lean_v3_adversarial_demo(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = main(["check-lean-v3", "--adversarial-demo"])
        out = buf.getvalue()
        self.assertEqual(rc, 1)
        self.assertNotIn(chr(36), out)
        payload = json.loads(out)
        self.assertEqual(payload["verdict"], "REJECT")
        self.assertEqual(payload["gate_bps"], -27_200)
        self.assertTrue(all(payload["d1_d6_flags"].values()))
        self.assertGreaterEqual(len(payload["violations"]), 6)

    def test_cli_check_lean_v3_clean_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            f = pathlib.Path(tmpdir) / "clean_v3.lean"
            f.write_text(CLEAN_LEAN_V3, encoding="utf-8")
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-lean-v3", str(f), "--strict", "--g30-junk-guards"])
            out = buf.getvalue()
            self.assertEqual(rc, 0)
            payload = json.loads(out)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["cov_bps"], 10_000)
            self.assertEqual(payload["gate_bps"], 65_400)
            self.assertFalse(any(payload["d1_d6_flags"].values()))

    def test_cli_check_lean_v3_rejects_all_d1_d6_files(self) -> None:
        cases = [
            ("d1", D1_MULTILINE_THEOREM, "D1_multiline_decl"),
            ("d2a", D2A_GUILLEMET_WARNING, "D2_guillemet_option"),
            ("d2b", D2B_GUILLEMET_SKIP_KERNEL, "D2_guillemet_option"),
            ("d3", D3_SECTION_VARIABLE_VACUOUS, "D3_section_variable_vacuity"),
            ("d4", D4_ABBREV_ALIAS_VACUOUS, "D4_abbrev_alias_vacuity"),
            ("d5", D5_METAPROG_MACRO, "D5_metaprog_escape"),
            ("d6", D6_G30_PREFIX_NAT_DIV_ZERO, "D6_g30_prefix_div_inv"),
        ]
        with tempfile.TemporaryDirectory() as tmpdir:
            for name, src, expected_flag in cases:
                with self.subTest(case=name):
                    f = pathlib.Path(tmpdir) / f"{name}.lean"
                    f.write_text(src, encoding="utf-8")
                    buf = io.StringIO()
                    with redirect_stdout(buf):
                        rc = main(["check-lean-v3", str(f), "--strict", "--g30-junk-guards"])
                    out = buf.getvalue()
                    self.assertEqual(rc, 1)
                    payload = json.loads(out)
                    self.assertEqual(payload["verdict"], "REJECT")
                    self.assertIs(payload["d1_d6_flags"][expected_flag], True)
                    self.assertEqual(payload["gate_bps"], -27_200)

    def test_cli_check_lean_v3_missing_file_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            missing = pathlib.Path(tmpdir) / "does_not_exist.lean"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-lean-v3", str(missing), "--strict"])
            out = buf.getvalue()
            self.assertEqual(rc, 1)
            payload = json.loads(out)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertEqual(payload["primary_code"], "REJECT_FILE_READ_ERROR")


if __name__ == "__main__":
    unittest.main()
