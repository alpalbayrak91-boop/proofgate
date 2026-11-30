"""Unit and Unicode fuzz tests for tools/version_guard.py (EYLEM-493)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.version_guard import (
    get_canonical_670_non_ascii_nd_digits,
    is_valid_version,
    parse_strict_version,
    run_self_test,
    validate_lean_version_gate,
)


class TestVersionGuardEylem493(unittest.TestCase):
    def test_01_table_11_canonical_cases(self) -> None:
        cases = [
            ("1.2.3", True),
            ("0.0.0", True),
            ("12.20.345", True),
            ("01.2.3", False),
            ("1.2.03", False),
            ("1.2.3-rc.1", False),
            ("1.2.3+build", False),
            ("１.２.３", False),
            ("1.٢.3", False),
            ("1.2.3\n", False),
            ("v1.2.3", False),
        ]
        for raw, expected in cases:
            self.assertEqual(is_valid_version(raw), expected, msg=f"failed on {raw!r}")

    def test_02_u2028_u2029_and_whitespace_rejected(self) -> None:
        for bad in (
            "1.2.3\u2028",
            "1.2.3\u2029",
            "\u20281.2.3",
            "1.2.3\r\n",
            " 1.2.3",
            "1.2.3 ",
            "1.2.3\t",
        ):
            self.assertFalse(is_valid_version(bad))
            self.assertEqual(validate_lean_version_gate(bad)["reason_code"], "INVALID_VERSION_SYNTAX")

    def test_03_min_lean_435_threshold_separation(self) -> None:
        self.assertEqual(validate_lean_version_gate("4.34.9")["reason_code"], "BELOW_MIN_LEAN_VERSION")
        self.assertEqual(validate_lean_version_gate("3.99.99")["reason_code"], "BELOW_MIN_LEAN_VERSION")
        self.assertEqual(validate_lean_version_gate("4.35.0")["reason_code"], "OK")
        self.assertEqual(validate_lean_version_gate("4.36.0")["reason_code"], "OK")
        self.assertEqual(validate_lean_version_gate("4.37.0-rc1")["reason_code"], "INVALID_VERSION_SYNTAX")
        self.assertEqual(validate_lean_version_gate("04.36.0")["reason_code"], "INVALID_VERSION_SYNTAX")

    def test_04_all_670_non_ascii_nd_digits_rejected(self) -> None:
        non_ascii_nd = get_canonical_670_non_ascii_nd_digits()
        self.assertEqual(len(non_ascii_nd), 670)
        for d in non_ascii_nd:
            self.assertFalse(is_valid_version(f"1{d}.2.3"))
            self.assertFalse(is_valid_version(f"{d}.2.3"))

    def test_05_full_18159_self_test_and_zero_chr36(self) -> None:
        res = run_self_test()
        self.assertEqual(res["status"], "ALL_PASS")
        self.assertEqual(res["total_tests"], 18159)
        self.assertEqual(res["fp"], 0)
        self.assertEqual(res["fn"], 0)
        self.assertEqual(res["chr36_count"], 0)
        self.assertEqual(parse_strict_version("4.36.0"), (4, 36, 0))
        self.assertIsNone(parse_strict_version(436))


if __name__ == "__main__":
    unittest.main()
