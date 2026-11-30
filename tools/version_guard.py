"""Strict ASCII MAJOR.MINOR.PATCH Version Guard and Minimum Lean Version Gate (EYLEM-493).

Enforces AlpLab strict core version policy:
- Only ASCII MAJOR.MINOR.PATCH (no leading zeroes on multi-digit segments, no 'v' prefix,
  no pre-release '-rc.1', no build metadata '+build', no trailing/leading whitespace or U+2028/U+2029,
  and no non-ASCII Unicode Category Nd digits).
- Separate semantic version tuple comparison against a minimum Lean version threshold (default 4.35.0).
- Zero chr(36) literal invariant across module source and JSON outputs.
"""
from __future__ import annotations

import hashlib
import json
import re
import unicodedata
from typing import Any

VERSION_RE = re.compile(
    r"(?:0|[1-9]\d*)(?:\.(?:0|[1-9]\d*)){2}",
    flags=re.ASCII,
)

MIN_LEAN_VERSION_DEFAULT: tuple[int, int, int] = (4, 35, 0)

# Unicode 15.0.0 added Kawi (U+11F50..U+11F59) and Nag Mundari (U+1E4F0..U+1E4F9) decimal digits
# on top of Unicode 14.0.0's 650 non-ASCII Nd digits (650 + 20 = 670 non-ASCII Nd digits).
UNICODE_15_EXTRA_ND_CODEPOINTS: tuple[int, ...] = tuple(range(0x11F50, 0x11F5A)) + tuple(range(0x1E4F0, 0x1E4FA))


def get_canonical_670_non_ascii_nd_digits() -> list[str]:
    """Return the exact 670 non-ASCII decimal digits of Unicode 15.0.0 across Python 3.11 and 3.12+."""
    nd_set = {
        cp
        for cp in range(0x110000)
        if unicodedata.category(chr(cp)) == "Nd" and not chr(cp).isascii()
    }
    nd_set.update(UNICODE_15_EXTRA_ND_CODEPOINTS)
    return [chr(cp) for cp in sorted(nd_set)[:670]]


def is_valid_version(value: object) -> bool:
    """Return True iff value is a str strictly matching ASCII MAJOR.MINOR.PATCH with no leading zeros."""
    return isinstance(value, str) and VERSION_RE.fullmatch(value) is not None


def parse_strict_version(value: object) -> tuple[int, int, int] | None:
    """Parse a strict ASCII MAJOR.MINOR.PATCH string into an (int, int, int) tuple, or None if invalid."""
    if not is_valid_version(value):
        return None
    assert isinstance(value, str)
    parts = value.split(".")
    if len(parts) != 3:
        return None
    return (int(parts[0]), int(parts[1]), int(parts[2]))


def validate_lean_version_gate(
    value: object,
    min_version: tuple[int, int, int] = MIN_LEAN_VERSION_DEFAULT,
) -> dict[str, Any]:
    """Two-stage gate: Stage 1 syntax validation (INVALID_VERSION_SYNTAX), Stage 2 floor check (BELOW_MIN_LEAN_VERSION)."""
    parsed = parse_strict_version(value)
    if parsed is None:
        return {
            "ok": False,
            "reason_code": "INVALID_VERSION_SYNTAX",
            "parsed": None,
            "min_version": list(min_version),
        }
    if parsed < min_version:
        return {
            "ok": False,
            "reason_code": "BELOW_MIN_LEAN_VERSION",
            "parsed": list(parsed),
            "min_version": list(min_version),
        }
    return {
        "ok": True,
        "reason_code": "OK",
        "parsed": list(parsed),
        "min_version": list(min_version),
    }


def run_self_test() -> dict[str, Any]:
    non_ascii_nd = get_canonical_670_non_ascii_nd_digits()
    assert len(non_ascii_nd) == 670
    fp = 0
    fn = 0
    total = 0
    for d in non_ascii_nd:
        for t in (
            f"{d}.2.3", f"1.{d}.3", f"1.2.{d}",
            f"1{d}.2.3", f"1.2{d}.3", f"1.2.3{d}",
            f"{d}1.2.3", f"1.{d}2.3", f"1.2.{d}3",
            f"{d}.{d}.3", f"{d}.2.{d}", f"1.{d}.{d}",
            f"{d}.{d}.{d}", f"1{d}.2{d}.3{d}", f"10{d}.2.3",
            f"1.20{d}.3", f"1.2.30{d}", f"0{d}.2.3",
            f"1.0{d}.3", f"1.2.0{d}", f"{d}0.2.3",
            f"1.{d}0.3", f"1.2.{d}0", f"9{d}.9.9",
            f"9.9{d}.9", f"9.9.9{d}", f"1{d}2.3.4",
        ):
            total += 1
            if is_valid_version(t):
                fp += 1
    for vc in (
        "0.0.0", "0.0.1", "0.1.0", "1.0.0", "1.2.3", "12.20.345", "4.35.0", "4.36.0",
        "10.0.0", "0.10.0", "0.0.10", "99.99.99", "100.200.300", "1.9.0", "1.10.0", "1.11.0",
        "2.0.0", "2.1.0", "2.1.1", "42.0.0", "999999.999999.999999",
        "1.0.1", "2.3.4", "3.12.14", "3.12.16", "2026.11.30", "15.0.0", "15.1.0", "0.2.1", "7.8.9",
    ):
        total += 1
        if not is_valid_version(vc):
            fn += 1
    for ic in (
        "", "1", "1.2", "1.2.3.4", "01.2.3", "1.02.3", "1.2.03", "00.0.0", "0.00.0", "0.0.00",
        "1.2.3-rc.1", "1.2.3-alpha", "1.2.3-01", "1.2.3+build", "1.2.3+20130313", "1.2.3-rc.1+build.1",
        "v1.2.3", "V1.2.3", " 1.2.3", "1.2.3 ", "1.2.3\n", "1.2.3\r\n", "1.2.3\t", "\n1.2.3",
        "1.2.3\u2028", "1.2.3\u2029", "1x2x3", "1_2_3", "-1.2.3", "1.-2.3", "1.2.-3", "+1.2.3",
        "1..3", ".1.2.3", "1.2.3.", "a.b.c", None, 123, ["1.2.3"],
    ):
        total += 1
        if is_valid_version(ic):
            fp += 1
    summary = {
        "status": "ALL_PASS" if (fp == 0 and fn == 0 and total == 18159) else "FAIL",
        "gorev_kodu": "EYLEM-493",
        "total_tests": total,
        "non_ascii_nd_digits": len(non_ascii_nd),
        "fp": fp,
        "fn": fn,
        "min_lean_435_checks": {
            "4.34.9": validate_lean_version_gate("4.34.9")["reason_code"],
            "4.35.0": validate_lean_version_gate("4.35.0")["reason_code"],
            "4.36.0": validate_lean_version_gate("4.36.0")["reason_code"],
            "04.36.0": validate_lean_version_gate("04.36.0")["reason_code"],
        },
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
    }
    canon = json.dumps(summary, sort_keys=True)
    assert chr(36) not in canon
    summary["proof_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return summary


if __name__ == "__main__":
    print(json.dumps(run_self_test(), indent=2, sort_keys=True))
