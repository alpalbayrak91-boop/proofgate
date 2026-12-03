#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate PG-35 v2.1 (PG35-B6..B10) red-team hardening verifier."""
from __future__ import annotations

import pathlib
import unittest

from proofgate.pg35_cross_version_axiom_dag_auditor import (
    ArchiveSnapshot,
    ConstNode,
    POLICY_STANDARD_MATHLIB,
)
from tools.proofgate_pg35_b6_b10_redteam_verifier import (
    audit_transition_pg35_v21,
    canonicalize_type_alpha_v21,
    run_redteam_audit,
)


class TestPg35B6ToB10RedTeamVerifier(unittest.TestCase):
    def test_all_five_v21_fixes_pass(self) -> None:
        rep = run_redteam_audit()
        self.assertTrue(rep["all_v21_pass"])
        self.assertTrue(rep["checks"]["PG35-B6_alpha0_capture"]["v21_alarm"])
        self.assertTrue(rep["checks"]["PG35-B7_ascription_bypass"]["v21_alarm"])
        self.assertTrue(rep["checks"]["PG35-B8_param_runtime_attr"]["v21_alarm"])
        self.assertTrue(rep["checks"]["PG35-B9_kind_case_bypass"]["v21_alarm"])
        self.assertTrue(rep["checks"]["PG35-B10_deterministic_jcs"]["v21_deterministic"])

    def test_b6_preserves_valid_alpha_equivalence(self) -> None:
        self.assertEqual(
            canonicalize_type_alpha_v21("(x_long : Nat) (_b0 : Nat) : x_long = _b0"),
            canonicalize_type_alpha_v21("(u : Nat) (v : Nat) : u = v"),
        )
        self.assertNotEqual(
            canonicalize_type_alpha_v21("(x : Nat) : x = __alpha_0"),
            canonicalize_type_alpha_v21("(x : Nat) : x = x"),
        )

    def test_b9_unknown_kind_fail_closed(self) -> None:
        old_s = ArchiveSnapshot("v4.28.0", {"T": ConstNode("T", "theorem", "(n : Nat) : n = n")})
        new_s = ArchiveSnapshot(
            "v4.36.0",
            {"T": ConstNode("T", "theorem", "(n : Nat) : n = n", value_deps=("W",)), "W": ConstNode("W", "unsafe_axiom", "False")},
        )
        res = audit_transition_pg35_v21(old_s, new_s, "T", POLICY_STANDARD_MATHLIB)
        self.assertTrue(res["alarm"])
        self.assertIn("UNEXPECTED_CONST_KIND:unsafe_axiom@W", res["reasons"])

    def test_zero_chr36_hygiene(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        for rel in (
            "tools/proofgate_pg35_b6_b10_redteam_verifier.py",
            "tests/test_pg35_b6_b10_redteam_verifier.py",
        ):
            self.assertNotIn(chr(36), (root / rel).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
