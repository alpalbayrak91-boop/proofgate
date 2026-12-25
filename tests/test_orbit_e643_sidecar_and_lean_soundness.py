# SPDX-License-Identifier: MIT
"""Unit tests for Erdős #643 raw DIMACS sidecar hardening and Pure-Init Lean 4 soundness proof."""

from __future__ import annotations

import ast
import importlib.util
import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

from proofgate.lean_gate import strip_lean_comments_and_strings

REPO_ROOT = Path(__file__).resolve().parent.parent
EX_DIR = REPO_ROOT / "examples" / "orbit_exhaustion_e643"
RECEIPT_PATH = EX_DIR / "e643_c0_a00_ref05_receipt.json"
SIDECAR_PATH = EX_DIR / "e643_c0_a00_semantic_sidecar.json"
CHECKER_PATH = EX_DIR / "independent_dimacs_semantic_checker.py"
LEAN_SOUNDNESS_PATH = EX_DIR / "OrbitExhaustionSoundness.lean"


def _load_semantic_checker() -> Any:
    spec = importlib.util.spec_from_file_location("e643_semantic_checker_test", str(CHECKER_PATH))
    if spec is None or spec.loader is None:
        raise RuntimeError("Unable to load independent_dimacs_semantic_checker.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestOrbitE643SidecarAndLeanSoundness(unittest.TestCase):
    def test_semantic_checker_zero_assert_and_strict_dimacs_header_literal_guards(self) -> None:
        chk = _load_semantic_checker()
        tree = ast.parse(CHECKER_PATH.read_text(encoding="utf-8"), filename=str(CHECKER_PATH))
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)

            dup_hdr = td_p / "dup_hdr.cnf"
            dup_hdr.write_text("p cnf 2 1\np cnf 2 1\n1 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(dup_hdr)

            late_hdr = td_p / "late_hdr.cnf"
            late_hdr.write_text("1 0\np cnf 2 1\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(late_hdr)

            no_hdr = td_p / "no_hdr.cnf"
            no_hdr.write_text("1 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(no_hdr)

            oob_lit = td_p / "oob.cnf"
            oob_lit.write_text("p cnf 2 1\n3 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(oob_lit)

            oob_neg = td_p / "oob_neg.cnf"
            oob_neg.write_text("p cnf 2 1\n-3 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(oob_neg)

            valid_cnf = td_p / "valid.cnf"
            valid_cnf.write_text("c comment\np cnf 2 2\n1 -2 0\n2 0\n", encoding="ascii")
            nv, nc, clauses = chk.parse_dimacs(valid_cnf)
            self.assertEqual((nv, nc), (2, 2))
            self.assertEqual(clauses, [(1, -2), (2,)])

    def test_semantic_checker_exact_2587_non_blocking_duplicate_detection(self) -> None:
        chk = _load_semantic_checker()
        five_set = chk.expected_5set_2cnf_clauses()
        sinz_set = chk.expected_sinz_clauses_exact_18()
        self.assertEqual(len(five_set), 31)
        self.assertEqual(len(sinz_set), 2554)

        m1, m2 = chk.MANDATORY_VARS
        base_non_blocking = [(m1,), (m2,)] + sorted(five_set) + sorted(sinz_set)
        self.assertEqual(len(base_non_blocking), 2587)

        cls_clean = chk.classify_dimacs_clauses(base_non_blocking, five_set, sinz_set)
        self.assertTrue(cls_clean["mandatory_exact"])
        self.assertTrue(cls_clean["five_set_exact"])
        self.assertTrue(cls_clean["sinz_exact"])
        self.assertEqual(cls_clean["non_blocking_count"], 2587)
        self.assertEqual(cls_clean["non_blocking_unique_count"], 2587)
        self.assertEqual(cls_clean["non_blocking_duplicates"], 0)
        self.assertEqual(cls_clean["unrecognized_count"], 0)

        # Duplicate mandatory unit clause or reversed 5-set 2-CNF clause must increment duplicates
        first_pair = sorted(five_set)[0]
        reversed_pair = (first_pair[1], first_pair[0])
        cls_dup = chk.classify_dimacs_clauses(
            base_non_blocking + [(m1,), reversed_pair],
            five_set,
            sinz_set,
        )
        self.assertEqual(cls_dup["non_blocking_count"], 2589)
        self.assertEqual(cls_dup["non_blocking_unique_count"], 2587)
        self.assertEqual(cls_dup["non_blocking_duplicates"], 2)

    def test_frozen_receipt_and_sidecar_epistemic_trust_boundary_intact(self) -> None:
        receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        sidecar = json.loads(SIDECAR_PATH.read_text(encoding="utf-8"))
        self.assertIs(receipt["qed_accept_allowed"], False)
        self.assertIs(receipt["trust_boundary"]["semantic_encoding_verified"], False)
        self.assertEqual(sidecar["referee_status"], "PENDING_US2_REVIEW")
        self.assertIs(sidecar["semantic_encoding_verified"], False)
        self.assertIs(sidecar["qed_accept_allowed"], False)

    def test_orbit_exhaustion_soundness_lean_hygiene(self) -> None:
        lean_text = LEAN_SOUNDNESS_PATH.read_text(encoding="utf-8")
        stripped, _ = strip_lean_comments_and_strings(lean_text)
        self.assertNotIn("sorry", stripped.lower())
        self.assertNotIn("axiom ", stripped.lower())
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        self.assertGreaterEqual(len(theorems), 12)
        for thm in theorems:
            self.assertIn(f"#print axioms {thm}", lean_text, thm)

        if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
            lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
            self.assertTrue(Path(lean_bin).is_file(), f"lean binary missing: {lean_bin}")
            with tempfile.TemporaryDirectory() as td:
                olean_out = Path(td) / "OrbitExhaustionSoundness.olean"
                proc = subprocess.run(
                    [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_out), str(LEAN_SOUNDNESS_PATH)],
                    capture_output=True,
                    text=True,
                    timeout=45,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
                self.assertNotIn("sorryAx", proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
