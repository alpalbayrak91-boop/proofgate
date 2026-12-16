# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, property-based, and live Lean 4.36.0 isolateDom regression tests
for tools/proofgate_v85_meta_extern_guard.py and
formal/ProofGateV85MetaAuditAndExternTrustSoundness.lean (v8.5.1).
"""
from __future__ import annotations

import ast
import json
import os
import pathlib
import random
import shutil
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.proofgate_v85_meta_extern_guard import (  # noqa: E402
    __version__,
    audit_lean_source_inv10b,
    eval_gate_v85_core,
    extract_backtick_name_literals,
    gate_v85_bps,
    strip_lean_comments_and_strings,
)

_ELAN_LEAN = pathlib.Path.home() / ".elan" / "bin" / "lean"
LEAN_BIN = shutil.which("lean") or (str(_ELAN_LEAN) if _ELAN_LEAN.exists() else None)
REQUIRE_LEAN = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "0") == "1"


class TestProofGateV85MetaExternGuard(unittest.TestCase):
    def test_01_char_literal_quote_does_not_hide_extern_or_axiom(self) -> None:
        src = (
            "def q1 : Char := '\"'\n"
            "@[implemented_by evil_impl]\n"
            "def good (n : Nat) : Nat := n\n"
            "axiom hidden_evil : False\n"
            "def q2 : Char := '\"'\n"
        )
        codes = {f.code for f in audit_lean_source_inv10b(src)}
        self.assertIn("IMPLEMENTED_BY_ATTR", codes)
        self.assertIn("CUSTOM_AXIOM", codes)

    def test_02_multiline_extern_and_csimp_and_unsafe_detected(self) -> None:
        src = (
            "@[inline,\n"
            "  extern \"c_evil\"]\n"
            "opaque f : Nat -> Nat\n"
            "@[csimp]\n"
            "theorem swap : f = f := rfl\n"
            "unsafe def u : Nat := 0\n"
            "set_option debug.skipKernelTC true\n"
        )
        codes = {f.code for f in audit_lean_source_inv10b(src)}
        self.assertEqual(codes, {"EXTERN_ATTR", "CSIMP_ATTR", "UNSAFE_DECL", "SKIP_KERNEL_TC"})

    def test_03_nested_comments_and_strings_do_not_false_positive(self) -> None:
        src = (
            "/- outer /- @[extern \"x\"] sorry axiom bad : False -/ still comment -/\n"
            "-- @[implemented_by foo] native_decide\n"
            'def msg : String := "@[extern] sorry axiom fake"\n'
            'def raw : String := r#"unsafe def x := sorry"#\n'
            "theorem clean (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        )
        self.assertEqual(audit_lean_source_inv10b(src), [])

    def test_04_compiler_trust_and_sorry_detected(self) -> None:
        src = (
            "theorem t1 : 1 = 1 := by native_decide\n"
            "theorem t2 : 1 = 1 := sorry\n"
            "def r := Lean.ofReduceNat\n"
        )
        codes = [f.code for f in audit_lean_source_inv10b(src)]
        self.assertIn("COMPILER_TRUST", codes)
        self.assertIn("SORRY_TOKEN", codes)
        self.assertEqual(codes.count("COMPILER_TRUST"), 2)

    def test_05_backtick_name_literals_separated_from_real_calls(self) -> None:
        src = (
            "def checkAx (nm : Name) : Bool :=\n"
            "  nm == ``sorryAx || nm == `Lean.ofReduceBool || nm == `Lean.ofReduceNat ||\n"
            "  nm == `Lean.trustCompiler || nm == `native_decide || nm == `\u00absorryAx\u00bb\n"
        )
        self.assertEqual(audit_lean_source_inv10b(src), [])
        lits = [lit for _, lit in extract_backtick_name_literals(src)]
        for expected in (
            "``sorryAx",
            "`Lean.ofReduceBool",
            "`Lean.ofReduceNat",
            "`Lean.trustCompiler",
            "`native_decide",
            "`\u00absorryAx\u00bb",
        ):
            self.assertIn(expected, lits)
        mixed = (
            "def bad1 (nm : Name) : Prop := if nm == `Lean.ofReduceBool then sorry else True\n"
            "def bad2 := `ok; axiom sneaky : False\n"
            "@[inline] unsafe def bad3 : Nat := 0\n"
        )
        codes = {f.code for f in audit_lean_source_inv10b(mixed)}
        self.assertEqual(codes, {"SORRY_TOKEN", "CUSTOM_AXIOM", "UNSAFE_DECL"})

    def test_06_syntax_quotations_and_interpolated_strings_not_stripped(self) -> None:
        src = (
            "macro \"cheat1\" : tactic => `(tactic| sorry)\n"
            "macro \"cheat2\" : command => `(command| axiom evil : False)\n"
            "macro \"cheat3\" : tactic => ``(tactic| native_decide)\n"
            "def cheat4 : String := s!\"val={sorry}\"\n"
            "def cheat5 : Nat := Lean.\u00abofReduceBool\u00bb\n"
        )
        codes = [f.code for f in audit_lean_source_inv10b(src)]
        self.assertEqual(codes.count("SORRY_TOKEN"), 2)
        self.assertIn("CUSTOM_AXIOM", codes)
        self.assertEqual(codes.count("COMPILER_TRUST"), 2)

    def test_07_strip_preserves_line_count_and_length(self) -> None:
        src = "line1\n/- a\nb\n-/\nline5\n-- c\n`Lean.ofReduceBool + ``sorryAx\nline7"
        stripped = strip_lean_comments_and_strings(src)
        self.assertEqual(stripped.count("\n"), src.count("\n"))
        self.assertEqual(len(stripped), len(src))

    def test_08_gate_v85_bps_parity_and_pbt_5000(self) -> None:
        self.assertEqual(__version__, "8.5.1")
        self.assertEqual(gate_v85_bps(60, 60, 60, 60, 60, True, True, True), 4200)
        self.assertEqual(gate_v85_bps(100, 100, 100, 100, 100, True, True, True), 29000)
        self.assertEqual(gate_v85_bps(True, 80, 80, 80, 80, True, True, True), -30000)  # type: ignore[arg-type]
        self.assertEqual(gate_v85_bps(80, 80, 80, 80, 80, 1, True, True), -30000)  # type: ignore[arg-type]
        rng = random.Random(20261128)
        for _ in range(5000):
            s1 = rng.randint(60, 100)
            s2 = rng.randint(60, 100)
            s3 = rng.randint(60, 100)
            s4 = rng.randint(60, 100)
            s5 = rng.randint(60, 100)
            ok = gate_v85_bps(s1, s2, s3, s4, s5, True, True, True)
            self.assertGreaterEqual(ok, 4200)
            self.assertLessEqual(ok, 29000)
            self.assertGreaterEqual(ok - gate_v85_bps(s1, s2, s3, s4, s5, False, True, True), 33900)
            self.assertGreaterEqual(ok - gate_v85_bps(s1, s2, s3, s4, s5, True, False, True), 34000)
            self.assertGreaterEqual(ok - gate_v85_bps(s1, s2, s3, s4, s5, True, True, False), 33700)
            if s1 < 100:
                self.assertGreaterEqual(
                    eval_gate_v85_core(s1 + 1, s2, s3, s4, s5),
                    eval_gate_v85_core(s1, s2, s3, s4, s5) + 70,
                )
            if s1 < 100 and s2 < 100:
                lhs = eval_gate_v85_core(s1 + 1, s2 + 1, s3, s4, s5) + eval_gate_v85_core(s1, s2, s3, s4, s5)
                rhs = eval_gate_v85_core(s1 + 1, s2, s3, s4, s5) + eval_gate_v85_core(s1, s2 + 1, s3, s4, s5) + 2
                self.assertEqual(lhs, rhs)

    def test_09_self_audit_lean_v85_isolatedom_and_hygiene(self) -> None:
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        v85_text = v85_path.read_text(encoding="utf-8")
        self.assertEqual(v85_text.count(chr(36)), 0)
        self.assertEqual(audit_lean_source_inv10b(v85_text), [])
        for token in (
            "isolateDom : Bool",
            "e05b_double_neg_before_class",
            "clean07_single_neg_hyp",
            "clean08_imp_from_zero",
            "t17_nezero_and_ne_zero_jointly_satisfiable",
            "bad_total" + chr(92) + chr(34) + ":11",
            "formal_theorems" + chr(92) + chr(34) + ":17",
        ):
            self.assertIn(token, v85_text, f"Missing isolateDom v8.5.1 token: {token}")
        for py_path in (
            ROOT / "tools" / "proofgate_v85_meta_extern_guard.py",
            pathlib.Path(__file__).resolve(),
        ):
            py_txt = py_path.read_text(encoding="utf-8")
            self.assertEqual(py_txt.count(chr(36)), 0)
            n_assert = sum(1 for n in ast.walk(ast.parse(py_txt)) if isinstance(n, ast.Assert))
            self.assertEqual(n_assert, 0, f"{py_path.name} contains ast.Assert")


class TestProofGateV85LiveLeanIsolateDom(unittest.TestCase):
    def test_10_live_lean436_isolatedom_17_of_17_receipt(self) -> None:
        if not REQUIRE_LEAN:
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean 4.36.0 isolateDom compile")
        if not LEAN_BIN:
            self.fail("lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
        v85_path = ROOT / "formal" / "ProofGateV85MetaAuditAndExternTrustSoundness.lean"
        res = subprocess.run(
            [LEAN_BIN, "--trust=0", "-DwarningAsError=true", str(v85_path)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(res.returncode, 0, f"Lean compile failed: {res.stderr}\n{res.stdout}")
        axiom_lines = [ln for ln in res.stdout.splitlines() if "PG85FormalSoundness.t" in ln]
        self.assertEqual(len(axiom_lines), 17, f"Expected 17 axiom lines, got {len(axiom_lines)}")
        for ln in axiom_lines:
            self.assertNotIn("sorryAx", ln)
        json_lines = [ln for ln in res.stdout.splitlines() if ln.startswith("PG85_UNIFIED_AUDIT_JSON:")]
        self.assertEqual(len(json_lines), 1)
        receipt = json.loads(json_lines[0].split("PG85_UNIFIED_AUDIT_JSON:", 1)[1])
        self.assertEqual(receipt["bad_total"], 11)
        self.assertEqual(receipt["pg84_caught"], 1)
        self.assertEqual(receipt["pg84_missed"], 10)
        self.assertEqual(receipt["pg84_clean_fp"], 2)
        self.assertEqual(receipt["pg85_caught"], 11)
        self.assertEqual(receipt["pg85_clean_fp"], 0)
        self.assertEqual(receipt["formal_theorems"], 17)
        self.assertTrue(receipt["all_ok"])


if __name__ == "__main__":
    unittest.main()
