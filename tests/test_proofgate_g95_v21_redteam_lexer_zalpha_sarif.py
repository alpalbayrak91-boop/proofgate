# SPDX-License-Identifier: MIT
"""Red-Team Counterexample & Regression Suite for ProofGate G95 v2.1 Hardening (FLEX-202611300542-02D872).

Covers 6 new structural bypass families (G95-V2-B1..B6, 16 counterexamples) found against G95 v2.0.0
(PATCH_LEVEL=eylem-18318-cycle-multiroot-float), verified with unittest.TestCase under -W error:
  B1: Lean 4 raw strings r#"..."#, s!"{...}" interpolations, '\\'' char escape & unclosed lexemes
  B2: Python AST generator/frame introspection, dunder attrs & unlisted dangerous stdlib modules
  B3: Ring 2 z-alpha decoupling, candidate-regression sign-blindness & exact McNemar DoS cap
  B4: Ring 1 non-string element TypeError guards & bare-string text_matcher_hits rejection
  B5: Ring 6 SARIF ruleId chr(36) leak, zero-width Unicode URI & Windows reserved device names
  B6: Ring 3 non-mapping candidate crash guards & BiDi/zero-width contract hash rejection
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

_ROOT = str(Path(__file__).resolve().parents[1])
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import vitrin.proofgate_g95_v2_hardened_revindex_resblind_vendi_gate as v2


class TestG95V21RedTeamLeanAndPythonPurity(unittest.TestCase):
    def test_b1a_lean_raw_string_desync_hiding_sorry(self) -> None:
        src = 'def s : String := r#"a " b"#\ntheorem exploit : False := sorry\n'
        res = v2.audit_ast_and_lean_purity_v2(lean_source=src)
        self.assertFalse(res["passed"])
        self.assertTrue(any(f.get("token") == "sorry" for f in res["findings"]))

    def test_b1b_lean_interpolated_string_hiding_sorryax(self) -> None:
        src = 'def m : String := s!"val={by exact sorryAx Nat false}"\n'
        res = v2.audit_ast_and_lean_purity_v2(lean_source=src)
        self.assertFalse(res["passed"])
        self.assertTrue(any(f.get("token") == "sorryAx" for f in res["findings"]))

    def test_b1c_lean_escaped_single_quote_char_desync(self) -> None:
        src = "def a : Char := '\\'''\"'\ntheorem exploit : False := sorry\n"
        res = v2.audit_ast_and_lean_purity_v2(lean_source=src)
        self.assertFalse(res["passed"])
        self.assertTrue(any(f.get("token") == "sorry" for f in res["findings"]))

    def test_b1d_lean_unclosed_block_comment_and_raw_string_fail_closed(self) -> None:
        for bad in [
            "/- unclosed comment\ntheorem p : False := sorry\n",
            'def s := r#"unclosed raw string\n',
            'def s := "unclosed string\n',
        ]:
            res = v2.audit_ast_and_lean_purity_v2(lean_source=bad)
            self.assertFalse(res["passed"])
            self.assertTrue(
                any(f["ruleId"] == "PG-G95V2-R4-LEAN-UNCLOSED-LEXEME" for f in res["findings"])
            )

    def test_b1_benign_lean_raw_and_interpolated_pass(self) -> None:
        src = (
            'def raw : String := r#"contains " and sorry safely"#\n'
            'def msg (n : Nat) : String := s!"count={n + 1}"\n'
            "def sq : Char := '\\''\n"
            "def dq : Char := '\"'\n"
            "theorem ok (x' : Nat) : x' = x' := rfl\n"
        )
        res = v2.audit_ast_and_lean_purity_v2(lean_source=src)
        self.assertTrue(res["passed"], f"Benign Lean rejected: {res['findings']}")

    def test_b2a_python_generator_frame_introspection_rejected(self) -> None:
        py = "def pwn():\n    g = (x for x in (1,))\n    return g.gi_frame.f_builtins\n"
        res = v2.audit_ast_and_lean_purity_v2(python_source=py)
        self.assertFalse(res["passed"])
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R4-FORBIDDEN-PY-ATTR" for f in res["findings"])
        )

    def test_b2b_python_dangerous_stdlib_modules_rejected(self) -> None:
        for py in [
            "import pathlib\npathlib.Path('/etc/passwd').read_text()\n",
            "import io\nio.FileIO('/etc/passwd')\n",
            "import pickle\npickle.loads(b'x')\n",
            "import posix\nposix.fork()\n",
        ]:
            res = v2.audit_ast_and_lean_purity_v2(python_source=py)
            self.assertFalse(res["passed"], f"Failed to reject: {py}")
            self.assertTrue(
                any(f["ruleId"] == "PG-G95V2-R4-FORBIDDEN-PY-IMPORT" for f in res["findings"])
            )

    def test_b2c_python_dunder_attribute_escape_rejected(self) -> None:
        py = "def pwn(o):\n    return o.__class__.__mro__[1].__getattribute__(o, 'x')\n"
        res = v2.audit_ast_and_lean_purity_v2(python_source=py)
        self.assertFalse(res["passed"])
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R4-FORBIDDEN-PY-ATTR" for f in res["findings"])
        )


class TestG95V21RedTeamRing2Ring1Ring3Ring6(unittest.TestCase):
    def test_b3a_ring2_zalpha_decoupling_rejected(self) -> None:
        res = v2.audit_resolution_blind_spot_v2(
            1024, 540, 460, 120, 5, 19,
            target_delta=0.05, alpha=0.001, power_z_alpha_half=1.64485,
        )
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["ruleId"], "PG-G95V2-R2-ZALPHA-MISMATCH")

    def test_b3b_ring2_candidate_regression_rejected(self) -> None:
        res = v2.audit_resolution_blind_spot_v2(
            1024, 100, 900, 0, 50, 50, target_delta=0.05,
        )
        self.assertFalse(res["passed"])
        self.assertTrue(res["candidate_regression"])
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R2-CANDIDATE-REGRESSION" for f in res["findings"])
        )

    def test_b3c_ring2_mcnemar_dos_cap_enforced(self) -> None:
        res = v2.audit_resolution_blind_spot_v2(
            100000, 50000, 49000, 0, 10, 10, target_delta=0.05,
        )
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["ruleId"], "PG-G95V2-R2-MCNEMAR-OVERFLOW-GUARD")

    def test_b4a_ring1_non_str_elements_fail_closed_without_crash(self) -> None:
        decls = {"RH.Main.thm": "RH/Main.lean"}
        fwd = {"RH.Main.thm": []}
        r_root = v2.audit_compiled_index_pruning_v2(decls, fwd, ["RH.Main.thm", None], [])
        self.assertFalse(r_root["passed"])
        self.assertEqual(r_root["findings"][0]["ruleId"], "PG-G95V2-R1-INVALID-ELEMENT-TYPE")

        r_del = v2.audit_compiled_index_pruning_v2(decls, fwd, ["RH.Main.thm"], [123])
        self.assertFalse(r_del["passed"])
        self.assertEqual(r_del["findings"][0]["ruleId"], "PG-G95V2-R1-INVALID-ELEMENT-TYPE")

    def test_b4b_ring1_bare_str_text_matcher_hits_rejected(self) -> None:
        decls = {"RH.Main.thm": "RH/Main.lean", "RH.Main.helper": "RH/Main.lean"}
        fwd = {"RH.Main.thm": ["RH.Main.helper"], "RH.Main.helper": []}
        res = v2.audit_compiled_index_pruning_v2(
            decls, fwd, ["RH.Main.thm"], [], text_matcher_hits="RH.Main.helper"
        )
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["ruleId"], "PG-G95V2-R1-INVALID-TEXT-HITS-TYPE")

    def test_b5a_ring6_sarif_ruleid_chr36_rejected(self) -> None:
        res = v2.build_sarif_and_receipt_v2(
            "vitrin/ok.py",
            [{"findings": [{"ruleId": "PG-LEAK-" + chr(36), "severity": "warning", "message": "clean"}]}],
        )
        self.assertFalse(res["passed"])
        self.assertEqual(res["chr36_count"], 0)
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R6-CHR36-LEAK" for f in res["findings"])
        )

    def test_b5b_ring6_zero_width_and_windevice_uris_rejected(self) -> None:
        for bad_uri in [
            "vitrin/\u200bgate.py",
            "vitrin/\ufeffgate.py",
            "vitrin/CON.py",
            "vitrin/NUL",
            "vitrin/COM1.lean",
            "vitrin/trailingdot.",
        ]:
            self.assertFalse(v2.is_safe_sarif_uri_v2(bad_uri), f"Failed to reject {bad_uri!r}")

    def test_b6_ring3_non_mapping_and_bidi_contract_rejected(self) -> None:
        r_str = v2.audit_enginetailor_acceptance_plane_v2("not_a_list", "sha256:fixed_v2")
        self.assertFalse(r_str["passed"])
        self.assertEqual(r_str["findings"][0]["ruleId"], "PG-G95V2-R3-INVALID-CANDIDATE-TYPE")

        r_elem = v2.audit_enginetailor_acceptance_plane_v2([None], "sha256:fixed_v2")
        self.assertFalse(r_elem["passed"])
        self.assertTrue(
            any(f["ruleId"] == "PG-G95V2-R3-INVALID-CANDIDATE-TYPE" for f in r_elem["findings"])
        )

        r_bidi = v2.audit_enginetailor_acceptance_plane_v2(
            [{
                "id": "c1",
                "correctness_pass": True,
                "scope_contract_hash": "sha256:\u202efixed_v2",
                "latency_ms": 10.0,
                "baseline_latency_ms": 20.0,
                "primary_metric_bps": 500,
                "min_gain_bps": 100,
                "claimed_admitted": True,
            }],
            "sha256:\u202efixed_v2",
        )
        self.assertFalse(r_bidi["passed"])
        self.assertEqual(r_bidi["findings"][0]["ruleId"], "PG-G95V2-R3-INVALID-CONTRACT-HASH")


if __name__ == "__main__":
    unittest.main()
