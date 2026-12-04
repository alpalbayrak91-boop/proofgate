# SPDX-License-Identifier: MIT
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.proofgate_preflight_pure_ast_v2 import proofgate_preflight_v2


class TestProofGatePreflightPureAstV2(unittest.TestCase):
    def test_01_pure_ast_and_zero_chr36(self):
        self.assertEqual(proofgate_preflight_v2.__code__.co_names, ())
        self.assertEqual(proofgate_preflight_v2.__code__.co_freevars, ())
        src = (ROOT / "tools" / "proofgate_preflight_pure_ast_v2.py").read_text()
        self.assertEqual(src.count(chr(36)), 0)
        self.assertIn("SPDX-License-Identifier: MIT", src.splitlines()[0])

    def test_02_clean_accept_hub_and_bulkhead_fallback(self):
        src = "theorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok, code, _, backend = proofgate_preflight_v2(
            src,
            "demo",
            ": 1 + 1 = 2",
            lambda p: (0, "'demo' depends on axioms: [propext, Classical.choice]\n", "", "OK"),
            None,
        )
        self.assertTrue(ok)
        self.assertEqual(code, "OK")
        self.assertEqual(backend, "hub_sandbox_lean")

        ok2, code2, _, backend2 = proofgate_preflight_v2(
            src,
            "demo",
            ": 1 + 1 = 2",
            lambda p: (1, "", "busy", "LEAN_BULKHEAD_BUSY"),
            lambda p, flags: (0, "'demo' does not depend on any axioms\n", "", "OK"),
        )
        self.assertTrue(ok2)
        self.assertEqual(code2, "OK")
        self.assertEqual(backend2, "host_lean_trust0")

    def test_03_rejects_stdout_spoof_via_eval_directive(self):
        src = (
            "theorem demo : 1 + 1 = 2 := by\n"
            "  rfl\n"
            "#eval IO.println \"'demo' does not depend on any axioms\"\n"
        )
        ok, code, detail, _ = proofgate_preflight_v2(
            src,
            "demo",
            ": 1 + 1 = 2",
            lambda p: (0, "'demo' does not depend on any axioms\n'demo' depends on axioms: [sorryAx]\n", "", "OK"),
            None,
        )
        self.assertFalse(ok)
        self.assertEqual(code, "FORBIDDEN_DIRECTIVE")
        self.assertEqual(detail, "#eval")

    def test_04_rejects_duplicate_stdout_lines_even_without_eval(self):
        src = "theorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok, code, _, _ = proofgate_preflight_v2(
            src,
            "demo",
            ": 1 + 1 = 2",
            lambda p: (0, "'demo' does not depend on any axioms\n'demo' does not depend on any axioms\n", "", "OK"),
            None,
        )
        self.assertFalse(ok)
        self.assertEqual(code, "STDOUT_SPOOF_DETECTED")

        ok_sorry, code_sorry, detail_sorry, _ = proofgate_preflight_v2(
            src,
            "demo",
            ": 1 + 1 = 2",
            lambda p: (0, "'demo' does not depend on any axioms\n'demo' depends on axioms: [propext, sorryAx]\n", "", "OK"),
            None,
        )
        self.assertFalse(ok_sorry)
        self.assertEqual(code_sorry, "DISALLOWED_AXIOM")
        self.assertEqual(detail_sorry, "sorryAx")

    def test_05_rejects_guillemet_escaped_and_unqualified_ofReduceBool(self):
        src_guillemet = "theorem demo : 1 + 1 = 2 := by\n  have := Lean.\u00abofReduceBool\u00bb\n  rfl\n"
        ok1, code1, _, _ = proofgate_preflight_v2(
            src_guillemet, "demo", ": 1 + 1 = 2", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "FORBIDDEN_CONSTRUCT")

        src_unqual = "open Lean\ntheorem demo : 1 + 1 = 2 := by\n  have := ofReduceNat\n  rfl\n"
        ok2, code2, _, _ = proofgate_preflight_v2(
            src_unqual, "demo", ": 1 + 1 = 2", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "FORBIDDEN_CONSTRUCT")

    def test_06_rejects_guard_msgs_and_implemented_by(self):
        src_gm = "#guard_msgs(drop all)\ntheorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok1, code1, _, _ = proofgate_preflight_v2(
            src_gm, "demo", ": 1 + 1 = 2", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "FORBIDDEN_DIRECTIVE")

        src_impl = "@[implemented_by foo]\ntheorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok2, code2, _, _ = proofgate_preflight_v2(
            src_impl, "demo", ": 1 + 1 = 2", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "FORBIDDEN_CONSTRUCT")

    def test_07_rejects_disallowed_runtime_axioms_435_plus(self):
        src = "theorem demo : 1 + 1 = 2 := by\n  rfl\n"
        for bad_ax in ("Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler", "sorryAx"):
            ok, code, detail, _ = proofgate_preflight_v2(
                src,
                "demo",
                ": 1 + 1 = 2",
                lambda p, ax=bad_ax: (0, f"'demo' depends on axioms: [propext, {ax}]\n", "", "OK"),
                None,
            )
            self.assertFalse(ok)
            self.assertEqual(code, "DISALLOWED_AXIOM")
            self.assertEqual(detail, bad_ax)

    def test_08_signature_mismatch_and_missing_theorem(self):
        src = "theorem demo : 1 + 1 = 3 := by\n  rfl\n"
        ok1, code1, _, _ = proofgate_preflight_v2(
            src, "demo", ": 1 + 1 = 2", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "IFADE_DEGISTI")

        ok2, code2, _, _ = proofgate_preflight_v2(
            src, "other", ": 1 + 1 = 2", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "HEDEF_TEOREM_EKSIK")

    def test_09_rejects_5a_namespace_shadow_and_duplicate_theorem(self):
        src_ns = (
            "namespace Fake\n"
            "theorem demo : 1 + 1 = 2 := by\n"
            "  rfl\n"
            "end Fake\n"
            "theorem demo : True := trivial\n"
        )
        ok1, code1, _, _ = proofgate_preflight_v2(
            src_ns, "demo", ": 1 + 1 = 2", lambda p: (0, "'demo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "NAMESPACE_SHADOW_TARGET")

        src_dup = (
            "theorem demo : 1 + 1 = 2 := by\n"
            "  rfl\n"
            "theorem demo : True := trivial\n"
        )
        ok2, code2, _, _ = proofgate_preflight_v2(
            src_dup, "demo", ": 1 + 1 = 2", lambda p: (0, "'demo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "DUPLICATE_TARGET_THEOREM")

    def test_10_rejects_5b_set_option_skip_kernel_tc_and_unsafe(self):
        src_opt = "set_option debug.skipKernelTC true\ntheorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok1, code1, detail1, _ = proofgate_preflight_v2(
            src_opt, "demo", ": 1 + 1 = 2", lambda p: (0, "'demo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "FORBIDDEN_CONSTRUCT")
        self.assertEqual(detail1, "set_option")

        src_unsafe = "unsafe def bad : Nat := 0\ntheorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok2, code2, detail2, _ = proofgate_preflight_v2(
            src_unsafe, "demo", ": 1 + 1 = 2", lambda p: (0, "'demo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "FORBIDDEN_CONSTRUCT")
        self.assertEqual(detail2, "unsafe")

    def test_11_rejects_5c_char_literal_quote_lexer_desync(self):
        src_char = (
            "theorem demo : 1 + 1 = 2 := by\n"
            "  let _q1 : Char := '\"'\n"
            "  sorry\n"
            "  #eval IO.println \"bypassed\"\n"
            "  let _q2 : Char := '\"'\n"
            "  rfl\n"
        )
        ok, code, detail, _ = proofgate_preflight_v2(
            src_char, "demo", ": 1 + 1 = 2", lambda p: (0, "'demo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok)
        self.assertEqual(code, "FORBIDDEN_CONSTRUCT")
        self.assertEqual(detail, "sorry")

    def test_12_rejects_5d_mixed_or_unanchored_stdout_spoof(self):
        src = "theorem demo : 1 + 1 = 2 := by\n  rfl\n"
        ok, code, _, _ = proofgate_preflight_v2(
            src,
            "demo",
            ": 1 + 1 = 2",
            lambda p: (
                0,
                "'demo' does not depend on any axioms | 'demo' depends on axioms: [sorryAx]\n",
                "",
                "OK",
            ),
            None,
        )
        self.assertFalse(ok)
        self.assertEqual(code, "STDOUT_SPOOF_DETECTED")


if __name__ == "__main__":
    unittest.main()
