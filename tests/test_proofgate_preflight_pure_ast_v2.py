# SPDX-License-Identifier: MIT
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.proofgate_preflight_pure_ast_v2 import proofgate_preflight_v2


class TestProofGatePreflightPureAstV2(unittest.TestCase):
    def test_01_pure_ast_zero_chr36_and_spdx_headers(self):
        self.assertEqual(proofgate_preflight_v2.__code__.co_names, ())
        self.assertEqual(proofgate_preflight_v2.__code__.co_freevars, ())
        for rel, expected_prefix in (
            ("tools/proofgate_preflight_pure_ast_v2.py", "# SPDX-License-Identifier: MIT"),
            ("tests/test_proofgate_preflight_pure_ast_v2.py", "# SPDX-License-Identifier: MIT"),
            ("formal/ProofGatePreflightV2Soundness.lean", "-- SPDX-License-Identifier: MIT"),
        ):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"chr(36) found in {rel}")
            self.assertTrue(
                text.splitlines()[0].strip() == expected_prefix,
                f"Missing SPDX header on line 1 of {rel}",
            )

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

    def test_09_vector4a_unclosed_and_mismatched_namespace(self):
        src_unclosed = "namespace Fake\ntheorem foo : 1 = 1 := rfl\n"
        ok1, code1, detail1, _ = proofgate_preflight_v2(
            src_unclosed, "Fake.foo", ": 1 = 1", lambda p: (0, "'Fake.foo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "UNCLOSED_NAMESPACE")
        self.assertEqual(detail1, "Fake")

        src_mismatch = "namespace Fake\ntheorem foo : 1 = 1 := rfl\nend Other\n"
        ok2, code2, detail2, _ = proofgate_preflight_v2(
            src_mismatch, "Fake.foo", ": 1 = 1", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "MISMATCHED_END")
        self.assertEqual(detail2, "Other")

    def test_10_vector4a_ambiguous_and_shadowed_theorem(self):
        # Probe 1 from TRT-DD79233E: duplicate declaration across namespace
        src_dup = "theorem foo : 1 = 1 := rfl\nnamespace Fake\ntheorem foo : 1 = 1 := rfl\nend Fake\n"
        ok1, code1, detail1, _ = proofgate_preflight_v2(
            src_dup, "foo", ": 1 = 1", lambda p: (0, "'foo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "AMBIGUOUS_THEOREM")
        self.assertEqual(detail1, "foo")

        # Shadowed inside closed namespace when expecting root-level foo
        src_shadow = "namespace Fake\ntheorem foo : 1 = 1 := rfl\nend Fake\n"
        ok2, code2, detail2, _ = proofgate_preflight_v2(
            src_shadow, "foo", ": 1 = 1", lambda p: (0, "'foo' does not depend on any axioms\n", "", "OK"), None
        )
        self.assertFalse(ok2)
        self.assertEqual(code2, "NAMESPACE_SHADOWED_THEOREM")
        self.assertEqual(detail2, "Fake.foo")

        # Properly qualified Fake.foo inside closed namespace is accepted
        ok3, code3, _, _ = proofgate_preflight_v2(
            src_shadow,
            "Fake.foo",
            ": 1 = 1",
            lambda p: (0, "'Fake.foo' does not depend on any axioms\n", "", "OK"),
            None,
        )
        self.assertTrue(ok3)
        self.assertEqual(code3, "OK")

    def test_11_vector4b_char_double_quote_literal_preserves_lexer_state(self):
        # Probe 2 from TRT-DD79233E: Char literal '"' must NOT break string state
        src = "def c : Char := '\"'\ntheorem foo : 1 = 1 := rfl\n"
        ok, code, _, _ = proofgate_preflight_v2(
            src,
            "foo",
            ": 1 = 1",
            lambda p: (0, "'foo' does not depend on any axioms\n", "", "OK"),
            None,
        )
        self.assertTrue(ok)
        self.assertEqual(code, "OK")

    def test_12_vector4c_raw_string_backslash_does_not_hide_sorry(self):
        # Probe 3 class: backslash before "# inside raw string closes the raw string in Lean 4
        src_smuggle = (
            'def s : String := r#"\\"#\n'
            'theorem foo : 1 = 1 := by sorry\n'
            'def t : String := "\\""\n'
        )
        ok1, code1, detail1, _ = proofgate_preflight_v2(
            src_smuggle, "foo", ": 1 = 1", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok1)
        self.assertEqual(code1, "FORBIDDEN_CONSTRUCT")
        self.assertEqual(detail1, "sorry")

        # Valid raw string followed by valid theorem is accepted
        src_ok = 'def s : String := r#""# ++ "ok"\ntheorem foo : 1 = 1 := rfl\n'
        ok2, code2, _, _ = proofgate_preflight_v2(
            src_ok,
            "foo",
            ": 1 = 1",
            lambda p: (0, "'foo' does not depend on any axioms\n", "", "OK"),
            None,
        )
        self.assertTrue(ok2)
        self.assertEqual(code2, "OK")

        # Unclosed raw string is rejected
        src_unclosed = 'def s : String := r#"unclosed\ntheorem foo : 1 = 1 := rfl\n'
        ok3, code3, _, _ = proofgate_preflight_v2(
            src_unclosed, "foo", ": 1 = 1", lambda p: (0, "", "", "OK"), None
        )
        self.assertFalse(ok3)
        self.assertEqual(code3, "UNCLOSED_RAW_STRING")

    def test_13_vector4de_rejects_metaprogramming_escapes(self):
        for kw in ("elab", "macro", "syntax", "unsafe", "run_cmd", "initialize"):
            src = f"{kw} foo\ntheorem demo : 1 = 1 := rfl\n"
            ok, code, detail, _ = proofgate_preflight_v2(
                src, "demo", ": 1 = 1", lambda p: (0, "", "", "OK"), None
            )
            self.assertFalse(ok)
            self.assertEqual(code, "FORBIDDEN_CONSTRUCT")
            self.assertEqual(detail, kw)


if __name__ == "__main__":
    unittest.main()
