# SPDX-License-Identifier: MIT
"""Positive and negative Lean 4 regression tests for compound and multi-line attribute evasion."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from proofgate.lean_gate import check_lean_source, iter_lean_attribute_entries
from proofgate.lean_import_scanner import scan_lean_transitive_imports
from proofgate.lean_v3_hardened_gate import check_lean_source_v3


class TestLeanAttributeEvasion(unittest.TestCase):
    def test_compound_inline_command_elab_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[inline, command_elab myCmd]\n"
            "def sneak : Nat := 1\n"
            "theorem ok (n : Nat) : n = n := rfl\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations)
        v3 = check_lean_source_v3(src, require_print_axioms=False, strict=True)
        self.assertEqual(v3.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_ESCAPE_SURFACE", v3.violations)

    def test_multiline_compound_command_elab_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[\n"
            "  inline,\n"
            "  command_elab myCmd\n"
            "]\n"
            "def sneak : Nat := 1\n"
            "theorem ok (n : Nat) : n = n := rfl\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations)

    def test_nested_bracket_before_command_elab_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[simp [Nat.add_comm, Nat.mul_comm], command_elab myCmd]\n"
            "def sneak : Nat := 1\n"
            "theorem ok (n : Nat) : n = n := rfl\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations)

    def test_nested_bracket_before_extern_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[simp [Nat.add_comm],\n"
            "  extern \"c_evil\"]\n"
            "def sneak (n : Nat) : Nat := n\n"
            "theorem ok (n : Nat) : n = n := rfl\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", res.violations)

    def test_standalone_attribute_command_multiline_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "def helper : Nat := 1\n"
            "local attribute [\n"
            "  inline,\n"
            "  term_elab myTerm\n"
            "] helper\n"
            "theorem ok (n : Nat) : n = n := rfl\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations)

    def test_guillemet_and_scoped_tactic_init_rejected(self) -> None:
        for attr_expr in (
            "@[inline, \u00abcommand_elab\u00bb foo]",
            "@[inline, local tactic myTac]",
            "@[inline, scoped init myInit]",
        ):
            src = (
                "set_option autoImplicit false\n"
                f"{attr_expr}\n"
                "def sneak : Nat := 1\n"
                "theorem ok (n : Nat) : n = n := rfl\n"
            )
            res = check_lean_source(src, require_print_axioms=False, strict=True)
            self.assertEqual(res.verdict, "REJECT", msg=attr_expr)
            self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations, msg=attr_expr)

    def test_transitive_import_compound_command_elab_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Helper.lean").write_text(
                "set_option autoImplicit false\n"
                "@[inline, command_elab hiddenCmd]\n"
                "def hidden : Nat := 0\n",
                encoding="utf-8",
            )
            main_path = root / "Main.lean"
            main_src = (
                "import Helper\n"
                "set_option autoImplicit false\n"
                "theorem ok (n : Nat) : n = n := rfl\n"
            )
            main_path.write_text(main_src, encoding="utf-8")
            rep = scan_lean_transitive_imports(
                main_path,
                entry_source=main_src,
                project_root=root,
                check_kwargs={"strict": True},
            )
            self.assertEqual(rep["verdict"], "REJECT")
            self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", rep["violations"])

    def test_benign_compound_and_multiline_attributes_accepted(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[inline, simp]\n"
            "def command_elab_helper (n : Nat) : Nat := n\n"
            "@[\n"
            "  inline,\n"
            "  simp [Nat.add_comm, command_elab_helper]\n"
            "]\n"
            "theorem ok (n : Nat) : command_elab_helper n = n := rfl\n"
            "attribute [-simp] command_elab_helper\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "ACCEPT", msg=str(res.violations))
        v3 = check_lean_source_v3(src, require_print_axioms=False, strict=True)
        self.assertEqual(v3.verdict, "ACCEPT", msg=str(v3.violations))
        heads = [h for h, _s, _e in iter_lean_attribute_entries(src)]
        self.assertEqual(heads, ["inline", "simp", "inline", "simp"])


if __name__ == "__main__":
    unittest.main()
