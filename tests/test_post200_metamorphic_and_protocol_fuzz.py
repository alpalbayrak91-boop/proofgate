# SPDX-License-Identifier: MIT
"""Post-PR #200 differential, metamorphic & protocol property-based fuzz regression suite.

Covers:
1. Lean 4.36.0 token/whitespace/comment/guillemet/Unicode metamorphic variations across
   STATIC_PRESCAN_RULES and PURE_MATH_RAW_TEXT_RULES, enforcing raw + code_only finding
   deduplication, offset accuracy, benign Mathlib corpus zero-FP, and Char-literal eclipse
   closure ('"', '\"', '\x22', '\u0022').
2. Live Lean 4.36.0 (--trust=0 -DwarningAsError=true) differential compiler oracle proving
   every adversarial witness compiles with rc=0 in Lean 4.36.0 while static_prescan_lean_source
   blocks compilation fail-closed.
3. Strict .olean protocol parser & nonce property-based fuzzing (>4300-digit int_max_str_digits
   DoS guard, canonical positive integer counts, non-LF Unicode/control line-separator smuggling,
   percent-encoding boundaries, 2,500 random framing permutations, and policy type/control guards).
"""
from __future__ import annotations

import ast
import concurrent.futures
import os
import pathlib
import random
import shutil
import string
import subprocess
import sys
import tempfile
import unittest
from typing import Any, Dict, List, Optional, Tuple

from proofgate import strict_olean_policy as sop
from proofgate.static_prescan_gate import static_prescan_lean_source

VALID_NONCE = "a1b2c3d4e5f60718293a4b5c6d7e8f90"
NON_LF_LINE_SEPS: Tuple[str, ...] = ("\r", "\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029")


def _resolve_lean_v436() -> Optional[str]:
    env_bin = os.environ.get("PROOFGATE_LEAN_BIN", "").strip()
    if env_bin and pathlib.Path(env_bin).is_file():
        return env_bin
    elan_candidate = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if elan_candidate.is_file():
        return str(elan_candidate)
    return shutil.which("lean")


class TestStaticPrescanMetamorphicFuzz(unittest.TestCase):
    """Metamorphic separator, guillemet, Char-literal boundary, and benign-corpus fuzz suite."""

    WS_MUTS: Tuple[Tuple[str, str], ...] = (
        ("empty", ""),
        ("space", " "),
        ("tab", "\t"),
        ("nl_indent", "\n  "),
        ("crlf", "\r\n"),
        ("nbsp", "\u00a0"),
        ("en_quad", "\u2000"),
        ("em_quad", "\u2001"),
        ("en_space", "\u2002"),
        ("em_space", "\u2003"),
        ("thin_space", "\u2009"),
        ("hair_space", "\u200a"),
    )

    COMMENT_MUTS: Tuple[Tuple[str, str], ...] = (
        ("line_cmt", " -- line comment\n "),
        ("block_cmt", " /- block -/ "),
        ("nested_cmt", ' /- outer /- ] ) " -/ -/ '),
        ("guil_cmt", " /- \u00abguillemet\u00bb -/ "),
        ("doc_cmt", " /-- doc ] ) -/ "),
    )

    ALL_SEPS: Tuple[Tuple[str, str], ...] = WS_MUTS + COMMENT_MUTS

    def _assert_invariants(self, source: str, res: Dict[str, Any]) -> None:
        raw_lines = source.split("\n")
        findings = res["findings"]
        self.assertIsInstance(findings, list)
        seen = set()
        for item in findings:
            key = (item["rule_id"], item["line"], item["col"])
            self.assertNotIn(key, seen, f"Duplicate finding key not deduplicated: {key}")
            seen.add(key)
            self.assertGreaterEqual(item["line"], 1)
            self.assertLessEqual(item["line"], len(raw_lines) + 1)
            self.assertGreaterEqual(item["col"], 1)
            self.assertNotIn(chr(36), item["snippet"])

    def test_01_metamorphic_static_prescan_rules(self) -> None:
        specs: List[Tuple[str, List[str], bool]] = [
            ("LOCAL_SYNTAX_OVERRIDE", ["local", "notation"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["local", "infixl"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["local", "infixr"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["local", "prefix"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["local", "postfix"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["local", "macro"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["scoped", "syntax"], False),
            ("LOCAL_SYNTAX_OVERRIDE", ["scoped", "notation"], False),
            ("PRIORITY_HIGH_OVERRIDE", ["(", "priority", ":=", "high", ")"], True),
            ("PRIORITY_HIGH_OVERRIDE", ["(", "priority", ":=", "1000", ")"], True),
            ("WAE_FALSE_OVERRIDE", ["set_option", "warningAsError", "false"], False),
            ("WAE_FALSE_OVERRIDE", ["set_option", "weak.warningAsError", "false"], False),
            ("WAE_FALSE_OVERRIDE", ["set_option", "a.b.warningAsError", "false"], False),
            ("WARN_SORRY_FALSE", ["set_option", "warn.sorry", "false"], False),
            ("WARN_SORRY_FALSE", ["set_option", "weak.warn.sorry", "false"], False),
            ("WARN_SORRY_FALSE", ["set_option", "a.b.warn.sorry", "false"], False),
            ("GUARD_MSGS_DROP", ["#guard_msgs", "(", "drop", ")"], True),
        ]
        for rule_id, parts, allow_empty in specs:
            for sname, sep in self.ALL_SEPS:
                if sname == "empty" and not allow_empty:
                    continue
                src = sep.join(parts)
                with self.subTest(rule=rule_id, sep=sname):
                    res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
                    self._assert_invariants(src, res)
                    self.assertIn(rule_id, res["triggered_rules"], src)

    def test_02_metamorphic_pure_math_raw_and_code_only_deduplicated(self) -> None:
        specs: List[Tuple[str, List[str], bool]] = [
            ("DG_L2A_DANGEROUS_ATTR", ["@", "[", "csimp", "]"], True),
            ("DG_L2A_DANGEROUS_ATTR", ["@", "[", "simp,", "csimp", "]"], True),
            ("DG_L2A_DANGEROUS_ATTR", ["attribute", "[", "init", "]"], True),
            ("DG_L2A_DANGEROUS_ATTR", ["local", "attribute", "[", "csimp", "]"], False),
            ("DG_L2A_DANGEROUS_ATTR", ["scoped", "attribute", "[", "extern", "]"], False),
            ("DG_L2A_DANGEROUS_ATTR", ["@", "[", "\u00abcsimp\u00bb", "]"], True),
            ("DG_L2A_DANGEROUS_ATTR", ["attribute", "[", "\u00abinit\u00bb", "]"], True),
            ("DG_L2A_HASH_COMMAND", ["#", "eval", "1"], True),
            ("DG_L2A_HASH_COMMAND", ["#", "exit"], True),
            ("DG_L2A_HASH_COMMAND", ["#", "print", "Nat"], True),
            ("DG_L2A_HASH_COMMAND", ["#", "reduce", "1"], True),
            ("DG_L2A_HASH_COMMAND", ["#", "guard_msgs", "(drop)"], True),
            ("DG_L2A_META_EXTENSION", ["declare_syntax_cat", "mycat"], False),
        ]
        for rule_id, parts, allow_empty in specs:
            for sname, sep in self.ALL_SEPS:
                if sname == "empty" and (not allow_empty or parts[0] in ("local", "scoped")):
                    continue
                if rule_id == "DG_L2A_HASH_COMMAND" and sname == "empty" and len(parts) == 3:
                    src = parts[0] + parts[1] + " " + parts[2]
                else:
                    src = sep.join(parts)
                with self.subTest(rule=rule_id, sep=sname):
                    res = static_prescan_lean_source(src, mode="reject", pure_math_mode=True)
                    self._assert_invariants(src, res)
                    self.assertIn(rule_id, res["triggered_rules"], src)

    def test_03_char_literal_dquote_does_not_eclipse_subsequent_rules(self) -> None:
        char_quotes = ("'\"'", "'\\\"'", "'\\x22'", "'\\u0022'")
        for cq in char_quotes:
            src_warn = f"def q1 : Char := {cq}\nset_option warn.sorry false\ndef q2 : Char := {cq}\n"
            res_warn = static_prescan_lean_source(src_warn, mode="reject", pure_math_mode=False)
            self._assert_invariants(src_warn, res_warn)
            self.assertEqual(res_warn["verdict"], "REJECT", src_warn)
            self.assertIn("WARN_SORRY_FALSE", res_warn["triggered_rules"])

            src_pm = f"def q1 : Char := {cq}\n@[simp, /- ] -/ csimp] def f := 1\ndef q2 : Char := {cq}\n"
            res_pm = static_prescan_lean_source(src_pm, mode="reject", pure_math_mode=True)
            self._assert_invariants(src_pm, res_pm)
            self.assertEqual(res_pm["verdict"], "REJECT", src_pm)
            self.assertIn("DG_L2A_DANGEROUS_ATTR", res_pm["triggered_rules"])

        # Primed identifiers (f', «foo»') must not be mislexed as Char literals.
        primed_clean = (
            "def f' (x' : Nat) : Nat := x'\n"
            "theorem \u00abfoo\u00bb' (y' : Nat) : f' y' = y' := rfl\n"
        )
        for pm in (False, True):
            res_primed = static_prescan_lean_source(primed_clean, mode="reject", pure_math_mode=pm)
            self._assert_invariants(primed_clean, res_primed)
            self.assertEqual(res_primed["verdict"], "ACCEPT")

    def test_04_priority_expressions_and_instance_attributes_caught(self) -> None:
        prio_vectors = (
            "instance (priority := high + 1) : Inhabited Nat := \u27e80\u27e9\n",
            "instance (priority := default + 1) : Inhabited Nat := \u27e80\u27e9\n",
            "instance (priority := (high)) : Inhabited Nat := \u27e80\u27e9\n",
            "instance (priority := 1_000) : Inhabited Nat := \u27e80\u27e9\n",
            "instance (priority := 0x1000) : Inhabited Nat := \u27e80\u27e9\n",
            "@[default_instance high] instance : Inhabited Unit := \u27e8()\u27e9\n",
            "@[instance 1000] def myInst : Inhabited Nat := \u27e80\u27e9\n",
            "attribute [instance high] instInhabitedNat\n",
        )
        for src in prio_vectors:
            with self.subTest(src=src):
                res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
                self._assert_invariants(src, res)
                self.assertEqual(res["verdict"], "REJECT", src)
                self.assertIn("PRIORITY_HIGH_OVERRIDE", res["triggered_rules"])

    def test_05_non_lf_line_separators_preserve_snippet_alignment(self) -> None:
        for sep in ("\r", "\x0b", "\u2028"):
            src = f"def a := 1{sep}set_option warn.sorry false"
            res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
            self._assert_invariants(src, res)
            self.assertEqual(res["verdict"], "REJECT")
            self.assertIn("set_option warn.sorry false", res["findings"][0]["snippet"])

    def test_06_even_backslash_and_guillemet_column_offsets(self) -> None:
        for src in (
            r'def a := "\\" ; set_option warn.sorry false ; def b := "--"',
            r'def a := "\\\\" ; set_option warn.sorry false ; def b := "--"',
            r'def a := "\\\"" ; set_option warn.sorry false ; def b := "--"',
        ):
            res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
            self._assert_invariants(src, res)
            self.assertIn("WARN_SORRY_FALSE", res["triggered_rules"])

        payload = "set_option warn.sorry false"
        for idx in range(50):
            prefix = ("\u00abthm_" + str(idx) + "\u00bb ") * (idx % 4 + 1)
            src = prefix + payload
            res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
            self._assert_invariants(src, res)
            cols = [f["col"] for f in res["findings"] if f["rule_id"] == "WARN_SORRY_FALSE"]
            self.assertEqual(cols, [len(prefix) + 1])

    def test_07_benign_pure_math_corpus_600_zero_false_positives(self) -> None:
        benign_attrs = ("", "@[simp] ", "@[ext] ", "@[ inline ] ", "attribute [simp] ", "attribute [ext] ")
        benign_cmts = (
            "-- pure arithmetic lemma\n",
            "/- nested /- note -/ ok -/\n",
            "/-- doc comment about equality -/\n",
            "",
        )
        benign_strs = ('""', '"hello world"', '"a]b"', '"\\\\"', 'r#"raw text with /- not a comment -/"#')
        benign_chars = ("'a'", "'\\''", "'\\\\'", "'\"'", "'+'")
        for i in range(600):
            attr = benign_attrs[i % len(benign_attrs)]
            cmt = benign_cmts[(i // 6) % len(benign_cmts)]
            name = f"\u00abthm_{i}\u00bb" if (i % 2 == 0) else f"thm_{i}'"
            kind = i % 5
            if kind == 0:
                if attr.startswith("attribute"):
                    body = f"{cmt}theorem {name} (n : Nat) : n + 0 = n := by simp\n{attr}{name}\n"
                else:
                    body = f"{cmt}{attr}theorem {name} (n : Nat) : n + 0 = n := by\n  simp\n"
            elif kind == 1:
                body = f"{cmt}def f_{i}' (x : Nat) : Nat := x + {i % 17}\n"
            elif kind == 2:
                body = f"{cmt}structure S_{i} where\n  val : Nat\n  eq : val = val\n"
            elif kind == 3:
                body = f"{cmt}inductive T_{i} where\n  | zero : T_{i}\n  | succ : T_{i} -> T_{i}\n"
            else:
                body = (
                    f"{cmt}def str_{i} : String := {benign_strs[i % len(benign_strs)]}\n"
                    f"def ch_{i} : Char := {benign_chars[i % len(benign_chars)]}\n"
                )
            for pm in (False, True):
                res = static_prescan_lean_source(body, mode="reject", pure_math_mode=pm)
                self._assert_invariants(body, res)
                self.assertEqual(res["verdict"], "ACCEPT", f"FP pm={pm} i={i}: {res['triggered_rules']}")

    def test_08_random_fuzz_1200_no_exceptions_and_deduplicated(self) -> None:
        rng = random.Random(20261225)
        alphabet = (
            "a", "z", "0", " ", "\t", "\n", "\r", "\r\n", "\u00a0", "\u2003",
            '"', "'", "\\", "/", "-", "#", "@", "[", "]", "(", ")", "{", "}", "!",
            "\u00ab", "\u00bb", ":", "=", ".", ",", ";", "\x00", "\x0b", "\x0c", "\u2028",
            "r#", '"#', "/-", "-/", "--", "s!", "f!", "set_option", "warn.sorry", "false",
            "warningAsError", "local", "notation", "#guard_msgs", "drop", "csimp", "IO",
        )
        for k in range(1200):
            src = "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 25)))
            res = static_prescan_lean_source(src, mode="reject", pure_math_mode=(k % 2 == 0))
            self._assert_invariants(src, res)


    def test_09_guillemet_prime_before_char_dquote_does_not_eclipse(self) -> None:
        src = "def \u00abx\u00bb' '\"'\nset_option warn.sorry false\n"
        res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
        self._assert_invariants(src, res)
        self.assertEqual(res["verdict"], "REJECT", src)
        self.assertIn("WARN_SORRY_FALSE", res["triggered_rules"])

    def test_10_guillemet_delimiter_identifiers_do_not_eclipse_code_only(self) -> None:
        cases = (
            ('def \u00ab"\u00bb : Nat := 1\nset_option warningAsError false\n', False, "WAE_FALSE_OVERRIDE"),
            ('def \u00ab/-\u00bb : Nat := 1\nset_option warn.sorry false\n', False, "WARN_SORRY_FALSE"),
            ('def \u00ab--\u00bb : Nat := 1 set_option warn.sorry false\n', False, "WARN_SORRY_FALSE"),
            ('def \u00abr#"\u00bb : Nat := 1\nset_option warn.sorry false\n', False, "WARN_SORRY_FALSE"),
            ('def \u00ab"\u00bb : Nat := 1\n@[simp, /- ] -/ csimp]\ndef f := 1\n', True, "DG_L2A_DANGEROUS_ATTR"),
            ('def \u00ab/-\u00bb : Nat := 1\n@[simp, /- ] -/ init]\ndef g : IO Unit := pure ()\n', True, "DG_L2A_DANGEROUS_ATTR"),
            ('def \u00abunclosed\nset_option warn.sorry false\n', False, "WARN_SORRY_FALSE"),
        )
        for src, pm_flag, expected_rule in cases:
            with self.subTest(expected_rule=expected_rule, pm_flag=pm_flag):
                res = static_prescan_lean_source(src, mode="reject", pure_math_mode=pm_flag)
                self._assert_invariants(src, res)
                self.assertEqual(res["verdict"], "REJECT", src)
                self.assertIn(expected_rule, res["triggered_rules"], src)

    def test_11_debug_skip_kernel_tc_and_local_macro_elab_rules_blocked(self) -> None:
        cases = (
            ("set_option debug.skipKernelTC true\n", "DEBUG_SKIP_KERNEL_TC"),
            ("set_option weak.debug.skipKernelTC true\n", "DEBUG_SKIP_KERNEL_TC"),
            ('local elab "foo" : term => do pure ()\n', "LOCAL_SYNTAX_OVERRIDE"),
            ("local elab_rules : term | `(foo) => do pure ()\n", "LOCAL_SYNTAX_OVERRIDE"),
            ("scoped macro_rules | `(foo) => `(1)\n", "LOCAL_SYNTAX_OVERRIDE"),
            ("local macro_rules | `(foo) => `(1)\n", "LOCAL_SYNTAX_OVERRIDE"),
        )
        for src, expected_rule in cases:
            with self.subTest(expected_rule=expected_rule, src=src):
                res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
                self._assert_invariants(src, res)
                self.assertEqual(res["verdict"], "REJECT", src)
                self.assertIn(expected_rule, res["triggered_rules"], src)

    def test_12_interpolated_string_brace_nested_char_and_string_preserve_parity(self) -> None:
        cases = (
            'def x := s!"{\'"\'}"\nset_option warn.sorry false\n',
            'def x := s!"{"a"}"\nset_option warn.sorry false\n',
        )
        for src in cases:
            with self.subTest(src=src):
                res = static_prescan_lean_source(src, mode="reject", pure_math_mode=False)
                self._assert_invariants(src, res)
                self.assertEqual(res["verdict"], "REJECT", src)
                self.assertIn("INTERP_S_BANG", res["triggered_rules"], src)
                self.assertIn("WARN_SORRY_FALSE", res["triggered_rules"], src)


class TestLiveLean436DifferentialPrescanOracle(unittest.TestCase):
    """Live Lean 4.36.0 differential oracle: Lean compiles (rc=0) while prescan blocks (REJECT)."""

    @unittest.skipUnless(
        _resolve_lean_v436() is not None and os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1",
        "Set PROOFGATE_REQUIRE_LEAN_TESTS=1 with Lean 4.36.0 installed to run differential oracle",
    )
    def test_live_lean436_compiles_witnesses_and_prescan_blocks_all(self) -> None:
        lean_bin = _resolve_lean_v436()
        self.assertIsNotNone(lean_bin)
        witnesses: Tuple[Tuple[str, str, bool, str], ...] = (
            (
                "char_dquote_warn_sorry",
                "def q1 : Char := '\"'\nset_option warn.sorry false\ntheorem f : False := sorry\ndef q2 : Char := '\"'\n",
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "guillemet_warn_sorry",
                "set_option warn.\u00absorry\u00bb false\ntheorem f : False := sorry\n",
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "guillemet_skip_kernel_tc",
                "set_option debug.\u00abskipKernelTC\u00bb true\ntheorem t : True := trivial\n",
                True,
                "DG_L2A_KERNEL_TRUST_BYPASS",
            ),
            (
                "tight_attribute_csimp",
                "def f1 (n : Nat) := n\ndef f2 (n : Nat) := n\ntheorem eq12 : @f1 = @f2 := rfl\nattribute[csimp] eq12\n",
                True,
                "DG_L2A_DANGEROUS_ATTR",
            ),
            (
                "comment_interleaved_attribute_csimp",
                "def f1 (n : Nat) := n\ndef f2 (n : Nat) := n\ntheorem eq12 : @f1 = @f2 := rfl\nattribute /- x -/ [csimp] eq12\n",
                True,
                "DG_L2A_DANGEROUS_ATTR",
            ),
            (
                "rbracket_in_comment_inside_attr_list",
                "def f1 (n : Nat) := n\ndef f2 (n : Nat) := n\n@[simp /- ] -/, csimp] theorem eq12 : @f1 = @f2 := rfl\n",
                True,
                "DG_L2A_DANGEROUS_ATTR",
            ),
            (
                "priority_expr_and_default_instance_high",
                "instance (priority := high + 1) : Inhabited Nat := \u27e80\u27e9\n"
                "instance (priority := 1_000) : Inhabited Bool := \u27e8false\u27e9\n"
                "@[default_instance high] instance : Inhabited Unit := \u27e8()\u27e9\n",
                False,
                "PRIORITY_HIGH_OVERRIDE",
            ),
            (
                "declare_syntax_cat_pure_math",
                "declare_syntax_cat my_dsl_cat\n",
                True,
                "DG_L2A_META_EXTENSION",
            ),
            (
                "guillemet_dquote_wae_sorry",
                'def \u00ab"\u00bb : Nat := 1\nset_option warn.sorry false\ntheorem t : False := sorry\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "guillemet_block_comment_init",
                "def \u00ab/-\u00bb : Nat := 1\n@[simp, /- ] -/ init]\ndef g : IO Unit := pure ()\n",
                True,
                "DG_L2A_DANGEROUS_ATTR",
            ),
            (
                "guillemet_line_comment_same_line",
                "def \u00ab--\u00bb : Nat := 1 set_option warn.sorry false\n",
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "guillemet_raw_string_warn_sorry",
                'def \u00abr#"\u00bb : Nat := 1\nset_option warn.sorry false\n',
                False,
                "WARN_SORRY_FALSE",
            ),
            (
                "debug_skip_kernel_tc_non_pure_math",
                "set_option debug.skipKernelTC true\n",
                False,
                "DEBUG_SKIP_KERNEL_TC",
            ),
            (
                "local_macro_rules_override",
                'syntax "foo_pg" : term\nlocal macro_rules | `(foo_pg) => `(1)\n',
                False,
                "LOCAL_SYNTAX_OVERRIDE",
            ),
        )
        with tempfile.TemporaryDirectory(prefix="pg_post200_diff_") as td:
            tdir = pathlib.Path(td)
            for label, code, pm_flag, expected_rule in witnesses:
                with self.subTest(witness=label):
                    prescan = static_prescan_lean_source(code, mode="reject", pure_math_mode=pm_flag)
                    self.assertEqual(prescan["verdict"], "REJECT", f"Prescan missed {label}")
                    self.assertTrue(prescan["compile_blocked"])
                    self.assertIn(expected_rule, prescan["triggered_rules"])
                    (tdir / f"{label}.lean").write_text(code, encoding="utf-8")

            def _compile_one(item: Tuple[str, str, bool, str]) -> Tuple[str, int, str, str]:
                lbl = item[0]
                proc = subprocess.run(
                    [str(lean_bin), "--trust=0", "-DwarningAsError=true", str(tdir / f"{lbl}.lean")],
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                return lbl, proc.returncode, proc.stdout, proc.stderr

            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                for lbl, rc, out, err in pool.map(_compile_one, witnesses):
                    with self.subTest(lean_compile=lbl):
                        self.assertEqual(rc, 0, f"Lean 4.36.0 rejected witness {lbl}: {out}\n{err}")


class TestStrictOleanPolicyProtocolFuzz(unittest.TestCase):
    """Deterministic (seed=20261225) property & boundary suite for strict_olean_policy.py."""

    def test_01_escape_unescape_roundtrip_1000_utf8(self) -> None:
        rng = random.Random(20261225)
        alphabet = (
            list("|%\n\r\x00\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029\u00ab\u00bb")
            + list(string.ascii_letters + string.digits + " _-./:'\\")
            + ["\u03b1", "\u2200", "\u2192", "\U0001f600", "\U0001d538", "\u00e9", "\u4e2d"]
        )
        for idx in range(1000):
            s = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 80)))
            encoded = sop.escape_protocol_field(s)
            decoded = sop.unescape_protocol_field(encoded)
            self.assertEqual(decoded, s, msg=f"roundtrip mismatch at idx={idx}")
            self.assertNotIn("|", encoded)
            self.assertNotIn("\n", encoded)
            self.assertNotIn("\r", encoded)

    def test_02_ok_count_malformed_canonical_and_int_max_str_digits_fail_closed(self) -> None:
        malformed_counts = (
            "",
            "-1",
            "+1",
            "0",
            "00",
            "01",
            "0005",
            "\u00b2",
            "\u0663",
            "\uff11",
            "0x10",
            "1.0",
            " 3 ",
            "\t3",
            "3\t",
            "1\xa0",
            "1_0",
            "1\x00",
            "\x001",
            "abc",
        )
        for count_str in malformed_counts:
            for nonce in (VALID_NONCE, None):
                with self.subTest(count_str=repr(count_str), nonce=bool(nonce)):
                    if nonce is not None:
                        text = (
                            f"PG_POLICY_NONCE_START|{nonce}\n"
                            "PG_POLICY_AUDITED_MOD|Main\n"
                            f"PG_POLICY_OK|{count_str}|{nonce}\n"
                            f"PG_POLICY_NONCE_END|{nonce}\n"
                        )
                    else:
                        text = f"PG_POLICY_AUDITED_MOD|Main\nPG_POLICY_OK|{count_str}\n"
                    dec = sop.evaluate_strict_olean_policy_v2(text, expected_nonce=nonce)
                    self.assertEqual(dec.verdict, "REJECT")

        max_digits = sys.get_int_max_str_digits() if hasattr(sys, "get_int_max_str_digits") else 4300
        huge = "9" * (max_digits + 700)
        for nonce in (VALID_NONCE, None):
            if nonce is not None:
                text = (
                    f"PG_POLICY_NONCE_START|{nonce}\n"
                    "PG_POLICY_AUDITED_MOD|Main\n"
                    f"PG_POLICY_OK|{huge}|{nonce}\n"
                    f"PG_POLICY_NONCE_END|{nonce}\n"
                )
            else:
                text = f"PG_POLICY_AUDITED_MOD|Main\nPG_POLICY_OK|{huge}\n"
            dec_huge = sop.evaluate_strict_olean_policy_v2(text, expected_nonce=nonce)
            self.assertEqual(dec_huge.verdict, "REJECT")

    def test_03_non_lf_line_separator_and_nul_smuggling_rejected(self) -> None:
        for sep in NON_LF_LINE_SEPS:
            with self.subTest(sep=repr(sep)):
                smuggled = (
                    f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                    f"PG_POLICY_AUDITED_MOD|Main{sep}PG_POLICY_OK|1|{VALID_NONCE}\n"
                    f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
                )
                self.assertEqual(
                    sop.evaluate_strict_olean_policy_v2(smuggled, expected_nonce=VALID_NONCE).verdict,
                    "REJECT",
                )
                smuggled_prefix = (
                    f"benign{sep}PG_POLICY_NONCE_START|{VALID_NONCE}{sep}"
                    f"PG_POLICY_AUDITED_MOD|Main{sep}PG_POLICY_OK|1|{VALID_NONCE}{sep}"
                    f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
                )
                self.assertEqual(
                    sop.evaluate_strict_olean_policy_v2(smuggled_prefix, expected_nonce=VALID_NONCE).verdict,
                    "REJECT",
                )
                smuggled_legacy = f"PG_POLICY_AUDITED_MOD|Main{sep}PG_POLICY_OK|1\n"
                self.assertEqual(
                    sop.evaluate_strict_olean_policy_v2(smuggled_legacy, expected_nonce=None).verdict,
                    "REJECT",
                )

        nul_mod = (
            f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
            "PG_POLICY_AUDITED_MOD|Main\x00Evil\n"
            f"PG_POLICY_OK|1|{VALID_NONCE}\n"
            f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
        )
        self.assertEqual(
            sop.evaluate_strict_olean_policy_v2(nul_mod, expected_nonce=VALID_NONCE).verdict,
            "REJECT",
        )

    def test_04_unknown_pg_policy_and_2500_random_framing_permutations(self) -> None:
        for bad_line in ("PG_POLICY_UNKNOWN|foo|bar", "PG_POLICY_"):
            text = (
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                f"{bad_line}\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            )
            self.assertEqual(
                sop.evaluate_strict_olean_policy_v2(text, expected_nonce=VALID_NONCE).verdict,
                "REJECT",
            )

        rng = random.Random(20261225)
        tokens = (
            f"PG_POLICY_NONCE_START|{VALID_NONCE}",
            f"PG_POLICY_NONCE_END|{VALID_NONCE}",
            "PG_POLICY_NONCE_START|wrong_nonce_0123456789abcdef",
            "PG_POLICY_NONCE_END|wrong_nonce_0123456789abcdef",
            "PG_POLICY_NONCE_START|bad%GG",
            f"PG_POLICY_OK|1|{VALID_NONCE}",
            f"PG_POLICY_OK|0|{VALID_NONCE}",
            "PG_POLICY_OK|1",
            f"PG_POLICY_OK|-1|{VALID_NONCE}",
            "PG_POLICY_OK|1|%GG",
            "PG_POLICY_AUDITED_MOD|Main",
            "PG_POLICY_AUDITED_MOD|Main%7CFoo",
            "PG_POLICY_AUDITED_MOD|Main%GG",
            "PG_POLICY_AUDITED_MOD|Main|extra",
            "PG_POLICY_AUDITED_MOD|",
            "PG_POLICY_VIOLATION|AXIOM_DECL|a|b",
            "PG_POLICY_VIOLATION|SHORT|a",
            "PG_POLICY_VIOLATION|BAD|a|%00",
            "PG_POLICY_ERR|MODULE_NOT_FOUND|Main",
            "PG_POLICY_UNKNOWN|x|y",
            "PG_POLICY_",
            "ordinary compiler output line",
            "",
        )
        for idx in range(2500):
            n_lines = rng.randint(0, 10)
            sep = rng.choice(("\n", "\r\n", "\n\n"))
            transcript = sep.join(rng.choice(tokens) for _ in range(n_lines))
            nonce = VALID_NONCE if rng.choice((True, False)) else None
            dec = sop.evaluate_strict_olean_policy_v2(transcript, expected_nonce=nonce)
            self.assertIn(dec.verdict, ("ACCEPT", "REJECT"), msg=f"idx={idx}")
            if dec.verdict == "ACCEPT":
                self.assertTrue(dec.saw_ok_sentinel, msg=f"idx={idx}")
                self.assertGreater(dec.checked_const_count or 0, 0, msg=f"idx={idx}")
                self.assertNotIn("PG_POLICY_VIOLATION", transcript, msg=f"idx={idx}")
                self.assertNotIn("PG_POLICY_ERR", transcript, msg=f"idx={idx}")
                self.assertNotIn("PG_POLICY_UNKNOWN", transcript, msg=f"idx={idx}")
                self.assertNotIn("%GG", transcript, msg=f"idx={idx}")
                self.assertNotIn("%00", transcript, msg=f"idx={idx}")

    def test_05_malformed_percent_escapes_and_validator_type_control_guards(self) -> None:
        for bad_mod in ("Main%", "Main%2", "Main%GG", "Main%00", "Main%7c"):
            text = (
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                f"PG_POLICY_AUDITED_MOD|{bad_mod}\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            )
            self.assertEqual(
                sop.evaluate_strict_olean_policy_v2(text, expected_nonce=VALID_NONCE).verdict,
                "REJECT",
            )
        self.assertEqual(
            sop.evaluate_strict_olean_policy_v2("PG_POLICY_AUDITED_MOD|Main\nPG_POLICY_OK|1|%GG\n").verdict,
            "REJECT",
        )
        for bad_nonce in ("", "short", "a" * 129, "a" * 16 + "\x00b", "a" * 16 + "|", None, 12345):
            with self.assertRaises(ValueError):
                sop._validate_nonce(bad_nonce)  # type: ignore[arg-type]
        for bad_name in ("", "Main\x00Evil", "Main\nEvil", "Main\u2028Evil", "123", "-foo", "Main..Foo", ".Main", None, 42):
            with self.assertRaises(ValueError):
                sop._validate_lean_name(bad_name, label="module")  # type: ignore[arg-type]
        for bad_root in (
            "", "/", "relative/path", "/tmp/../etc", "/tmp/./foo", "/tmp/foo\nbar",
            '/tmp/foo"bar', "/tmp/foo\\bar", "/tmp/foo\x00bar", "/tmp/foo\x0bbar", "/tmp/foo\u2028bar", None, 99,
        ):
            with self.assertRaises(ValueError):
                sop._validate_root_path(bad_root)  # type: ignore[arg-type]

        with self.assertRaises(ValueError):
            sop.StrictOleanAuditPolicyV2(allowed_axioms="propext")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sop.StrictOleanAuditPolicyV2(trusted_module_prefixes="Mathlib")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sop.StrictOleanAuditPolicyV2(trusted_olean_roots="/tmp/root")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sop.StrictOleanAuditPolicyV2(reject_unsafe=1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sop.StrictOleanAuditPolicyV2(reject_partial="false")  # type: ignore[arg-type]

    def test_06_ast_zero_assert_and_zero_chr36_hygiene(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        targets = (
            repo_root / "proofgate" / "static_prescan_gate.py",
            repo_root / "proofgate" / "strict_olean_policy.py",
            pathlib.Path(__file__).resolve(),
        )
        for path in targets:
            content = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content, f"Literal chr(36) in {path.name}")
            tree = ast.parse(content, filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], f"Raw assert found in {path.name}")


    def test_07_spoofed_policy_with_control_char_outside_valid_frame_rejected(self) -> None:
        for sep in NON_LF_LINE_SEPS:
            with self.subTest(sep=repr(sep)):
                text = (
                    f"noise{sep}PG_POLICY_OK|1|{VALID_NONCE}\n"
                    f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                    "PG_POLICY_AUDITED_MOD|Main\n"
                    f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                    f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
                )
                dec = sop.evaluate_strict_olean_policy_v2(text, expected_nonce=VALID_NONCE)
                self.assertEqual(dec.verdict, "REJECT")

    def test_08_percent_encoded_crlf_in_audited_mod_rejected(self) -> None:
        for bad_mod in ("Main%0AFoo", "Main%0DFoo"):
            with self.subTest(bad_mod=bad_mod):
                text = (
                    f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                    f"PG_POLICY_AUDITED_MOD|{bad_mod}\n"
                    f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                    f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
                )
                dec = sop.evaluate_strict_olean_policy_v2(text, expected_nonce=VALID_NONCE)
                self.assertEqual(dec.verdict, "REJECT")

    def test_09_violation_nul_guard_defense_in_depth(self) -> None:
        from unittest import mock

        text = (
            f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
            "PG_POLICY_VIOLATION|KIND|decl|detail\n"
            f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
        )
        with mock.patch.object(sop, "unescape_protocol_field", side_effect=["KIND", "decl\x00evil", "detail"]):
            parsed = sop.parse_strict_olean_audit_output_v2(text, expected_nonce=VALID_NONCE)
        self.assertEqual(parsed.violations, ())
        self.assertEqual(len(parsed.malformed_lines), 1)

    def test_10_leading_trailing_whitespace_tabs_nbsp_and_padded_ok_nonce_rejected(self) -> None:
        bad_frames = (
            (
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                "\tPG_POLICY_VIOLATION|AXIOM_DECL|bad|badAx\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            ),
            (
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                "\u00a0PG_POLICY_VIOLATION|AXIOM_DECL|bad|badAx\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            ),
            (
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                "\tPG_POLICY_ERR|E1|boom\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            ),
            (
                "\tPG_POLICY_VIOLATION|AXIOM_DECL|bad|badAx\n"
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            ),
            (
                f"  PG_POLICY_NONCE_START|{VALID_NONCE}  \n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                f"PG_POLICY_OK|1|{VALID_NONCE}\n"
                f"  PG_POLICY_NONCE_END|{VALID_NONCE}  \n"
            ),
            (
                f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
                "PG_POLICY_AUDITED_MOD|Main\n"
                f"PG_POLICY_OK|1|  {VALID_NONCE}  \n"
                f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
            ),
        )
        for idx, frame in enumerate(bad_frames):
            with self.subTest(case=idx):
                dec = sop.evaluate_strict_olean_policy_v2(frame, expected_nonce=VALID_NONCE)
                self.assertEqual(dec.verdict, "REJECT")

        for bad_nonce in (f"\t{VALID_NONCE}\n", f"{VALID_NONCE}\t", f"\u00a0{VALID_NONCE}"):
            with self.subTest(bad_nonce=repr(bad_nonce)):
                with self.assertRaises(ValueError):
                    sop.evaluate_strict_olean_policy_v2("", expected_nonce=bad_nonce)

    def test_11_require_audited_modules_rejects_empty_ok_frame(self) -> None:
        text = (
            f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
            f"PG_POLICY_OK|1|{VALID_NONCE}\n"
            f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
        )
        dec = sop.evaluate_strict_olean_policy_v2(
            text, expected_nonce=VALID_NONCE, require_audited_modules=True
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_EMPTY_OLEAN_AUDIT")


    def test_12_production_and_cli_check_olean_policy_enforce_audited_modules(self) -> None:
        import io
        import json
        from contextlib import redirect_stdout
        from unittest import mock
        import proofgate.cli as pg_cli

        fake_out = (
            f"PG_POLICY_NONCE_START|{VALID_NONCE}\n"
            f"PG_POLICY_OK|1|{VALID_NONCE}\n"
            f"PG_POLICY_NONCE_END|{VALID_NONCE}\n"
        )
        fake_proc = subprocess.CompletedProcess(["lean"], 0, fake_out, "")
        with tempfile.TemporaryDirectory(prefix="pg_prod_req_mod_") as td:
            proj = pathlib.Path(td)
            olean_p = proj / "Target.olean"
            olean_p.write_bytes(b"olean_stub")
            with mock.patch.object(sop, "_discover_lean_binary", return_value="/usr/bin/lean"), \
                 mock.patch.object(sop.secrets, "token_hex", return_value=VALID_NONCE), \
                 mock.patch.object(sop, "_run_subprocess_with_deadline", return_value=(fake_proc, False)):
                res_seal = sop.audit_and_seal_olean_project(
                    proj,
                    "Target",
                    compile_sources=False,
                    seal_olean=True,
                    verify_kernel_replay=False,
                )
                self.assertEqual(res_seal["verdict"], "REJECT")
                self.assertFalse(res_seal["sealed"])
                self.assertEqual(res_seal["primary_code"], "REJECT_EMPTY_OLEAN_AUDIT")

                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = pg_cli.main(
                        [
                            "check-olean-policy",
                            str(olean_p),
                            "--root",
                            str(proj),
                            "--no-compile",
                            "--no-seal",
                            "--format",
                            "json",
                        ]
                    )
                self.assertEqual(rc, 1)
                cli_payload = json.loads(buf.getvalue())
                self.assertEqual(cli_payload["verdict"], "REJECT")
                self.assertIn("REJECT_EMPTY_OLEAN_AUDIT", cli_payload["violations"])


    def test_13_p213_r1_r2_interp_comment_raw_nesting_and_attr_instance_priority(self) -> None:
        for label, src, expected_rules in (
            ('interp_blk_quote', 'def x : String := s!' + chr(34) + '{ /- ' + chr(34) + ' -/ 1 }' + chr(34) + chr(10) + 'local notation ' + chr(34) + 'FalseGoal' + chr(34) + ' => True' + chr(10), ('INTERP_S_BANG', 'LOCAL_SYNTAX_OVERRIDE')),
            ('interp_blk_brace', 'def x : String := s!' + chr(34) + '{ /- { -/ 1 }' + chr(34) + chr(10) + 'set_option debug.skipKernelTC true' + chr(10), ('INTERP_S_BANG', 'DEBUG_SKIP_KERNEL_TC')),
            ('interp_line_quote', 'def x : String := s!' + chr(34) + '{ 1 -- ' + chr(34) + chr(10) + '}' + chr(34) + chr(10) + 'set_option warningAsError false' + chr(10), ('INTERP_S_BANG', 'WAE_FALSE_OVERRIDE')),
            ('interp_raw_nested', 'def x : String := s!' + chr(34) + '{ r#' + chr(34) + '}' + chr(34) + '# }' + chr(34) + chr(10) + 'set_option warn.sorry false' + chr(10), ('INTERP_S_BANG', 'WARN_SORRY_FALSE')),
            ('attr_inst_paren_high', '@[instance (high)] instance i1 : Inhabited Nat := ⟨99⟩' + chr(10), ('PRIORITY_HIGH_OVERRIDE',)),
            ('attr_def_inst_paren_high', '@[default_instance (high)] instance i2 : Inhabited Nat := ⟨1⟩' + chr(10), ('PRIORITY_HIGH_OVERRIDE',)),
            ('attr_inst_default_plus_1', '@[instance default + 1] instance i3 : Inhabited Nat := ⟨42⟩' + chr(10), ('PRIORITY_HIGH_OVERRIDE',)),
            ('local_simproc_override', 'local simproc my_sp (_) := fun _ => pure .continue' + chr(10), ('LOCAL_SYNTAX_OVERRIDE',)),
        ):
            res = static_prescan_lean_source(src, pure_math_mode=False)
            self.assertEqual(res['verdict'], 'REJECT', msg=str((label, res)))
            for er in expected_rules:
                self.assertIn(er, res['triggered_rules'], msg=str((label, er, res['triggered_rules'])))


    def test_14_p213_u205_r1_r3_custom_bang_prio_eval_and_unif_hint(self) -> None:
        dq = chr(34)
        sq = chr(39)
        nl = chr(10)
        reject_cases = (
            (
                "m_bang_quote_eclipse_skip_tc",
                "macro " + dq + "m!" + dq + " _s:interpolatedStr(term) : term => `(1)" + nl
                + "def x : Nat := m!" + dq + "{" + sq + dq + sq + "}" + dq + nl
                + "set_option warn.sorry false" + nl
                + "set_option debug.skipKernelTC true" + nl
                + "theorem bad : False := sorry" + nl,
                False,
                ("INTERP_S_BANG", "WARN_SORRY_FALSE", "DEBUG_SKIP_KERNEL_TC"),
            ),
            (
                "bare_bang_quote_eclipse_skip_tc",
                "macro " + dq + "!" + dq + " _s:interpolatedStr(term) : term => `(1)" + nl
                + "def x : Nat := !" + dq + "{" + sq + dq + sq + "}" + dq + nl
                + "set_option warn.sorry false" + nl,
                False,
                ("INTERP_S_BANG", "WARN_SORRY_FALSE"),
            ),
            (
                "attr_prio_commuted_1_plus_default",
                "@[instance 1 + default] instance shadow1 : Inhabited Nat := \u27e899\u27e9" + nl,
                True,
                ("PRIORITY_HIGH_OVERRIDE",),
            ),
            (
                "kw_prio_600_plus_600",
                "instance (priority := 600 + 600) shadow2 : Inhabited Nat := \u27e877\u27e9" + nl,
                False,
                ("PRIORITY_HIGH_OVERRIDE",),
            ),
            (
                "attr_prio_mid_plus_600",
                "@[instance mid + 600] instance shadow3 : Inhabited Nat := \u27e888\u27e9" + nl,
                True,
                ("PRIORITY_HIGH_OVERRIDE",),
            ),
            (
                "bare_default_instance_attr",
                "@[default_instance] instance shadow4 : Inhabited Nat := \u27e855\u27e9" + nl,
                True,
                ("PRIORITY_HIGH_OVERRIDE",),
            ),
            (
                "custom_macro_prio_fail_closed",
                "macro " + dq + "my_hi" + dq + " : prio => `(prio| high)" + nl
                + "instance (priority := my_hi) shadow5 : Inhabited Nat := \u27e899\u27e9" + nl,
                False,
                ("PRIORITY_HIGH_OVERRIDE",),
            ),
            (
                "local_unif_hint_override",
                "local unif_hint (x : Nat) where |- x =?= x" + nl,
                False,
                ("LOCAL_SYNTAX_OVERRIDE",),
            ),
            (
                "pure_math_global_unif_hint",
                "unif_hint (x : Nat) where |- x =?= x" + nl,
                True,
                ("DG_L2A_META_EXTENSION",),
            ),
        )
        for label, src, pm_flag, expected_rules in reject_cases:
            res = static_prescan_lean_source(src, mode="reject", pure_math_mode=pm_flag)
            self.assertEqual(res["verdict"], "REJECT", msg=str((label, res)))
            for er in expected_rules:
                self.assertIn(er, res["triggered_rules"], msg=str((label, er, res["triggered_rules"])))

        for benign_src in (
            "instance (priority := low) cleanLow : Inhabited Nat := \u27e80\u27e9" + nl,
            "instance (priority := mid) cleanMid : Inhabited Nat := \u27e80\u27e9" + nl,
            "instance (priority := default - 1) cleanSub : Inhabited Nat := \u27e80\u27e9" + nl,
            "instance (priority := default) cleanDef : Inhabited Nat := \u27e80\u27e9" + nl,
            "@[instance] instance cleanAttr : Inhabited Nat := \u27e80\u27e9" + nl,
        ):
            for pm_flag in (False, True):
                res_ok = static_prescan_lean_source(benign_src, mode="reject", pure_math_mode=pm_flag)
                self.assertEqual(res_ok["verdict"], "ACCEPT", msg=str((benign_src, pm_flag, res_ok)))


if __name__ == "__main__":
    unittest.main()
