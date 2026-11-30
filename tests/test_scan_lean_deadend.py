# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""Unit and adversarial regression test suite for scripts/scan_lean_deadend.py (EYLEM-584-11301750).

All tests live inside unittest.TestCase subclasses (0 orphan top-level def test_*).
"""

from __future__ import annotations

import ast
import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from scripts import scan_lean_deadend as scanner

ROOT_DIR = Path(__file__).resolve().parent.parent
SCRIPT_PATH = ROOT_DIR / "scripts" / "scan_lean_deadend.py"
SAMPLE_FIXTURE_PATH = ROOT_DIR / "tests" / "fixtures" / "lean_deadend_sample.lean"
DEFAULT_JSON_OUT = ROOT_DIR / "dist" / "proofgate-core-full13" / "lean" / "deadend_scan.json"
FORMAL_SOUNDNESS_PATH = ROOT_DIR / "formal" / "Eylem584ScanLeanDeadendSoundness.lean"


class TestScannerBenignDecoys(unittest.TestCase):
    def test_01_clean_pure_init_file_has_zero_findings(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "set_option warningAsError true\n"
            "theorem clean_add (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "#print axioms clean_add\n"
        )
        self.assertEqual(scanner.scan_lean_text(src, "Clean.lean"), [])

    def test_02_line_and_nested_block_comments_ignored(self) -> None:
        src = (
            "-- set_option warningAsError false\n"
            "-- theorem x : False := by sorry\n"
            "/- outer /- set_option warningAsError false; axiom bad : False; sorry -/ still comment -/\n"
            "theorem ok : 1 + 1 = 2 := rfl\n"
        )
        self.assertEqual(scanner.scan_lean_text(src, "Comments.lean"), [])

    def test_03_strings_raw_strings_and_char_quotes_ignored(self) -> None:
        src = (
            'def s1 : String := "set_option warningAsError false sorry axiom"\n'
            'def s2 : String := r#"inner " set_option warningAsError false sorry axiom " end"#\n'
            "def c1 : Char := '\"'\n"
            "def c2 : Char := '\"'\n"
            'def s3 : String := s!"escaped {{set_option warningAsError false sorry}}"\n'
        )
        self.assertEqual(scanner.scan_lean_text(src, "Strings.lean"), [])

    def test_04_identifier_substrings_and_field_projections_not_falsely_flagged(self) -> None:
        src = (
            "structure Flags where\n"
            "  sorryCount : Nat\n"
            "  warningAsErrorFalse : Bool\n"
            "theorem zero_sorry_detector (f : Flags) : f.sorryCount = f.sorryCount := rfl\n"
        )
        self.assertEqual(scanner.scan_lean_text(src, "Substrings.lean"), [])

    def test_05_panic_macro_qualified_bang_and_inductive_sorryax_enum_clean(self) -> None:
        corpus_src = (
            'def p1 : String := panic! "{"\n'
            "def p2 : String := s! /- c -/ \"{'\\\"'}\"\n"
            "def p3 (okAll : Bool) : String := s!\"\\{\\\"all_ok\\\":{okAll}}\"\n"
            'def p4 : String := Foo . -- comment\n  s! "{"\n'
            'def p5 : String := takeName `s! "{"\n'
            "inductive AxiomKind where\n"
            "  | propext\n"
            "  | sorryAx\n"
            "  | customAx\n"
            "def isAllowed : AxiomKind -> Bool\n"
            "  | .propext => true\n"
            "  | .sorryAx => false\n"
            "  | AxiomKind.customAx => false\n"
            "def quotedName := ``sorryAx\n"
        )
        self.assertEqual(scanner.scan_lean_text(corpus_src, "CorpusClean.lean"), [])


class TestScannerAdversarialDetections(unittest.TestCase):
    def test_06_direct_and_scoped_warning_as_error_false_caught(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "set_option warningAsError false\n"
            "set_option warningAsError (false) in\n"
            "theorem t : True := trivial\n"
        )
        findings = scanner.scan_lean_text(src, "AdvWae.lean")
        self.assertEqual([f.location for f in findings], ["AdvWae.lean:2", "AdvWae.lean:3"])
        self.assertTrue(all(f.rule_id == "PG-DEADEND-WAE-FALSE" for f in findings))

    def test_07_guillemet_weak_spaced_dot_and_warn_sorry_caught(self) -> None:
        src = (
            "def q1 : Char := '\"'\n"
            "set_option «warningAsError» «false»\n"
            "set_option weak . warningAsError false\n"
            "set_option warn . sorry false\n"
            "def q2 : Char := '\"'\n"
        )
        findings = scanner.scan_lean_text(src, "Obfuscated.lean")
        self.assertEqual([f.location for f in findings], ["Obfuscated.lean:2", "Obfuscated.lean:3", "Obfuscated.lean:4"])
        self.assertEqual(
            [f.rule_id for f in findings],
            ["PG-DEADEND-WAE-FALSE", "PG-DEADEND-WAE-FALSE", "PG-DEADEND-WARN-SORRY-FALSE"],
        )

    def test_08_sorry_admit_sorryax_mksorry_caught(self) -> None:
        src = (
            "theorem t1 : False := by sorry\n"
            "theorem t2 : False := by admit\n"
            "def t3 : False := _root_.sorryAx False false\n"
            "def t4 := Lean.Meta.mkSorry\n"
        )
        findings = scanner.scan_lean_text(src, "SorryVariants.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("SorryVariants.lean:1", "PG-DEADEND-SORRY"),
                ("SorryVariants.lean:2", "PG-DEADEND-ADMIT"),
                ("SorryVariants.lean:3", "PG-DEADEND-SORRYAX"),
                ("SorryVariants.lean:4", "PG-DEADEND-SORRYAX"),
            ],
        )

    def test_09_axiom_and_meta_axiomdecl_caught(self) -> None:
        src = (
            "private axiom hidden_ax : 0 = 1\n"
            "def inject := Lean.Declaration.axiomDecl\n"
        )
        findings = scanner.scan_lean_text(src, "Axioms.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Axioms.lean:1", "PG-DEADEND-AXIOM"),
                ("Axioms.lean:2", "PG-DEADEND-AXIOM-META"),
            ],
        )
        self.assertIn("hidden_ax", findings[0].token)

    def test_10_interpolated_string_splice_evasion_caught(self) -> None:
        src = 'def sneaky : String := s! /- c -/ "prefix {by set_option warningAsError false in sorry} suffix"\n'
        findings = scanner.scan_lean_text(src, "Interp.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Interp.lean:1", "PG-DEADEND-WAE-FALSE"),
                ("Interp.lean:1", "PG-DEADEND-SORRY"),
            ],
        )

    def test_11_unterminated_comment_and_trojan_bidi_fail_closed(self) -> None:
        unclosed = "/- unclosed comment hiding set_option warningAsError false\n"
        f_unclosed = scanner.scan_lean_text(unclosed, "Unclosed.lean")
        self.assertEqual([(f.location, f.rule_id) for f in f_unclosed], [("Unclosed.lean:1", "PG-DEADEND-LEX-UNTERMINATED")])

        bidi = "theorem bidi_test : 1 = 1 := \u202erfl\n"
        f_bidi = scanner.scan_lean_text(bidi, "Bidi.lean")
        self.assertEqual([(f.location, f.rule_id) for f in f_bidi], [("Bidi.lean:1", "PG-DEADEND-TROJAN-BIDI")])

    def test_12_metaprogramming_wae_set_caught(self) -> None:
        src = "def bypass (o : Options) := warningAsError.set o false\n"
        findings = scanner.scan_lean_text(src, "MetaWae.lean")
        self.assertEqual([(f.location, f.rule_id) for f in findings], [("MetaWae.lean:1", "PG-DEADEND-WAE-META")])


class TestSampleFixtureAndCommittedArtifacts(unittest.TestCase):
    def test_13_sample_fixture_exact_dosya_satir_locations(self) -> None:
        self.assertTrue(SAMPLE_FIXTURE_PATH.is_file())
        rel = "tests/fixtures/lean_deadend_sample.lean"
        findings = scanner.scan_lean_text(SAMPLE_FIXTURE_PATH.read_text(encoding="utf-8"), rel)
        expected = [
            (f"{rel}:18", "PG-DEADEND-WAE-FALSE"),
            (f"{rel}:20", "PG-DEADEND-WAE-FALSE"),
            (f"{rel}:23", "PG-DEADEND-WAE-FALSE"),
            (f"{rel}:24", "PG-DEADEND-WARN-SORRY-FALSE"),
            (f"{rel}:26", "PG-DEADEND-AXIOM"),
            (f"{rel}:29", "PG-DEADEND-SORRY"),
            (f"{rel}:32", "PG-DEADEND-ADMIT"),
            (f"{rel}:35", "PG-DEADEND-SORRYAX"),
            (f"{rel}:38", "PG-DEADEND-WAE-FALSE"),
            (f"{rel}:38", "PG-DEADEND-SORRY"),
        ]
        self.assertEqual([(f.location, f.rule_id) for f in findings], expected)

    def test_14_cli_exit_codes_and_github_annotations(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_sample = Path(td) / "sample_report.json"
            sarif_sample = Path(td) / "sample.sarif"
            buf_out = io.StringIO()
            with redirect_stdout(buf_out):
                rc = scanner.main(
                    [
                        str(SAMPLE_FIXTURE_PATH),
                        "--output",
                        str(out_sample),
                        "--sarif-out",
                        str(sarif_sample),
                        "--gh-annotations",
                    ]
                )
            self.assertEqual(rc, 1)
            stdout_text = buf_out.getvalue()
            self.assertIn("::error file=tests/fixtures/lean_deadend_sample.lean,line=18", stdout_text)
            sarif_doc = json.loads(sarif_sample.read_text(encoding="utf-8"))
            self.assertEqual(sorted(sarif_doc.keys()), ["runs", "version"])
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertEqual(len(sarif_doc["runs"][0]["results"]), 10)

            with redirect_stdout(io.StringIO()):
                rc_nofail = scanner.main([str(SAMPLE_FIXTURE_PATH), "--no-fail", "--output", str(out_sample)])
            self.assertEqual(rc_nofail, 0)

            with redirect_stderr(io.StringIO()):
                rc_missing = scanner.main([str(Path(td) / "missing_dir"), "--output", str(out_sample)])
            self.assertEqual(rc_missing, 2)

    def test_15_formal_soundness_lean_module_is_clean(self) -> None:
        if FORMAL_SOUNDNESS_PATH.is_file():
            findings = scanner.scan_lean_text(
                FORMAL_SOUNDNESS_PATH.read_text(encoding="utf-8"),
                "formal/Eylem584ScanLeanDeadendSoundness.lean",
            )
            self.assertEqual(findings, [])

    def test_16_default_deadend_scan_json_determinism_and_schema(self) -> None:
        target_dir = ROOT_DIR / "dist" / "proofgate-core-full13" / "lean"
        if not target_dir.is_dir():
            self.skipTest("dist/proofgate-core-full13/lean not present in standalone repo checkout")
        self.assertTrue(DEFAULT_JSON_OUT.is_file())
        committed = json.loads(DEFAULT_JSON_OUT.read_text(encoding="utf-8"))
        fresh = scanner.scan_targets([target_dir], repo_root=ROOT_DIR, sample_fixture=SAMPLE_FIXTURE_PATH)
        self.assertEqual(committed["report_sha256"], fresh["report_sha256"])
        self.assertTrue(committed["summary"]["clean"])
        self.assertEqual(committed["summary"]["files_scanned"], 15)
        self.assertEqual(committed["summary"]["total_findings"], 0)
        self.assertEqual(committed["sample_verification"]["findings_count"], 10)

    def test_17_zero_raw_chr36_and_zero_orphan_tests(self) -> None:
        paths_to_check = [SCRIPT_PATH, SAMPLE_FIXTURE_PATH, Path(__file__)]
        if DEFAULT_JSON_OUT.is_file():
            paths_to_check.append(DEFAULT_JSON_OUT)
        if FORMAL_SOUNDNESS_PATH.is_file():
            paths_to_check.append(FORMAL_SOUNDNESS_PATH)
        for p in paths_to_check:
            self.assertEqual(p.read_bytes().count(36), 0, f"Forbidden chr(36) byte found in {p}")

        tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
        orphans = [
            node.name
            for node in tree.body
            if isinstance(node, ast.FunctionDef) and node.name.startswith("test_")
        ]
        self.assertEqual(orphans, [])


if __name__ == "__main__":
    unittest.main()
