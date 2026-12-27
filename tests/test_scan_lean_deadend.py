# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""Unit and adversarial regression test suite for scripts/scan_lean_deadend.py v2.0 (EYLEM-584-11301750).

All tests live inside unittest.TestCase subclasses (0 orphan top-level def test_*).
Compatible with Python 3.10, 3.11, and 3.12.
"""

from __future__ import annotations

import ast
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
SCRIPT_PATH = ROOT_DIR / "scripts" / "scan_lean_deadend.py"
SAMPLE_FIXTURE_PATH = ROOT_DIR / "tests" / "fixtures" / "lean_deadend_sample.lean"
DEFAULT_JSON_OUT = ROOT_DIR / "dist" / "proofgate-core-full13" / "lean" / "deadend_scan.json"
FORMAL_SOUNDNESS_PATH = ROOT_DIR / "formal" / "Eylem584ScanLeanDeadendSoundness.lean"

_SPEC = importlib.util.spec_from_file_location("scan_lean_deadend", SCRIPT_PATH)
if _SPEC is None or _SPEC.loader is None:
    raise RuntimeError(f"Unable to load {SCRIPT_PATH}")
scanner = importlib.util.module_from_spec(_SPEC)
sys.modules["scan_lean_deadend"] = scanner
_SPEC.loader.exec_module(scanner)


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
            "theorem zero_sorry_detector (f : Flags) : (f).sorryCount = f.sorryCount := rfl\n"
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

    def test_13_rt1_focusing_dot_before_sorry_admit_sorryax_caught(self) -> None:
        src = (
            "theorem rt1_a : False := by\n"
            "  . sorry\n"
            "theorem rt1_b : False := by\n"
            "  . admit\n"
            "def rt1_c : False :=\n"
            "  . sorryAx False false\n"
        )
        findings = scanner.scan_lean_text(src, "Rt1FocusDot.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt1FocusDot.lean:2", "PG-DEADEND-SORRY"),
                ("Rt1FocusDot.lean:4", "PG-DEADEND-ADMIT"),
                ("Rt1FocusDot.lean:6", "PG-DEADEND-SORRYAX"),
            ],
        )

    def test_14_rt2_inductive_state_leak_into_macro_syntax_quote_caught(self) -> None:
        src = (
            "inductive UnitTag : Type\n"
            "| mk : UnitTag\n"
            'macro "stealth_sorry" : tactic => `(tactic| sorry)\n'
            "theorem rt2_macro : False := by stealth_sorry\n"
        )
        findings = scanner.scan_lean_text(src, "Rt2MacroLeak.lean")
        self.assertEqual([(f.location, f.rule_id) for f in findings], [("Rt2MacroLeak.lean:3", "PG-DEADEND-SORRY")])

    def test_15_rt3_debug_by_as_sorry_zero_token_escape_caught(self) -> None:
        src = (
            "set_option debug.byAsSorry true\n"
            "set_option weak.debug.byAsSorry (Bool.true) in\n"
            "theorem rt3_sneak : 1 = 2 := by rfl\n"
        )
        findings = scanner.scan_lean_text(src, "Rt3ByAsSorry.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt3ByAsSorry.lean:1", "PG-DEADEND-DEBUG-BYASSORRY"),
                ("Rt3ByAsSorry.lean:2", "PG-DEADEND-DEBUG-BYASSORRY"),
            ],
        )

    def test_16_rt4_debug_skip_kernel_tc_caught(self) -> None:
        src = (
            "set_option debug.skipKernelTC true\n"
            "set_option «weak.debug.skipKernelTC» true in\n"
            "theorem rt4_probe : True := trivial\n"
        )
        findings = scanner.scan_lean_text(src, "Rt4SkipKernel.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt4SkipKernel.lean:1", "PG-DEADEND-SKIP-KERNEL-TC"),
                ("Rt4SkipKernel.lean:2", "PG-DEADEND-SKIP-KERNEL-TC"),
            ],
        )

    def test_17_rt5_spaced_dot_chains_and_multi_root_caught(self) -> None:
        src = (
            "set_option warningAsError Bool . false\n"
            "def m1 (o : Options) := warningAsError . set o false\n"
            "def m2 := Lean . Meta . mkSorry\n"
            "def m3 := Lean . Declaration . axiomDecl\n"
            "def m4 := _root_._root_.sorryAx False false\n"
        )
        findings = scanner.scan_lean_text(src, "Rt5Spaced.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt5Spaced.lean:1", "PG-DEADEND-WAE-FALSE"),
                ("Rt5Spaced.lean:2", "PG-DEADEND-WAE-META"),
                ("Rt5Spaced.lean:3", "PG-DEADEND-SORRYAX"),
                ("Rt5Spaced.lean:4", "PG-DEADEND-AXIOM-META"),
                ("Rt5Spaced.lean:5", "PG-DEADEND-SORRYAX"),
            ],
        )


class TestSampleFixtureAndCommittedArtifacts(unittest.TestCase):
    def test_18_sample_fixture_exact_dosya_satir_locations(self) -> None:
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
            (f"{rel}:41", "PG-DEADEND-SORRY"),
            (f"{rel}:45", "PG-DEADEND-SORRY"),
            (f"{rel}:47", "PG-DEADEND-DEBUG-BYASSORRY"),
            (f"{rel}:48", "PG-DEADEND-SKIP-KERNEL-TC"),
        ]
        self.assertEqual([(f.location, f.rule_id) for f in findings], expected)

    def test_19_cli_exit_codes_and_github_annotations(self) -> None:
        prev_cwd = os.getcwd()
        try:
            with tempfile.TemporaryDirectory() as td:
                out_sample = Path(td) / "sample_report.json"
                sarif_sample = Path(td) / "sample.sarif"

                os.chdir(ROOT_DIR)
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
                self.assertIn("::error file=tests/fixtures/lean_deadend_sample.lean,line=41", stdout_text)
                sarif_doc = json.loads(sarif_sample.read_text(encoding="utf-8"))
                self.assertEqual(sorted(sarif_doc.keys()), ["runs", "version"])
                self.assertEqual(sarif_doc["version"], "2.1.0")
                self.assertEqual(len(sarif_doc["runs"][0]["results"]), 14)

                parent_dir = ROOT_DIR.parent
                if parent_dir != ROOT_DIR:
                    os.chdir(parent_dir)
                    rel_from_parent = SAMPLE_FIXTURE_PATH.resolve().relative_to(parent_dir.resolve()).as_posix()
                    buf_parent = io.StringIO()
                    with redirect_stdout(buf_parent):
                        rc_parent = scanner.main(
                            [
                                str(SAMPLE_FIXTURE_PATH),
                                "--output",
                                str(Path(td) / "parent_report.json"),
                                "--gh-annotations",
                            ]
                        )
                    self.assertEqual(rc_parent, 1)
                    parent_out = buf_parent.getvalue()
                    self.assertIn(f"::error file={rel_from_parent},line=18", parent_out)
                    self.assertIn(f"::error file={rel_from_parent},line=41", parent_out)

                os.chdir(ROOT_DIR)
                with redirect_stdout(io.StringIO()):
                    rc_nofail = scanner.main([str(SAMPLE_FIXTURE_PATH), "--no-fail", "--output", str(out_sample)])
                self.assertEqual(rc_nofail, 0)

                with redirect_stderr(io.StringIO()):
                    rc_missing = scanner.main([str(Path(td) / "missing_dir"), "--output", str(out_sample)])
                self.assertEqual(rc_missing, 2)
        finally:
            os.chdir(prev_cwd)

    def test_20_formal_soundness_lean_module_is_clean(self) -> None:
        self.assertTrue(FORMAL_SOUNDNESS_PATH.is_file())
        findings = scanner.scan_lean_text(
            FORMAL_SOUNDNESS_PATH.read_text(encoding="utf-8"),
            "formal/Eylem584ScanLeanDeadendSoundness.lean",
        )
        self.assertEqual(findings, [])

    def test_21_default_deadend_scan_json_determinism_and_schema(self) -> None:
        core_src_dir = ROOT_DIR / "dist" / "proofgate-core-full13" / "lean" / "ProofGateCore"
        if core_src_dir.is_dir():
            self.assertTrue(DEFAULT_JSON_OUT.is_file())
            committed = json.loads(DEFAULT_JSON_OUT.read_text(encoding="utf-8"))
            self.assertEqual(committed["schema_version"], "proofgate-lean-deadend-scan-v2.0")
            self.assertTrue(committed["summary"]["clean"])
            self.assertEqual(committed["summary"]["files_scanned"], 15)
            self.assertEqual(committed["summary"]["total_findings"], 0)
            self.assertEqual(committed["sample_verification"]["findings_count"], 14)
            target_dir = ROOT_DIR / "dist" / "proofgate-core-full13" / "lean"
            fresh = scanner.scan_targets([target_dir], repo_root=ROOT_DIR, sample_fixture=SAMPLE_FIXTURE_PATH)
            self.assertEqual(committed["report_sha256"], fresh["report_sha256"])
        else:
            with tempfile.TemporaryDirectory() as td:
                ci_json = Path(td) / "dist" / "proofgate-core-full13" / "lean" / "deadend_scan.json"
                with redirect_stdout(io.StringIO()):
                    rc = scanner.main(
                        [
                            str(FORMAL_SOUNDNESS_PATH),
                            "--sample-fixture",
                            str(SAMPLE_FIXTURE_PATH),
                            "--output",
                            str(ci_json),
                        ]
                    )
                self.assertEqual(rc, 0)
                generated = json.loads(ci_json.read_text(encoding="utf-8"))
                self.assertEqual(generated["schema_version"], "proofgate-lean-deadend-scan-v2.0")
                self.assertTrue(generated["summary"]["clean"])
                self.assertEqual(generated["sample_verification"]["findings_count"], 14)

    def test_22_zero_raw_chr36_and_zero_orphan_tests(self) -> None:
        paths_to_check = [SCRIPT_PATH, SAMPLE_FIXTURE_PATH, FORMAL_SOUNDNESS_PATH, DEFAULT_JSON_OUT, Path(__file__)]
        for p in paths_to_check:
            if p.is_file():
                self.assertEqual(p.read_bytes().count(36), 0, f"Forbidden chr(36) byte found in {p}")

        tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
        orphans = [
            node.name
            for node in tree.body
            if isinstance(node, ast.FunctionDef) and node.name.startswith("test_")
        ]
        self.assertEqual(orphans, [])


    def test_23_rt6_by_dot_sorry_and_admit_without_space_caught(self) -> None:
        nl = chr(10)
        src = nl.join([
            "theorem rt6_a : False := by .sorry",
            "theorem rt6_b : False := by .admit",
            "theorem rt6_c : True ∧ False := by",
            "  constructor",
            "  .trivial",
            "  .admit",
            "",
        ])
        findings = scanner.scan_lean_text(src, "Rt6NoSpaceDot.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt6NoSpaceDot.lean:1", "PG-DEADEND-SORRY"),
                ("Rt6NoSpaceDot.lean:2", "PG-DEADEND-ADMIT"),
                ("Rt6NoSpaceDot.lean:6", "PG-DEADEND-ADMIT"),
            ],
        )

    def test_24_rt7_mvar_dot_admit_and_rt8_elab_admit_goal_caught(self) -> None:
        nl = chr(10)
        src = nl.join([
            "theorem rt7 : False := by run_tac do g.admit",
            "theorem rt8a : False := by run_tac Lean.Elab.admitGoal g",
            "def rt8b := Lean.MVarId.admit",
            "",
        ])
        findings = scanner.scan_lean_text(src, "Rt7Rt8Meta.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt7Rt8Meta.lean:1", "PG-DEADEND-ADMIT"),
                ("Rt7Rt8Meta.lean:2", "PG-DEADEND-SORRYAX"),
                ("Rt7Rt8Meta.lean:3", "PG-DEADEND-SORRYAX"),
            ],
        )

    def test_25_fp1_local_inductive_admit_enum_clean_but_rt9_tactic_by_caught(self) -> None:
        nl = chr(10)
        clean_enum = nl.join([
            "inductive SandboxDecision where",
            "  | admit",
            "  | defer",
            "def classify (ok : Bool) : SandboxDecision := if ok then .admit else .defer",
            "theorem classify_ok (h : classify true = .admit) : True := by trivial",
            "",
        ])
        self.assertEqual(scanner.scan_lean_text(clean_enum, "Konu1EnumClean.lean"), [])

        poisoned = clean_enum + "theorem sneak : False := by .admit" + nl
        findings = scanner.scan_lean_text(poisoned, "PoisonedDecoy.lean")
        self.assertEqual([(f.location, f.rule_id) for f in findings], [("PoisonedDecoy.lean:6", "PG-DEADEND-ADMIT")])

    def test_26_v21_5ring_co_names_empty_and_vendi_vs2_selftest(self) -> None:
        self.assertEqual(scanner.lean_deadend_5ring_gate_bps.__code__.co_names, ())
        st = scanner.run_self_test()
        self.assertEqual(st["status"], "PASS")
        self.assertEqual(st["verdict"], "ACCEPT")
        self.assertEqual(st["vendi_vs2"], 14.0)
        self.assertEqual(st["clone_vendi_vs2"], 1.0)
        self.assertEqual(st["gate_5ring_bps"], 68000)


    def test_27_rt10_inductive_decoy_plus_macro_and_helper_syntax_quote_dot_admit_caught(self) -> None:
        nl = chr(10)
        src = nl.join([
            "inductive Decoy where",
            "  | admit",
            'macro "sneak_adm" : tactic => `(tactic| .admit)',
            "macro_rules | `(tactic| sneak_mr) => `(tactic| .admit)",
            'elab "sneak_el" : tactic => do Lean.Elab.Tactic.evalTactic (← `(tactic| .admit))',
            "def helperQuote : Lean.MacroM (Lean.TSyntax `tactic) := `(tactic| .admit)",
            "theorem pwn : False := by sneak_adm",
            "",
        ])
        findings = scanner.scan_lean_text(src, "Rt10MacroDecoy.lean")
        self.assertEqual(
            [(f.location, f.rule_id) for f in findings],
            [
                ("Rt10MacroDecoy.lean:3", "PG-DEADEND-ADMIT"),
                ("Rt10MacroDecoy.lean:4", "PG-DEADEND-ADMIT"),
                ("Rt10MacroDecoy.lean:5", "PG-DEADEND-ADMIT"),
                ("Rt10MacroDecoy.lean:6", "PG-DEADEND-ADMIT"),
            ],
        )

    def test_28_d3_standalone_script_invocation_without_pythonpath_succeeds(self) -> None:
        clean_env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        with tempfile.TemporaryDirectory() as td:
            out_json = Path(td) / "standalone_out.json"
            proc = subprocess.run(
                [sys.executable, str(SCRIPT_PATH), str(FORMAL_SOUNDNESS_PATH), "--output", str(out_json)],
                cwd=td,
                env=clean_env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertTrue(out_json.is_file())

    def test_29_perf_v22_parallel_jobs_byte_identical_determinism(self) -> None:
        formal_dir = ROOT_DIR / "formal"
        rep1 = scanner.scan_targets([formal_dir], repo_root=ROOT_DIR, jobs=1)
        rep2 = scanner.scan_targets([formal_dir], repo_root=ROOT_DIR, jobs=2)
        self.assertEqual(rep1["report_sha256"], rep2["report_sha256"])
        self.assertTrue(rep1["summary"]["clean"])

    def test_30_ci_yml_wires_dedicated_static_gate_and_kernel_replay(self) -> None:
        ci_yml = (ROOT_DIR / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("lean-deadend-static-gate:", ci_yml)
        self.assertIn("leanchecker Eylem584ScanLeanDeadendSoundness", ci_yml)
        self.assertNotIn(chr(36), ci_yml)


    def test_31_rt11_trust_compiler_and_of_reduce_bool_caught(self) -> None:
        src = (
            "theorem a : true = true := by native_decide\n"
            "def b := Lean.ofReduceBool\n"
            "def c := Lean.ofReduceNat\n"
        )
        res = scanner.scan_lean_text(src, "rt11.lean")
        self.assertEqual([f.rule_id for f in res], ["PG-DEADEND-TRUST-COMPILER"] * 3)

    def test_32_rt12_implemented_by_csimp_extern_caught_without_ident_fp(self) -> None:
        src = (
            "def evil (_ : Nat) : Bool := true\n"
            "@[implemented_by evil] def spec (_ : Nat) : Bool := false\n"
            "@[csimp] theorem bad_eq : @id = @id := rfl\n"
            '@[extern "c_fn"] opaque extFn : Nat -> Nat\n'
            "def extern_helper (csimp_flag : Nat) : Nat := csimp_flag\n"
        )
        res = scanner.scan_lean_text(src, "rt12.lean")
        self.assertEqual([f.rule_id for f in res], ["PG-DEADEND-CODEGEN-OVERRIDE"] * 3)
        self.assertEqual([f.line for f in res], [2, 3, 4])

    def test_33_negative_regression_external_cwd_annotation_path_differs_from_repo_cwd(self) -> None:
        prev_cwd = os.getcwd()
        try:
            with tempfile.TemporaryDirectory() as ext_td:
                ext_dir = Path(ext_td).resolve()
                out_json = ext_dir / "ext_report.json"
                os.chdir(ext_dir)
                buf_ext = io.StringIO()
                with redirect_stdout(buf_ext):
                    rc_ext = scanner.main(
                        [
                            str(SAMPLE_FIXTURE_PATH),
                            "--output",
                            str(out_json),
                            "--gh-annotations",
                        ]
                    )
                self.assertEqual(rc_ext, 1)
                ext_out = buf_ext.getvalue()
                self.assertNotIn(
                    "::error file=tests/fixtures/lean_deadend_sample.lean,line=18",
                    ext_out,
                    "External non-ancestor cwd must not emit bare repo-relative annotation path",
                )
                self.assertIn(
                    f"::error file={SAMPLE_FIXTURE_PATH.resolve().as_posix()},line=18",
                    ext_out,
                )
        finally:
            os.chdir(prev_cwd)


if __name__ == "__main__":
    unittest.main()
