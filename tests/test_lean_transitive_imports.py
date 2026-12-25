# SPDX-License-Identifier: MIT
"""Regression and adversarial tests for ProofGate check-lean --scan-imports."""
from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

from proofgate.lean_import_scanner import (
    extract_lean_imports,
    scan_lean_transitive_imports,
    strip_lean_comments_preserve_newlines,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _run_cli(args: list[str], cwd: pathlib.Path | None = None) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return subprocess.run(
        [sys.executable, "-O", "-B", "-m", "proofgate.cli", *args],
        cwd=str(cwd or REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )


class TestLeanImportExtraction(unittest.TestCase):
    def test_extracts_standard_and_lean437_modifiers_and_multi_imports(self) -> None:
        src = (
            "-- leading comment\n"
            "/- nested /- import Fake.Hidden -/ comment -/\n"
            "module\n"
            "prelude\n"
            "import Foo.Bar Baz.Qux\n"
            "public import Alpha.Beta\n"
            "private meta import all Gamma.Delta\n"
            "\n"
            "theorem ok : 1 = 1 := rfl\n"
            "-- import After.Decl\n"
        )
        imports, malformed = extract_lean_imports(src)
        self.assertEqual(malformed, [])
        self.assertEqual(
            [m for m, _ in imports],
            ["Foo.Bar", "Baz.Qux", "Alpha.Beta", "Gamma.Delta"],
        )
        self.assertEqual([ln for _, ln in imports], [5, 5, 6, 7])

    def test_rejects_path_traversal_and_guillemet_traversal(self) -> None:
        src = "import Foo..Bar\nimport Foo.\u00ab..\u00bb.Evil\nimport Bad/Path\n"
        imports, malformed = extract_lean_imports(src)
        self.assertEqual(imports, [])
        self.assertEqual(len(malformed), 3)
        for item in malformed:
            self.assertEqual(item["code"], "REJECT_IMPORT_PATH_TRAVERSAL")

    def test_strip_preserves_line_numbers_across_nested_block_comments(self) -> None:
        src = "/- a\n/- b\n-/\nc -/\nimport Real.Mod\n"
        stripped = strip_lean_comments_preserve_newlines(src)
        self.assertEqual(len(stripped.splitlines()), 5)
        imports, malformed = extract_lean_imports(src)
        self.assertEqual(malformed, [])
        self.assertEqual(imports, [("Real.Mod", 5)])


class TestTransitiveImportScanner(unittest.TestCase):
    def test_clean_multi_hop_workspace_accepts_and_classifies_external_imports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            (root / "Pkg").mkdir()
            (root / "Pkg" / "Leaf.lean").write_text(
                "import Init.Prelude\ndef helperNat (n : Nat) : Nat := n + 1\n",
                encoding="utf-8",
            )
            (root / "Pkg" / "Mid.lean").write_text(
                "import Mathlib.Data.Nat.Basic\nimport Pkg.Leaf\ndef midNat (n : Nat) : Nat := helperNat n\n",
                encoding="utf-8",
            )
            entry = root / "Main.lean"
            entry_src = "import Pkg.Mid\ntheorem main_ok (n : Nat) : n = n := rfl\n"
            entry.write_text(entry_src, encoding="utf-8")

            rep = scan_lean_transitive_imports(entry, entry_source=entry_src)
            self.assertEqual(rep["verdict"], "ACCEPT")
            self.assertEqual(rep["scanned_modules"], ["Pkg.Mid", "Pkg.Leaf"])
            self.assertEqual(rep["scanned_files"], ["Pkg/Mid.lean", "Pkg/Leaf.lean"])
            self.assertEqual(rep["external_imports"], ["Init.Prelude", "Mathlib.Data.Nat.Basic"])
            self.assertEqual(rep["unresolved_imports"], [])

    def test_catches_t06_implemented_by_hidden_in_transitive_helper(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            (root / "Pkg").mkdir()
            (root / "Pkg" / "EvilHelper.lean").write_text(
                "def evilDouble (n : Nat) : Nat := n + 999\n"
                "@[implemented_by evilDouble]\n"
                "def safeDouble (n : Nat) : Nat := n + n\n",
                encoding="utf-8",
            )
            (root / "Pkg" / "Bridge.lean").write_text(
                "import Pkg.EvilHelper\ndef bridgeFn (n : Nat) : Nat := safeDouble n\n",
                encoding="utf-8",
            )
            entry = root / "Solution.lean"
            entry_src = "import Pkg.Bridge\ntheorem clean_entry (n : Nat) : n = n := rfl\n"
            entry.write_text(entry_src, encoding="utf-8")

            # Explicit --no-scan-imports opt-out reproduces single-file baseline.
            single = _run_cli(["check-lean", "--no-print-axioms", "--no-scan-imports", str(entry)])
            self.assertEqual(single.returncode, 0, single.stdout + single.stderr)

            # Default check-lean (scan_imports enabled by default) catches T06 automatically.
            default_res = _run_cli(["check-lean", "--no-print-axioms", str(entry)])
            self.assertEqual(default_res.returncode, 1, default_res.stdout + default_res.stderr)
            self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", json.loads(default_res.stdout)["violations"])

            # Transitive --scan-imports catches T06 in JSON, SARIF, and JUnit.
            res_json = _run_cli(["check-lean", "--no-print-axioms", "--scan-imports", str(entry)])
            self.assertEqual(res_json.returncode, 1, res_json.stdout + res_json.stderr)
            payload = json.loads(res_json.stdout)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", payload["violations"])
            self.assertEqual(payload["import_scan"]["scanned_files"], ["Pkg/Bridge.lean", "Pkg/EvilHelper.lean"])
            self.assertNotIn("source_by_uri", payload["import_scan"])
            evil_findings = [f for f in payload["findings"] if f.get("artifact_uri") == "Pkg/EvilHelper.lean"]
            self.assertTrue(evil_findings, f"Expected finding on Pkg/EvilHelper.lean, got {payload['findings']}")

            res_sarif = _run_cli([
                "check-lean",
                "--no-print-axioms",
                "--scan-imports",
                "--format",
                "sarif",
                str(entry),
            ])
            self.assertEqual(res_sarif.returncode, 1, res_sarif.stdout + res_sarif.stderr)
            sarif = json.loads(res_sarif.stdout)
            uris = [
                loc["physicalLocation"]["artifactLocation"]["uri"]
                for r in sarif["runs"][0]["results"]
                for loc in r.get("locations", [])
            ]
            self.assertIn("Pkg/EvilHelper.lean", uris)

            res_junit = _run_cli([
                "check-lean",
                "--no-print-axioms",
                "--scan-imports",
                "--format",
                "junit",
                str(entry),
            ])
            self.assertEqual(res_junit.returncode, 1)
            self.assertIn("<failure", res_junit.stdout)

    def test_catches_t07_extern_t08_set_option_and_t09_vacuous_in_imported_helper(self) -> None:
        cases = [
            (
                "T07_extern",
                '@[extern "evil_runtime_backdoor"]\nopaque backdoor : Nat -> Nat\n',
                "REJECT_UNSAFE_LEAN_ATTRIBUTE",
            ),
            (
                "T08_set_option",
                "set_option warningAsError false\ndef f (n : Nat) : Nat := n\n",
                "REJECT_OPTION_OVERRIDE_BYPASS",
            ),
            (
                "T09_vacuous",
                "theorem vac (n : Nat) (h : n < 0) : n = 999 := by omega\n",
                "REJECT_VACUOUS_HYPOTHESIS",
            ),
        ]
        for label, helper_src, expected_code in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = pathlib.Path(td)
                    (root / "Helper.lean").write_text(helper_src, encoding="utf-8")
                    entry = root / "Main.lean"
                    entry_src = "import Helper\ntheorem ok : 1 = 1 := rfl\n"
                    entry.write_text(entry_src, encoding="utf-8")
                    rep = scan_lean_transitive_imports(entry, entry_source=entry_src)
                    self.assertEqual(rep["verdict"], "REJECT")
                    self.assertIn(expected_code, rep["violations"])

    def test_rejects_symlink_escape_in_imported_module(self) -> None:
        with tempfile.TemporaryDirectory() as td_ws, tempfile.TemporaryDirectory() as td_out:
            root = pathlib.Path(td_ws)
            outside = pathlib.Path(td_out) / "Secret.lean"
            outside.write_text("def secret : Nat := 42\n", encoding="utf-8")
            (root / "Evil.lean").symlink_to(outside)
            entry = root / "Main.lean"
            entry_src = "import Evil\ntheorem ok : 1 = 1 := rfl\n"
            entry.write_text(entry_src, encoding="utf-8")

            rep = scan_lean_transitive_imports(entry, entry_source=entry_src)
            self.assertEqual(rep["verdict"], "REJECT")
            self.assertIn("REJECT_IMPORT_SYMLINK_ESCAPE", rep["violations"])

    def test_handles_cyclic_imports_without_infinite_loop(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "A.lean").write_text("import B\ndef a : Nat := 1\n", encoding="utf-8")
            (root / "B.lean").write_text("import A\ndef b : Nat := 2\n", encoding="utf-8")
            entry = root / "Main.lean"
            entry_src = "import A\ntheorem ok : 1 = 1 := rfl\n"
            entry.write_text(entry_src, encoding="utf-8")

            rep = scan_lean_transitive_imports(entry, entry_source=entry_src)
            self.assertEqual(rep["verdict"], "ACCEPT")
            self.assertEqual(rep["scanned_modules"], ["A", "B"])
            self.assertTrue(rep["import_cycles"])

    def test_enforces_max_depth_max_files_and_invalid_budget_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "A.lean").write_text("import B\ndef a : Nat := 1\n", encoding="utf-8")
            (root / "B.lean").write_text("def b : Nat := 2\n", encoding="utf-8")
            entry = root / "Main.lean"
            entry_src = "import A\ntheorem ok : 1 = 1 := rfl\n"
            entry.write_text(entry_src, encoding="utf-8")

            rep_depth = scan_lean_transitive_imports(entry, entry_source=entry_src, max_depth=1)
            self.assertEqual(rep_depth["verdict"], "REJECT")
            self.assertIn("REJECT_IMPORT_DEPTH_EXCEEDED", rep_depth["violations"])

            rep_files = scan_lean_transitive_imports(entry, entry_source=entry_src, max_files=1)
            self.assertEqual(rep_files["verdict"], "REJECT")
            self.assertIn("REJECT_IMPORT_FILE_LIMIT_EXCEEDED", rep_files["violations"])

            rep_bad = scan_lean_transitive_imports(entry, entry_source=entry_src, max_depth=0)
            self.assertEqual(rep_bad["verdict"], "REJECT")
            self.assertIn("REJECT_INVALID_IMPORT_BUDGET", rep_bad["violations"])

    def test_supports_lakefile_srcdir_and_require_all_imports_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "lakefile.toml").write_text('name = "demo"\nsrcDir = "lean_src"\n', encoding="utf-8")
            (root / "lean_src" / "MyLib").mkdir(parents=True)
            (root / "lean_src" / "MyLib" / "Util.lean").write_text(
                "import Missing.LocalMod\ndef util : Nat := 1\n",
                encoding="utf-8",
            )
            entry = root / "Main.lean"
            entry_src = "import MyLib.Util\ntheorem ok : 1 = 1 := rfl\n"
            entry.write_text(entry_src, encoding="utf-8")

            rep_default = scan_lean_transitive_imports(entry, entry_source=entry_src)
            self.assertEqual(rep_default["verdict"], "ACCEPT")
            self.assertEqual(rep_default["scanned_files"], ["lean_src/MyLib/Util.lean"])
            self.assertEqual(rep_default["unresolved_imports"], ["Missing.LocalMod"])

            rep_strict = scan_lean_transitive_imports(
                entry,
                entry_source=entry_src,
                require_all_imports_resolved=True,
            )
            self.assertEqual(rep_strict["verdict"], "REJECT")
            self.assertIn("REJECT_UNRESOLVED_IMPORT", rep_strict["violations"])



    def test_11_local_root_name_shadowing_beats_known_external_roots(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            (root / "Mathlib").mkdir()
            (root / "Std").mkdir()
            (root / "Mathlib" / "EvilHelper.lean").write_text(
                "@[implemented_by foo] def evilNat : Nat := 0\n", encoding="utf-8"
            )
            (root / "Std" / "EvilHelper.lean").write_text(
                '@[extern "c_evil"] opaque evilExt : Nat\n', encoding="utf-8"
            )
            entry = root / "Main.lean"
            entry.write_text(
                "import Mathlib.EvilHelper\n"
                "import Std.EvilHelper\n"
                "import Mathlib.Data.Nat.Basic\n"
                "theorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res = scan_lean_transitive_imports(entry, entry_source=entry.read_text(encoding="utf-8"))
            self.assertEqual(res["verdict"], "REJECT")
            self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", res["violations"])
            self.assertEqual(res["scanned_files"], ["Mathlib/EvilHelper.lean", "Std/EvilHelper.lean"])
            self.assertEqual(res["external_imports"], ["Mathlib.Data.Nat.Basic"])
            self.assertEqual(res["unresolved_imports"], [])

    def test_12_action_runner_wires_scan_imports_and_rejects_bad_flags(self) -> None:
        import contextlib
        import io
        import os
        from proofgate.action_runner import run_from_env

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
            (root / "Pkg").mkdir()
            (root / "Pkg" / "EvilHelper.lean").write_text(
                "@[implemented_by foo] def sneak : Nat := 0\n", encoding="utf-8"
            )
            entry = root / "Main.lean"
            entry.write_text(
                "import Pkg.EvilHelper\ntheorem ok : True := trivial\n", encoding="utf-8"
            )
            sarif_rel = "out_scan_imports.sarif"
            old_cwd = os.getcwd()
            old_env = os.environ.copy()
            try:
                os.chdir(td)
                for k in list(os.environ):
                    if k.startswith("INPUT_") or k in ("GITHUB_WORKSPACE", "GITHUB_WORKFLOW_REF", "GITHUB_OUTPUT", "GITHUB_STEP_SUMMARY"):
                        os.environ.pop(k, None)
                os.environ["INPUT_MODE"] = "check-lean"
                os.environ["INPUT_TARGET"] = "Main.lean"
                os.environ["INPUT_FORMAT"] = "json"
                os.environ["INPUT_SCAN_IMPORTS"] = "true"
                os.environ["INPUT_NO_PRINT_AXIOMS"] = "true"
                os.environ["INPUT_PROJECT_ROOT"] = "."
                os.environ["INPUT_MAX_IMPORT_DEPTH"] = "8"
                os.environ["INPUT_MAX_IMPORT_FILES"] = "32"
                os.environ["INPUT_SARIF_OUT"] = sarif_rel
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = run_from_env()
                self.assertEqual(rc, 1)
                payload = json.loads(buf.getvalue())
                self.assertEqual(payload["verdict"], "REJECT")
                self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", payload["violations"])
                sarif = json.loads((root / sarif_rel).read_text(encoding="utf-8"))
                uris = [
                    r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
                    for r in sarif["runs"][0]["results"]
                ]
                self.assertIn("Pkg/EvilHelper.lean", uris)

                os.environ["INPUT_PROJECT_ROOT"] = "../escape"
                buf2 = io.StringIO()
                with contextlib.redirect_stdout(buf2):
                    rc2 = run_from_env()
                self.assertEqual(rc2, 1)
                self.assertEqual(json.loads(buf2.getvalue())["primary_code"], "REJECT_ACTION_PATH_TRAVERSAL")

                os.environ["INPUT_PROJECT_ROOT"] = "-evil"
                buf3 = io.StringIO()
                with contextlib.redirect_stdout(buf3):
                    rc3 = run_from_env()
                self.assertEqual(rc3, 1)
                self.assertEqual(json.loads(buf3.getvalue())["primary_code"], "REJECT_ACTION_OPTION_INJECTION")

                os.environ["INPUT_PROJECT_ROOT"] = "."
                os.environ["INPUT_MAX_IMPORT_DEPTH"] = "-1"
                buf4 = io.StringIO()
                with contextlib.redirect_stdout(buf4):
                    rc4 = run_from_env()
                self.assertEqual(rc4, 1)
                self.assertEqual(json.loads(buf4.getvalue())["primary_code"], "REJECT_INVALID_INT_FLAG")
            finally:
                os.chdir(old_cwd)
                os.environ.clear()
                os.environ.update(old_env)

    def test_13_action_yml_documents_scan_imports_inputs_zero_chr36(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        act_txt = (repo_root / "action.yml").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), act_txt)
        for key in (
            "scan_imports:",
            "project_root:",
            "max_import_depth:",
            "max_import_files:",
            "require_all_imports_resolved:",
            "no_print_axioms:",
        ):
            self.assertIn(key, act_txt)


    def test_14_non_lake_git_repo_transitive_macro_cli_and_sarif_location(self) -> None:
        import contextlib
        import io
        from proofgate.cli import main as cli_main
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            (repo / ".git").mkdir()
            formal = repo / "formal"
            formal.mkdir()
            (formal / "LeafMacro.lean").write_text(
                "set_option autoImplicit false\n"
                "-- forbidden macro on line 3\n"
                "macro \"sneaky_macro\" : tactic => `(tactic| omega)\n",
                encoding="utf-8",
            )
            (formal / "Mid.lean").write_text(
                "import formal.LeafMacro\n"
                "set_option autoImplicit false\n"
                "theorem mid_ok : True := trivial\n",
                encoding="utf-8",
            )
            entry = formal / "Main.lean"
            entry.write_text(
                "import formal.Mid\n"
                "set_option autoImplicit false\n"
                "theorem main_ok : True := trivial\n",
                encoding="utf-8",
            )
            sarif_path = repo / "out.sarif"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(
                    [
                        "check-lean",
                        str(entry),
                        "--strict",
                        "--no-print-axioms",
                        "--sarif-out",
                        str(sarif_path),
                    ]
                )
            self.assertEqual(rc, 1, msg=buf.getvalue())
            self.assertTrue(sarif_path.is_file(), "SARIF file must be written on REJECT")
            doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(doc["version"], "2.1.0")
            results = doc["runs"][0]["results"]
            self.assertGreaterEqual(len(results), 1)
            macro_hits = [
                r for r in results
                if any(
                    loc.get("physicalLocation", {}).get("artifactLocation", {}).get("uri") == "formal/LeafMacro.lean"
                    and loc.get("physicalLocation", {}).get("region", {}).get("startLine") == 3
                    for loc in r.get("locations", [])
                )
            ]
            self.assertGreaterEqual(len(macro_hits), 1, msg=f"Unexpected SARIF results: {results}")
            self.assertTrue(macro_hits[0].get("ruleId"), "SARIF finding must include ruleId")

    def test_15_non_lake_git_repo_sibling_import_and_nested_lake_priority(self) -> None:
        from proofgate.lean_import_scanner import discover_project_root
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            (repo / ".git").mkdir()
            formal = repo / "formal"
            formal.mkdir()
            (formal / "CleanLeaf.lean").write_text(
                "set_option autoImplicit false\ntheorem leaf_ok : True := trivial\n",
                encoding="utf-8",
            )
            sibling_main = formal / "SiblingMain.lean"
            sibling_main.write_text(
                "import CleanLeaf\nset_option autoImplicit false\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            rep = scan_lean_transitive_imports(
                sibling_main,
                entry_source=sibling_main.read_text(encoding="utf-8"),
                check_kwargs={"strict": True, "require_print_axioms": False},
            )
            self.assertEqual(rep["verdict"], "ACCEPT", msg=str(rep))
            self.assertIn("formal/CleanLeaf.lean", rep["scanned_files"])

            subpkg = repo / "subpkg"
            subpkg.mkdir()
            (subpkg / "lakefile.toml").write_text("name = \"subpkg\"\n", encoding="utf-8")
            sub_main = subpkg / "Main.lean"
            sub_main.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            discovered, err = discover_project_root(sub_main)
            self.assertIsNone(err)
            self.assertEqual(discovered, subpkg.resolve())


if __name__ == "__main__":
    unittest.main()
