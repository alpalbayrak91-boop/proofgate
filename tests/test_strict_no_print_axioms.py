# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
from pathlib import Path

from proofgate.action_runner import run_from_env
from proofgate.lean_gate import check_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3

REPO_ROOT = Path(__file__).resolve().parent.parent


CLEAN_NO_PRINT_WITH_AUTO_IMPLICIT = """set_option autoImplicit false

theorem add_comm_nat (a b : Nat) : a + b = b + a := by
  omega
"""

CLEAN_NO_PRINT_NO_AUTO_IMPLICIT = """theorem add_comm_nat (a b : Nat) : a + b = b + a := by
  omega
"""

AUTO_IMPLICIT_TRUE_SRC = """set_option autoImplicit true

theorem add_comm_nat (a b : Nat) : a + b = b + a := by
  omega
"""

MACRO_NO_PRINT_SRC = """set_option autoImplicit false

macro "sneaky" : tactic => `(tactic| omega)

theorem add_comm_nat (a b : Nat) : a + b = b + a := by
  sneaky
"""


def _run_cli(args: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(REPO_ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return subprocess.run(
        [sys.executable, "-O", "-B", "-m", "proofgate.cli", *args],
        cwd=str(cwd or REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestStrictWithNoPrintAxioms(unittest.TestCase):
    def test_01_api_positive_clean_strict_no_print_axioms(self) -> None:
        res = check_lean_source(
            CLEAN_NO_PRINT_WITH_AUTO_IMPLICIT,
            strict=True,
            require_print_axioms=False,
        )
        self.assertEqual(res.verdict, "ACCEPT", f"Expected ACCEPT, got violations={res.violations}")
        self.assertEqual(res.violations, [])

        res_v3 = check_lean_source_v3(
            CLEAN_NO_PRINT_WITH_AUTO_IMPLICIT,
            strict=True,
            require_print_axioms=False,
        )
        self.assertEqual(res_v3.verdict, "ACCEPT", f"Expected v3 ACCEPT, got violations={res_v3.violations}")
        self.assertEqual(res_v3.violations, [])

    def test_02_api_negative_missing_auto_implicit_false_still_rejected(self) -> None:
        res = check_lean_source(
            CLEAN_NO_PRINT_NO_AUTO_IMPLICIT,
            strict=True,
            require_print_axioms=False,
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", res.violations)
        self.assertNotIn("REJECT_MISSING_PRINT_AXIOMS", res.violations)
        self.assertNotIn("REJECT_LOW_PRINT_AXIOMS_COVERAGE", res.violations)

        res_v3 = check_lean_source_v3(
            CLEAN_NO_PRINT_NO_AUTO_IMPLICIT,
            strict=True,
            require_print_axioms=False,
        )
        self.assertEqual(res_v3.verdict, "REJECT")
        self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", res_v3.violations)
        self.assertNotIn("REJECT_MISSING_PRINT_AXIOMS", res_v3.violations)

    def test_03_api_negative_macro_metaprog_still_rejected(self) -> None:
        res = check_lean_source(
            MACRO_NO_PRINT_SRC,
            strict=True,
            require_print_axioms=False,
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations)
        self.assertNotIn("REJECT_MISSING_PRINT_AXIOMS", res.violations)

        res_v3 = check_lean_source_v3(
            MACRO_NO_PRINT_SRC,
            strict=True,
            require_print_axioms=False,
        )
        self.assertEqual(res_v3.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res_v3.violations)
        self.assertNotIn("REJECT_MISSING_PRINT_AXIOMS", res_v3.violations)

    def test_04_api_negative_strict_default_still_requires_print_axioms(self) -> None:
        res = check_lean_source(CLEAN_NO_PRINT_WITH_AUTO_IMPLICIT, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_MISSING_PRINT_AXIOMS", res.violations)
        self.assertIn("REJECT_LOW_PRINT_AXIOMS_COVERAGE", res.violations)

    def test_05_cli_strict_no_print_axioms_positive_and_negatives(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            clean_f = root / "Clean.lean"
            clean_f.write_text(CLEAN_NO_PRINT_WITH_AUTO_IMPLICIT, encoding="utf-8")
            no_ai_f = root / "NoAutoImplicit.lean"
            no_ai_f.write_text(CLEAN_NO_PRINT_NO_AUTO_IMPLICIT, encoding="utf-8")
            ai_true_f = root / "AutoImplicitTrue.lean"
            ai_true_f.write_text(AUTO_IMPLICIT_TRUE_SRC, encoding="utf-8")
            macro_f = root / "Macro.lean"
            macro_f.write_text(MACRO_NO_PRINT_SRC, encoding="utf-8")

            p_ok = _run_cli(["check-lean", "--strict", "--no-print-axioms", str(clean_f)])
            self.assertEqual(p_ok.returncode, 0, f"stdout={p_ok.stdout} stderr={p_ok.stderr}")
            self.assertEqual(json.loads(p_ok.stdout)["verdict"], "ACCEPT")

            p_ai_req = _run_cli(
                ["check-lean", "--strict", "--no-print-axioms", "--auto-implicit-false", str(no_ai_f)]
            )
            self.assertEqual(p_ai_req.returncode, 1)
            d_ai_req = json.loads(p_ai_req.stdout)
            self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", d_ai_req["violations"])
            self.assertNotIn("REJECT_MISSING_PRINT_AXIOMS", d_ai_req["violations"])

            p_ai_true = _run_cli(["check-lean", "--strict", "--no-print-axioms", str(ai_true_f)])
            self.assertEqual(p_ai_true.returncode, 1)
            self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", json.loads(p_ai_true.stdout)["violations"])

            p_macro = _run_cli(["check-lean", "--strict", "--no-print-axioms", str(macro_f)])
            self.assertEqual(p_macro.returncode, 1)
            self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", json.loads(p_macro.stdout)["violations"])

    def test_06_transitive_helper_macro_rejected_under_strict_no_print_axioms(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lakefile.lean").write_text("package Demo\n", encoding="utf-8")
            pkg = root / "Demo"
            pkg.mkdir()
            (pkg / "Helper.lean").write_text(MACRO_NO_PRINT_SRC, encoding="utf-8")
            entry = root / "Main.lean"
            entry.write_text(
                "import Demo.Helper\n"
                "set_option autoImplicit false\n\n"
                "theorem ok_main (n : Nat) : n = n := rfl\n",
                encoding="utf-8",
            )
            proc = _run_cli(
                [
                    "check-lean",
                    "--strict",
                    "--no-print-axioms",
                    "--scan-imports",
                    "--project-root",
                    str(root),
                    str(entry),
                ]
            )
            self.assertEqual(proc.returncode, 1, f"stdout={proc.stdout} stderr={proc.stderr}")
            data = json.loads(proc.stdout)
            self.assertEqual(data["verdict"], "REJECT")
            self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", data["violations"])

    def test_07_action_runner_strict_true_no_print_axioms_true_sarif(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lakefile.lean").write_text("package Demo\n", encoding="utf-8")
            pkg = root / "Demo"
            pkg.mkdir()
            (pkg / "CleanHelper.lean").write_text(
                "set_option autoImplicit false\n\n"
                "theorem helper_id (n : Nat) : n = n := rfl\n",
                encoding="utf-8",
            )
            entry = root / "Solution.lean"
            entry.write_text(
                "import Demo.CleanHelper\n"
                "set_option autoImplicit false\n\n"
                "theorem sol_ok (a b : Nat) : a + b = b + a := by\n  omega\n",
                encoding="utf-8",
            )
            sarif_ok = root / "ok.sarif"
            clean_env = {
                "INPUT_MODE": "check-lean",
                "INPUT_TARGET": str(entry),
                "INPUT_STRICT": "true",
                "INPUT_NO_PRINT_AXIOMS": "true",
                "INPUT_SCAN_IMPORTS": "true",
                "INPUT_PROJECT_ROOT": str(root),
                "INPUT_FORMAT": "sarif",
                "INPUT_SARIF_OUT": str(sarif_ok),
            }
            with mock.patch.dict(os.environ, clean_env, clear=False):
                rc_ok = run_from_env()
            self.assertEqual(rc_ok, 0, f"Expected ActionRunner RC=0, got rc={rc_ok}")
            self.assertTrue(sarif_ok.is_file())
            sarif_doc = json.loads(sarif_ok.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc.get("version"), "2.1.0")
            self.assertEqual(sarif_doc["runs"][0]["results"], [])

            bad = root / "BadMacro.lean"
            bad.write_text(MACRO_NO_PRINT_SRC, encoding="utf-8")
            sarif_bad = root / "bad.sarif"
            bad_env = {
                "INPUT_MODE": "check-lean",
                "INPUT_TARGET": str(bad),
                "INPUT_STRICT": "true",
                "INPUT_NO_PRINT_AXIOMS": "true",
                "INPUT_SCAN_IMPORTS": "false",
                "INPUT_PROJECT_ROOT": "",
                "INPUT_FORMAT": "sarif",
                "INPUT_SARIF_OUT": str(sarif_bad),
            }
            with mock.patch.dict(os.environ, bad_env, clear=False):
                rc_bad = run_from_env()
            self.assertEqual(rc_bad, 1, f"Expected ActionRunner RC=1 on macro, got rc={rc_bad}")

    def test_08_readme_action_snippet_no_strict_false_workaround(self) -> None:
        readme_txt = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        self.assertNotIn('strict: "false"', readme_txt)
        self.assertIn('no_print_axioms: "true"', readme_txt)


if __name__ == "__main__":
    unittest.main()
