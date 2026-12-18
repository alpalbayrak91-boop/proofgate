# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate strict .olean policy K7-K8 residual bypasses."""
from __future__ import annotations

import ast
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from proofgate.strict_olean_policy import (
    STRICT_OLEAN_AUDIT_LIB_V2_SRC,
    StrictOleanAuditPolicyV2,
    audit_and_seal_olean_project,
    evaluate_strict_olean_policy_v2,
)

LEAN_BIN = shutil.which("lean")


class TestStrictOleanPolicyK7K8Unit(unittest.TestCase):
    def test_k7_lean_source_collects_axioms_on_transitive_imports(self) -> None:
        imp_section = STRICT_OLEAN_AUDIT_LIB_V2_SRC.split("if checkTransitiveImports then", 1)[1]
        self.assertIn("pgCollectAxioms env #[cName]", imp_section)
        self.assertIn("TRANSITIVE_AXIOM", imp_section)

    def test_k8_lean_source_canonicalizes_olean_realpath_before_origin_check(self) -> None:
        self.assertIn("IO.FS.realPath", STRICT_OLEAN_AUDIT_LIB_V2_SRC)

    def test_k7_transitive_native_decide_violation_classified_kernel_trust(self) -> None:
        stdout = "PG_POLICY_VIOLATION|TRANSITIVE_AXIOM|EvilNativeMod.hiddenNative|transitive_import:EvilNativeMod:Lean.ofReduceBool\n"
        dec = evaluate_strict_olean_policy_v2(stdout, policy=StrictOleanAuditPolicyV2())
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_KERNEL_TRUST_AXIOM")
        self.assertIn("REJECT_KERNEL_TRUST_AXIOM", dec.violations)

    def test_k7_transitive_sorry_violation_classified_sorryax(self) -> None:
        stdout = "PG_POLICY_VIOLATION|TRANSITIVE_AXIOM|EvilSorryMod.hiddenSorry|transitive_import:EvilSorryMod:sorryAx\n"
        dec = evaluate_strict_olean_policy_v2(stdout, policy=StrictOleanAuditPolicyV2())
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_SORRYAX")
        self.assertIn("REJECT_SORRYAX", dec.violations)

    def test_k7_transitive_disallowed_standard_axiom_classified(self) -> None:
        pol = StrictOleanAuditPolicyV2(allowed_axioms=frozenset({"propext"}))
        stdout = "PG_POLICY_VIOLATION|TRANSITIVE_AXIOM|HelperMod.usesChoice|transitive_import:HelperMod:Classical.choice\n"
        dec = evaluate_strict_olean_policy_v2(stdout, policy=pol)
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_DISALLOWED_STANDARD_AXIOM")

    def test_static_kural3_spdx_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


@unittest.skipUnless(LEAN_BIN is not None, "lean binary required for live .olean test")
class TestStrictOleanPolicyK7K8LiveOlean(unittest.TestCase):
    def test_live_k7_transitive_sorryax_rejected_and_not_sealed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k7sorry_live_") as td:
            p = pathlib.Path(td)
            (p / "EvilSorryMod.lean").write_text(
                "theorem hiddenSorry : False := sorry\n",
                encoding="utf-8",
            )
            (p / "TargetSorry.lean").write_text(
                "import EvilSorryMod\ntheorem ok : 1 = 1 := rfl\n",
                encoding="utf-8",
            )
            env = dict(os.environ)
            env["LEAN_PATH"] = str(p) + (":" + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p), "-o", str(p / "EvilSorryMod.olean"), str(p / "EvilSorryMod.lean")],
                check=True,
                env=env,
                capture_output=True,
            )
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p), "-o", str(p / "TargetSorry.olean"), str(p / "TargetSorry.lean")],
                check=True,
                env=env,
                capture_output=True,
            )
            res = audit_and_seal_olean_project(
                p,
                "TargetSorry",
                policy=StrictOleanAuditPolicyV2(),
                compile_sources=False,
                seal_olean=True,
            )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["primary_code"], "REJECT_SORRYAX")
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])

    def test_live_k8_symlink_trusted_origin_escape_rejected_and_not_sealed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k8sym_live_") as td:
            base = pathlib.Path(td)
            untrusted = base / "untrusted_outside"
            trusted_root = base / "trusted_root"
            proj = base / "proj"
            (untrusted / "Mathlib").mkdir(parents=True)
            (trusted_root / "Mathlib").mkdir(parents=True)
            proj.mkdir(parents=True)
            (untrusted / "Mathlib" / "EvilSym.lean").write_text(
                "axiom forged : False\n",
                encoding="utf-8",
            )
            subprocess.run(
                [
                    LEAN_BIN,
                    "--trust=0",
                    "-R",
                    str(untrusted),
                    "-o",
                    str(untrusted / "Mathlib" / "EvilSym.olean"),
                    str(untrusted / "Mathlib" / "EvilSym.lean"),
                ],
                check=True,
                capture_output=True,
            )
            os.symlink(untrusted / "Mathlib" / "EvilSym.olean", trusted_root / "Mathlib" / "EvilSym.olean")
            (proj / "TargetSym.lean").write_text(
                "import Mathlib.EvilSym\ntheorem ok : 1 = 1 := rfl\n",
                encoding="utf-8",
            )
            old_lp = os.environ.get("LEAN_PATH")
            os.environ["LEAN_PATH"] = str(trusted_root) + (":" + old_lp if old_lp else "")
            try:
                pol = StrictOleanAuditPolicyV2(trusted_olean_roots=(str(trusted_root),))
                res = audit_and_seal_olean_project(
                    proj,
                    "TargetSym",
                    policy=pol,
                    compile_sources=True,
                    seal_olean=True,
                )
            finally:
                if old_lp is None:
                    os.environ.pop("LEAN_PATH", None)
                else:
                    os.environ["LEAN_PATH"] = old_lp
            self.assertEqual(res["verdict"], "REJECT")
            self.assertIn("REJECT_SPOOFED_TRUSTED_PREFIX", res["violations"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])

    def test_live_clean_project_accepted_and_sealed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_clean_live_") as td:
            p = pathlib.Path(td)
            (p / "CleanHelperMod.lean").write_text(
                "theorem cleanLemma : 2 + 2 = 4 := rfl\n",
                encoding="utf-8",
            )
            (p / "TargetClean.lean").write_text(
                "import CleanHelperMod\ntheorem ok : 2 + 2 = 4 := cleanLemma\n",
                encoding="utf-8",
            )
            res = audit_and_seal_olean_project(
                p,
                "TargetClean",
                policy=StrictOleanAuditPolicyV2(),
                compile_sources=True,
                seal_olean=True,
            )
            self.assertEqual(res["verdict"], "ACCEPT")
            self.assertTrue(res["sealed"])
            self.assertIsNotNone(res["merkle_root_sha256"])
            self.assertEqual(len(res["merkle_root_sha256"]), 64)


if __name__ == "__main__":
    unittest.main()
