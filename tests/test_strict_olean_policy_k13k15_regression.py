# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate strict .olean policy K13-K15 COI=0 v2 sealing bypasses."""
from __future__ import annotations

import ast
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest

from proofgate.strict_olean_policy import (
    POLICY_VERSION,
    StrictOleanAuditPolicyV2,
    audit_and_seal_olean_project,
)

LEAN_BIN = shutil.which("lean") or (
    str(pathlib.Path.home() / ".elan" / "bin" / "lean")
    if (pathlib.Path.home() / ".elan" / "bin" / "lean").is_file()
    else None
)


class TestStrictOleanPolicyK13K15Hygiene(unittest.TestCase):
    def test_policy_version_bumped_to_v240(self) -> None:
        self.assertEqual(POLICY_VERSION, "2.5.0-v165-bm289-hardened")

    def test_static_kural3_spdx_ctrl_bytes_and_zero_raw_assert(self) -> None:
        for path in (
            pathlib.Path(__file__),
            pathlib.Path(__file__).resolve().parent.parent / "proofgate" / "strict_olean_policy.py",
        ):
            raw = path.read_bytes()
            txt = raw.decode("utf-8")
            self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
            self.assertEqual(txt.count(chr(36)), 0)
            bad_ctrl = [b for b in raw if b < 32 and b not in (9, 10, 13)]
            self.assertEqual(bad_ctrl, [])
            raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
            self.assertEqual(raw_asserts, 0)


@unittest.skipUnless(LEAN_BIN is not None, "lean binary required for live .olean test")
class TestStrictOleanPolicyK13K15LiveOlean(unittest.TestCase):
    def test_live_k13_external_lean_path_audited_module_missing_from_seal_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k13_ext_") as td_ext, \
             tempfile.TemporaryDirectory(prefix="pg_k13_proj_") as td_proj:
            p_ext = pathlib.Path(td_ext)
            p_proj = pathlib.Path(td_proj)
            (p_ext / "ExtHelper.lean").write_text("theorem ext_ok : 1 = 1 := rfl\n", encoding="utf-8")
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p_ext), "-o", str(p_ext / "ExtHelper.olean"), str(p_ext / "ExtHelper.lean")],
                check=True,
                capture_output=True,
            )
            (p_proj / "Target.lean").write_text("import ExtHelper\ntheorem ok : 1 = 1 := ext_ok\n", encoding="utf-8")
            old_lp = os.environ.get("LEAN_PATH")
            os.environ["LEAN_PATH"] = str(p_ext)
            try:
                res = audit_and_seal_olean_project(
                    p_proj,
                    "Target",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=True,
                    seal_olean=True,
                    lean_bin=LEAN_BIN,
                )
            finally:
                if old_lp is None:
                    os.environ.pop("LEAN_PATH", None)
                else:
                    os.environ["LEAN_PATH"] = old_lp
            self.assertEqual(res["verdict"], "REJECT")
            self.assertFalse(res["passed"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertIn("REJECT_MISSING_AUDITED_OLEAN_IN_SEAL_SCOPE", res["violations"])

    def test_live_k14_symlink_escape_olean_and_lean_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k14_ext_") as td_ext, \
             tempfile.TemporaryDirectory(prefix="pg_k14_proj1_") as td_proj1, \
             tempfile.TemporaryDirectory(prefix="pg_k14_proj2_") as td_proj2:
            p_ext = pathlib.Path(td_ext)
            p_proj1 = pathlib.Path(td_proj1)
            p_proj2 = pathlib.Path(td_proj2)
            (p_ext / "Target.lean").write_text("theorem ext_sym : 2 = 2 := rfl\n", encoding="utf-8")
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p_ext), "-o", str(p_ext / "Target.olean"), str(p_ext / "Target.lean")],
                check=True,
                capture_output=True,
            )
            (p_proj1 / "Target.olean").symlink_to(p_ext / "Target.olean")
            res_olean = audit_and_seal_olean_project(
                p_proj1,
                "Target",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                compile_sources=False,
                seal_olean=True,
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res_olean["verdict"], "REJECT")
            self.assertFalse(res_olean["passed"])
            self.assertFalse(res_olean["sealed"])
            self.assertIsNone(res_olean["merkle_root_sha256"])
            self.assertIn("REJECT_SYMLINK_ESCAPE_IN_PROJECT", res_olean["violations"])

            (p_proj2 / "Target.lean").symlink_to(p_ext / "Target.lean")
            res_lean = audit_and_seal_olean_project(
                p_proj2,
                "Target",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                compile_sources=True,
                seal_olean=True,
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res_lean["verdict"], "REJECT")
            self.assertFalse(res_lean["passed"])
            self.assertFalse(res_lean["sealed"])
            self.assertIsNone(res_lean["merkle_root_sha256"])
            self.assertIn("REJECT_SYMLINK_ESCAPE_IN_PROJECT", res_lean["violations"])

    def test_live_k15_preexisting_rogue_olean_in_compile_mode_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k15_proj_") as td_proj:
            p_proj = pathlib.Path(td_proj)
            (p_proj / "Rogue.lean").write_text("axiom rogue_evil : False\n", encoding="utf-8")
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p_proj), "-o", str(p_proj / "Rogue.olean"), str(p_proj / "Rogue.lean")],
                check=True,
                capture_output=True,
            )
            (p_proj / "Rogue.lean").unlink()
            (p_proj / "Target.lean").write_text("theorem clean_ok : 1 = 1 := rfl\n", encoding="utf-8")
            res = audit_and_seal_olean_project(
                p_proj,
                "Target",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                compile_sources=True,
                seal_olean=True,
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertFalse(res["passed"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertIn("REJECT_PREEXISTING_ROGUE_OLEAN_IN_PROJECT", res["violations"])

    def test_live_sound_two_module_project_complete_seal(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_sound_k13k15_") as td:
            p = pathlib.Path(td)
            (p / "Helper.lean").write_text("theorem helper_ok : 1 + 1 = 2 := rfl\n", encoding="utf-8")
            (p / "Target.lean").write_text(
                "import Helper\ntheorem target_ok : 1 + 1 = 2 := helper_ok\n",
                encoding="utf-8",
            )
            res = audit_and_seal_olean_project(
                p,
                "Target",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                compile_sources=True,
                seal_olean=True,
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res["verdict"], "ACCEPT")
            self.assertTrue(res["passed"])
            self.assertTrue(res["sealed"])
            self.assertIsNotNone(res["merkle_root_sha256"])
            self.assertEqual(len(res["merkle_root_sha256"]), 64)
            sealed_mods = sorted(a["module"] for a in res["olean_artifacts"])
            audited_mods = sorted(res.get("audited_modules", []))
            self.assertEqual(sealed_mods, ["Helper", "Target"])
            self.assertEqual(audited_mods, sealed_mods)


if __name__ == "__main__":
    unittest.main()
