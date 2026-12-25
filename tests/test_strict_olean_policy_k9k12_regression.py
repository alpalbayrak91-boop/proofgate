# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate strict .olean policy K9-K12 residual bypasses."""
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
    STRICT_OLEAN_AUDIT_LIB_V2_SRC,
    StrictOleanAuditPolicyV2,
    audit_and_seal_olean_project,
    evaluate_strict_olean_policy_v2,
    parse_strict_olean_audit_output_v2,
)

LEAN_BIN = shutil.which("lean") or (
    str(pathlib.Path.home() / ".elan" / "bin" / "lean")
    if (pathlib.Path.home() / ".elan" / "bin" / "lean").is_file()
    else None
)


class TestStrictOleanPolicyK9K12Unit(unittest.TestCase):
    def test_k9_lean_source_emits_audited_module_list(self) -> None:
        self.assertIn("PG_POLICY_AUDITED_MOD|", STRICT_OLEAN_AUDIT_LIB_V2_SRC)

    def test_k9_parser_extracts_audited_modules(self) -> None:
        stdout = (
            "PG_POLICY_AUDITED_MOD|Target\n"
            "PG_POLICY_AUDITED_MOD|CleanHelper\n"
            "PG_POLICY_OK|2\n"
        )
        parsed = parse_strict_olean_audit_output_v2(stdout)
        self.assertTrue(parsed.saw_ok_sentinel)
        self.assertEqual(parsed.malformed_lines, ())
        self.assertEqual(parsed.audited_modules, ("Target", "CleanHelper"))

    def test_k10_empty_target_module_violation_rejected(self) -> None:
        stdout = "PG_POLICY_VIOLATION|EMPTY_TARGET_MODULE|EmptyTarget|zero_target_declarations\n"
        dec = evaluate_strict_olean_policy_v2(stdout, policy=StrictOleanAuditPolicyV2.zero_axiom())
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_EMPTY_OLEAN_AUDIT")
        self.assertIn("REJECT_EMPTY_OLEAN_AUDIT", dec.violations)

    def test_k10_lean_source_tracks_target_scanned_separately(self) -> None:
        self.assertIn("EMPTY_TARGET_MODULE", STRICT_OLEAN_AUDIT_LIB_V2_SRC)

    def test_k12_wildcard_and_relative_trusted_olean_roots_rejected(self) -> None:
        for bad_root in ("/", "///", "relative/path", "/opt/./lean"):
            with self.subTest(bad_root=bad_root):
                with self.assertRaises(ValueError):
                    StrictOleanAuditPolicyV2(trusted_olean_roots=(bad_root,))

    def test_policy_version_bumped_to_v230(self) -> None:
        self.assertEqual(POLICY_VERSION, "2.5.0-v165-bm289-hardened")

    def test_static_kural3_spdx_and_zero_raw_assert(self) -> None:
        txt = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertEqual(txt.count(chr(36)), 0)
        raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
        self.assertEqual(raw_asserts, 0)


@unittest.skipUnless(LEAN_BIN is not None, "lean binary required for live .olean test")
class TestStrictOleanPolicyK9K12LiveOlean(unittest.TestCase):
    def test_live_k9_unimported_evil_olean_rejected_and_not_sealed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k9_live_") as td:
            p = pathlib.Path(td)
            (p / "Evil.lean").write_text("axiom evil : False\n", encoding="utf-8")
            (p / "Target.lean").write_text("theorem ok : 1 = 1 := rfl\n", encoding="utf-8")
            res = audit_and_seal_olean_project(
                p,
                "Target",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertFalse(res["passed"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertIn("REJECT_UNAUDITED_OLEAN_IN_SEAL_SCOPE", res["violations"])

    def test_live_k10_empty_target_importing_clean_helper_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k10_live_") as td:
            p = pathlib.Path(td)
            (p / "CleanHelper.lean").write_text("theorem helper_ok : 1 = 1 := rfl\n", encoding="utf-8")
            (p / "Target.lean").write_text("import CleanHelper\n", encoding="utf-8")
            res = audit_and_seal_olean_project(
                p,
                "Target",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertFalse(res["passed"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertIn("REJECT_EMPTY_OLEAN_AUDIT", res["violations"])

    def test_live_k11_missing_target_olean_with_decoy_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_k11_ext_") as td_ext, \
             tempfile.TemporaryDirectory(prefix="pg_k11_proj_") as td_proj:
            p_ext = pathlib.Path(td_ext)
            p_proj = pathlib.Path(td_proj)
            (p_ext / "Target.lean").write_text("theorem ok : 1 = 1 := rfl\n", encoding="utf-8")
            (p_proj / "Decoy.lean").write_text("axiom evil : False\n", encoding="utf-8")
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p_ext), "-o", str(p_ext / "Target.olean"), str(p_ext / "Target.lean")],
                check=True,
                capture_output=True,
            )
            subprocess.run(
                [LEAN_BIN, "--trust=0", "-R", str(p_proj), "-o", str(p_proj / "Decoy.olean"), str(p_proj / "Decoy.lean")],
                check=True,
                capture_output=True,
            )
            old_lp = os.environ.get("LEAN_PATH")
            os.environ["LEAN_PATH"] = str(p_ext)
            try:
                res = audit_and_seal_olean_project(
                    p_proj,
                    "Target",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=False,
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
            self.assertIn("REJECT_TARGET_OLEAN_MISSING_FROM_PROJECT", res["violations"])

    def test_live_sound_multi_module_proof_accept_and_sealed_parity(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_sound_live_") as td:
            p = pathlib.Path(td)
            (p / "CleanHelper.lean").write_text("theorem helper_ok : 1 = 1 := rfl\n", encoding="utf-8")
            (p / "CleanTarget.lean").write_text(
                "import CleanHelper\ntheorem target_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                encoding="utf-8",
            )
            res = audit_and_seal_olean_project(
                p,
                "CleanTarget",
                policy=StrictOleanAuditPolicyV2.zero_axiom(),
                lean_bin=LEAN_BIN,
            )
            self.assertEqual(res["verdict"], "ACCEPT")
            self.assertTrue(res["passed"])
            self.assertTrue(res["sealed"])
            self.assertIsNotNone(res["merkle_root_sha256"])
            self.assertEqual(len(res["merkle_root_sha256"]), 64)
            mods = sorted(a["module"] for a in res["olean_artifacts"])
            self.assertEqual(mods, ["CleanHelper", "CleanTarget"])


if __name__ == "__main__":
    unittest.main()
