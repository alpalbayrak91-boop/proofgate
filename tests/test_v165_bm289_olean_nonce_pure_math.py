# SPDX-License-Identifier: MIT
"""Regression tests for V165-BM-289 strict .olean loadExts:=false, setExporting false,
128-bit cryptographic nonce framing, and static_prescan_gate pure_math_mode."""
from __future__ import annotations

import os
import pathlib
import shutil
import tempfile
import unittest

from proofgate.static_prescan_gate import (
    PURE_MATH_RAW_TEXT_RULES,
    static_prescan_lean_source,
)
from proofgate.strict_olean_policy import (
    POLICY_VERSION,
    STRICT_OLEAN_AUDIT_LIB_V2_SRC,
    StrictOleanAuditPolicyV2,
    audit_and_seal_olean_project,
    build_strict_olean_audit_runner_v2,
    evaluate_strict_olean_policy_v2,
    parse_strict_olean_audit_output_v2,
)


def _resolve_lean_v436() -> str | None:
    cand = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if cand.is_file():
        return str(cand)
    return shutil.which("lean")


class TestV165Bm289StrictOleanNonceAndLoadExts(unittest.TestCase):
    def test_01_policy_version_and_lean_source_hardening(self) -> None:
        self.assertEqual(POLICY_VERSION, "2.5.0-v165-bm289-hardened")
        self.assertIn("loadExts := false", STRICT_OLEAN_AUDIT_LIB_V2_SRC)
        self.assertIn("envRaw.setExporting false", STRICT_OLEAN_AUDIT_LIB_V2_SRC)
        self.assertIn("PG_POLICY_NONCE_START|", STRICT_OLEAN_AUDIT_LIB_V2_SRC)
        self.assertIn("PG_POLICY_NONCE_END|", STRICT_OLEAN_AUDIT_LIB_V2_SRC)
        pol = StrictOleanAuditPolicyV2()
        self.assertFalse(pol.load_exts)
        self.assertTrue(pol.set_exporting_false)
        self.assertFalse(pol.to_dict()["load_exts"])
        self.assertTrue(pol.to_dict()["set_exporting_false"])

    def test_02_runner_builder_validates_and_embeds_nonce(self) -> None:
        nonce = "a1b2c3d4e5f60718293a4b5c6d7e8f90"
        src = build_strict_olean_audit_runner_v2("CleanMod", nonce=nonce)
        self.assertIn(f'"{nonce}"', src)
        with self.assertRaises(ValueError):
            build_strict_olean_audit_runner_v2("CleanMod", nonce="short")
        with self.assertRaises(ValueError):
            build_strict_olean_audit_runner_v2("CleanMod", nonce="bad|pipe|nonce_123456")

    def test_03_nonce_framing_accepts_valid_and_rejects_spoofed(self) -> None:
        nonce = "0123456789abcdef0123456789abcdef"
        good_out = (
            f"PG_POLICY_NONCE_START|{nonce}\n"
            "PG_POLICY_AUDITED_MOD|CleanMod\n"
            f"PG_POLICY_OK|3|{nonce}\n"
            f"PG_POLICY_NONCE_END|{nonce}\n"
        )
        dec_ok = evaluate_strict_olean_policy_v2(good_out, expected_nonce=nonce)
        self.assertEqual(dec_ok.verdict, "ACCEPT")
        self.assertEqual(dec_ok.checked_const_count, 3)

        # Missing nonce frame -> REJECT_POLICY_NONCE_MISMATCH
        legacy_out = "PG_POLICY_AUDITED_MOD|CleanMod\nPG_POLICY_OK|3\n"
        dec_no_nonce = evaluate_strict_olean_policy_v2(legacy_out, expected_nonce=nonce)
        self.assertEqual(dec_no_nonce.verdict, "REJECT")
        self.assertIn("REJECT_POLICY_NONCE_MISMATCH", dec_no_nonce.violations)

        # Spoofed PG_POLICY_OK outside nonce frame -> REJECT_POLICY_NONCE_MISMATCH
        spoofed_outside = "PG_POLICY_OK|1\n" + good_out
        dec_outside = evaluate_strict_olean_policy_v2(spoofed_outside, expected_nonce=nonce)
        self.assertEqual(dec_outside.verdict, "REJECT")
        self.assertIn("REJECT_POLICY_NONCE_MISMATCH", dec_outside.violations)

        # Wrong nonce inside PG_POLICY_OK -> REJECT_POLICY_NONCE_MISMATCH
        wrong_ok = (
            f"PG_POLICY_NONCE_START|{nonce}\n"
            "PG_POLICY_AUDITED_MOD|CleanMod\n"
            "PG_POLICY_OK|3|ffffffffffffffffffffffffffffffff\n"
            f"PG_POLICY_NONCE_END|{nonce}\n"
        )
        dec_wrong = evaluate_strict_olean_policy_v2(wrong_ok, expected_nonce=nonce)
        self.assertEqual(dec_wrong.verdict, "REJECT")
        self.assertIn("REJECT_POLICY_NONCE_MISMATCH", dec_wrong.violations)

        # Backward compatibility when expected_nonce is None
        dec_legacy = evaluate_strict_olean_policy_v2(legacy_out)
        self.assertEqual(dec_legacy.verdict, "ACCEPT")
        parsed_legacy = parse_strict_olean_audit_output_v2(legacy_out)
        self.assertIsNone(parsed_legacy.nonce_verified)


class TestV165Bm289PureMathStaticPrescan(unittest.TestCase):
    def test_01_clean_pure_math_passes_both_modes(self) -> None:
        clean_lean = (
            "theorem add_comm_nat (a b : Nat) : a + b = b + a := by\n"
            "  exact Nat.add_comm a b\n"
        )
        res_default = static_prescan_lean_source(clean_lean, mode="reject", pure_math_mode=False)
        res_pure = static_prescan_lean_source(clean_lean, mode="reject", pure_math_mode=True)
        self.assertEqual(res_default["verdict"], "ACCEPT")
        self.assertFalse(res_default["pure_math_mode"])
        self.assertEqual(res_pure["verdict"], "ACCEPT")
        self.assertTrue(res_pure["pure_math_mode"])

    def test_02_pure_math_mode_catches_all_layer2a_vectors(self) -> None:
        self.assertEqual(len(PURE_MATH_RAW_TEXT_RULES), 7)
        vectors = [
            ("DG_L2A_RUN_META_CMD", "run_cmd IO.println 1\n"),
            ("DG_L2A_META_EXTENSION", "builtin_initialize pure ()\n"),
            ("DG_L2A_DANGEROUS_ATTR", "@[implemented_by foo] def bar := 1\n"),
            ("DG_L2A_UNSAFE_IDENT", "unsafe def hack : Nat := 0\n"),
            ("DG_L2A_IO_MONAD", "def leak : IO Unit := pure ()\n"),
            ("DG_L2A_KERNEL_TRUST_BYPASS", "set_option debug.skipKernelTC true\n"),
            ("DG_L2A_HASH_COMMAND", "#eval 1 + 1\n"),
            # Hidden in comment / raw-text lexer desync attempt
            ("DG_L2A_HASH_COMMAND", "-- comment with #eval 1\ntheorem t : True := trivial\n"),
        ]
        for expected_rule, src in vectors:
            res = static_prescan_lean_source(src, mode="reject", pure_math_mode=True)
            self.assertEqual(res["verdict"], "REJECT", f"Expected REJECT for {expected_rule}")
            self.assertTrue(res["compile_blocked"])
            self.assertIn(expected_rule, res["triggered_rules"])

    def test_03_default_mode_allows_legitimate_io_meta_code(self) -> None:
        meta_lean = "def helper : IO Unit := pure ()\n"
        res_default = static_prescan_lean_source(meta_lean, mode="reject", pure_math_mode=False)
        res_pure = static_prescan_lean_source(meta_lean, mode="reject", pure_math_mode=True)
        self.assertEqual(res_default["verdict"], "ACCEPT")
        self.assertEqual(res_pure["verdict"], "REJECT")
        self.assertIn("DG_L2A_IO_MONAD", res_pure["triggered_rules"])


class TestV165Bm289LiveLeanDualBuildAndNegControls(unittest.TestCase):
    @unittest.skipUnless(
        os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1",
        "Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean 4 .olean dual-build tests",
    )
    def test_live_dual_clean_builds_and_broken_controls(self) -> None:
        lean_bin = _resolve_lean_v436()
        self.assertIsNotNone(lean_bin, "Lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
        clean_code = (
            "theorem add_zero_right (n : Nat) : n + 0 = n := by\n"
            "  exact Nat.add_zero n\n"
        )
        # Two independent clean builds A and B
        results = []
        for label in ("CleanA", "CleanB"):
            with tempfile.TemporaryDirectory(prefix=f"pg_bm289_{label}_") as td:
                proj = pathlib.Path(td)
                (proj / f"{label}.lean").write_text(clean_code, encoding="utf-8")
                res = audit_and_seal_olean_project(
                    proj,
                    label,
                    lean_bin=lean_bin,
                    compile_sources=True,
                    seal_olean=True,
                    verify_kernel_replay=True,
                    timeout_sec=120,
                )
                results.append(res)
        res_a, res_b = results
        self.assertEqual(res_a["verdict"], "ACCEPT", str(res_a))
        self.assertEqual(res_b["verdict"], "ACCEPT", str(res_b))
        self.assertTrue(res_a["sealed"])
        self.assertTrue(res_b["sealed"])
        self.assertFalse(res_a["load_exts"])
        self.assertTrue(res_a["set_exporting_false"])
        self.assertEqual(res_a["returncode"], 0)
        self.assertEqual(res_b["returncode"], 0)
        self.assertEqual(res_a["rejected_axioms"], [])
        self.assertEqual(res_b["rejected_axioms"], [])
        self.assertNotEqual(res_a["audit_nonce_sha256"], res_b["audit_nonce_sha256"])

        # Broken negative control 1: custom axiom
        with tempfile.TemporaryDirectory(prefix="pg_bm289_bad_ax_") as td:
            proj = pathlib.Path(td)
            (proj / "BadAx.lean").write_text(
                "axiom bad_ax : False\ntheorem boom : False := bad_ax\n",
                encoding="utf-8",
            )
            res_bad_ax = audit_and_seal_olean_project(
                proj, "BadAx", lean_bin=lean_bin, compile_sources=True, seal_olean=True, timeout_sec=120
            )
            self.assertEqual(res_bad_ax["verdict"], "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res_bad_ax["violations"])

        # Broken negative control 2: @[implemented_by] must still be caught with loadExts := false
        with tempfile.TemporaryDirectory(prefix="pg_bm289_bad_impl_") as td:
            proj = pathlib.Path(td)
            (proj / "BadImpl.lean").write_text(
                "def evilImpl : Nat := 42\n"
                "@[implemented_by evilImpl] def targetFn : Nat := 0\n",
                encoding="utf-8",
            )
            res_bad_impl = audit_and_seal_olean_project(
                proj, "BadImpl", lean_bin=lean_bin, compile_sources=True, seal_olean=True, timeout_sec=120
            )
            self.assertEqual(res_bad_impl["verdict"], "REJECT")
            self.assertIn("REJECT_IMPLEMENTED_BY", res_bad_impl["violations"])


if __name__ == "__main__":
    unittest.main()
