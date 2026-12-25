# SPDX-License-Identifier: MIT
"""Verifier-First unit + live Lean 4.36.0 .olean suite for strict_olean_policy v2.1.

Zero external dependencies, zero ast.Assert (python3 -O safe), zero ASCII-36.
Covers K1-K4 (BLG-8E5B3CEE / worker-r ad19cbba6318c283) and K5-K6
(transitive AXIOM_DECL + trusted-prefix .olean origin spoofing).
"""
from __future__ import annotations

import ast
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

_THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import proofgate.strict_olean_policy as policy_mod
from proofgate.strict_olean_policy import (
    ALLOWED_STANDARD_AXIOMS,
    POLICY_VERSION,
    STRICT_OLEAN_AUDIT_LIB_V2_SRC,
    ZERO_AXIOMS,
    StrictOleanAuditPolicyV2,
    build_strict_olean_audit_runner_v2,
    escape_protocol_field,
    evaluate_strict_olean_policy_v2,
    unescape_protocol_field,
)

LEAN_BIN = shutil.which("lean")
RUN_LIVE_LEAN = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "") == "1"


class TestStrictOleanPolicyV21Unit(unittest.TestCase):
    def test_01_k1_partial_decl_rejected_and_configurable(self) -> None:
        stdout = "PG_POLICY_VIOLATION|PARTIAL_DECL|Foo.loop|partial_defn\n"
        dec = evaluate_strict_olean_policy_v2(stdout, "", 0)
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_PARTIAL_DECLARATION")
        relaxed = StrictOleanAuditPolicyV2(reject_partial=False)
        dec_ok = evaluate_strict_olean_policy_v2(stdout + "PG_POLICY_OK|1\n", "", 0, policy=relaxed)
        self.assertEqual(dec_ok.verdict, "ACCEPT")

    def test_02_k3_builtin_initialize_rejected_and_configurable(self) -> None:
        stdout = "PG_POLICY_VIOLATION|BUILTIN_INITIALIZE_DECL|Bad.initHook|io_unit_builtin_init\n"
        dec = evaluate_strict_olean_policy_v2(stdout, "", 0)
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_BUILTIN_INITIALIZE_DECLARATION")
        relaxed = StrictOleanAuditPolicyV2(reject_builtin_initialize=False)
        dec_ok = evaluate_strict_olean_policy_v2(stdout + "PG_POLICY_OK|1\n", "", 0, policy=relaxed)
        self.assertEqual(dec_ok.verdict, "ACCEPT")

    def test_03_k4_percent_escape_roundtrip_and_no_delimiters(self) -> None:
        raw = "\u00abt|evil\nPG_POLICY_OK|1\r%25\u00bb"
        enc = escape_protocol_field(raw)
        self.assertNotIn("|", enc)
        self.assertNotIn("\n", enc)
        self.assertNotIn("\r", enc)
        self.assertEqual(unescape_protocol_field(enc), raw)
        line = f"PG_POLICY_VIOLATION|TRANSITIVE_AXIOM|{enc}|sorryAx\n"
        dec = evaluate_strict_olean_policy_v2(line, "", 0)
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_SORRYAX")

    def test_04_k4_extra_unescaped_pipe_and_bad_percent_fail_closed(self) -> None:
        dec_pipe = evaluate_strict_olean_policy_v2(
            "PG_POLICY_VIOLATION|TRANSITIVE_AXIOM|a|b|sorryAx\n", "", 0
        )
        self.assertEqual(dec_pipe.verdict, "REJECT")
        self.assertEqual(dec_pipe.primary_code, "REJECT_POLICY_AUDIT_ERROR")
        dec_pct = evaluate_strict_olean_policy_v2(
            "PG_POLICY_VIOLATION|TRANSITIVE_AXIOM|a%ZZb|sorryAx\n", "", 0
        )
        self.assertEqual(dec_pct.verdict, "REJECT")
        self.assertEqual(dec_pct.primary_code, "REJECT_POLICY_AUDIT_ERROR")

    def test_05_contradictory_or_duplicate_ok_sentinel_fail_closed(self) -> None:
        dec_dup = evaluate_strict_olean_policy_v2("PG_POLICY_OK|2\nPG_POLICY_OK|2\n", "", 0)
        self.assertEqual(dec_dup.verdict, "REJECT")
        self.assertEqual(dec_dup.primary_code, "REJECT_POLICY_AUDIT_ERROR")
        dec_contra = evaluate_strict_olean_policy_v2(
            "PG_POLICY_VIOLATION|AXIOM_DECL|badAx|badAx\nPG_POLICY_OK|1\n", "", 0
        )
        self.assertEqual(dec_contra.verdict, "REJECT")
        self.assertIn("REJECT_POLICY_AUDIT_ERROR", dec_contra.violations)

    def test_06_k5_transitive_axiom_decl_rejected(self) -> None:
        stdout = "PG_POLICY_VIOLATION|AXIOM_DECL|backdoor|transitive_import:EvilHelper:backdoor\n"
        dec = evaluate_strict_olean_policy_v2(stdout, "", 0)
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_CUSTOM_AXIOM_DECL")
        self.assertIn("transitive_import:EvilHelper:backdoor", dec.rejected_axioms)

    def test_07_k6_spoofed_trusted_prefix_rejected_and_root_validation(self) -> None:
        stdout = (
            "PG_POLICY_VIOLATION|SPOOFED_TRUSTED_PREFIX|Mathlib.EvilSpoof|"
            "untrusted_olean_origin:/tmp/proj/Mathlib/EvilSpoof.olean\n"
        )
        dec = evaluate_strict_olean_policy_v2(stdout, "", 0)
        self.assertEqual(dec.verdict, "REJECT")
        self.assertEqual(dec.primary_code, "REJECT_SPOOFED_TRUSTED_PREFIX")
        with self.assertRaises(ValueError):
            StrictOleanAuditPolicyV2(trusted_olean_roots=("/bad/\"path",))
        with self.assertRaises(ValueError):
            StrictOleanAuditPolicyV2(trusted_olean_roots=("/bad\npath",))

    def test_08_policy_hierarchy_and_runner_determinism(self) -> None:
        self.assertEqual(POLICY_VERSION, "2.5.0-v165-bm289-hardened")
        p_cf = StrictOleanAuditPolicyV2.choice_free()
        self.assertEqual(StrictOleanAuditPolicyV2.zero_axiom().allowed_axioms, ZERO_AXIOMS)
        self.assertEqual(StrictOleanAuditPolicyV2.standard().allowed_axioms, ALLOWED_STANDARD_AXIOMS)
        r1 = build_strict_olean_audit_runner_v2("PgTarget", p_cf)
        r2 = build_strict_olean_audit_runner_v2("PgTarget", p_cf)
        self.assertEqual(r1, r2)
        self.assertIn("true true []", r1)
        with self.assertRaises(ValueError):
            build_strict_olean_audit_runner_v2("Bad; #eval 1")

    def test_09_nonzero_rc_and_missing_sentinel_fail_closed(self) -> None:
        dec_rc = evaluate_strict_olean_policy_v2("PG_POLICY_OK|1\n", "boom", 1)
        self.assertEqual(dec_rc.verdict, "REJECT")
        self.assertEqual(dec_rc.primary_code, "REJECT_POLICY_AUDIT_ERROR")
        dec_empty = evaluate_strict_olean_policy_v2("", "", 0)
        self.assertEqual(dec_empty.verdict, "REJECT")
        self.assertEqual(dec_empty.primary_code, "REJECT_POLICY_AUDIT_ERROR")

    def test_10_zero_ast_assert_and_zero_ascii36_hygiene(self) -> None:
        for p in (pathlib.Path(policy_mod.__file__).resolve(), pathlib.Path(__file__).resolve()):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"ASCII-36 found in {p.name}")
            tree = ast.parse(txt)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {p.name}")


    def test_10b_coi0_fail_open_empty_protocol_traversal_unsealed_rejected(self) -> None:
        from unittest.mock import patch
        from proofgate.strict_olean_policy import audit_and_seal_olean_project

        dec_empty = evaluate_strict_olean_policy_v2(
            "PG_POLICY_OK|0\n",
            policy=StrictOleanAuditPolicyV2.zero_axiom(),
        )
        self.assertEqual(dec_empty.verdict, "REJECT")
        self.assertIn("REJECT_EMPTY_OLEAN_AUDIT", dec_empty.violations)

        dec_unrec = evaluate_strict_olean_policy_v2(
            "PG_POLICY_FATAL|CORRUPT\nPG_POLICY_OK|1\n",
            policy=StrictOleanAuditPolicyV2.zero_axiom(),
        )
        self.assertEqual(dec_unrec.verdict, "REJECT")
        self.assertIn("REJECT_POLICY_AUDIT_ERROR", dec_unrec.violations)

        with self.assertRaises(ValueError):
            pol_trav = StrictOleanAuditPolicyV2(trusted_olean_roots=("/usr/lib/lean/../../../tmp/evil",))
            build_strict_olean_audit_runner_v2("CleanMod", pol_trav)

        class _FakeProc:
            returncode = 0
            stdout = "PG_POLICY_NONCE_START|0123456789abcdef0123456789abcdef\nPG_POLICY_OK|2|0123456789abcdef0123456789abcdef\nPG_POLICY_NONCE_END|0123456789abcdef0123456789abcdef\n"
            stderr = ""

        with tempfile.TemporaryDirectory() as td:
            proj = pathlib.Path(td)
            with patch("proofgate.strict_olean_policy._discover_lean_binary", return_value="/usr/bin/lean"), \
                 patch("proofgate.strict_olean_policy.secrets.token_hex", return_value="0123456789abcdef0123456789abcdef"), \
                 patch("proofgate.strict_olean_policy._run_subprocess_with_deadline", return_value=(_FakeProc(), False)):
                res_unsealed = audit_and_seal_olean_project(
                    proj,
                    "GhostMod",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=False,
                    seal_olean=True,
                )
            self.assertEqual(res_unsealed["verdict"], "REJECT")
            self.assertFalse(res_unsealed["passed"])
            self.assertFalse(res_unsealed["sealed"])
            self.assertIn("REJECT_UNSEALED_OLEAN_ARTIFACT", res_unsealed["violations"])

        dec_clean = evaluate_strict_olean_policy_v2(
            "PG_POLICY_OK|3\n",
            policy=StrictOleanAuditPolicyV2.zero_axiom(),
        )
        self.assertEqual(dec_clean.verdict, "ACCEPT")
        self.assertEqual(dec_clean.checked_const_count, 3)


@unittest.skipUnless(LEAN_BIN is not None and RUN_LIVE_LEAN, "live Lean 4.36.0 .olean tests require lean + PROOFGATE_REQUIRE_LEAN_TESTS=1")
class TestStrictOleanPolicyV21LiveLean(unittest.TestCase):
    _lib_tmp: tempfile.TemporaryDirectory[str]
    _lib_dir: pathlib.Path

    @classmethod
    def setUpClass(cls) -> None:
        if LEAN_BIN is None:
            raise unittest.SkipTest("lean binary not available")
        cls._lib_tmp = tempfile.TemporaryDirectory(prefix="pg_olean_v21_lib_")
        cls._lib_dir = pathlib.Path(cls._lib_tmp.name)
        lib_lean = cls._lib_dir / "PgStrictAuditLibV2.lean"
        lib_olean = cls._lib_dir / "PgStrictAuditLibV2.olean"
        lib_lean.write_text(STRICT_OLEAN_AUDIT_LIB_V2_SRC, encoding="utf-8")
        r_lib = subprocess.run(
            [LEAN_BIN, "-R", str(cls._lib_dir), "-o", str(lib_olean), str(lib_lean)],
            capture_output=True,
            text=True,
            check=False,
        )
        if r_lib.returncode != 0:
            raise RuntimeError(f"Failed compiling PgStrictAuditLibV2.lean: {r_lib.stdout} {r_lib.stderr}")

    @classmethod
    def tearDownClass(cls) -> None:
        cls._lib_tmp.cleanup()

    def _audit_files(
        self,
        files: dict[str, str],
        target_module: str,
        policy: StrictOleanAuditPolicyV2,
    ) -> policy_mod.StrictOleanPolicyDecisionV2:
        if LEAN_BIN is None:
            raise unittest.SkipTest("lean binary not available")
        with tempfile.TemporaryDirectory(prefix="pg_olean_v21_case_") as tmp:
            tmp_dir = pathlib.Path(tmp)
            env = os.environ.copy()
            env["LEAN_PATH"] = f"{tmp_dir}:{self._lib_dir}"
            for rel, src in files.items():
                mod_lean = tmp_dir / rel
                mod_lean.parent.mkdir(parents=True, exist_ok=True)
                mod_olean = mod_lean.with_suffix(".olean")
                mod_lean.write_text(src, encoding="utf-8")
                r_mod = subprocess.run(
                    [LEAN_BIN, "-R", str(tmp_dir), "-o", str(mod_olean), str(mod_lean)],
                    capture_output=True,
                    text=True,
                    env=env,
                    check=False,
                )
                self.assertEqual(r_mod.returncode, 0, f"Compile failed for {rel}: {r_mod.stdout} {r_mod.stderr}")
            runner_lean = tmp_dir / "PgRunner.lean"
            runner_lean.write_text(
                build_strict_olean_audit_runner_v2(target_module, policy),
                encoding="utf-8",
            )
            r_run = subprocess.run(
                [LEAN_BIN, "-R", str(tmp_dir), str(runner_lean)],
                capture_output=True,
                text=True,
                env=env,
                check=False,
            )
            return evaluate_strict_olean_policy_v2(r_run.stdout, r_run.stderr, r_run.returncode, policy=policy)

    def test_11_live_clean_module_accepted(self) -> None:
        dec = self._audit_files(
            {"CleanMod.lean": "theorem t_add (n : Nat) : n + 0 = n := Nat.add_zero n\n"},
            "CleanMod",
            StrictOleanAuditPolicyV2.zero_axiom(),
        )
        self.assertEqual(dec.verdict, "ACCEPT")
        self.assertEqual(dec.primary_code, "STRICT_OLEAN_POLICY_ACCEPT")

    def test_12_live_k1_partial_def_rejected(self) -> None:
        dec = self._audit_files(
            {"PartialMod.lean": "partial def loop (n : Nat) : Nat := loop n\n"},
            "PartialMod",
            StrictOleanAuditPolicyV2.standard(),
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertIn("REJECT_PARTIAL_DECLARATION", dec.violations)

    def test_13_live_k3_builtin_initialize_rejected(self) -> None:
        dec = self._audit_files(
            {"BuiltinInitMod.lean": "builtin_initialize x : IO.Ref Nat <- IO.mkRef 0\n"},
            "BuiltinInitMod",
            StrictOleanAuditPolicyV2.standard(),
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertIn("REJECT_BUILTIN_INITIALIZE_DECLARATION", dec.violations)

    def test_14_live_k2_transitive_import_unsafe_rejected(self) -> None:
        dec = self._audit_files(
            {
                "BadDep.lean": "unsafe def badVal : Nat := 7\ndef safeVal : Nat := 7\n",
                "CleanCaller.lean": "import BadDep\ntheorem ok : safeVal = 7 := rfl\n",
            },
            "CleanCaller",
            StrictOleanAuditPolicyV2.standard(),
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertIn("REJECT_UNSAFE_DECLARATION", dec.violations)

    def test_15_live_k4_guillemet_pipe_injection_blocked(self) -> None:
        dec = self._audit_files(
            {"GuillemetMod.lean": "theorem \u00abt|evil\u00bb : False := sorry\n"},
            "GuillemetMod",
            StrictOleanAuditPolicyV2.standard(),
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertIn("REJECT_SORRYAX", dec.violations)

    def test_16_live_k5_transitive_axiom_decl_rejected(self) -> None:
        dec = self._audit_files(
            {
                "EvilHelper.lean": "axiom backdoor : False\ndef okVal : Nat := 42\n",
                "CleanTarget.lean": "import EvilHelper\ntheorem t : okVal = 42 := rfl\n",
            },
            "CleanTarget",
            StrictOleanAuditPolicyV2.standard(),
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertIn("REJECT_CUSTOM_AXIOM_DECL", dec.violations)

    def test_17_live_k6_mathlib_prefix_spoof_rejected(self) -> None:
        dec = self._audit_files(
            {
                "Mathlib/EvilSpoof.lean": (
                    "unsafe def badPtr : Nat := 1\n"
                    "partial def badLoop (n : Nat) : Nat := badLoop n\n"
                    "axiom spoofAx : False\n"
                ),
                "SpoofTarget.lean": "import Mathlib.EvilSpoof\ntheorem ok : 1 + 1 = 2 := rfl\n",
            },
            "SpoofTarget",
            StrictOleanAuditPolicyV2.standard(),
        )
        self.assertEqual(dec.verdict, "REJECT")
        self.assertIn("REJECT_SPOOFED_TRUSTED_PREFIX", dec.violations)
        self.assertIn("REJECT_CUSTOM_AXIOM_DECL", dec.violations)
        self.assertIn("REJECT_UNSAFE_DECLARATION", dec.violations)
        self.assertIn("REJECT_PARTIAL_DECLARATION", dec.violations)


    def test_18_live_audit_and_seal_olean_project_merkle_root(self) -> None:
        from proofgate.strict_olean_policy import audit_and_seal_olean_project

        with tempfile.TemporaryDirectory(prefix="pg_seal_ok_") as td:
            proj = pathlib.Path(td)
            (proj / "CleanSeal.lean").write_text(
                "theorem t_seal (n : Nat) : n + 0 = n := Nat.add_zero n" + chr(10),
                encoding="utf-8",
            )
            ok = audit_and_seal_olean_project(proj, "CleanSeal", lean_bin=LEAN_BIN)
            self.assertEqual(ok["verdict"], "ACCEPT")
            self.assertTrue(ok["sealed"])
            self.assertIsNotNone(ok["merkle_root_sha256"])
            self.assertEqual(len(ok["merkle_root_sha256"]), 64)
            self.assertEqual(len(ok["olean_artifacts"]), 1)
            self.assertEqual(ok["olean_artifacts"][0]["module"], "CleanSeal")

        with tempfile.TemporaryDirectory(prefix="pg_seal_bad_") as td:
            proj = pathlib.Path(td)
            (proj / "BadPartial.lean").write_text(
                "partial def badLoop (n : Nat) : Nat := badLoop (n + 1)" + chr(10),
                encoding="utf-8",
            )
            bad = audit_and_seal_olean_project(proj, "BadPartial", lean_bin=LEAN_BIN)
            self.assertEqual(bad["verdict"], "REJECT")
            self.assertFalse(bad["sealed"])
            self.assertIsNone(bad["merkle_root_sha256"])
            self.assertIn("REJECT_PARTIAL_DECLARATION", bad["violations"])

    def test_19_cli_and_action_runner_check_olean_policy(self) -> None:
        import io
        import json
        from contextlib import redirect_stdout
        from unittest.mock import patch
        from proofgate.action_runner import run_from_env
        from proofgate.cli import main as cli_main

        with tempfile.TemporaryDirectory(prefix="pg_seal_cli_") as td:
            proj = pathlib.Path(td)
            target = proj / "CleanCli.lean"
            target.write_text(
                "theorem t_cli (n : Nat) : 0 + n = n := Nat.zero_add n" + chr(10),
                encoding="utf-8",
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(["check-olean-policy", str(target), "--root", str(proj), "--format", "json"])
            self.assertEqual(rc, 0)
            data = json.loads(buf.getvalue())
            self.assertEqual(data["verdict"], "ACCEPT")
            self.assertTrue(data["sealed"])
            self.assertEqual(len(data["merkle_root_sha256"]), 64)

            with patch.dict(os.environ, {"INPUT_MODE": "check-olean-policy", "INPUT_TARGET": str(target), "INPUT_FORMAT": "json"}, clear=False):
                buf_ar = io.StringIO()
                with redirect_stdout(buf_ar):
                    rc_ar = run_from_env()
                self.assertEqual(rc_ar, 0)
                ar_data = json.loads(buf_ar.getvalue())
                self.assertEqual(ar_data["verdict"], "ACCEPT")
                self.assertTrue(ar_data["sealed"])

if __name__ == "__main__":
    unittest.main()
