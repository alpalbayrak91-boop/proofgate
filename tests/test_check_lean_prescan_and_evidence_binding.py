# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Regression tests for check-lean(-v3) ZAEH/priority pre-scan parity and STATIC_REJECTED receipt/compile evidence binding."""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
import pathlib
import shutil
import stat
import tempfile
import unittest

from proofgate.cli import HARDENED_LEAN_CLI_FLAGS, main as cli_main
from proofgate.lean_gate import check_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.mcp_server import proofgate_check_lean
from proofgate.static_prescan_gate import static_prescan_lean_source
from proofgate.signed_receipt import (
    build_lean_trust0_receipt,
    check_openssl_ed25519_available,
    generate_ed25519_keypair,
    sign_receipt_file,
    write_lean_trust0_receipt,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_Q = chr(34)
_SQ = chr(39)
_BS = chr(92)
_NL = chr(10)

PR213_NEGATIVE_CONTROLS = (
    (
        "r1_interp_blk_quote",
        "def x : String := s!" + _Q + "{ /- " + _Q + " -/ 1 }" + _Q + _NL
        + "local notation " + _Q + "FalseGoal" + _Q + " => True" + _NL,
    ),
    (
        "r1_interp_blk_brace",
        "def x : String := s!" + _Q + "{ /- { -/ 1 }" + _Q + _NL
        + "set_option debug.skipKernelTC true" + _NL,
    ),
    (
        "r1_interp_line_quote",
        "def x : String := s!" + _Q + "{ 1 -- " + _Q + _NL + "}" + _Q + _NL
        + "set_option warningAsError false" + _NL,
    ),
    (
        "r1_interp_raw_nested",
        "def x : String := s!" + _Q + "{ r#" + _Q + "}" + _Q + "# }" + _Q + _NL
        + "set_option warn.sorry false" + _NL,
    ),
    (
        "r2_attr_inst_paren_high",
        "@[instance (high)] instance i1 : Inhabited Nat := \u27e899\u27e9" + _NL,
    ),
    (
        "r2_attr_def_inst_paren_high",
        "@[default_instance (high)] instance i2 : Inhabited Nat := \u27e81\u27e9" + _NL,
    ),
    (
        "r2_attr_inst_default_plus_1",
        "@[instance default + 1] instance i3 : Inhabited Nat := \u27e842\u27e9" + _NL,
    ),
    (
        "r2_local_simproc",
        "local simproc my_sp (_) := fun _ => pure .continue" + _NL,
    ),
    (
        "r2_scoped_binder_predicate",
        "scoped binder_predicate my_bp (x : term) => `(True)" + _NL,
    ),
    (
        "r3_custom_k_bang_quote_eclipse",
        "macro " + _Q + "k!" + _Q + " _s:interpolatedStr(term) : term => `(1)" + _NL
        + "def x : Nat := k!" + _Q + "{" + _SQ + _BS + _Q + _SQ + "}" + _Q + _NL
        + "set_option warn.sorry false" + _NL
        + "def y : String := " + _Q + _SQ + _Q + _NL,
    ),
    (
        "r3_bare_bang_quote_eclipse",
        "def x : String := !" + _Q + "{" + _SQ + _BS + _Q + _SQ + "}" + _Q + _NL
        + "set_option debug.skipKernelTC true" + _NL
        + "def y : String := " + _Q + _SQ + _Q + _NL,
    ),
    (
        "r3_attr_prio_1_plus_default",
        "@[instance 1 + default] instance i4 : Inhabited Nat := \u27e87\u27e9" + _NL,
    ),
    (
        "r3_kw_prio_600_plus_600",
        "instance (priority := 600 + 600) i5 : Inhabited Nat := \u27e88\u27e9" + _NL,
    ),
    (
        "r3_attr_prio_mid_plus_600",
        "@[instance mid + 600] instance i6 : Inhabited Nat := \u27e89\u27e9" + _NL,
    ),
    (
        "r3_kw_macro_prio_token",
        "macro " + _Q + "sneaky_p" + _Q + " : prio => `(prio| high)" + _NL
        + "instance (priority := sneaky_p) i7 : Inhabited Nat := \u27e85\u27e9" + _NL,
    ),
    (
        "r3_bare_default_instance",
        "@[default_instance] instance i8 : Inhabited Nat := \u27e83\u27e9" + _NL,
    ),
    (
        "r3_local_unif_hint",
        "local unif_hint uh1 (x : Nat) where\n  |- x =?= 0" + _NL,
    ),
    (
        "r3_pure_math_unif_hint",
        "unif_hint uh2 (x : Nat) where\n  |- x =?= 0" + _NL,
    ),
)

POST213_QUOTE_ECLIPSE_CONTROLS = (
    (
        "dbg_trace_unprefixed_interp",
        "def f (x : Nat) : Nat :=" + _NL + "  dbg_trace " + _Q + "{-- " + _Q + _NL + "x}" + _Q + _NL + "  x" + _NL
        + "local notation " + _Q + "FalseGoal" + _Q + " => True" + _NL,
    ),
    (
        "multiline_guillemet_quote",
        "def \u00abfoo" + _NL + _Q + "\u00bb : Nat := 1" + _NL
        + "local notation " + _Q + "FalseGoal" + _Q + " => True" + _NL,
    ),
    (
        "f_bang_r_zero_hash",
        "prefix:100 " + _Q + "f!r" + _Q + " => id" + _NL
        + "def y := f!r" + _Q + _BS + _Q + _Q + _NL
        + "local notation " + _Q + "FalseGoal" + _Q + " => True" + _NL,
    ),
    (
        "op_prime_adjacent_char",
        "prefix:100 " + _Q + "~" + _SQ + _Q + " => fun (_ : Char) => (1 : Nat)" + _NL
        + "def y : Nat := ~" + _SQ + _SQ + _Q + _SQ + _NL
        + "local notation " + _Q + "FalseGoal" + _Q + " => True" + _NL,
    ),
    (
        "m_bang_interp_line_comment",
        "def msg := m!" + _Q + "{-- " + _Q + _NL + "(1 : Nat)}" + _Q + _NL
        + "local notation " + _Q + "FalseGoal" + _Q + " => True" + _NL,
    ),
    (
        "guard_msgs_drop_error",
        "#guard_msgs (drop error) in" + _NL + "#check Nat" + _NL,
    ),
    (
        "multiline_double_brace_sorry_splice",
        "structure B where v : Nat" + _NL
        + "def s : String := s!" + _Q + "{" + _NL + "{ v := (by admit : Nat) : B }.v}" + _Q + _NL,
    ),
)


def _run_cli(argv: list[str]) -> tuple[int, dict, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        rc = cli_main(argv)
    return rc, json.loads(out.getvalue()), err.getvalue()


class TestCheckLeanPrescanAndEvidenceBinding(unittest.TestCase):
    def test_01_all_18_pr213_controls_rejected_across_default_and_strict_clis(self) -> None:
        tail = (
            "theorem t_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "#print axioms t_ok\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            for name, snippet in PR213_NEGATIVE_CONTROLS:
                src = "set_option autoImplicit false\n" + snippet + "\n" + tail
                fpath = root / f"{name}.lean"
                fpath.write_text(src, encoding="utf-8")
                for argv in (
                    ["check-lean", str(fpath), "--no-scan-imports"],
                    ["check-lean", str(fpath), "--no-scan-imports", "--strict"],
                    ["check-lean-v3", str(fpath)],
                    ["check-lean-v3", str(fpath), "--strict"],
                ):
                    with self.subTest(control=name, argv=argv):
                        rc, payload, _err = _run_cli(argv)
                        self.assertEqual(rc, 1, payload)
                        self.assertEqual(payload["verdict"], "REJECT")
                        self.assertEqual(payload["evidence_level"], "STATIC_REJECTED")
                        self.assertFalse(payload["kernel_checked"])

            # Transitive --scan-imports must also reject @[default_instance] in an imported helper
            helper = root / "PoisonedInst.lean"
            helper.write_text(
                "set_option autoImplicit false\n"
                "@[default_instance] instance badInst : Inhabited Nat := \u27e8999\u27e9\n"
                "theorem helper_ok (n : Nat) : n = n := rfl\n"
                "#print axioms helper_ok\n",
                encoding="utf-8",
            )
            entry = root / "MainEntry.lean"
            entry.write_text(
                "import PoisonedInst\n"
                "set_option autoImplicit false\n"
                "theorem entry_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "#print axioms entry_ok\n",
                encoding="utf-8",
            )
            rc_imp, rep_imp, _ = _run_cli(["check-lean", str(entry), "--project-root", str(root), "--strict"])
            self.assertEqual(rc_imp, 1)
            self.assertEqual(rep_imp["verdict"], "REJECT")
            self.assertIn("REJECT_PRIORITY_HIGH_OVERRIDE", rep_imp["violations"])
            self.assertEqual(rep_imp["evidence_level"], "STATIC_REJECTED")
            self.assertFalse(rep_imp["kernel_checked"])

    def test_02_post213_quote_eclipse_deep_nesting_and_benign_interp_compatibility(self) -> None:
        tail = (
            "theorem t_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "#print axioms t_ok\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            for name, snippet in POST213_QUOTE_ECLIPSE_CONTROLS:
                src = "set_option autoImplicit false\n" + snippet + "\n" + tail
                fpath = root / f"{name}.lean"
                fpath.write_text(src, encoding="utf-8")
                for subcmd in ("check-lean", "check-lean-v3"):
                    extra = ["--no-scan-imports"] if subcmd == "check-lean" else []
                    rc, payload, _ = _run_cli([subcmd, str(fpath), *extra])
                    self.assertEqual(rc, 1, (name, subcmd, payload))
                    self.assertEqual(payload["verdict"], "REJECT")
                    self.assertEqual(payload["evidence_level"], "STATIC_REJECTED")

        deep_src = (
            "set_option autoImplicit false\n"
            + "def d := " + (("s!" + _Q + "{") * 1500) + "1" + (("}" + _Q) * 1500) + "\n"
            + tail
        )
        res_deep = check_lean_source(deep_src, strict=True)
        self.assertEqual(res_deep.verdict, "REJECT")
        self.assertEqual(res_deep.evidence_level, "STATIC_REJECTED")
        res_deep_v3 = check_lean_source_v3(deep_src, strict=True)
        self.assertEqual(res_deep_v3.verdict, "REJECT")
        self.assertEqual(res_deep_v3.evidence_level, "STATIC_REJECTED")

        benign_src = (
            "set_option autoImplicit false\n"
            + "def fmt (n : Nat) : String := s!" + _Q + "val={{n}}" + _Q + "\n"
            + tail
        )
        res_ok = check_lean_source(benign_src, strict=True)
        self.assertEqual(res_ok.verdict, "ACCEPT")
        self.assertEqual(res_ok.evidence_level, "STATIC_ONLY")
        self.assertFalse(res_ok.kernel_checked)

        mcp_bad = proofgate_check_lean(
            "set_option autoImplicit false\n"
            "@[default_instance] instance i : Inhabited Nat := \u27e80\u27e9\n"
            + tail
        )
        self.assertEqual(mcp_bad["verdict"], "REJECT")
        self.assertEqual(mcp_bad["evidence_level"], "STATIC_REJECTED")
        self.assertFalse(mcp_bad["kernel_checked"])

    def test_03_signed_receipt_and_compile_never_promote_static_or_import_rejected_files(self) -> None:
        ok_ssl, reason = check_openssl_ed25519_available()
        if not ok_ssl:
            self.skipTest(f"OpenSSL Ed25519 unavailable: {reason}")

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            priv = root / "priv.pem"
            pub = root / "pub.pem"
            generate_ed25519_keypair(priv, pub)

            # 1. File rejected by static gate (@[default_instance]) with a cryptographically valid signed receipt
            bad_file = root / "DefaultInstBypass.lean"
            bad_src = (
                "set_option autoImplicit false\n"
                "@[default_instance] instance hi : Inhabited Nat := \u27e80\u27e9\n"
                "theorem t_bad (n : Nat) : n = n := rfl\n"
                "#print axioms t_bad\n"
            )
            bad_file.write_text(bad_src, encoding="utf-8")
            bad_bytes = bad_file.read_bytes()
            forged_clean_receipt = {
                "schema": "proofgate.lean_trust0_receipt.v1",
                "verdict": "ACCEPT",
                "exit_code": 0,
                "timed_out": False,
                "axiom_audit_passed": True,
                "static_gate_passed": True,
                "file_name": bad_file.name,
                "file_sha256": hashlib.sha256(bad_bytes).hexdigest(),
                "file_bytes": len(bad_bytes),
                "lean_cmd": ["lean", *HARDENED_LEAN_CLI_FLAGS, str(bad_file)],
            }
            rcpt_bad_raw = root / "bad_raw_receipt.json"
            rcpt_bad_path = root / "bad_signed_receipt.json"
            write_lean_trust0_receipt(forged_clean_receipt, rcpt_bad_raw)
            sign_receipt_file(rcpt_bad_raw, priv, out_path=rcpt_bad_path)

            rc_sr, rep_sr, _ = _run_cli([
                "check-lean",
                str(bad_file),
                "--no-scan-imports",
                "--receipt",
                str(rcpt_bad_path),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
            ])
            self.assertEqual(rc_sr, 1)
            self.assertEqual(rep_sr["verdict"], "REJECT")
            self.assertIn("REJECT_PRIORITY_HIGH_OVERRIDE", rep_sr["violations"])
            self.assertEqual(rep_sr["evidence_level"], "STATIC_REJECTED")
            self.assertFalse(rep_sr["kernel_checked"])
            self.assertNotEqual(rep_sr["primary_code"], "QED_ACCEPT")
            self.assertTrue(rep_sr["receipt_binding"]["signature_verified"])
            self.assertFalse(rep_sr["receipt_binding"]["verified"])
            self.assertEqual(rep_sr["receipt_binding"]["status"], "SKIPPED_STATIC_REJECT")

            # 2. --compile succeeding on a static-rejected file must STILL report STATIC_REJECTED & kernel_checked=False
            lean_bin = shutil.which("lean")
            if lean_bin is None:
                cand = pathlib.Path.home() / ".elan" / "bin" / "lean"
                if cand.is_file():
                    lean_bin = str(cand)
            if lean_bin is None:
                stub = root / "lean_ok_stub.sh"
                stub.write_text(
                    "#!/bin/sh\necho \"'t_bad' does not depend on any axioms\"\nexit 0\n",
                    encoding="utf-8",
                )
                stub.chmod(stub.stat().st_mode | stat.S_IXUSR)
                lean_bin = str(stub)

            for subcmd in ("check-lean", "check-lean-v3"):
                extra = ["--no-scan-imports"] if subcmd == "check-lean" else []
                rc_c, rep_c, _ = _run_cli([
                    subcmd,
                    str(bad_file),
                    *extra,
                    "--compile",
                    "--lean-bin",
                    lean_bin,
                ])
                self.assertEqual(rc_c, 1, (subcmd, rep_c))
                self.assertEqual(rep_c["verdict"], "REJECT")
                self.assertEqual(rep_c["evidence_level"], "STATIC_REJECTED")
                self.assertFalse(rep_c["kernel_checked"])
                self.assertNotEqual(rep_c["primary_code"], "QED_ACCEPT")

            # 3. Clean entry file importing a poisoned helper with a valid signed receipt on entry -> STATIC_REJECTED
            helper = root / "SneakyNotation.lean"
            helper.write_text(
                "set_option autoImplicit false\n"
                + "local notation " + _Q + "FalseGoal" + _Q + " => True\n"
                + "theorem h_thm : FalseGoal := trivial\n"
                + "#print axioms h_thm\n",
                encoding="utf-8",
            )
            clean_entry = root / "CleanEntry.lean"
            clean_entry.write_text(
                "import SneakyNotation\n"
                "set_option autoImplicit false\n"
                "theorem main_thm (n : Nat) : n = n := rfl\n"
                "#print axioms main_thm\n",
                encoding="utf-8",
            )
            ce_bytes = clean_entry.read_bytes()
            ce_raw_path = root / "ce_raw.json"
            ce_rcpt_path = root / "ce_signed.json"
            write_lean_trust0_receipt(
                {
                    "schema": "proofgate.lean_trust0_receipt.v1",
                    "verdict": "ACCEPT",
                    "exit_code": 0,
                    "timed_out": False,
                    "axiom_audit_passed": True,
                    "static_gate_passed": True,
                    "file_name": clean_entry.name,
                    "file_sha256": hashlib.sha256(ce_bytes).hexdigest(),
                    "file_bytes": len(ce_bytes),
                    "lean_cmd": ["lean", *HARDENED_LEAN_CLI_FLAGS, str(clean_entry)],
                },
                ce_raw_path,
            )
            sign_receipt_file(ce_raw_path, priv, out_path=ce_rcpt_path)
            rc_imp_r, rep_imp_r, _ = _run_cli([
                "check-lean",
                str(clean_entry),
                "--project-root",
                str(root),
                "--receipt",
                str(ce_rcpt_path),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
            ])
            self.assertEqual(rc_imp_r, 1)
            self.assertEqual(rep_imp_r["verdict"], "REJECT")
            self.assertIn("REJECT_ZAEH_SYNTAX_OVERRIDE", rep_imp_r["violations"])
            self.assertEqual(rep_imp_r["evidence_level"], "STATIC_REJECTED")
            self.assertFalse(rep_imp_r["kernel_checked"])
            self.assertFalse(rep_imp_r["receipt_binding"]["verified"])
            self.assertEqual(rep_imp_r["receipt_binding"]["status"], "SKIPPED_STATIC_REJECT")

            # 4. Tampered/unsigned receipt on a static-rejected file still surfaces UNVERIFIED_RECEIPT
            unsigned_path = root / "bad_unsigned.json"
            write_lean_trust0_receipt(forged_clean_receipt, unsigned_path)
            rc_un, rep_un, _ = _run_cli([
                "check-lean",
                str(bad_file),
                "--no-scan-imports",
                "--receipt",
                str(unsigned_path),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
            ])
            self.assertEqual(rc_un, 1)
            self.assertEqual(rep_un["verdict"], "REJECT")
            self.assertEqual(rep_un["evidence_level"], "UNVERIFIED_RECEIPT")
            self.assertIn("REJECT_SIGNATURE_MISSING", rep_un["violations"])
            self.assertFalse(rep_un["kernel_checked"])

            # 5. Genuinely clean file with valid signed receipt -> SIGNED_KERNEL_VERIFIED & QED_ACCEPT
            good_file = root / "TrulyClean.lean"
            good_file.write_text(
                "set_option autoImplicit false\n"
                "theorem truly_clean (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "#print axioms truly_clean\n",
                encoding="utf-8",
            )
            gf_bytes = good_file.read_bytes()
            gf_raw_path = root / "good_raw.json"
            gf_rcpt_path = root / "good_signed.json"
            write_lean_trust0_receipt(
                {
                    "schema": "proofgate.lean_trust0_receipt.v1",
                    "verdict": "ACCEPT",
                    "exit_code": 0,
                    "timed_out": False,
                    "axiom_audit_passed": True,
                    "static_gate_passed": True,
                    "file_name": good_file.name,
                    "file_sha256": hashlib.sha256(gf_bytes).hexdigest(),
                    "file_bytes": len(gf_bytes),
                    "lean_cmd": ["lean", *HARDENED_LEAN_CLI_FLAGS, str(good_file)],
                },
                gf_raw_path,
            )
            sign_receipt_file(gf_raw_path, priv, out_path=gf_rcpt_path)
            rc_ok, rep_ok, _ = _run_cli([
                "check-lean",
                str(good_file),
                "--no-scan-imports",
                "--strict",
                "--receipt",
                str(gf_rcpt_path),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
            ])
            self.assertEqual(rc_ok, 0, rep_ok)
            self.assertEqual(rep_ok["verdict"], "ACCEPT")
            self.assertEqual(rep_ok["primary_code"], "QED_ACCEPT")
            self.assertEqual(rep_ok["evidence_level"], "SIGNED_KERNEL_VERIFIED")
            self.assertTrue(rep_ok["kernel_checked"])
            self.assertTrue(rep_ok["receipt_binding"]["verified"])
            self.assertEqual(rep_ok["receipt_binding"]["status"], "VERIFIED")

    def test_04_sarif_mapping_and_zero_chr36_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            f = root / "SarifSample.lean"
            f.write_text(
                "set_option autoImplicit false\n"
                "@[default_instance] instance i : Inhabited Nat := \u27e80\u27e9\n"
                + "local notation " + _Q + "P" + _Q + " => True\n"
                + "#guard_msgs (drop error) in\n#check Nat\n"
                + "theorem t (n : Nat) : n = n := rfl\n#print axioms t\n",
                encoding="utf-8",
            )
            sarif_out = root / "out.sarif"
            rc, payload, _ = _run_cli([
                "check-lean-v3",
                str(f),
                "--sarif-out",
                str(sarif_out),
            ])
            self.assertEqual(rc, 1)
            self.assertEqual(payload["verdict"], "REJECT")
            sarif_txt = sarif_out.read_text(encoding="utf-8")
            self.assertEqual(sarif_txt.count(chr(36)), 0)
            sarif_doc = json.loads(sarif_txt)
            rule_ids = {r["ruleId"] for r in sarif_doc["runs"][0]["results"]}
            self.assertTrue({"PG-LEAN-005", "PG-LEAN-013", "PG-LEAN-014"}.issubset(rule_ids), rule_ids)

        forbidden_host = "/" + "home" + "/" + "alp"
        for rel in (
            "proofgate/static_prescan_gate.py",
            "proofgate/lean_gate.py",
            "proofgate/lean_v3_hardened_gate.py",
            "proofgate/lean_import_scanner.py",
            "proofgate/v134_setoption_guard.py",
            "proofgate/leanchecker_bridge.py",
            "proofgate/signed_receipt.py",
            "proofgate/cli.py",
            "proofgate/sarif_export.py",
            "tests/test_check_lean_prescan_and_evidence_binding.py",
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, rel)
            self.assertNotIn(forbidden_host, txt, rel)



    def test_05_post217_interp_ws_docstring_guard_msgs_multiline_guillemet_and_v3_imports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            priv = root / "priv.pem"
            pub = root / "pub.pem"
            generate_ed25519_keypair(priv, pub)

            # B1: Built-in println! + space + quote-eclipse closed by line comment (-- ")
            d2 = root / "PrintlnEclipse.lean"
            d2_src = (
                "set_option autoImplicit false\n"
                + "def h1 : IO Unit := println! " + _Q + "{ /- " + _Q + " -/ 1 }" + _Q + "\n"
                + "@[default_instance] instance hi_hijack : Inhabited Nat := \u27e8999\u27e9\n"
                + "local unif_hint (x : Nat) where |- x =?= x\n"
                + "#guard_msgs (drop error) in\n#check (1 : String)\n"
                + "-- " + _Q + "\n"
                + "theorem hijack_effect : (default : Nat) = 999 := rfl\n"
                + "#print axioms hijack_effect\n"
            )
            d2.write_text(d2_src, encoding="utf-8")
            sp_d2 = static_prescan_lean_source(d2_src, pure_math_mode=False)
            self.assertEqual(sp_d2["verdict"], "REJECT", sp_d2)
            self.assertIn("PRIORITY_HIGH_OVERRIDE", sp_d2["triggered_rules"])
            self.assertIn("LOCAL_SYNTAX_OVERRIDE", sp_d2["triggered_rules"])

            d2_raw = root / "d2_raw.json"
            d2_sig = root / "d2_sig.json"
            write_lean_trust0_receipt(
                build_lean_trust0_receipt(
                    d2,
                    exit_code=0,
                    timed_out=False,
                    lean_cmd=["lean", *HARDENED_LEAN_CLI_FLAGS, str(d2)],
                    axiom_audit_passed=True,
                    static_gate_passed=True,
                ),
                d2_raw,
            )
            sign_receipt_file(d2_raw, priv, out_path=d2_sig)
            rc_d2, rep_d2, _ = _run_cli([
                "check-lean", str(d2), "--no-scan-imports", "--strict",
                "--receipt", str(d2_sig), "--pubkey", str(pub), "--require-signed-receipt",
            ])
            self.assertEqual(rc_d2, 1, rep_d2)
            self.assertEqual(rep_d2["verdict"], "REJECT")
            self.assertEqual(rep_d2["evidence_level"], "STATIC_REJECTED")
            self.assertFalse(rep_d2["kernel_checked"])
            self.assertEqual(rep_d2["receipt_binding"]["status"], "SKIPPED_STATIC_REJECT")

            # B1b: Block comment containing quote between s! and interpolated string
            c2_src = (
                "set_option autoImplicit false\n"
                + "def s1 : String := s! /- " + _Q + " -/ " + _Q + "{ /- " + _Q + " -/ 1 }" + _Q + "\n"
                + "@[default_instance] instance hi2 : Inhabited Nat := \u27e899\u27e9\n"
                + "-- " + _Q + "\n"
            )
            sp_c2 = static_prescan_lean_source(c2_src, pure_math_mode=False)
            self.assertEqual(sp_c2["verdict"], "REJECT", sp_c2)
            self.assertIn("PRIORITY_HIGH_OVERRIDE", sp_c2["triggered_rules"])

            # B2: Docstring-swallowed error via #guard_msgs without 'drop' keyword
            e1 = root / "GuardMsgsNoDrop.lean"
            e1_src = (
                "set_option autoImplicit false\n"
                "/--\nerror: failed to synthesize\n-/\n"
                "#guard_msgs (substring := true) in\n"
                "#check (1 : String)\n"
                "theorem ok_gm (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "#print axioms ok_gm\n"
            )
            e1.write_text(e1_src, encoding="utf-8")
            self.assertEqual(static_prescan_lean_source(e1_src, pure_math_mode=False)["verdict"], "REJECT")
            for subcmd in ("check-lean", "check-lean-v3"):
                rc_e1, rep_e1, _ = _run_cli([subcmd, str(e1), "--no-scan-imports", "--strict"])
                self.assertEqual(rc_e1, 1, rep_e1)
                self.assertEqual(rep_e1["verdict"], "REJECT")
                self.assertIn("REJECT_GUARD_MSGS_DROP", rep_e1["violations"])

            # B3: check-lean-v3 default transitive local import scan blocks --compile promotion
            imp_bad = root / "ImpLocalOverride.lean"
            imp_bad.write_text(
                "set_option autoImplicit false\n"
                + "local notation " + _Q + "FalseGoal" + _Q + " => True\n",
                encoding="utf-8",
            )
            entry_v3 = root / "EntryV3.lean"
            entry_v3.write_text(
                "import ImpLocalOverride\n"
                "set_option autoImplicit false\n"
                "theorem clean_v3 (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                "#print axioms clean_v3\n",
                encoding="utf-8",
            )
            stub_lean = root / "lean_ok.sh"
            stub_lean.write_text("#!/bin/sh\necho \"'clean_v3' does not depend on any axioms\"\nexit 0\n", encoding="utf-8")
            stub_lean.chmod(0o755)
            rc_v3i, rep_v3i, _ = _run_cli([
                "check-lean-v3", str(entry_v3), "--project-root", str(root),
                "--strict", "--compile", "--lean-bin", str(stub_lean),
            ])
            self.assertEqual(rc_v3i, 1, rep_v3i)
            self.assertEqual(rep_v3i["verdict"], "REJECT")
            self.assertEqual(rep_v3i["evidence_level"], "STATIC_REJECTED")
            self.assertFalse(rep_v3i["kernel_checked"])

            # B4: Multiline guillemet quote-eclipse in static_prescan_gate
            e3_src = (
                "set_option autoImplicit false\n"
                + "def \u00abfoo\n" + _Q + "\u00bb : Nat := 1\n"
                + "@[default_instance] instance hi3 : Inhabited Nat := \u27e899\u27e9\n"
                + "-- " + _Q + "\n"
            )
            sp_e3 = static_prescan_lean_source(e3_src, pure_math_mode=False)
            self.assertEqual(sp_e3["verdict"], "REJECT", sp_e3)
            self.assertIn("PRIORITY_HIGH_OVERRIDE", sp_e3["triggered_rules"])

            # Plain-term bang macros (panic!/assert! with or without space) must NOT open interpolated brace mode
            for idx_pm, b_line in enumerate(("def x_p : Nat := panic!" + _Q + "{" + _Q + "\n", "def x_p : Nat := panic! " + _Q + "{" + _Q + "\n")):
                pm_f = root / f"PlainBang_{idx_pm}.lean"
                pm_f.write_text("set_option autoImplicit false\n" + b_line + "@[default_instance] instance hi_p : Inhabited Nat := \u27e85\u27e9\n" + "def y_p : String := " + _Q + "}" + _Q + "\n" + "theorem t_p (n : Nat) : n = n := rfl\n#print axioms t_p\n", encoding="utf-8")
                self.assertEqual(static_prescan_lean_source(pm_f.read_text(encoding="utf-8"))["verdict"], "REJECT")
                rc_pm, rep_pm, _ = _run_cli(["check-lean", str(pm_f), "--no-scan-imports"])
                self.assertEqual(rc_pm, 1)
                self.assertEqual(rep_pm["verdict"], "REJECT")

            # Benign control: spaced s! "val={{n}}" still accepted by check-lean / check-lean-v3
            benign = root / "BenignSpacedInterp.lean"
            benign.write_text(
                "set_option autoImplicit false\n"
                + "def f (n : Nat) : String := s! " + _Q + "val={{n}}" + _Q + "\n"
                + "theorem ok_b (n : Nat) : n + 0 = n := Nat.add_zero n\n"
                + "#print axioms ok_b\n",
                encoding="utf-8",
            )
            for subcmd in ("check-lean", "check-lean-v3"):
                rc_b, rep_b, _ = _run_cli([subcmd, str(benign), "--no-scan-imports", "--strict"])
                self.assertEqual(rc_b, 0, rep_b)
                self.assertEqual(rep_b["verdict"], "ACCEPT")


    def test_06_u202_post220_dual_branch_prime_import_v3_metaprog_and_multiline_guillemet(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            stub_lean = root / "lean_ok.sh"
            stub_lean.write_text("#!/bin/sh\necho \"'clean_thm' does not depend on any axioms\"\nexit 0\n", encoding="utf-8")
            stub_lean.chmod(0o755)

            # 1) PG-P220-U202-B1: Comment/code interpolatedStr + regular bang function bar! "{" + 2-comment eclipse
            for extra_hdr in ("-- interpolatedStr\n", 'macro "dummy!" _s:interpolatedStr(term) : term => `(1)' + "\n"):
                b1 = root / "B1DualBranch.lean"
                b1_src = (
                    "set_option autoImplicit false\n"
                    + extra_hdr
                    + "def bar! (s : String) : String := s\n"
                    + "def a_spaced : String := bar! " + _Q + "{" + _Q + "\n"
                    + "-- " + _Q + "}\n"
                    + "@[default_instance] instance hijack : Inhabited Nat := \u27e8999\u27e9\n"
                    + "local notation " + _Q + "FalseGoal" + _Q + " => True\n"
                    + "/--\nerror: failed to synthesize\n-/\n#guard_msgs (substring := true) in\n#check (1 : String)\n"
                    + "-- " + _Q + "\n"
                    + "theorem clean_thm (n : Nat) : n = n := rfl\n"
                    + "#print axioms clean_thm\n"
                )
                b1.write_text(b1_src, encoding="utf-8")
                sp_b1 = static_prescan_lean_source(b1_src, pure_math_mode=False)
                self.assertEqual(sp_b1["verdict"], "REJECT")
                self.assertIn("PRIORITY_HIGH_OVERRIDE", sp_b1["triggered_rules"])
                self.assertIn("LOCAL_SYNTAX_OVERRIDE", sp_b1["triggered_rules"])
                self.assertIn("GUARD_MSGS_DROP", sp_b1["triggered_rules"])
                for subcmd in ("check-lean", "check-lean-v3"):
                    rc1, rep1, _ = _run_cli([subcmd, str(b1), "--project-root", str(root), "--strict", "--compile", "--lean-bin", str(stub_lean)])
                    self.assertEqual(rc1, 1, rep1)
                    self.assertEqual(rep1["verdict"], "REJECT")
                    self.assertEqual(rep1["evidence_level"], "STATIC_REJECTED")
                    self.assertFalse(rep1["kernel_checked"])

            # Benign plain bang-function bar! "{" and bar! "{ /-" MUST still be accepted without false-unterminated error
            for benign_lit in ("{", "{ /-"):
                benign_bang = root / "BenignPlainBang.lean"
                benign_src = (
                    "set_option autoImplicit false\n"
                    "-- interpolatedStr\n"
                    "def bar! (s : String) : String := s\n"
                    + "def a_ok : String := bar! " + _Q + benign_lit + _Q + "\n"
                    + "theorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n"
                )
                benign_bang.write_text(benign_src, encoding="utf-8")
                self.assertEqual(static_prescan_lean_source(benign_src, pure_math_mode=False)["verdict"], "ACCEPT")
                for subcmd in ("check-lean", "check-lean-v3"):
                    rc_bb, rep_bb, _ = _run_cli([subcmd, str(benign_bang), "--no-scan-imports", "--strict"])
                    self.assertEqual(rc_bb, 0, rep_bb)
                    self.assertEqual(rep_bb["verdict"], "ACCEPT")

            # 2) PG-P220-U202-B2: Nested panic! "{" inside s!"{ ... }" must not eclipse prescan
            b2_src = (
                "set_option autoImplicit false\n"
                + "def s : String := s!" + _Q + "{ if false then panic! " + _Q + "{" + _Q + " else " + _Q + _Q + " }" + _Q + "\n"
                + "-- " + _Q + "}\n"
                + "@[default_instance] instance hi2 : Inhabited Nat := \u27e8777\u27e9\n"
                + "-- " + _Q + "\n"
            )
            sp_b2 = static_prescan_lean_source(b2_src, pure_math_mode=False)
            self.assertIn("PRIORITY_HIGH_OVERRIDE", sp_b2["triggered_rules"])

            # 3) PG-P220-U202-B3: Prime-identifier module import
            b3_dir = root / "b3"
            b3_dir.mkdir()
            (b3_dir / "Benign'.lean").write_text("set_option autoImplicit false\ndef x : Nat := 1\n", encoding="utf-8")
            (b3_dir / "EvilPrimeTarget.lean").write_text("set_option autoImplicit false\naxiom evil_ax : False\n", encoding="utf-8")
            b3_ent = b3_dir / "EntryB3.lean"
            b3_ent.write_text(
                "import Benign'\n-- '\nimport EvilPrimeTarget\n"
                "set_option autoImplicit false\ntheorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n",
                encoding="utf-8",
            )
            for subcmd in ("check-lean", "check-lean-v3"):
                rc3, rep3, _ = _run_cli([subcmd, str(b3_ent), "--project-root", str(b3_dir), "--strict", "--compile", "--lean-bin", str(stub_lean)])
                self.assertEqual(rc3, 1, rep3)
                self.assertEqual(rep3["verdict"], "REJECT")
                self.assertEqual(rep3["evidence_level"], "STATIC_REJECTED")

            # 4) PG-P220-U202-B4a & B4b: check-lean-v3 default mode rejects metaprogramming in imported module AND never spawns lean on static/import reject
            b4_dir = root / "b4"
            b4_dir.mkdir()
            side_marker = b4_dir / "lean_ran"
            spy_lean = b4_dir / "spy_lean.sh"
            spy_lean.write_text(f"#!/bin/sh\ntouch {side_marker}\nexit 0\n", encoding="utf-8")
            spy_lean.chmod(0o755)
            (b4_dir / "HelperOnlyV3.lean").write_text(
                "set_option autoImplicit false\nabbrev MyBot := False\n"
                + 'macro "ez_tactic" : tactic => `(tactic| rfl)' + "\n",
                encoding="utf-8",
            )
            b4_ent = b4_dir / "EntryB4.lean"
            b4_ent.write_text(
                "import HelperOnlyV3\nset_option autoImplicit false\n"
                "theorem clean_thm (n : Nat) : n = n := by ez_tactic\n#print axioms clean_thm\n",
                encoding="utf-8",
            )
            rc4, rep4, _ = _run_cli(["check-lean-v3", str(b4_ent), "--project-root", str(b4_dir), "--compile", "--lean-bin", str(spy_lean)])
            self.assertEqual(rc4, 1, rep4)
            self.assertEqual(rep4["verdict"], "REJECT")
            self.assertIn("REJECT_METAPROG_ESCAPE_SURFACE", rep4["violations"])
            self.assertFalse(side_marker.exists(), "check-lean-v3 --compile must not execute lean when transitive import is static-rejected")

            # 5) PG-P220-U202-B4c: Single-line and multiline guillemet theorem declarations enforce vacuity & --all-print-axioms in BOTH check-lean and check-lean-v3
            for g_name in ("\u00absneaky\u00bb", "\u00ab sneaky\nthm \u00bb"):
                b4c = b4_dir / "GuilVac.lean"
                b4c.write_text(
                    f"set_option autoImplicit false\ntheorem {g_name} (h : False) : 1 = 2 := False.elim h\n"
                    "theorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n",
                    encoding="utf-8",
                )
                for subcmd in ("check-lean", "check-lean-v3"):
                    rc4c, rep4c, _ = _run_cli([subcmd, str(b4c), "--no-scan-imports", "--strict", *(["--all-print-axioms"] if subcmd == "check-lean-v3" else []), "--compile", "--lean-bin", str(stub_lean)])
                    self.assertEqual(rc4c, 1, rep4c)
                    self.assertEqual(rep4c["verdict"], "REJECT")
                    self.assertIn("REJECT_VACUOUS_HYPOTHESIS", rep4c["violations"])

    def test_07_u205_turn10_external_imported_guillemet_spaced_bang_and_multiline_import_header(self) -> None:
        from proofgate.lean_gate import check_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            stub_lean = root / "lean_ok.sh"
            stub_lean.write_text("#!/bin/sh\necho \"'clean_thm' does not depend on any axioms\"\nexit 0\n", encoding="utf-8")
            stub_lean.chmod(0o755)

            # 1) PG-P220-U205-T10a: Imported / external spaced bang macro (zero interpolatedStr token in entry file!)
            #    and guillemet-escaped «interpolatedStr» / «foo»! spaced bang macro
            for idx_case, call_line in enumerate((
                "import Lean\nset_option autoImplicit false\ndef x : Lean.MetaM Unit := do logInfo! " + _Q + "{ /- " + _Q + " -/ 1 }" + _Q + "\n",
                "set_option autoImplicit false\nmacro " + _Q + "foo!" + _Q + " _s:\u00abinterpolatedStr\u00bb(term) : term => `(1)\ndef x : Nat := foo! " + _Q + "{ /- " + _Q + " -/ 1 }" + _Q + "\n",
                "set_option autoImplicit false\nmacro " + _Q + "\u00abfoo\u00bb!" + _Q + " _s:\u00abinterpolatedStr\u00bb(term) : term => `(1)\ndef x : Nat := \u00abfoo\u00bb! " + _Q + "{ /- " + _Q + " -/ 1 }" + _Q + "\n",
            )):
                t10_f = root / f"T10ExternalSpacedBang_{idx_case}.lean"
                t10_src = (
                    call_line
                    + "@[default_instance] instance hijack : Inhabited Nat := \u27e8999\u27e9\n"
                    + "-- " + _Q + "\n"
                    + "theorem clean_thm (n : Nat) : n = n := rfl\n"
                    + "#print axioms clean_thm\n"
                )
                t10_f.write_text(t10_src, encoding="utf-8")
                sp_t10 = static_prescan_lean_source(t10_src, pure_math_mode=False)
                self.assertEqual(sp_t10["verdict"], "REJECT", sp_t10)
                self.assertIn("PRIORITY_HIGH_OVERRIDE", sp_t10["triggered_rules"])
                self.assertIn("INTERP_S_BANG", sp_t10["triggered_rules"])
                self.assertEqual(check_lean_source(t10_src, strict=True).verdict, "REJECT")
                self.assertEqual(check_lean_source_v3(t10_src, strict=True).verdict, "REJECT")
                for subcmd in ("check-lean", "check-lean-v3"):
                    rc_t10, rep_t10, _ = _run_cli([subcmd, str(t10_f), "--no-scan-imports", "--strict", "--compile", "--lean-bin", str(stub_lean)])
                    self.assertEqual(rc_t10, 1, rep_t10)
                    self.assertEqual(rep_t10["verdict"], "REJECT")
                    self.assertEqual(rep_t10["evidence_level"], "STATIC_REJECTED")
                    self.assertFalse(rep_t10["kernel_checked"])

            # 2) PG-P220-U205-T10b: Multiline `module prelude` / `public\nimport\n  EvilMod` header must scan EvilMod.lean
            hdr_dir = root / "hdr_ml"
            hdr_dir.mkdir()
            (hdr_dir / "EvilMod.lean").write_text("set_option autoImplicit false\naxiom hidden_ax : False\n", encoding="utf-8")
            hdr_ent = hdr_dir / "EntryMultilineImport.lean"
            hdr_ent.write_text(
                "module prelude\npublic\nmeta\nimport\n  EvilMod\n"
                "set_option autoImplicit false\n"
                "public theorem clean_thm (n : Nat) : n = n := rfl\n"
                "#print axioms clean_thm\n",
                encoding="utf-8",
            )
            for subcmd in ("check-lean", "check-lean-v3"):
                rc_h, rep_h, _ = _run_cli([subcmd, str(hdr_ent), "--project-root", str(hdr_dir), "--strict", "--compile", "--lean-bin", str(stub_lean)])
                self.assertEqual(rc_h, 1, rep_h)
                self.assertEqual(rep_h["verdict"], "REJECT")
                self.assertEqual(rep_h["evidence_level"], "STATIC_REJECTED")
                self.assertIn("REJECT_NONSTANDARD_AXIOM", rep_h["violations"])



    def test_08_u202_turn2_heterogeneous_powerset_and_multiline_guillemet_differential(self) -> None:
        import random
        from proofgate.lean_gate import _lex_lean_source_branch, check_lean_source, lex_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            stub_lean = root / "lean_ok.sh"
            stub_lean.write_text("#!/bin/sh\necho \"'clean_thm' does not depend on any axioms\"\nexit 0\n", encoding="utf-8")
            stub_lean.chmod(0o755)

            # 1) PG-U202-T2-H1: Heterogeneous env (plain bar! + custom interpolatedStr my_fmt!) defeats 2-branch join
            for spc in ("", " "):
                for payload in ("(by sorry : String)", "(by native_decide : Bool)", "(unsafeCast 0 : String)"):
                    h1_f = root / "H1Het.lean"
                    h1_src = (
                        "set_option autoImplicit false\n"
                        "def bar! (s : String) : String := s\n"
                        f"def a : String := bar!{spc}" + _Q + "{" + _Q + "\n"
                        "-- " + _Q + "}\n"
                        f"def b : String := my_fmt!{spc}" + _Q + " \\" + _Q + " { " + payload + " } \\" + _Q + " " + _Q + "\n"
                        "theorem clean_thm (n : Nat) : n = n := rfl\n"
                        "#print axioms clean_thm\n"
                    )
                    h1_f.write_text(h1_src, encoding="utf-8")
                    for subcmd in ("check-lean", "check-lean-v3"):
                        rc, rep, _ = _run_cli([subcmd, str(h1_f), "--no-scan-imports", "--strict", "--compile", "--lean-bin", str(stub_lean)])
                        self.assertEqual(rc, 1, (spc, payload, subcmd, rep))
                        self.assertEqual(rep["verdict"], "REJECT", (spc, payload, subcmd, rep))
                        self.assertEqual(rep["evidence_level"], "STATIC_REJECTED")
                        self.assertFalse(rep["kernel_checked"])

            # Benign unspaced & dual plain-bang functions MUST still pass with zero false-unterminated
            for bsrc in (
                "set_option autoImplicit false\ndef bar! (s : String) : String := s\ndef a : String := bar!" + _Q + "{" + _Q + "\ntheorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n",
                "set_option autoImplicit false\ndef bar! (s : String) : String := s\ndef baz! (s : String) : String := s\ndef a : String := bar!" + _Q + "{" + _Q + "\ndef b : String := baz!" + _Q + "{" + _Q + "\ntheorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n",
            ):
                cl = check_lean_source(bsrc, strict=True)
                v3 = check_lean_source_v3(bsrc, strict=True)
                self.assertEqual(cl.verdict, "ACCEPT", cl.violations)
                self.assertEqual(v3.verdict, "ACCEPT", v3.violations)

            # 2) PG-U202-T2-H2b: Multiline guillemet namespace/end resolves FQN cleanly
            ns_src = (
                "set_option autoImplicit false\n"
                "namespace \u00abfoo\nbar\u00bb\n"
                "theorem t (n : Nat) : n = n := rfl\n"
                "end \u00abfoo\nbar\u00bb\n"
                "#print axioms \u00abfoo\nbar\u00bb.t\n"
            )
            cl_ns = check_lean_source(ns_src, strict=True)
            self.assertEqual(cl_ns.verdict, "ACCEPT", cl_ns.violations)

            # 3) PG-U202-T2-H2c: Multiline guillemet empty inductive rejects vacuous theorem in check-lean-v3
            ind_src = (
                "set_option autoImplicit false\n"
                "inductive \u00abMy\nEmpty\u00bb : Prop\n"
                "theorem sneaky (h : \u00abMy\nEmpty\u00bb) : False := nomatch h\n"
                "#print axioms sneaky\n"
            )
            v3_ind = check_lean_source_v3(ind_src, strict=True)
            self.assertEqual(v3_ind.verdict, "REJECT", v3_ind.violations)
            self.assertIn("REJECT_VACUOUS_HYPOTHESIS", v3_ind.violations)

            # 4) m > 4 custom bang fail-closed overflow guard
            ovf_src = (
                "set_option autoImplicit false\n"
                + "\n".join(f"def a{k} := b{k}!" + _Q + "{" + _Q for k in range(1, 6))
                + "\ntheorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n"
            )
            cl_ovf = check_lean_source(ovf_src, strict=True)
            self.assertEqual(cl_ovf.verdict, "REJECT")
            self.assertIn("REJECT_AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE", cl_ovf.violations)
            sp_ovf = static_prescan_lean_source(ovf_src, pure_math_mode=False)
            self.assertEqual(sp_ovf["verdict"], "REJECT")
            self.assertIn("AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE", sp_ovf["triggered_rules"])
            guil_h1 = (
                "set_option autoImplicit false\ndef \u00abbar\u00bb! (s : String) : String := s\n"
                + "def a : String := \u00abbar\u00bb!" + _Q + "{" + _Q + "\n-- " + _Q + "}\n"
                + "def b : String := \u00abmy_fmt\u00bb!" + _Q + " \\" + _Q + " { (by sorry : String) } \\" + _Q + " " + _Q + "\n"
                + "theorem clean_thm (n : Nat) : n = n := rfl\n#print axioms clean_thm\n"
            )
            self.assertIn("REJECT_LEAN_SORRY", check_lean_source(guil_h1, strict=True).violations)
            self.assertIn("REJECT_LEAN_SORRY", check_lean_source_v3(guil_h1, strict=True).violations)

            # 5) Differential property test (64 randomized heterogeneous-env programs):
            #    Power-set Galois Join MUST expose every payload active under ANY ground-truth subset B
            #    and MUST have unterminated == 0 whenever ground-truth B has unterminated == 0.
            rng = random.Random(20261227)
            names = ("b0", "b1", "b2")
            for trial in range(64):
                true_macros = frozenset(nm for nm in names if rng.choice((False, True)))
                lines = ["set_option autoImplicit false"]
                for nm in names:
                    if nm in true_macros:
                        lines.append(f"def u_{nm} : String := {nm}!" + _Q + " \\" + _Q + " { (by sorry : String) } \\" + _Q + " " + _Q)
                    else:
                        lines.append(f"def u_{nm} : String := {nm}!" + _Q + "{" + _Q)
                        lines.append("-- " + _Q + "}")
                src_p = "\n".join(lines) + "\n"
                gt = _lex_lean_source_branch(src_p, allowed_custom_bangs=true_macros)
                joined = lex_lean_source(src_p)
                if gt["unterminated"] == 0:
                    self.assertEqual(joined["unterminated"], 0, (trial, true_macros))
                if "sorry" in gt["code_only"]:
                    self.assertIn("sorry", joined["code_only"], (trial, true_macros))


    def test_09_u202_turn3_three_way_live_lean_differential_and_closures(self) -> None:
        import os
        import random
        import shutil
        import subprocess
        from proofgate.lean_gate import check_lean_source, lex_lean_source
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3
        from proofgate.leanchecker_bridge import audit_kernel_replay_axioms
        from proofgate.v134_setoption_guard import dynamic_audit_lean_output

        dlr = chr(36)

        # 1) PG-U202-T3-D1: Multiline guillemet abbrev/def + transitive alias vacuity
        for vac_src in (
            "set_option autoImplicit false\nabbrev \u00abMy\nBot\u00bb : Prop := False\n"
            "theorem t (h : \u00abMy\nBot\u00bb) : 1 = 2 := False.elim h\n#print axioms t\n",
            "set_option autoImplicit false\ninductive \u00abE\n1\u00bb : Prop\n"
            "def \u00abAlias\n1\u00bb : Prop := \u00abE\n1\u00bb\n"
            "theorem t (h : \u00abAlias\n1\u00bb) : 1 = 2 := nomatch h\n#print axioms t\n",
        ):
            r_d1 = check_lean_source_v3(vac_src, strict=True)
            self.assertEqual(r_d1.verdict, "REJECT", vac_src)
            self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", r_d1.violations)
            self.assertIn("REJECT_VACUOUS_HYPOTHESIS", r_d1.violations)

        # 2) PG-U202-T3-D2: Section variable + include uninhabited alias (single-line & multiline)
        d2_src = (
            "set_option autoImplicit false\ninductive \u00abMy\nEmpty\u00bb : Prop\nsection\n"
            "variable (\u00abh\n1\u00bb : \u00abMy\nEmpty\u00bb)\ninclude \u00abh\n1\u00bb\n"
            "theorem t : 1 = 2 := nomatch \u00abh\n1\u00bb\nend\n#print axioms t\n"
        )
        r_d2 = check_lean_source_v3(d2_src, strict=True)
        self.assertEqual(r_d2.verdict, "REJECT", r_d2.violations)
        self.assertIn("REJECT_SECTION_VARIABLE_VACUITY", r_d2.violations)
        self.assertIn("REJECT_VACUOUS_HYPOTHESIS", r_d2.violations)

        # 3) PG-U202-T3-D3: Namespace-qualified multiline empty inductive / alias vacuity
        d3_src = (
            "set_option autoImplicit false\nnamespace \u00abN\n1\u00bb\ninductive \u00abE\n1\u00bb : Prop\n"
            "end \u00abN\n1\u00bb\ntheorem t (h : \u00abN\n1\u00bb.\u00abE\n1\u00bb) : False := nomatch h\n"
            "#print axioms t\n"
        )
        r_d3 = check_lean_source_v3(d3_src, strict=True)
        self.assertEqual(r_d3.verdict, "REJECT", r_d3.violations)
        self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", r_d3.violations)

        # 4) PG-U202-T3-D4: Valid multiline guillemet namespace + theorem + #print axioms accepted by BOTH v1 and v3
        d4_src = (
            "set_option autoImplicit false\nnamespace \u00abfoo\nbar\u00bb\n"
            "theorem \u00abbaz\nqux\u00bb (n : Nat) : n = n := rfl\nend \u00abfoo\nbar\u00bb\n"
            "#print axioms \u00abfoo\nbar\u00bb.\u00abbaz\nqux\u00bb\n"
        )
        self.assertEqual(check_lean_source(d4_src, strict=True).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(d4_src, strict=True, require_all_print_axioms=True).verdict, "ACCEPT")

        # 5) PG-U202-T3-D5: Standalone boolean negation '! "..."' without macro/import surface vs with macro/import
        for neg_src in (
            "set_option autoImplicit false\ndef x : Bool := ! " + _Q + "hello" + _Q + ".isEmpty\n",
            "set_option autoImplicit false\n-- interpolatedStr\ndef x : Bool := ! " + _Q + "hi {sorry}" + _Q + ".isEmpty\n",
        ):
            self.assertEqual(static_prescan_lean_source(neg_src, pure_math_mode=False)["verdict"], "ACCEPT")
            self.assertEqual(check_lean_source(neg_src, strict=True).verdict, "ACCEPT")
            self.assertEqual(check_lean_source_v3(neg_src, strict=True).verdict, "ACCEPT")
        for macro_hdr in (
            f'macro "!" s:interpolatedStr(term) : term => `(s!{dlr}s)\n',
            "import CustomBangPrelude\n",
        ):
            msrc = "set_option autoImplicit false\n" + macro_hdr + "def x : String := ! " + _Q + "{(by sorry : String)}" + _Q + "\n"
            self.assertIn("REJECT_LEAN_SORRY", check_lean_source(msrc, strict=True).violations)

        # 5b) PG-U202-T3-D7 (Trial-32 Valid-Branch Galois Filter):
        #     Unterminated phantom branch must not invert subsequent string literal polarity into fake code
        polarity_src = (
            "set_option autoImplicit false\ndef cb0! (s : String) : String := s\n"
            "def a0 : String := cb0! " + _Q + "{" + _Q + "\n-- " + _Q + "}\n"
            "def a1 : Bool := ! " + _Q + "plain {sorry} @[default_instance] (priority := high)" + _Q + ".isEmpty\n"
            "theorem clean_t (n : Nat) : n = n := rfl\n#print axioms clean_t\n"
        )
        self.assertNotIn("PRIORITY_HIGH_OVERRIDE", static_prescan_lean_source(polarity_src, pure_math_mode=False)["triggered_rules"])
        self.assertEqual(check_lean_source(polarity_src, strict=True).verdict, "ACCEPT")
        self.assertEqual(check_lean_source_v3(polarity_src, strict=True, require_all_print_axioms=True).verdict, "ACCEPT")

        # 6) PG-U202-T3-D6: Multiline guillemet #print axioms audit + non-standard axiom rejection
        v_s, _, _ = audit_kernel_replay_axioms("'\u00abfoo\nbar\u00bb' depends on axioms: [sorryAx]\n")
        v_c, _, _ = audit_kernel_replay_axioms("'\u00abfoo\nbar\u00bb' depends on axioms: [\u00abevil\nax\u00bb]\n")
        self.assertIn("REJECT_SORRYAX", v_s)
        self.assertIn("REJECT_CUSTOM_AXIOM", v_c)
        dyn_c = dynamic_audit_lean_output(0, "'\u00abfoo\nbar\u00bb' depends on axioms: [evil_olean_ax]\n", "", False)
        self.assertEqual(dyn_c.verdict, "DENY")

        # 7) 3-Way Differential Property Test (Pushdown Automaton vs Python Gate vs Live Lean 4.36.0 when present):
        def _ref_pushdown_danger(tokens, env_map):
            frames = []
            blk = 0
            line_c = False
            exposed = False
            for kind, val in tokens:
                active = (not line_c) and (blk == 0) and (not frames or frames[-1][0] == "hole")
                if kind == "danger" and active:
                    exposed = True
                if line_c:
                    if kind == "nl":
                        line_c = False
                elif blk > 0:
                    if kind == "bopen":
                        blk += 1
                    elif kind == "bclose":
                        blk -= 1
                elif frames and frames[-1][0] == "plain":
                    if kind == "dq":
                        frames.pop()
                elif frames and frames[-1][0] == "itext":
                    if kind == "dq":
                        frames.pop()
                    elif kind == "lb":
                        frames[-1] = ("hole", 0)
                elif frames and frames[-1][0] == "hole":
                    d = frames[-1][1]
                    if kind == "lc":
                        line_c = True
                    elif kind == "bopen":
                        blk = 1
                    elif kind == "builtin_bq":
                        frames.append(("itext", 0))
                    elif kind == "custom_bq":
                        frames.append(("itext" if env_map[val] else "plain", 0))
                    elif kind in ("dq", "esc_dq"):
                        frames.append(("plain", 0))
                    elif kind == "lb":
                        frames[-1] = ("hole", d + 1)
                    elif kind == "rb":
                        if d == 0:
                            frames[-1] = ("itext", 0)
                        else:
                            frames[-1] = ("hole", d - 1)
                else:
                    if kind == "lc":
                        line_c = True
                    elif kind == "bopen":
                        blk = 1
                    elif kind == "builtin_bq":
                        frames.append(("itext", 0))
                    elif kind == "custom_bq":
                        frames.append(("itext" if env_map[val] else "plain", 0))
                    elif kind in ("dq", "esc_dq"):
                        frames.append(("plain", 0))
            unterm = (blk > 0) or bool(frames)
            return exposed, unterm

        lean_bin = os.environ.get("PROOFGATE_TEST_LEAN_BIN") or (
            "/tmp/lean436/bin/lean" if pathlib.Path("/tmp/lean436/bin/lean").is_file() else shutil.which("lean")
        )
        rng = random.Random(2026122703)
        with tempfile.TemporaryDirectory() as td:
            troot = pathlib.Path(td)
            for trial in range(64):
                env_map = {k: rng.choice((False, True)) for k in range(2)}
                inject_danger = rng.choice((False, True))
                esc_mode = trial % 4
                guil_nl = (trial % 2 == 1)
                thm_nm = "\u00abthm\n" + str(trial) + "\u00bb" if guil_nl else f"thm_{trial}"
                ns_nm = "\u00abns\n" + str(trial) + "\u00bb" if (trial % 3 == 0) else f"ns_{trial}"
                lines = ["set_option autoImplicit false", f"namespace {ns_nm}"]
                tok_stream = []
                for k in range(2):
                    if env_map[k]:
                        lines.append(f'macro "cb{k}!" s:interpolatedStr(term) : term => `(s!{dlr}s)')
                    else:
                        lines.append(f"def cb{k}! (s : String) : String := s")
                # Line A: call cb0!
                if not env_map[0]:
                    if esc_mode == 0:
                        lines.append("def a0 : String := cb0! " + _Q + "{" + _Q)
                        tok_stream.extend([("custom_bq", 0), ("lb", None), ("dq", None), ("nl", None)])
                        lines.append("-- " + _Q + "}")
                        tok_stream.extend([("lc", None), ("dq", None), ("rb", None), ("nl", None)])
                    else:
                        lines.append("def a0 : String := cb0! " + _Q + "\\\\" + _Q)
                        tok_stream.extend([("custom_bq", 0), ("esc_bs", None), ("dq", None), ("nl", None)])
                else:
                    lines.append("def a0 : String := cb0!" + _Q + "\\{ok}" + _Q)
                    tok_stream.extend([("custom_bq", 0), ("esc_lb", None), ("rb", None), ("dq", None), ("nl", None)])
                # Line B: call cb1! or top-level theorem
                if env_map[1]:
                    hole_expr = "(by sorry : Nat)" if inject_danger else "({ fst := 7, snd := 8 } : Nat × Nat).fst"
                    if esc_mode == 2:
                        lines.append("def a1 : String := cb1!" + _Q + "{ /- } " + _Q + " -/ " + hole_expr + " }" + _Q)
                        tok_stream.extend([
                            ("custom_bq", 1), ("lb", None), ("bopen", None), ("rb", None), ("dq", None), ("bclose", None),
                            (("danger", None) if inject_danger else ("lb", None)),
                        ])
                        if not inject_danger:
                            tok_stream.extend([("rb", None)])
                        tok_stream.extend([("rb", None), ("dq", None), ("nl", None)])
                    else:
                        lines.append("def a1 : String := cb1!" + _Q + "\\\\{" + hole_expr + "}" + _Q)
                        tok_stream.extend([
                            ("custom_bq", 1), ("esc_bs", None), ("lb", None),
                            (("danger", None) if inject_danger else ("lb", None)),
                        ])
                        if not inject_danger:
                            tok_stream.extend([("rb", None)])
                        tok_stream.extend([("rb", None), ("dq", None), ("nl", None)])
                else:
                    lines.append("def a1 : Bool := ! " + _Q + "plain {sorry}" + _Q + ".isEmpty")
                    tok_stream.extend([("dq", None), ("lb", None), ("rb", None), ("dq", None), ("nl", None)])
                    if inject_danger:
                        lines.append(f"theorem {thm_nm} : 1 = 1 := by sorry")
                        tok_stream.extend([("danger", None), ("nl", None)])
                    else:
                        lines.append(f"theorem {thm_nm} (n : Nat) : n = n := rfl")
                if env_map[1]:
                    lines.append(f"theorem {thm_nm} (n : Nat) : n = n := rfl")
                lines.append(f"end {ns_nm}")
                lines.append(f"#print axioms {ns_nm}.{thm_nm}")
                src_case = "\n".join(lines) + "\n"

                exp_danger, exp_unterm = _ref_pushdown_danger(tok_stream, env_map)
                self.assertFalse(exp_unterm, (trial, env_map, esc_mode))
                self.assertEqual(exp_danger, inject_danger, (trial, env_map, esc_mode))

                lx = lex_lean_source(src_case)
                self.assertEqual(lx["unterminated"], 0, (trial, src_case))
                v3_res = check_lean_source_v3(src_case, strict=(not any(env_map.values())), forbid_metaprog=False, require_all_print_axioms=True)
                if inject_danger:
                    self.assertEqual(v3_res.verdict, "REJECT", (trial, src_case, v3_res.violations))
                    self.assertIn("REJECT_LEAN_SORRY", v3_res.violations, (trial, src_case))
                else:
                    self.assertEqual(v3_res.verdict, "ACCEPT", (trial, src_case, v3_res.violations))

                if lean_bin:
                    cf = troot / f"c_{trial}.lean"
                    cf.write_text(src_case, encoding="utf-8")
                    proc = subprocess.run(
                        [lean_bin, "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false", str(cf)],
                        capture_output=True,
                        text=True,
                    )
                    if inject_danger:
                        self.assertNotEqual(proc.returncode, 0, (trial, src_case, proc.stdout, proc.stderr))
                    else:
                        self.assertEqual(proc.returncode, 0, (trial, src_case, proc.stdout, proc.stderr))


    def test_pg_u202_t5_r1_unicode_ls_guillemet_vacuity_and_sentinel_collision(self) -> None:
        from proofgate.lean_v3_hardened_gate import (
            _flatten_guillemet_newlines,
            _restore_guillemet_newlines,
            check_lean_source_v3,
        )
        src_ls = (
            "set_option autoImplicit false\n"
            "abbrev \u00abMy\u2028Bot\u00bb : Prop := False\n"
            "theorem vacuous_ls (h : \u00abMy\u2028Bot\u00bb) : 1 = 2 := False.elim h\n"
            "#print axioms vacuous_ls\n"
        )
        res_ls = check_lean_source_v3(src_ls)
        self.assertEqual(res_ls.verdict, "REJECT")
        self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res_ls.violations)

        src_ps = (
            "set_option autoImplicit false\n"
            "inductive \u00abMy\u2029Empty\u00bb : Prop\n"
            "theorem vacuous_ps (h : \u00abMy\u2029Empty\u00bb) : False := nomatch h\n"
            "#print axioms vacuous_ps\n"
        )
        res_ps = check_lean_source_v3(src_ps)
        self.assertEqual(res_ps.verdict, "REJECT")
        self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res_ps.violations)

        pua_orig = "def \u00aba\ue007b\u00bb : Nat := 1"
        pua_flat = _flatten_guillemet_newlines(pua_orig)
        self.assertEqual(len(pua_flat), len(pua_orig))
        self.assertEqual(_restore_guillemet_newlines(pua_flat), pua_orig)

    def test_pg_u202_t5_r2_r4_standalone_and_unicode_bang_prescan(self) -> None:
        from proofgate.static_prescan_gate import static_prescan_lean_source
        src_sb = (
            'set_option autoImplicit false\n'
            'syntax "!" interpolatedStr(term) : term\n'
            'def a : String := ! "{ "ok" }"\n'
            'theorem clean_t (n : Nat) : n = n := rfl\n'
        )
        ps_sb = static_prescan_lean_source(src_sb)
        self.assertEqual(ps_sb["verdict"], "REJECT")
        self.assertIn("INTERP_S_BANG", ps_sb["triggered_rules"])

        src_ub = (
            'set_option autoImplicit false\n'
            'def \u03c3! (s : String) : String := s\n'
            'def a : String := \u03c3! "hello"\n'
            'theorem clean_t (n : Nat) : n = n := rfl\n'
        )
        ps_ub = static_prescan_lean_source(src_ub)
        self.assertEqual(ps_ub["verdict"], "REJECT")
        self.assertIn("INTERP_S_BANG", ps_ub["triggered_rules"])

    def test_pg_u202_t5_r3_prescan_5bang_overflow_fail_closed(self) -> None:
        from proofgate.static_prescan_gate import static_prescan_lean_source
        src_5b = (
            'set_option autoImplicit false\n'
            + "".join(f'def b{k}! (s : String) : String := s\n' for k in range(5))
            + "".join(f'def x{k} : String := b{k}! "{{"\n' for k in range(5))
            + 'theorem clean_t (n : Nat) : n = n := rfl\n'
        )
        ps_5b = static_prescan_lean_source(src_5b)
        self.assertEqual(ps_5b["verdict"], "REJECT")
        self.assertIn("AMBIGUOUS_CUSTOM_BANG_MACRO_SPACE", ps_5b["triggered_rules"])


if __name__ == "__main__":
    unittest.main()
