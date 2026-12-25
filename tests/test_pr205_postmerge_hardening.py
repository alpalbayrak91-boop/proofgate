# SPDX-License-Identifier: MIT
"""Post-merge adversarial soundness regressions for PR #205 (v2.14.4 -> v2.14.5)."""

from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import subprocess
import stat
import sys
import tempfile
import unittest

import shutil

from proofgate.cli import HARDENED_LEAN_CLI_FLAGS, main as cli_main
from proofgate.lean_gate import audit_lean_cli_flags, check_lean_source
from proofgate.signed_receipt import (
    build_lean_trust0_receipt,
    check_openssl_ed25519_available,
    generate_ed25519_keypair,
    sign_receipt_file,
    write_lean_trust0_receipt,
)


def _run_cli(*argv: str) -> tuple[int, dict]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = cli_main(list(argv))
    return rc, json.loads(out_buf.getvalue())


class TestPr205PostMergeHardening(unittest.TestCase):
    def test_k1a_vacuous_implication_spoofing_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem k1a_vacuous_imp (n : Nat) : n = n := by\n"
            "  let q : Nat := 0\n"
            "  have _himp : q \u2260 0 \u2192 q \u2260 0 := fun h => h\n"
            "  have _hdiv : 10 / q = 0 := by simp [q]\n"
            "  rfl\n"
            "#print axioms k1a_vacuous_imp\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k1b_closed_forall_subscope_leak_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem k1b_closed_forall (q : Nat) : 10 / q = 10 / q := by\n"
            "  have _hsub : \u2200 q : Nat, 1 \u2264 q \u2192 1 \u2264 q := fun _ h => h\n"
            "  have _hdiv : 10 / q = 10 / q := rfl\n"
            "  rfl\n"
            "#print axioms k1b_closed_forall\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k1c_nested_negative_polarity_and_wide_negation_rejected(self) -> None:
        nested_src = (
            "set_option autoImplicit false\n"
            "theorem k1c_nested_neg : \u2200 q : Nat, (1 \u2264 q \u2192 False) \u2192 10 / q = 0 := by\n"
            "  intro q h\n"
            "  omega\n"
            "#print axioms k1c_nested_neg\n"
        )
        res_nested = check_lean_source(nested_src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res_nested.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res_nested.violations)

        wide_neg_src = (
            "set_option autoImplicit false\n"
            "theorem k1c_wide_neg : \u2200 q : Nat, \u00ac (               1 \u2264 q ) \u2192 10 / q = 0 := by\n"
            "  intro q h\n"
            "  omega\n"
            "#print axioms k1c_wide_neg\n"
        )
        res_wide = check_lean_source(wide_neg_src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res_wide.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res_wide.violations)

    def test_k1d_sibling_bullet_branch_does_not_leak_have_guard(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem k1d_branch_leak (q : Nat) : True := by\n"
            "  by_cases h : 1 \u2264 q\n"
            "  \u00b7 have hpos : 1 \u2264 q := h\n"
            "    trivial\n"
            "  \u00b7 have _hdiv : 10 / q = 0 := by omega\n"
            "    trivial\n"
            "#print axioms k1d_branch_leak\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k2a_tonat_shadowed_by_inner_lambda_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem k2a_tonat_shadow (qZ : Int) (hqZ : 1 \u2264 qZ) : True := by\n"
            "  have _h1 : 1 \u2264 qZ := hqZ\n"
            "  let q : Nat := Int.toNat qZ\n"
            "  have _hbad : (fun q : Nat => 10 / q) 0 = 0 := rfl\n"
            "  trivial\n"
            "#print axioms k2a_tonat_shadow\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k2b_have_rebinding_zero_after_local_guard_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem k2b_have_rebind (q : Nat) (hq : 1 \u2264 q) : True := by\n"
            "  have _h1 : 1 \u2264 q := hq\n"
            "  have _hbad : (have q : Nat := 0; 10 / q) = 0 := rfl\n"
            "  trivial\n"
            "#print axioms k2b_have_rebind\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k2c_closed_rat_binder_does_not_whitelist_non_rat_den_zero(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "structure FakeRat where\n"
            "  den : Nat\n"
            "theorem k2c_fake_rat_den (n : Nat) : n = n := by\n"
            "  let _unused := (fun (r : Rat) => r)\n"
            "  let r : FakeRat := { den := 0 }\n"
            "  have _hbad : 10 / r.den = 0 := rfl\n"
            "  rfl\n"
            "#print axioms k2c_fake_rat_den\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k2d_tonat_on_nonzero_negative_int_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem k2d_tonat_neg_int (qZ : Int) (hq : qZ \u2260 0) : True := by\n"
            "  have _hne : qZ \u2260 0 := hq\n"
            "  let q : Nat := Int.toNat qZ\n"
            "  have _hdiv : 10 / q = 10 / q := rfl\n"
            "  trivial\n"
            "#print axioms k2d_tonat_neg_int\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_k3a_noop_compiler_binary_cannot_forge_signed_qed_receipt_on_false_theorem(self) -> None:
        ok, reason = check_openssl_ed25519_available()
        if not ok:
            self.skipTest(f"OpenSSL Ed25519 unavailable: {reason}")
        false_src = (
            "set_option autoImplicit false\n"
            "theorem false_zero_eq_one (n : Nat) : n + 0 = n + 1 := by\n"
            "  rfl\n"
            "#print axioms false_zero_eq_one\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            lp = root / "EvilFalse.lean"
            lp.write_text(false_src, encoding="utf-8")
            noop_bin = root / "noop_lean.py"
            noop_bin.write_text(f"#!{sys.executable}\nraise SystemExit(0)\n", encoding="utf-8")
            noop_bin.chmod(noop_bin.stat().st_mode | stat.S_IXUSR)

            rcpt_unsigned = root / "evil.unsigned.json"
            rc_emit, emit_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--compile",
                "--lean-bin",
                str(noop_bin),
                "--receipt-out",
                str(rcpt_unsigned),
                "--format",
                "json",
            )
            self.assertEqual(rc_emit, 1)
            self.assertEqual(emit_payload["verdict"], "REJECT")
            emitted_obj = json.loads(rcpt_unsigned.read_text(encoding="utf-8"))
            self.assertEqual(emitted_obj["verdict"], "REJECT")
            self.assertFalse(emitted_obj["axiom_audit_passed"])

            priv = root / "priv.pem"
            pub = root / "pub.pem"
            generate_ed25519_keypair(priv, pub)
            rcpt_signed = root / "evil.signed.json"
            sign_receipt_file(rcpt_unsigned, priv, out_path=rcpt_signed)

            rc_verify, verify_payload = _run_cli(
                "check-lean",
                str(lp),
                "--no-scan-imports",
                "--receipt",
                str(rcpt_signed),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_verify, 1)
            self.assertEqual(verify_payload["verdict"], "REJECT")
            self.assertNotEqual(verify_payload.get("primary_code"), "QED_ACCEPT")
            self.assertNotEqual(verify_payload.get("evidence_level"), "SIGNED_KERNEL_VERIFIED")

    def test_k3b_trust_override_weakened_flags_and_static_reject_cannot_emit_accept_receipt(self) -> None:
        ok, reason = check_openssl_ed25519_available()
        if not ok:
            self.skipTest(f"OpenSSL Ed25519 unavailable: {reason}")
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            vac_lp = root / "VacuousFalse.lean"
            vac_lp.write_text(
                "set_option autoImplicit false\n"
                "theorem vac_false (h : False) : 0 = 1 := False.elim h\n"
                "#print axioms vac_false\n",
                encoding="utf-8",
            )
            for bad_cmd in (
                ["lean", "--trust=0", "--trust=10", str(vac_lp)],
                ["lean", "--trust=0", "-t", "5", str(vac_lp)],
                ["lean", "--trust=0", "-Ddebug.skipKernelTC=true", str(vac_lp)],
                ["lean", "--trust=0", "-DwarningAsError=false", str(vac_lp)],
                ["lean", "--trust=0", "-Dlinter.unusedSimpArgs=false", str(vac_lp)],
                ["lean", "--trust=0", "-DmaxHeartbeats=0", str(vac_lp)],
                ["lean", "--trust=0", "-t10", str(vac_lp)],
                ["lean", "--trust=0", "--version", str(vac_lp)],
                ["lean", "--trust=0", "-v", str(vac_lp)],
                ["lean", "--", "--trust=0", str(vac_lp)],
            ):
                with self.assertRaises(ValueError):
                    build_lean_trust0_receipt(vac_lp, exit_code=0, lean_cmd=bad_cmd)

            fake_lean = root / "fake_lean_vac.py"
            fake_lean.write_text(
                f"#!{sys.executable}\n"
                "print(\"'vac_false' does not depend on any axioms\")\n",
                encoding="utf-8",
            )
            fake_lean.chmod(fake_lean.stat().st_mode | stat.S_IXUSR)
            vac_rcpt = root / "vac.unsigned.json"
            rc_vac, vac_payload = _run_cli(
                "check-lean",
                str(vac_lp),
                "--no-scan-imports",
                "--compile",
                "--lean-bin",
                str(fake_lean),
                "--receipt-out",
                str(vac_rcpt),
                "--format",
                "json",
            )
            self.assertEqual(rc_vac, 1)
            self.assertEqual(vac_payload["verdict"], "REJECT")
            vac_obj = json.loads(vac_rcpt.read_text(encoding="utf-8"))
            self.assertEqual(vac_obj["verdict"], "REJECT")
            self.assertFalse(vac_obj["static_gate_passed"])

            # Weakened CLI flags must halt pre-compile on check-lean --compile too.
            clean_lp = root / "Clean.lean"
            clean_lp.write_text(
                "set_option autoImplicit false\n"
                "theorem clean_id (n : Nat) : n = n := rfl\n"
                "#print axioms clean_id\n",
                encoding="utf-8",
            )
            rc_weak, weak_payload = _run_cli(
                "check-lean",
                str(clean_lp),
                "--no-scan-imports",
                "--clear-lean-cli-flags",
                "--compile",
                "--lean-bin",
                str(fake_lean),
                "--format",
                "json",
            )
            self.assertEqual(rc_weak, 1)
            self.assertEqual(weak_payload["verdict"], "REJECT")
            self.assertTrue(weak_payload["compiler_audit"]["halted_precompile"])

            # Forged JSON receipt with verdict='ACCEPT' and --trust=10 must be rejected.
            priv = root / "priv.pem"
            pub = root / "pub.pem"
            generate_ed25519_keypair(priv, pub)
            forged = build_lean_trust0_receipt(
                clean_lp,
                exit_code=0,
                lean_cmd=["lean", "--trust=0", str(clean_lp)],
                stdout_text="'clean_id' does not depend on any axioms\n",
            )
            forged["lean_cmd"] = ["lean", "--trust=0", "--trust=10", str(clean_lp)]
            forged_unsigned = root / "forged.unsigned.json"
            forged_signed = root / "forged.signed.json"
            write_lean_trust0_receipt(forged, forged_unsigned)
            sign_receipt_file(forged_unsigned, priv, out_path=forged_signed)
            rc_forged, forged_payload = _run_cli(
                "check-lean",
                str(clean_lp),
                "--no-scan-imports",
                "--receipt",
                str(forged_signed),
                "--pubkey",
                str(pub),
                "--require-signed-receipt",
                "--format",
                "json",
            )
            self.assertEqual(rc_forged, 1)
            self.assertEqual(forged_payload["verdict"], "REJECT")
            self.assertIn("REJECT_RECEIPT_KERNEL_FAILED", forged_payload["violations"])


    def test_s1_cli_early_exit_stdin_spaced_d_and_positional_flags_rejected(self) -> None:
        for bad_extra in (
            ('-V',),
            ('--short-version',),
            ('--deps',),
            ('--src-deps',),
            ('--stdin',),
            ('--run',),
            ('--server',),
            ('--worker',),
            ('--plugin=evil.so',),
            ('--load-dynlib=evil.so',),
            ('--setup=evil.json',),
            ('--incr-load=evil.olean',),
            ('--',),
            ('-qv',),
            ('-t=5',),
            ('-D', 'warningAsError=false'),
            ('-D', 'debug.proofAsSorry=true'),
            ('-D', 'debug.skipKernelTC=true'),
            ('-D' + chr(171) + 'warningAsError' + chr(187) + '=(false)',),
            ('ExtraTarget.lean',),
        ):
            issues = audit_lean_cli_flags((*HARDENED_LEAN_CLI_FLAGS, *bad_extra))
            self.assertGreaterEqual(len(issues), 1, msg=str(bad_extra))

        lean_bin = shutil.which('lean')
        if lean_bin is None:
            cand = pathlib.Path.home() / '.elan' / 'bin' / 'lean'
            if cand.is_file():
                lean_bin = str(cand)
        if lean_bin is not None:
            base_cli = ['--lean-cli-flag=' + f for f in HARDENED_LEAN_CLI_FLAGS]
            with tempfile.TemporaryDirectory() as td:
                evil_lp = pathlib.Path(td) / 'FalseRfl.lean'
                evil_lp.write_text(
                    'set_option autoImplicit false' + chr(10) + 'theorem false_thm (n : Nat) : n + 0 = n + 1 := by rfl' + chr(10),
                    encoding='utf-8',
                )
                for extra in (
                    ['--lean-cli-flag=-V'],
                    ['--lean-cli-flag=--short-version'],
                    ['--lean-cli-flag=--deps'],
                    ['--lean-cli-flag=--src-deps'],
                    ['--lean-cli-flag=--stdin'],
                    ['--lean-cli-flag=-D', '--lean-cli-flag=debug.proofAsSorry=true', '--lean-cli-flag=-D', '--lean-cli-flag=warningAsError=false'],
                ):
                    for subcmd in ('check-lean', 'check-lean-v3'):
                        rc, rep = _run_cli(
                            subcmd,
                            str(evil_lp),
                            '--no-print-axioms',
                            '--compile',
                            '--lean-bin',
                            lean_bin,
                            *base_cli,
                            *extra,
                        )
                        self.assertEqual(rc, 1, msg=str((subcmd, extra, rep)))
                        self.assertEqual(rep['verdict'], 'REJECT')
                        self.assertIn('REJECT_WEAKENED_LEAN_CLI_FLAGS', rep['violations'])
                        self.assertTrue(rep['compiler_audit']['halted_precompile'])

    def test_s2_receipt_stdin_early_exit_target_swap_post_doubledash_and_missing_static_rejected(self) -> None:
        ok, reason = check_openssl_ed25519_available()
        if not ok:
            self.skipTest('OpenSSL Ed25519 unavailable: ' + str(reason))
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            evil_lp = root / 'EvilAx.lean'
            good_lp = root / 'GoodAx.lean'
            evil_lp.write_text(
                'set_option autoImplicit false' + chr(10) + 'theorem false_thm (n : Nat) : n + 0 = n + 1 := by rfl' + chr(10) + '#print axioms false_thm' + chr(10),
                encoding='utf-8',
            )
            good_lp.write_text(
                'set_option autoImplicit false' + chr(10) + 'theorem false_thm (n : Nat) : n + 0 = n + 0 := by rfl' + chr(10) + '#print axioms false_thm' + chr(10),
                encoding='utf-8',
            )
            ok_out = chr(39) + 'false_thm' + chr(39) + ' does not depend on any axioms' + chr(10)
            for bad_cmd in (
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '--stdin', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '-V', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '--short-version', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '--deps', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '--src-deps', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '--plugin=evil.so', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, '--setup=evil.json', str(evil_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, str(good_lp)],
                ['lean', *HARDENED_LEAN_CLI_FLAGS, str(good_lp), str(evil_lp)],
                ['lean', '--trust=0', '--', '--trust=10', '-Ddebug.skipKernelTC=true', str(evil_lp)],
                ['lean', '--trust=0', '-D', 'debug.proofAsSorry=true', str(evil_lp)],
            ):
                with self.assertRaises(ValueError, msg=str(bad_cmd)):
                    build_lean_trust0_receipt(evil_lp, exit_code=0, lean_cmd=bad_cmd, stdout_text=ok_out)

            priv = root / 'priv.pem'
            pub = root / 'pub.pem'
            generate_ed25519_keypair(priv, pub)
            base_rec = build_lean_trust0_receipt(
                evil_lp,
                exit_code=0,
                lean_cmd=['lean', *HARDENED_LEAN_CLI_FLAGS, str(evil_lp)],
                stdout_text=ok_out,
            )
            mutations = [
                ('stdin', {**base_rec, 'lean_cmd': ['lean', *HARDENED_LEAN_CLI_FLAGS, '--stdin', str(evil_lp)]}),
                ('short_v', {**base_rec, 'lean_cmd': ['lean', *HARDENED_LEAN_CLI_FLAGS, '-V', str(evil_lp)]}),
                ('deps', {**base_rec, 'lean_cmd': ['lean', *HARDENED_LEAN_CLI_FLAGS, '--deps', str(evil_lp)]}),
                ('swap', {**base_rec, 'lean_cmd': ['lean', *HARDENED_LEAN_CLI_FLAGS, str(good_lp)]}),
                ('post_dd', {**base_rec, 'lean_cmd': ['lean', '--trust=0', '--', '--trust=10', str(evil_lp)]}),
                ('no_static', {k: v for k, v in base_rec.items() if k != 'static_gate_passed'}),
            ]
            for label, mutated in mutations:
                raw_p = root / (label + '.unsigned.json')
                sig_p = root / (label + '.signed.json')
                write_lean_trust0_receipt(mutated, raw_p)
                sign_receipt_file(raw_p, priv, out_path=sig_p)
                rc_v, rep_v = _run_cli(
                    'check-lean',
                    str(evil_lp),
                    '--no-scan-imports',
                    '--receipt',
                    str(sig_p),
                    '--pubkey',
                    str(pub),
                    '--require-signed-receipt',
                    '--format',
                    'json',
                )
                self.assertEqual(rc_v, 1, msg=str((label, rep_v)))
                self.assertEqual(rep_v['verdict'], 'REJECT')
                self.assertIn('REJECT_RECEIPT_KERNEL_FAILED', rep_v['violations'])
                self.assertNotEqual(rep_v.get('evidence_level'), 'SIGNED_KERNEL_VERIFIED')

    def test_s3_check_lean_v3_noop_compiler_and_import_scan_receipt_order_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            evil_lp = root / 'EvilV3.lean'
            evil_lp.write_text(
                'set_option autoImplicit false' + chr(10) + 'theorem bad_v3 (n : Nat) : n + 0 = n + 1 := by rfl' + chr(10) + '#print axioms bad_v3' + chr(10),
                encoding='utf-8',
            )
            noop_bin = root / 'noop_lean.py'
            noop_bin.write_text(
                '#!' + sys.executable + chr(10) + 'import sys' + chr(10) + 'sys.exit(0)' + chr(10),
                encoding='utf-8',
            )
            noop_bin.chmod(noop_bin.stat().st_mode | stat.S_IXUSR)
            rc_v3, rep_v3 = _run_cli(
                'check-lean-v3',
                str(evil_lp),
                '--compile',
                '--lean-bin',
                str(noop_bin),
                '--format',
                'json',
            )
            self.assertEqual(rc_v3, 1)
            self.assertEqual(rep_v3['verdict'], 'REJECT')
            self.assertIn('REJECT_LEAN_COMPILE', rep_v3['violations'])

            bad_imp = root / 'BadImp.lean'
            bad_imp.write_text(
                'set_option autoImplicit false' + chr(10) + 'theorem vac_imp (h : False) : 0 = 1 := False.elim h' + chr(10) + '#print axioms vac_imp' + chr(10),
                encoding='utf-8',
            )
            entry_imp = root / 'EntryImp.lean'
            entry_imp.write_text(
                'import BadImp' + chr(10) + 'set_option autoImplicit false' + chr(10) + 'theorem clean_entry (n : Nat) : n = n := rfl' + chr(10) + '#print axioms clean_entry' + chr(10),
                encoding='utf-8',
            )
            fake_ok = root / 'fake_ok.py'
            ok_line = chr(39) + 'clean_entry' + chr(39) + ' does not depend on any axioms'
            fake_ok.write_text(
                '#!' + sys.executable + chr(10) + 'print(' + repr(ok_line) + ')' + chr(10),
                encoding='utf-8',
            )
            fake_ok.chmod(fake_ok.stat().st_mode | stat.S_IXUSR)
            imp_rcpt = root / 'entry.unsigned.json'
            rc_imp, rep_imp = _run_cli(
                'check-lean',
                str(entry_imp),
                '--project-root',
                str(root),
                '--compile',
                '--lean-bin',
                str(fake_ok),
                '--receipt-out',
                str(imp_rcpt),
                '--format',
                'json',
            )
            self.assertEqual(rc_imp, 1)
            self.assertEqual(rep_imp['verdict'], 'REJECT')
            imp_obj = json.loads(imp_rcpt.read_text(encoding='utf-8'))
            self.assertEqual(imp_obj['verdict'], 'REJECT')
            self.assertFalse(imp_obj['static_gate_passed'])

    def test_s4_same_basename_bare_relative_cwd_swap_symlink_and_sorry_stdout_rejected(self) -> None:
        ok, reason = check_openssl_ed25519_available()
        if not ok:
            self.skipTest('OpenSSL Ed25519 unavailable: ' + str(reason))
        lean_bin = shutil.which('lean')
        if lean_bin is None:
            cand = pathlib.Path.home() / '.elan' / 'bin' / 'lean'
            if cand.is_file():
                lean_bin = str(cand)
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            good_dir = root / 'good'
            evil_dir = root / 'evil'
            good_dir.mkdir()
            evil_dir.mkdir()
            good_lp = good_dir / 'EvilAx.lean'
            evil_lp = evil_dir / 'EvilAx.lean'
            good_lp.write_text(
                'set_option autoImplicit false' + chr(10) + 'theorem false_thm (n : Nat) : n + 0 = n + 0 := by rfl' + chr(10) + '#print axioms false_thm' + chr(10),
                encoding='utf-8',
            )
            evil_lp.write_text(
                'set_option autoImplicit false' + chr(10) + 'theorem false_thm (n : Nat) : n + 0 = n + 1 := by rfl' + chr(10) + '#print axioms false_thm' + chr(10),
                encoding='utf-8',
            )
            bare_cmd = [lean_bin or 'lean', *HARDENED_LEAN_CLI_FLAGS, 'EvilAx.lean']
            if lean_bin is not None:
                proc_g = subprocess.run(bare_cmd, cwd=str(good_dir), text=True, capture_output=True, timeout=30)
                self.assertEqual(proc_g.returncode, 0, msg=proc_g.stderr)
                good_stdout = proc_g.stdout
            else:
                good_stdout = chr(39) + 'false_thm' + chr(39) + ' does not depend on any axioms' + chr(10)

            old_cwd = os.getcwd()
            try:
                os.chdir(good_dir)
                # Same-basename bare relative target compiled in good_dir MUST NOT bind to evil_dir/EvilAx.lean
                with self.assertRaises(ValueError):
                    build_lean_trust0_receipt(evil_lp, exit_code=0, lean_cmd=bare_cmd, stdout_text=good_stdout)
                with self.assertRaises(ValueError):
                    build_lean_trust0_receipt(pathlib.Path('..') / 'evil' / 'EvilAx.lean', exit_code=0, lean_cmd=bare_cmd, stdout_text=good_stdout)
                # Legitimate bare relative target in same CWD succeeds for good_dir/EvilAx.lean
                ok_rel = build_lean_trust0_receipt(pathlib.Path('EvilAx.lean'), exit_code=0, lean_cmd=bare_cmd, stdout_text=good_stdout)
                self.assertEqual(ok_rel['verdict'], 'ACCEPT')
                ok_abs = build_lean_trust0_receipt(good_lp, exit_code=0, lean_cmd=bare_cmd, stdout_text=good_stdout)
                self.assertEqual(ok_abs['file_sha256'], ok_rel['file_sha256'])
            finally:
                os.chdir(old_cwd)

            # Explicit cmd_cwd mismatch also fails closed without chdir
            with self.assertRaises(ValueError):
                build_lean_trust0_receipt(evil_lp, exit_code=0, lean_cmd=bare_cmd, stdout_text=good_stdout, cmd_cwd=good_dir)
            ok_cwd = build_lean_trust0_receipt(good_lp, exit_code=0, lean_cmd=bare_cmd, stdout_text=good_stdout, cmd_cwd=good_dir)
            self.assertEqual(ok_cwd['verdict'], 'ACCEPT')

            # Terminal symlink target in lean_cmd or lean_path fails closed
            sym_lp = root / 'EvilSym.lean'
            sym_lp.symlink_to(good_lp)
            with self.assertRaises(ValueError):
                build_lean_trust0_receipt(sym_lp, exit_code=0, lean_cmd=['lean', *HARDENED_LEAN_CLI_FLAGS, str(sym_lp)], stdout_text=good_stdout)

            # Non-empty stdout reporting sorryAx automatically downgrades axiom_audit_passed & verdict
            sorry_out = chr(39) + 'false_thm' + chr(39) + ' depends on axioms: [propext, sorryAx]' + chr(10)
            sorry_rec = build_lean_trust0_receipt(
                good_lp,
                exit_code=0,
                lean_cmd=['lean', *HARDENED_LEAN_CLI_FLAGS, str(good_lp)],
                stdout_text=sorry_out,
            )
            self.assertEqual(sorry_rec['verdict'], 'REJECT')
            self.assertFalse(sorry_rec['axiom_audit_passed'])

            # Signed receipt verification rejects file_name mismatch and backslash-disguised target swap
            priv = root / 'priv.pem'
            pub = root / 'pub.pem'
            generate_ed25519_keypair(priv, pub)
            base_evil = build_lean_trust0_receipt(
                evil_lp,
                exit_code=0,
                lean_cmd=['lean', *HARDENED_LEAN_CLI_FLAGS, str(evil_lp)],
                stdout_text=good_stdout,
            )
            for label, mut in (
                ('fname_swap', {**base_evil, 'file_name': 'GoodAx.lean'}),
                ('bslash_swap', {**base_evil, 'lean_cmd': ['lean', *HARDENED_LEAN_CLI_FLAGS, 'good' + chr(92) + 'GoodAx.lean']}),
            ):
                rp = root / (label + '.unsigned.json')
                sp = root / (label + '.signed.json')
                write_lean_trust0_receipt(mut, rp)
                sign_receipt_file(rp, priv, out_path=sp)
                rc_m, rep_m = _run_cli(
                    'check-lean',
                    str(evil_lp),
                    '--no-scan-imports',
                    '--receipt',
                    str(sp),
                    '--pubkey',
                    str(pub),
                    '--require-signed-receipt',
                    '--format',
                    'json',
                )
                self.assertEqual(rc_m, 1, msg=str((label, rep_m)))
                self.assertEqual(rep_m['verdict'], 'REJECT')
                self.assertIn('REJECT_RECEIPT_KERNEL_FAILED', rep_m['violations'])

if __name__ == "__main__":
    unittest.main()
