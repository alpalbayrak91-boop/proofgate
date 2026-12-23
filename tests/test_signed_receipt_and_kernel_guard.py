# SPDX-License-Identifier: MIT
"""Adversarial unit, CLI E2E, and SARIF 2.1.0 tests for Ed25519 signed receipts and check-kernel guards."""

from __future__ import annotations

import base64
import hashlib
import json
import os
import pathlib
import stat
import subprocess
import sys
import tempfile
import unittest

from proofgate.leanchecker_bridge import replay_lean_kernel
from proofgate.precheck_receipt import PrecheckStatus, build_receipt
from proofgate.signed_receipt import (
    MAX_RECEIPT_BYTES,
    _ED25519_L,
    canonical_receipt_bytes,
    decode_ed25519_signature_b64,
    generate_ed25519_keypair,
    hash_regular_file,
    load_and_verify_signed_receipt,
    parse_receipt_json_strict,
    sign_receipt_file,
    validate_ed25519_pubkey_pem,
    verify_ed25519_receipt_signature,
)

VALID_LEAN = (
    "theorem add_zero_ok (n : Nat) : n + 0 = n := by\n"
    "  simp\n"
    "#print axioms add_zero_ok\n"
)

# Exact same byte length as VALID_LEAN (66 bytes) to test same-length SHA-256 substitution
SAME_LEN_LEAN = (
    "theorem add_zero_ok (n : Nat) : n + 0 = n := by\n"
    "  rfl \n"
    "#print axioms add_zero_ok\n"
)


import contextlib
import io
from proofgate.cli import main as cli_main

def _run_cli(args: list[str]) -> tuple[int, str, str]:
    buf_out = io.StringIO()
    buf_err = io.StringIO()
    with contextlib.redirect_stdout(buf_out), contextlib.redirect_stderr(buf_err):
        rc = cli_main(args)
    return int(rc), buf_out.getvalue(), buf_err.getvalue()


class TestSignedReceiptAndKernelGuard(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        self.lean_file = self.root / "Demo.lean"
        self.lean_file.write_text(VALID_LEAN, encoding="utf-8")
        self.sha, self.nbytes = hash_regular_file(self.lean_file)
        self.priv = self.root / "ed25519.key"
        self.pub = self.root / "ed25519.pub"
        generate_ed25519_keypair(self.priv, self.pub)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _write_receipt(self, data: dict, name: str = "receipt.json") -> pathlib.Path:
        p = self.root / name
        p.write_text(json.dumps(data, indent=2, sort_keys=True), encoding="utf-8")
        return p

    def _base_receipt(self) -> dict:
        return {
            "verdict": "ACCEPT",
            "primary_code": "KERNEL_REPLAY_ACCEPT",
            "lean_rc": 0,
            "leanchecker_rc": 0,
            "timed_out": False,
            "file_sha256": self.sha,
            "file_bytes": self.nbytes,
            "worker_threads": 1,
        }

    def test_01_keygen_permissions_under_permissive_umask(self) -> None:
        old_umask = os.umask(0o000)
        try:
            priv2 = self.root / "k2.key"
            pub2 = self.root / "k2.pub"
            rc, out, _ = _run_cli(["keygen", "--priv-out", str(priv2), "--pub-out", str(pub2)])
            self.assertEqual(rc, 0)
            payload = json.loads(out)
            self.assertEqual(payload["status"], "OK")
            mode = stat.S_IMODE(priv2.stat().st_mode)
            self.assertEqual(mode, 0o600)
            validate_ed25519_pubkey_pem(pub2.read_bytes())
            # Without --force, refuses overwrite
            rc_dup, _, _ = _run_cli(["keygen", "--priv-out", str(priv2), "--pub-out", str(pub2)])
            self.assertEqual(rc_dup, 1)
        finally:
            os.umask(old_umask)

    def test_02_sign_and_verify_e2e_cli_accept(self) -> None:
        rcpt = self._write_receipt(self._base_receipt())
        signed = self.root / "signed.json"
        rc_s, out_s, _ = _run_cli(["sign-receipt", str(rcpt), "--privkey", str(self.priv), "--out", str(signed)])
        self.assertEqual(rc_s, 0)
        self.assertEqual(json.loads(out_s)["status"], "OK")

        rc_v, out_v, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(signed),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--format", "json",
        ])
        self.assertEqual(rc_v, 0)
        data = json.loads(out_v)
        self.assertEqual(data["verdict"], "ACCEPT")
        self.assertEqual(data["evidence_level"], "SIGNED_KERNEL_VERIFIED")
        self.assertTrue(data["receipt_binding"]["signature_verified"])
        self.assertTrue(data["receipt_binding"]["verified"])

    def test_03_unsigned_receipt_rejected_with_pg_sign_001_sarif(self) -> None:
        rcpt = self._write_receipt(self._base_receipt())
        rc, out, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(rcpt),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--format", "sarif",
        ])
        self.assertEqual(rc, 1)
        sarif = json.loads(out)
        self.assertEqual(sarif["version"], "2.1.0")
        results = sarif["runs"][0]["results"]
        self.assertTrue(any(r["ruleId"] == "PG-SIGN-001" for r in results))
        self.assertTrue(all(len(r.get("locations", [])) >= 1 for r in results))

    def test_04_same_length_sha256_substitution_rejected_pg_rcpt_002(self) -> None:
        self.assertEqual(len(VALID_LEAN.encode("utf-8")), len(SAME_LEN_LEAN.encode("utf-8")))
        rcpt = self._write_receipt(self._base_receipt())
        sign_receipt_file(rcpt, self.priv)
        # Mutate target file preserving exact byte length
        self.lean_file.write_text(SAME_LEN_LEAN, encoding="utf-8")
        rc, out, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(rcpt),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--format", "sarif",
        ])
        self.assertEqual(rc, 1)
        sarif = json.loads(out)
        rule_ids = [r["ruleId"] for r in sarif["runs"][0]["results"]]
        self.assertIn("PG-RCPT-002", rule_ids)

    def test_05_tampered_receipt_field_rejected_pg_sign_003(self) -> None:
        rcpt = self._write_receipt(self._base_receipt())
        sign_receipt_file(rcpt, self.priv)
        tampered = json.loads(rcpt.read_text(encoding="utf-8"))
        tampered["worker_threads"] = 2
        rcpt.write_text(json.dumps(tampered), encoding="utf-8")
        rc, out, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(rcpt),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--format", "sarif",
        ])
        self.assertEqual(rc, 1)
        sarif = json.loads(out)
        self.assertIn("PG-SIGN-003", [r["ruleId"] for r in sarif["runs"][0]["results"]])

    def test_06_canonical_json_duplicate_keys_nan_bom_rejected(self) -> None:
        with self.assertRaises(ValueError):
            parse_receipt_json_strict(b'{"verdict":"ACCEPT","verdict":"REJECT"}')
        with self.assertRaises(ValueError):
            parse_receipt_json_strict(b'{"meta":{"a":1,"a":2}}')
        with self.assertRaises(ValueError):
            parse_receipt_json_strict(b'{"elapsed":NaN}')
        with self.assertRaises(ValueError):
            parse_receipt_json_strict(b'\xef\xbb\xbf{"verdict":"ACCEPT"}')
        with self.assertRaises(ValueError):
            parse_receipt_json_strict(b'\xff\xfe')
        with self.assertRaises(ValueError):
            parse_receipt_json_strict(b'[1,2,3]')

    def test_07_signature_malleability_and_non_canonical_b64_rejected(self) -> None:
        # Non-canonical base64 with trailing newline
        raw64 = b"\x01" * 64
        with self.assertRaises(ValueError):
            decode_ed25519_signature_b64(base64.b64encode(raw64).decode("ascii") + "\n")
        # Wrong length (63 bytes)
        with self.assertRaises(ValueError):
            decode_ed25519_signature_b64(base64.b64encode(b"\x01" * 63).decode("ascii"))
        # Malleable scalar S >= L
        bad_s = (_ED25519_L + 1).to_bytes(32, "little")
        malleable = b"\x02" * 32 + bad_s
        with self.assertRaises(ValueError):
            decode_ed25519_signature_b64(base64.b64encode(malleable).decode("ascii"))

    def test_08_bool_as_int_and_timed_out_fail_closed(self) -> None:
        # exit_code: False (False == 0 in Python!) must be rejected
        d = self._base_receipt()
        del d["lean_rc"]
        del d["leanchecker_rc"]
        d["exit_code"] = False
        rcpt = self._write_receipt(d, "bool_rc.json")
        rc, out, _ = _run_cli(["check-lean", str(self.lean_file), "--receipt", str(rcpt), "--require-receipt"])
        self.assertEqual(rc, 1)
        self.assertIn("REJECT_RECEIPT_KERNEL_FAILED", json.loads(out)["violations"])

        # timed_out: 0 (not strict False) must be rejected
        d2 = self._base_receipt()
        d2["timed_out"] = 0
        rcpt2 = self._write_receipt(d2, "int_to.json")
        rc2, out2, _ = _run_cli(["check-lean", str(self.lean_file), "--receipt", str(rcpt2), "--require-receipt"])
        self.assertEqual(rc2, 1)
        self.assertIn("REJECT_RECEIPT_KERNEL_FAILED", json.loads(out2)["violations"])

    def test_09_symlink_target_rejected_pg_rcpt_002(self) -> None:
        sym = self.root / "Link.lean"
        sym.symlink_to(self.lean_file)
        rcpt = self._write_receipt(self._base_receipt())
        rc, out, _ = _run_cli(["check-lean", str(sym), "--receipt", str(rcpt), "--require-receipt"])
        self.assertEqual(rc, 1)
        self.assertIn("REJECT_RECEIPT_UNBOUND", json.loads(out)["violations"])

    def test_10_non_ed25519_and_private_key_rejected_pg_sign_004(self) -> None:
        rcpt = self._write_receipt(self._base_receipt())
        sign_receipt_file(rcpt, self.priv)
        # Private key passed as --pubkey
        rc1, out1, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(rcpt),
            "--pubkey", str(self.priv),
            "--require-signed-receipt",
        ])
        self.assertEqual(rc1, 1)
        self.assertIn("REJECT_PUBKEY_INVALID", json.loads(out1)["violations"])

        # Multi-PEM pubkey rejected
        multi = self.root / "multi.pub"
        pub_text = self.pub.read_text(encoding="ascii")
        multi.write_text(pub_text + "\n" + pub_text, encoding="ascii")
        with self.assertRaises(ValueError):
            validate_ed25519_pubkey_pem(multi.read_bytes())

    def test_11_missing_openssl_and_libressl_rejected_pg_sign_005(self) -> None:
        rcpt = self._write_receipt(self._base_receipt())
        sign_receipt_file(rcpt, self.priv)
        # Missing binary
        rc1, out1, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(rcpt),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--openssl-bin", str(self.root / "no_such_openssl"),
        ])
        self.assertEqual(rc1, 1)
        self.assertIn("REJECT_OPENSSL_UNAVAILABLE", json.loads(out1)["violations"])

        # Mocked LibreSSL binary
        fake_libressl = self.root / "fake_libressl.sh"
        fake_libressl.write_text("#!/bin/sh\necho 'LibreSSL 3.3.6'\n", encoding="utf-8")
        fake_libressl.chmod(0o755)
        rc2, out2, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(rcpt),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--openssl-bin", str(fake_libressl),
        ])
        self.assertEqual(rc2, 1)
        self.assertIn("REJECT_OPENSSL_UNAVAILABLE", json.loads(out2)["violations"])

    def test_12_check_kernel_invalid_jobs_and_timeout_fail_closed(self) -> None:
        for bad_jobs in (0, -1, True, 999):
            res = replay_lean_kernel(self.lean_file, jobs=bad_jobs)  # type: ignore[arg-type]
            self.assertEqual(res.verdict, "REJECT")
            self.assertEqual(res.primary_code, "REJECT_KERNEL_INVALID_ARGS")
        for bad_to in (0, -5, True):
            res = replay_lean_kernel(self.lean_file, timeout_sec=bad_to)  # type: ignore[arg-type]
            self.assertEqual(res.verdict, "REJECT")
            self.assertEqual(res.primary_code, "REJECT_KERNEL_INVALID_ARGS")

        rc, out, _ = _run_cli(["check-kernel", str(self.lean_file), "--jobs", "0", "--format", "sarif"])
        self.assertEqual(rc, 1)
        sarif = json.loads(out)
        self.assertIn("PG-KERN-001", [r["ruleId"] for r in sarif["runs"][0]["results"]])


    def test_13_real_subprocess_cli_e2e(self) -> None:
        rcpt = self._write_receipt(self._base_receipt(), "sub_rcpt.json")
        sign_receipt_file(rcpt, self.priv)
        proc = subprocess.run(
            [
                sys.executable, "-O", "-B", "-m", "proofgate.cli",
                "check-lean", str(self.lean_file),
                "--receipt", str(rcpt),
                "--pubkey", str(self.pub),
                "--require-signed-receipt",
                "--format", "json",
            ],
            capture_output=True,
            text=True,
            timeout=20,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["verdict"], "ACCEPT")
        self.assertEqual(data["evidence_level"], "SIGNED_KERNEL_VERIFIED")


    def test_14_pem_line_boundary_garbage_rejected_pg_sign_004(self) -> None:
        rcpt = self._write_receipt(self._base_receipt(), "pem_bound_rcpt.json")
        sign_receipt_file(rcpt, self.priv)
        pub_lines = self.pub.read_text(encoding="ascii").strip("\r\n").splitlines()
        body = "\n".join(pub_lines[1:-1])
        bad_pems = [
            f"-----BEGIN PUBLIC KEY-----EXTRA\n{body}\n-----END PUBLIC KEY-----\n",
            f"-----BEGIN PUBLIC KEY----- \n{body}\n-----END PUBLIC KEY-----\n",
            f"-----BEGIN PUBLIC KEY-----\n{body}\nEXTRA-----END PUBLIC KEY-----\n",
            f"# comment\n-----BEGIN PUBLIC KEY-----\n{body}\n-----END PUBLIC KEY-----\n",
            f"-----BEGIN PUBLIC KEY-----\n{body}\n-----END PUBLIC KEY-----\ntrailing\n",
            f"-----BEGIN PUBLIC KEY-----\n\n{body}\n-----END PUBLIC KEY-----\n",
        ]
        for idx, pem_txt in enumerate(bad_pems):
            bad_pub = self.root / f"bad_pub_{idx}.pem"
            bad_pub.write_text(pem_txt, encoding="ascii")
            with self.assertRaises(ValueError):
                validate_ed25519_pubkey_pem(bad_pub.read_bytes())
            env = load_and_verify_signed_receipt(rcpt, bad_pub)
            self.assertFalse(env["ok"])
            self.assertEqual(env["code"], "REJECT_PUBKEY_INVALID")
            rc, out, _ = _run_cli([
                "check-lean", str(self.lean_file),
                "--receipt", str(rcpt),
                "--pubkey", str(bad_pub),
                "--require-signed-receipt",
                "--format", "sarif",
            ])
            self.assertEqual(rc, 1)
            rule_ids = [r["ruleId"] for r in json.loads(out)["runs"][0]["results"]]
            self.assertIn("PG-SIGN-004", rule_ids)
            self.assertNotIn("PG-SIGN-003", rule_ids)

    def test_15_signature_alg_allowlist_fail_closed_pg_sign_002(self) -> None:
        rcpt = self._write_receipt(self._base_receipt(), "alg_rcpt.json")
        sign_receipt_file(rcpt, self.priv)
        signed_obj = json.loads(rcpt.read_text(encoding="utf-8"))

        omitted_obj = {k: v for k, v in signed_obj.items() if k != "signature_alg"}
        ok_omit, code_omit, _ = verify_ed25519_receipt_signature(omitted_obj, self.pub)
        self.assertTrue(ok_omit)
        self.assertEqual(code_omit, "SIGNED_KERNEL_VERIFIED")

        for idx, bad_alg in enumerate(["RSA-SHA256", "Ed25519ph", "ed25519", "none", "", None, 123, True]):
            mutated = dict(signed_obj)
            mutated["signature_alg"] = bad_alg
            bad_p = self._write_receipt(mutated, f"bad_alg_{idx}.json")
            env = load_and_verify_signed_receipt(bad_p, self.pub)
            self.assertFalse(env["ok"])
            self.assertEqual(env["code"], "REJECT_SIGNATURE_MALFORMED")
            rc, out, _ = _run_cli([
                "check-lean", str(self.lean_file),
                "--receipt", str(bad_p),
                "--pubkey", str(self.pub),
                "--require-signed-receipt",
                "--format", "sarif",
            ])
            self.assertEqual(rc, 1)
            rule_ids = [r["ruleId"] for r in json.loads(out)["runs"][0]["results"]]
            self.assertIn("PG-SIGN-002", rule_ids)

    def test_16_receipt_10mib_cap_and_empty_rejected_pg_rcpt_001(self) -> None:
        oversized = self.root / "oversized_10mib.json"
        with oversized.open("wb") as fh:
            fh.write(b"{\"pad\":\"")
            fh.write(b"a" * (MAX_RECEIPT_BYTES + 1))
            fh.write(b"\"}")
        env_big = load_and_verify_signed_receipt(oversized, self.pub)
        self.assertFalse(env_big["ok"])
        self.assertEqual(env_big["code"], "REJECT_RECEIPT_MALFORMED")
        rc_big, out_big, _ = _run_cli([
            "check-lean", str(self.lean_file),
            "--receipt", str(oversized),
            "--pubkey", str(self.pub),
            "--require-signed-receipt",
            "--format", "sarif",
        ])
        self.assertEqual(rc_big, 1)
        self.assertIn("PG-RCPT-001", [r["ruleId"] for r in json.loads(out_big)["runs"][0]["results"]])

        empty_p = self.root / "empty_rcpt.json"
        empty_p.write_bytes(b"")
        env_empty = load_and_verify_signed_receipt(empty_p, self.pub)
        self.assertFalse(env_empty["ok"])
        self.assertEqual(env_empty["code"], "REJECT_RECEIPT_MALFORMED")

        small_p = self._write_receipt(self._base_receipt(), "small_cap.json")
        sign_receipt_file(small_p, self.priv)
        env_cap = load_and_verify_signed_receipt(small_p, self.pub, max_receipt_bytes=32)
        self.assertFalse(env_cap["ok"])
        self.assertEqual(env_cap["code"], "REJECT_RECEIPT_MALFORMED")
        for bad_max in (0, -1, True):
            env_bad_max = load_and_verify_signed_receipt(small_p, self.pub, max_receipt_bytes=bad_max)  # type: ignore[arg-type]
            self.assertFalse(env_bad_max["ok"])
            self.assertEqual(env_bad_max["code"], "REJECT_RECEIPT_MALFORMED")

    def test_17_symlink_receipt_pubkey_and_target_rejected(self) -> None:
        rcpt = self._write_receipt(self._base_receipt(), "real_rcpt.json")
        sign_receipt_file(rcpt, self.priv)

        rcpt_link = self.root / "link_rcpt.json"
        rcpt_link.symlink_to(rcpt)
        env1 = load_and_verify_signed_receipt(rcpt_link, self.pub, target_path=self.lean_file)
        self.assertFalse(env1["ok"])
        self.assertEqual(env1["code"], "REJECT_RECEIPT_MALFORMED")

        pub_link = self.root / "link_pub.pem"
        pub_link.symlink_to(self.pub)
        env2 = load_and_verify_signed_receipt(rcpt, pub_link, target_path=self.lean_file)
        self.assertFalse(env2["ok"])
        self.assertEqual(env2["code"], "REJECT_PUBKEY_INVALID")

        target_link = self.root / "link_target.lean"
        target_link.symlink_to(self.lean_file)
        env3 = load_and_verify_signed_receipt(rcpt, self.pub, target_path=target_link)
        self.assertFalse(env3["ok"])
        self.assertEqual(env3["code"], "REJECT_RECEIPT_UNBOUND")

    def test_18_wrong_file_sha256_and_size_rejected_pg_rcpt_002(self) -> None:
        rcpt = self._write_receipt(self._base_receipt(), "bind_rcpt.json")
        sign_receipt_file(rcpt, self.priv)

        other = self.root / "OtherSameLen.lean"
        other.write_text(SAME_LEN_LEAN, encoding="utf-8")
        env_target = load_and_verify_signed_receipt(rcpt, self.pub, target_path=other)
        self.assertFalse(env_target["ok"])
        self.assertTrue(env_target["signature_verified"])
        self.assertEqual(env_target["code"], "REJECT_RECEIPT_UNBOUND")

        wrong_sha = "0" * 64 if self.sha != "0" * 64 else "f" * 64
        env_sha = load_and_verify_signed_receipt(
            rcpt,
            self.pub,
            expected_file_sha256=wrong_sha,
            expected_file_bytes=self.nbytes,
        )
        self.assertFalse(env_sha["ok"])
        self.assertEqual(env_sha["code"], "REJECT_RECEIPT_UNBOUND")

        env_bytes = load_and_verify_signed_receipt(
            rcpt,
            self.pub,
            expected_file_sha256=self.sha,
            expected_file_bytes=self.nbytes + 1,
        )
        self.assertFalse(env_bytes["ok"])
        self.assertEqual(env_bytes["code"], "REJECT_RECEIPT_UNBOUND")

        env_missing = load_and_verify_signed_receipt(rcpt, self.pub, require_file_binding=True)
        self.assertFalse(env_missing["ok"])
        self.assertEqual(env_missing["code"], "REJECT_RECEIPT_UNBOUND")

    def test_19_domain_agnostic_3state_envelopes_verified_while_lean_gate_preserves_accept_policy(self) -> None:
        cases = [
            (PrecheckStatus.NO_COUNTEREXAMPLE, 0, None),
            (PrecheckStatus.COUNTEREXAMPLE_FOUND, 1, {"mismatch_index": 0, "expected": 1, "actual": 2}),
            (PrecheckStatus.UNVERIFIABLE_LOCAL_DATA, 2, {"missing_snapshot": "A403678"}),
        ]
        for st, code_int, wit in cases:
            pre_rcpt = build_receipt(
                claim_id=f"CLAIM-{st.value}",
                job_id=f"JOB-{st.value}",
                runner="precheck_unit",
                status=st,
                tested_domain="bounded finite scan",
                data_snapshot=f"sha256:{self.sha}",
                exit_code=code_int,
                stdout_sha256=self.sha,
                summary=f"3-state envelope check {st.value}",
                witness=wit,
                qed_accept_allowed=False,
            )
            payload = pre_rcpt.to_dict()
            payload["file_sha256"] = self.sha
            payload["file_bytes"] = self.nbytes
            p = self._write_receipt(payload, f"pre_{st.value}.json")
            sign_receipt_file(p, self.priv)

            env = load_and_verify_signed_receipt(p, self.pub, target_path=self.lean_file)
            self.assertTrue(env["ok"], env["message"])
            self.assertEqual(env["code"], "SIGNED_RECEIPT_ENVELOPE_VERIFIED")
            self.assertTrue(env["signature_verified"])
            self.assertTrue(env["file_binding_verified"])
            self.assertEqual(env["receipt"]["status"], st.value)
            self.assertIs(env["receipt"]["qed_accept_allowed"], False)

            rc_lean, out_lean, _ = _run_cli([
                "check-lean", str(self.lean_file),
                "--receipt", str(p),
                "--pubkey", str(self.pub),
                "--require-signed-receipt",
                "--format", "sarif",
            ])
            self.assertEqual(rc_lean, 1)
            rule_ids = [r["ruleId"] for r in json.loads(out_lean)["runs"][0]["results"]]
            self.assertIn("PG-RCPT-003", rule_ids)


    def test_20_canon_v2_rejects_float_and_unsafe_int(self) -> None:
        base_payload = self._base_receipt()
        base_payload["canon_version"] = 2

        for label, bad_wit in [
            ("float_int_like", {"amount": 2000.0}),
            ("float_neg_zero", {"delta": -0.0}),
            ("float_halfway", {"ratio": 0.95525}),
            ("unsafe_int_pos", {"big_id": (1 << 53) + 1}),
            ("unsafe_int_neg", {"big_id": -((1 << 53) + 1)}),
        ]:
            payload = dict(base_payload)
            payload["witness"] = bad_wit
            p = self._write_receipt(payload, f"bad_v2_{label}.json")
            with self.assertRaises(ValueError):
                sign_receipt_file(p, self.priv)
            payload["signature_alg"] = "Ed25519"
            payload["signature_b64"] = "A" * 86 + "=="
            p_raw = self._write_receipt(payload, f"bad_v2_raw_{label}.json")
            env = load_and_verify_signed_receipt(p_raw, self.pub, target_path=self.lean_file)
            self.assertFalse(env["ok"])
            self.assertEqual(env["code"], "REJECT_RECEIPT_MALFORMED")

    def test_21_canon_v2_sign_and_verify_float_free_roundtrip(self) -> None:
        payload = self._base_receipt()
        payload["canon_version"] = 2
        payload["witness"] = {
            "exact_ratio": "0.9552",
            "amount_str": "2000.00",
            "safe_max": (1 << 53) - 1,
            "big_id_str": str((1 << 53) + 1),
            "flag": True,
            "empty": None,
        }
        p = self._write_receipt(payload, "good_v2.json")
        res = sign_receipt_file(p, self.priv)
        self.assertEqual(res["status"], "OK")
        raw_obj = json.loads(p.read_text(encoding="utf-8"))
        self.assertTrue(canonical_receipt_bytes(raw_obj).startswith(b"proofgate-receipt-v2\n"))
        env = load_and_verify_signed_receipt(p, self.pub, target_path=self.lean_file)
        self.assertTrue(env["ok"], env["message"])
        self.assertEqual(env["code"], "SIGNED_RECEIPT_ENVELOPE_VERIFIED")
        self.assertTrue(env["signature_verified"])
        self.assertTrue(env["file_binding_verified"])

    def test_22_canon_v2_rejects_invalid_version_and_cross_domain_tamper(self) -> None:
        for idx, bad_ver in enumerate([0, 3, "2", True, 2.0, None]):
            payload = self._base_receipt()
            payload["canon_version"] = bad_ver
            p = self._write_receipt(payload, f"bad_ver_{idx}.json")
            with self.assertRaises(ValueError):
                sign_receipt_file(p, self.priv)

        payload = self._base_receipt()
        payload["canon_version"] = 2
        payload["witness"] = {"amount_str": "2000.00"}
        p = self._write_receipt(payload, "v2_downgrade.json")
        sign_receipt_file(p, self.priv)
        tampered = json.loads(p.read_text(encoding="utf-8"))
        del tampered["canon_version"]
        p_tamp = self._write_receipt(tampered, "v2_downgrade_tampered.json")
        env = load_and_verify_signed_receipt(p_tamp, self.pub, target_path=self.lean_file)
        self.assertFalse(env["ok"])
        self.assertEqual(env["code"], "REJECT_SIGNATURE_INVALID")

    def test_23_v1_legacy_float_receipt_backward_compat(self) -> None:
        payload = self._base_receipt()
        payload["witness"] = {"legacy_amount": 2000.0, "legacy_conf": 0.74}
        p = self._write_receipt(payload, "legacy_v1_float.json")
        sign_receipt_file(p, self.priv)
        raw_obj = json.loads(p.read_text(encoding="utf-8"))
        self.assertTrue(canonical_receipt_bytes(raw_obj).startswith(b"proofgate-receipt-v1\n"))
        env = load_and_verify_signed_receipt(p, self.pub, target_path=self.lean_file)
        self.assertTrue(env["ok"], env["message"])
        self.assertEqual(env["code"], "SIGNED_RECEIPT_ENVELOPE_VERIFIED")

if __name__ == "__main__":
    unittest.main()
