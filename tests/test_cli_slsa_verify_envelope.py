# SPDX-License-Identifier: MIT
import base64
import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest


def _run_cli(args, env_extra=None):
    env = os.environ.copy()
    env.pop("PROOFGATE_HMAC_KEY", None)
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sys.executable, "-m", "proofgate", *args],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


class TestCliSlsaVerifyEnvelope(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self._tmp.name)
        self.art = self.root / "art.lean"
        self.art.write_text("theorem t : 1 + 1 = 2 := rfl\n", encoding="utf-8")
        self.att = self.root / "att.json"
        self.raw_dsse = self.root / "dsse.json"
        res = _run_cli(
            ["slsa-attest", str(self.art), "--hmac-key-env", "PG_TEST_KEY", "--verify"],
            env_extra={"PG_TEST_KEY": "secret-key-alpha"},
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.att_data = json.loads(res.stdout)
        self.att.write_text(json.dumps(self.att_data), encoding="utf-8")
        self.raw_dsse.write_text(json.dumps(self.att_data["dsse"]), encoding="utf-8")

    def tearDown(self):
        self._tmp.cleanup()

    def test_valid_attestation_and_raw_dsse_accept(self):
        for env_path in (self.att, self.raw_dsse):
            r = _run_cli(
                ["slsa-attest", str(self.art), "--verify-envelope", str(env_path), "--hmac-key-env", "PG_TEST_KEY"],
                env_extra={"PG_TEST_KEY": "secret-key-alpha"},
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertNotIn("Traceback", r.stderr)
            payload = json.loads(r.stdout)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["verification"]["verdict"], "ACCEPT")

    def test_wrong_key_rejects_cleanly(self):
        r = _run_cli(
            ["slsa-attest", str(self.art), "--verify-envelope", str(self.att), "--hmac-key-env", "PG_TEST_KEY"],
            env_extra={"PG_TEST_KEY": "wrong-key-omega"},
        )
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("Traceback", r.stderr)
        payload = json.loads(r.stdout)
        self.assertEqual(payload["verdict"], "REJECT")
        self.assertIn("REJECT_SLSA_DSSE_SIGNATURE", payload["verification"]["violations"])

    def test_modified_artifact_after_signing_rejects_cleanly(self):
        self.art.write_text("theorem t : 1 + 1 = 2 := by sorry\n", encoding="utf-8")
        r = _run_cli(
            ["slsa-attest", str(self.art), "--verify-envelope", str(self.att), "--hmac-key-env", "PG_TEST_KEY"],
            env_extra={"PG_TEST_KEY": "secret-key-alpha"},
        )
        self.assertEqual(r.returncode, 1)
        self.assertNotIn("Traceback", r.stderr)
        payload = json.loads(r.stdout)
        self.assertEqual(payload["verdict"], "REJECT")
        self.assertIn("REJECT_SLSA_SUBJECT_DIGEST_MISMATCH", payload["verification"]["violations"])

    def test_tampered_dsse_payload_and_signature_reject_cleanly(self):
        # Tampered payload
        bad_pay = copy.deepcopy(self.att_data)
        decoded = json.loads(base64.b64decode(bad_pay["dsse"]["payload"]))
        decoded["subject"][0]["digest"]["sha256"] = "0" * 64
        bad_pay["dsse"]["payload"] = base64.b64encode(json.dumps(decoded).encode()).decode()
        p1 = self.root / "bad_pay.json"
        p1.write_text(json.dumps(bad_pay), encoding="utf-8")

        # Tampered signature
        bad_sig = copy.deepcopy(self.att_data)
        sig_b = bytearray(base64.b64decode(bad_sig["dsse"]["signatures"][0]["sig"]))
        sig_b[0] ^= 0xFF
        bad_sig["dsse"]["signatures"][0]["sig"] = base64.b64encode(bytes(sig_b)).decode()
        p2 = self.root / "bad_sig.json"
        p2.write_text(json.dumps(bad_sig), encoding="utf-8")

        # Corrupt base64
        bad_b64 = copy.deepcopy(self.att_data)
        bad_b64["dsse"]["payload"] = "!!!not-b64!!!"
        p3 = self.root / "bad_b64.json"
        p3.write_text(json.dumps(bad_b64), encoding="utf-8")

        for p in (p1, p2, p3):
            r = _run_cli(
                ["slsa-attest", str(self.art), "--verify-envelope", str(p), "--hmac-key-env", "PG_TEST_KEY"],
                env_extra={"PG_TEST_KEY": "secret-key-alpha"},
            )
            self.assertEqual(r.returncode, 1, p.name)
            self.assertNotIn("Traceback", r.stderr)
            payload = json.loads(r.stdout)
            self.assertEqual(payload["verdict"], "REJECT", p.name)

    def test_corrupted_json_null_dsse_and_missing_envelope_reject_cleanly(self):
        p_json = self.root / "broken.json"
        p_json.write_text("{not-json", encoding="utf-8")
        p_null = self.root / "null_dsse.json"
        p_null.write_text(json.dumps({"statement": {}, "dsse": None}), encoding="utf-8")
        p_missing = self.root / "does_not_exist.json"

        for p in (p_json, p_null, p_missing):
            r = _run_cli(
                ["slsa-attest", str(self.art), "--verify-envelope", str(p), "--hmac-key-env", "PG_TEST_KEY"],
                env_extra={"PG_TEST_KEY": "secret-key-alpha"},
            )
            self.assertEqual(r.returncode, 1, p.name)
            self.assertNotIn("Traceback", r.stderr)
            payload = json.loads(r.stdout)
            self.assertEqual(payload["verdict"], "REJECT", p.name)

    def test_ephemeral_or_missing_key_rejected_for_verify_envelope(self):
        for extra_flags in (["--ephemeral-key"], []):
            r = _run_cli(
                ["slsa-attest", str(self.art), "--verify-envelope", str(self.att), *extra_flags],
            )
            self.assertEqual(r.returncode, 1)
            self.assertNotIn("Traceback", r.stderr)
            payload = json.loads(r.stdout)
            self.assertEqual(payload["verdict"], "REJECT")


if __name__ == "__main__":
    unittest.main()
