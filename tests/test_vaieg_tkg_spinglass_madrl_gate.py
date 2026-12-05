# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate VAIEG TKG Spin-Glass MADRL gate and Lean 4.36.0 soundness file (FLEX-202612022000-104290)."""
from __future__ import annotations

import hashlib
import pathlib
import unittest

from proofgate import vaieg_tkg_spinglass_madrl_gate as vaieg

ROOT = pathlib.Path(__file__).resolve().parent.parent


class TestProofGateVaiegTkgSpinGlassMadrlGate(unittest.TestCase):
    def test_01_lean_soundness_file_present_zero_sorry_zero_chr36(self) -> None:
        lean_path = ROOT / "formal" / "ProofGateVaiegTkgSpinGlassMadrlSoundness.lean"
        self.assertTrue(lean_path.exists())
        raw = lean_path.read_bytes()
        self.assertNotIn(36, raw)
        txt = raw.decode("utf-8")
        self.assertNotIn("sorry", txt.split())
        self.assertEqual(
            hashlib.sha256(raw).hexdigest(),
            "7d88e6be28c6db67912b1e139944193c5d6342d0375fb9b80c7d93df143923e4",
        )

    def test_02_module_zero_chr36_and_ed25519_torsion8_rejection(self) -> None:
        mod_path = ROOT / "proofgate" / "vaieg_tkg_spinglass_madrl_gate.py"
        raw = mod_path.read_bytes()
        self.assertNotIn(36, raw)
        self.assertEqual(
            hashlib.sha256(raw).hexdigest(),
            "49935d79b6d8b2fa15a7c8e8068c87dacdc0fcf5ed77b82294a4e217a33129f3",
        )
        self.assertEqual(len(vaieg.ED25519_TORSION8_HEX), 8)
        for hex_pt in vaieg.ED25519_TORSION8_HEX:
            self.assertFalse(vaieg.verify_prime_subgroup_key(bytes.fromhex(hex_pt)))

    def test_03_ed25519_sign_verify_roundtrip_and_tamper_reject(self) -> None:
        seed = bytes([7] * 32)
        pk = vaieg.ed25519_public_key(seed)
        self.assertTrue(vaieg.verify_prime_subgroup_key(pk))
        msg = b"proofgate-vaieg-tkg-spinglass-v1"
        sig = vaieg.ed25519_sign_pure(seed, msg)
        self.assertTrue(vaieg.ed25519_verify_pure(pk, msg, sig))
        self.assertFalse(vaieg.ed25519_verify_pure(pk, msg + b"!", sig))

    def test_04_rfc6962_leaf_hash_domain_separation(self) -> None:
        payload = vaieg.canonical_jcs_bytes({"agent": "ultra-2", "round": 1})
        leaf = vaieg.rfc6962_leaf_hash(payload)
        self.assertEqual(leaf, hashlib.sha256(bytes([0]) + payload).hexdigest())


if __name__ == "__main__":
    unittest.main()
