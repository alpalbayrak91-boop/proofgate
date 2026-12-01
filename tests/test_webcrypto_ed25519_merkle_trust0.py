# SPDX-License-Identifier: MIT
"""Unit tests for webcrypto_ed25519_merkle_trust0.mjs (Node.js WebCrypto Ed25519 + Merkle + Trust=0)."""

import json
import os
import subprocess
import unittest


REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CANDIDATES = [
    os.path.join(REPO_ROOT, "webcrypto_ed25519_merkle_trust0.mjs"),
    os.path.join(REPO_ROOT, "proofgate", "webcrypto_ed25519_merkle_trust0.mjs"),
]
SCRIPT_PATH = next((p for p in CANDIDATES if os.path.exists(p)), CANDIDATES[0])


class TestWebCryptoEd25519MerkleTrust0(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        proc = subprocess.run(
            ["node", "--no-warnings", SCRIPT_PATH, "--iterations=1000"],
            capture_output=True,
            text=True,
            check=True,
            timeout=60,
        )
        cls.result = json.loads(proc.stdout)

    def test_ed25519_key_and_signature_lengths(self):
        self.assertEqual(len(self.result["ed25519_public_key_hex"]), 64)
        self.assertEqual(len(self.result["ed25519_jwk_thumbprint_sha256"]), 64)
        self.assertEqual(len(self.result["merkle_root_sha256_hex"]), 64)
        self.assertEqual(len(self.result["merkle_root_ed25519_sig_hex"]), 128)

    def test_merkle_tree_structure(self):
        self.assertEqual(self.result["leaf_count"], 16)
        self.assertEqual(self.result["merkle_depth"], 4)
        self.assertNotEqual(
            self.result["sample_leaf0_raw_sha256"],
            self.result["sample_leaf0_rfc6962_sha256"],
        )

    def test_1000_valid_iterations_integrity_and_latency(self):
        valid = self.result["benchmark_valid"]
        self.assertEqual(valid["iterations"], 1000)
        self.assertEqual(valid["passed"], 1000)
        self.assertEqual(valid["false_reject_rate"], 0.0)
        self.assertGreater(valid["full_cycle"]["meanMs"], 0.0)
        self.assertLessEqual(valid["full_cycle"]["p50Ms"], valid["full_cycle"]["p99Ms"])

    def test_4000_adversarial_vectors_rejected(self):
        adv = self.result["benchmark_adversarial"]
        self.assertEqual(adv["iterations_per_vector"], 1000)
        self.assertEqual(adv["tampered_metadata_rejected"], 1000)
        self.assertEqual(adv["tampered_merkle_path_rejected"], 1000)
        self.assertEqual(adv["forged_ed25519_sig_rejected"], 1000)
        self.assertEqual(adv["wrong_pubkey_rejected"], 1000)
        self.assertEqual(adv["false_accept_rate"], 0.0)


if __name__ == "__main__":
    unittest.main()
