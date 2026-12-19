# SPDX-License-Identifier: MIT
"""OP-K4 odd-batch Merkle two-sig forgery, enforce_subgroup_r, 128-bit bound, and fail-closed type closure tests."""
from __future__ import annotations

import pathlib
import unittest

from proofgate import opk4_merkle_hardened as opk4
from proofgate import rfc6962_olean_merkle as rfc

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
WEBCRYPTO_TS = REPO_ROOT / "proofgate" / "rfc6962_olean_merkle_webcrypto.ts"


class TestOpk4OddBatchSubgroupR128BitClosure(unittest.TestCase):
    def setUp(self) -> None:
        self.seed0 = b"\x11" * 32
        self.seed1 = b"\x22" * 32
        self.pub0 = opk4.ed25519_public_key(self.seed0)
        self.msg0 = b"opk4-leaf-alpha"
        self.msg1 = b"opk4-leaf-beta"
        self.sig0 = opk4.ed25519_sign(self.seed0, self.msg0)
        self.sig1 = opk4.ed25519_sign(self.seed0, self.msg1)
        self.valid_batch = [
            (self.pub0, self.msg0, self.sig0),
            (self.pub0, self.msg1, self.sig1),
        ]
        self.leaves = [self.msg0, self.msg1]
        self.root = opk4.RFC6962MerkleTree(self.leaves).root

    def test_two_sig_s_cancellation_forged_batch_repro_and_rejection(self) -> None:
        forged = opk4.build_s_cancellation_counterexample(
            self.seed0, self.seed1, self.msg0, self.msg1
        )
        self.assertTrue(opk4.vulnerable_legacy_batch_verify(forged))
        res = opk4.verify_subgroup_odd_scalar_batch_hardened(forged)
        self.assertFalse(res.accepted)
        self.assertEqual(res.code, "BATCH_EQUATION_FAILED")
        self.assertFalse(rfc.verify_subgroup_odd_scalar_batch(forged))

    def test_two_sig_paired_t2_r_cancellation_repro_and_enforce_subgroup_r(self) -> None:
        paired = opk4.build_paired_t2_r_cancellation_counterexample(
            self.seed0, self.msg0, self.msg1
        )
        for pub, msg, sig in paired:
            self.assertFalse(opk4.ed25519_verify(pub, msg, sig, enforce_subgroup_r=True))
        vuln_res = opk4.verify_subgroup_odd_scalar_batch_hardened(
            paired, enforce_subgroup_r=False
        )
        self.assertTrue(vuln_res.accepted)
        self.assertTrue(rfc.verify_subgroup_odd_scalar_batch(paired, enforce_subgroup_r=False))

        safe_res = opk4.verify_subgroup_odd_scalar_batch_hardened(
            paired, enforce_subgroup_r=True
        )
        self.assertFalse(safe_res.accepted)
        self.assertEqual(safe_res.code, "SUBGROUP_R_REJECTED")
        self.assertFalse(rfc.verify_subgroup_odd_scalar_batch(paired, enforce_subgroup_r=True))

    def test_128bit_weight_bounds_enforced_strictly(self) -> None:
        ok_res = opk4.verify_subgroup_odd_scalar_batch_hardened(
            self.valid_batch,
            custom_weights=[1, (1 << 128) - 1],
            enforce_128bit_bound=True,
        )
        self.assertTrue(ok_res.accepted)
        self.assertTrue(
            rfc.verify_subgroup_odd_scalar_batch(
                self.valid_batch,
                custom_weights=[1, (1 << 128) - 1],
                enforce_128bit_bound=True,
            )
        )
        for bad_weights in (
            [0, 3],
            [2, 3],
            [1, 1 << 128],
            [1, (1 << 128) + 1],
            [1, opk4.ED25519_L],
            [True, 3],
        ):
            with self.subTest(bad_weights=bad_weights):
                res = opk4.verify_subgroup_odd_scalar_batch_hardened(
                    self.valid_batch,
                    custom_weights=bad_weights,
                    enforce_128bit_bound=True,
                )
                self.assertFalse(res.accepted)
                self.assertFalse(
                    rfc.verify_subgroup_odd_scalar_batch(
                        self.valid_batch,
                        custom_weights=bad_weights,
                        enforce_128bit_bound=True,
                    )
                )

    def test_custom_weights_type_confusion_fail_closed(self) -> None:
        for bad_cw in (b"\x01\x03", bytearray(b"\x01\x03"), {0: 1, 1: 3}, {1, 3}, "13"):
            with self.subTest(bad_cw_type=type(bad_cw).__name__):
                res = opk4.verify_subgroup_odd_scalar_batch_hardened(
                    self.valid_batch, custom_weights=bad_cw
                )
                self.assertFalse(res.accepted)
                self.assertEqual(res.code, "INVALID_CUSTOM_WEIGHTS_TYPE")
                self.assertFalse(
                    rfc.verify_subgroup_odd_scalar_batch(
                        self.valid_batch, custom_weights=bad_cw
                    )
                )

    def test_batch_nonce_and_items_non_sequence_fail_closed(self) -> None:
        res_nonce = opk4.verify_subgroup_odd_scalar_batch_hardened(
            self.valid_batch, batch_nonce="not-bytes"
        )
        self.assertFalse(res_nonce.accepted)
        self.assertEqual(res_nonce.code, "INVALID_BATCH_NONCE_TYPE")

        for bad_items in (None, 42, "ab", {0: self.valid_batch[0], 1: self.valid_batch[1]}):
            with self.subTest(bad_items_type=type(bad_items).__name__):
                res = opk4.verify_subgroup_odd_scalar_batch_hardened(bad_items)
                self.assertFalse(res.accepted)
                self.assertEqual(res.code, "INVALID_ITEMS_TYPE")
                self.assertFalse(rfc.verify_subgroup_odd_scalar_batch(bad_items))

    def test_merkle_batch_and_signed_batch_non_sequence_fail_closed(self) -> None:
        res_root = opk4.verify_merkle_batch_strict(self.leaves, None)
        self.assertFalse(res_root.accepted)
        self.assertEqual(res_root.code, "INVALID_EXPECTED_ROOT_TYPE")

        res_root_str = opk4.verify_merkle_batch_strict(self.leaves, "a" * 32)
        self.assertFalse(res_root_str.accepted)
        self.assertEqual(res_root_str.code, "INVALID_EXPECTED_ROOT_TYPE")

        res_leaves = opk4.verify_merkle_batch_strict(b"ab", self.root)
        self.assertFalse(res_leaves.accepted)
        self.assertEqual(res_leaves.code, "INVALID_LEAVES_TYPE")

        ok, code, _m, _b = opk4.verify_merkle_signed_batch(self.leaves, self.root, None)
        self.assertFalse(ok)
        self.assertEqual(code, "INVALID_SIGNED_ITEMS_TYPE")

    def test_sth_verify_and_batch_malformed_inputs_fail_closed(self) -> None:
        bad_sth = rfc.SignedTreeHead(
            epoch_label="t0",
            tree_size=2,
            tx_time_ms=1,
            valid_time_ms=1,
            root_hash_hex="00" * 32,
            public_key_hex="zz",
            signature_hex="00" * 64,
        )
        self.assertFalse(bad_sth.verify_signature())
        self.assertFalse(rfc.verify_sth_batch(None))
        self.assertFalse(rfc.verify_sth_batch([bad_sth]))
        self.assertFalse(rfc.verify_sth_batch(["not-an-sth"]))

    def test_webcrypto_ts_enforces_prime_subgroup_r(self) -> None:
        src = WEBCRYPTO_TS.read_text(encoding="utf-8")
        self.assertIn("export function verifyPrimeSubgroupR(", src)
        self.assertIn("if (!verifyPrimeSubgroupR(sigBytes.subarray(0, 32))) return false;", src)


if __name__ == "__main__":
    unittest.main()
