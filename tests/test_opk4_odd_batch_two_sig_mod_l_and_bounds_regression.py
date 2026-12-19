# SPDX-License-Identifier: MIT
"""OP-K4 odd-batch two-signature forgery, zero-mod-L weight, enforce_subgroup_r,
and 128-bit bound fail-closed regression tests.
"""

from __future__ import annotations

import unittest

from proofgate import opk4_merkle_hardened as opk4
from proofgate import rfc6962_olean_merkle as rfc


class TestOpk4OddBatchTwoSigModLAndBoundsRegression(unittest.TestCase):
    def setUp(self) -> None:
        self.seed0 = bytes([0x42] * 32)
        self.seed1 = bytes([0x43] * 32)
        self.pub0 = opk4.ed25519_public_key(self.seed0)
        self.msg0 = b"opk4-regression-leaf-0"
        self.msg1 = b"opk4-regression-leaf-1"
        self.sig0 = opk4.ed25519_sign(self.seed0, self.msg0)
        self.sig1 = opk4.ed25519_sign(self.seed0, self.msg1)
        self.valid_pair = [
            (self.pub0, self.msg0, self.sig0),
            (self.pub0, self.msg1, self.sig1),
        ]
        forged_s0 = ((int.from_bytes(self.sig0[32:], "little") + 12345) % opk4.ED25519_L).to_bytes(
            32, "little"
        )
        forged_s1 = ((int.from_bytes(self.sig1[32:], "little") + 67890) % opk4.ED25519_L).to_bytes(
            32, "little"
        )
        self.forged_sig0 = self.sig0[:32] + forged_s0
        self.forged_sig1 = self.sig1[:32] + forged_s1
        self.forged_pair = [
            (self.pub0, self.msg0, self.forged_sig0),
            (self.pub0, self.msg1, self.forged_sig1),
        ]
        self.mixed_pair = [
            (self.pub0, self.msg0, self.forged_sig0),
            (self.pub0, self.msg1, self.sig1),
        ]

    def test_two_sig_s_cancellation_forged_batch_repro_and_hardened_reject(self) -> None:
        s_cancel = opk4.build_s_cancellation_counterexample(
            self.seed0, self.seed1, self.msg0, self.msg1
        )
        self.assertTrue(opk4.vulnerable_legacy_batch_verify(s_cancel))
        hard_res = opk4.verify_subgroup_odd_scalar_batch_hardened(s_cancel)
        self.assertFalse(hard_res.accepted)
        self.assertEqual(hard_res.code, "BATCH_EQUATION_FAILED")
        self.assertFalse(rfc.verify_subgroup_odd_scalar_batch(s_cancel))

    def test_two_sig_t2_r_cancellation_forged_batch_enforce_subgroup_r_boundary(self) -> None:
        t2_pair = opk4.build_paired_t2_r_cancellation_counterexample(
            self.seed0, self.msg0, self.msg1
        )
        relaxed = opk4.verify_subgroup_odd_scalar_batch_hardened(
            t2_pair, enforce_subgroup_r=False
        )
        self.assertTrue(relaxed.accepted)
        strict = opk4.verify_subgroup_odd_scalar_batch_hardened(
            t2_pair, enforce_subgroup_r=True
        )
        self.assertFalse(strict.accepted)
        self.assertEqual(strict.code, "SUBGROUP_R_REJECTED")
        self.assertTrue(rfc.verify_subgroup_odd_scalar_batch(t2_pair, enforce_subgroup_r=False))
        self.assertFalse(rfc.verify_subgroup_odd_scalar_batch(t2_pair, enforce_subgroup_r=True))

    def test_mod_l_zero_custom_weights_reject_two_sig_forged_batch_opk4(self) -> None:
        for batch, weights in [
            (self.forged_pair, [opk4.ED25519_L, opk4.ED25519_L]),
            (self.forged_pair, [3 * opk4.ED25519_L, opk4.ED25519_L]),
            (self.mixed_pair, [opk4.ED25519_L, 1]),
            (self.valid_pair, [opk4.ED25519_L, 1]),
        ]:
            with self.subTest(weights=weights):
                res = opk4.verify_subgroup_odd_scalar_batch_hardened(
                    batch,
                    custom_weights=weights,
                    enforce_subgroup_r=True,
                    enforce_odd_weights=True,
                    enforce_128bit_bound=False,
                )
                self.assertFalse(res.accepted)
                self.assertEqual(res.code, "WEIGHT_MOD_L_ZERO_REJECTED")

    def test_mod_l_zero_custom_weights_reject_two_sig_forged_batch_rfc6962(self) -> None:
        for batch, weights in [
            (self.forged_pair, [opk4.ED25519_L, opk4.ED25519_L]),
            (self.forged_pair, [3 * opk4.ED25519_L, opk4.ED25519_L]),
            (self.mixed_pair, [opk4.ED25519_L, 1]),
            (self.valid_pair, [opk4.ED25519_L, 1]),
        ]:
            with self.subTest(weights=weights):
                ok = rfc.verify_subgroup_odd_scalar_batch(
                    batch,
                    custom_weights=weights,
                    enforce_subgroup_r=True,
                    enforce_odd_weights=True,
                    enforce_128bit_bound=False,
                )
                self.assertFalse(ok)

    def test_128bit_weight_bounds_and_non_mod_l_compat(self) -> None:
        # Strict 128-bit boundaries [1, 2^128 - 1]
        res_min_max = opk4.verify_subgroup_odd_scalar_batch_hardened(
            self.valid_pair,
            custom_weights=[1, (1 << 128) - 1],
            enforce_128bit_bound=True,
        )
        self.assertTrue(res_min_max.accepted)
        for bad_w in [0, -1, 1 << 128, (1 << 128) + 1, opk4.ED25519_L, True, 1.0, "1"]:
            with self.subTest(bad_w=bad_w):
                res_bad = opk4.verify_subgroup_odd_scalar_batch_hardened(
                    self.valid_pair,
                    custom_weights=[bad_w, 3],
                    enforce_128bit_bound=True,
                )
                self.assertFalse(res_bad.accepted)
                self.assertEqual(res_bad.code, "WEIGHT_OUT_OF_128BIT_BOUND")
                self.assertFalse(
                    rfc.verify_subgroup_odd_scalar_batch(
                        self.valid_pair,
                        custom_weights=[bad_w, 3],
                        enforce_128bit_bound=True,
                    )
                )
        # Non-multiple-of-L > 2^128 odd weight remains accepted when enforce_128bit_bound=False
        res_relaxed = opk4.verify_subgroup_odd_scalar_batch_hardened(
            self.valid_pair,
            custom_weights=[(1 << 128) + 1, 3],
            enforce_128bit_bound=False,
        )
        self.assertTrue(res_relaxed.accepted)
        self.assertTrue(
            rfc.verify_subgroup_odd_scalar_batch(
                self.valid_pair,
                custom_weights=[(1 << 128) + 1, 3],
                enforce_128bit_bound=False,
            )
        )

    def test_ed25519_verify_non_bool_enforce_subgroup_r_fails_closed(self) -> None:
        self.assertTrue(opk4.ed25519_verify(self.pub0, self.msg0, self.sig0, enforce_subgroup_r=True))
        self.assertTrue(rfc.ed25519_verify(self.pub0, self.msg0, self.sig0, enforce_subgroup_r=True))
        for bad_flag in [0, 1, None, "true", []]:
            with self.subTest(bad_flag=bad_flag):
                self.assertFalse(
                    opk4.ed25519_verify(self.pub0, self.msg0, self.sig0, enforce_subgroup_r=bad_flag)
                )
                self.assertFalse(
                    rfc.ed25519_verify(self.pub0, self.msg0, self.sig0, enforce_subgroup_r=bad_flag)
                )
        self.assertFalse(opk4.ed25519_verify("not-bytes", self.msg0, self.sig0))
        self.assertFalse(rfc.ed25519_verify("not-bytes", self.msg0, self.sig0))

    def test_validate_128bit_weight_non_bool_require_odd_fails_closed(self) -> None:
        self.assertEqual(opk4.validate_128bit_weight(2, require_odd=False), (True, 2))
        self.assertEqual(opk4.validate_128bit_weight(2, require_odd=True), (False, 0))
        self.assertEqual(rfc.validate_128bit_weight(2, require_odd=False), (True, 2))
        self.assertEqual(rfc.validate_128bit_weight(2, require_odd=True), (False, 0))
        for bad_flag in [0, 1, None, "false", []]:
            with self.subTest(bad_flag=bad_flag):
                self.assertEqual(opk4.validate_128bit_weight(2, require_odd=bad_flag), (False, 0))
                self.assertEqual(rfc.validate_128bit_weight(2, require_odd=bad_flag), (False, 0))


if __name__ == "__main__":
    unittest.main()
