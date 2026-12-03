#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Coset / prime-subgroup [L]A == O and odd-scalar batch tests for rfc6962_olean_merkle.py."""
import unittest

from proofgate import rfc6962_olean_merkle as m


class TestCosetSubgroupAndOddBatch(unittest.TestCase):
    def test_zero_and_identity_pubkeys_rejected(self) -> None:
        zero_key = bytes(32)
        id_key = bytes([1]) + bytes(31)
        self.assertTrue(m.is_zero_or_identity_pubkey(zero_key))
        self.assertTrue(m.is_zero_or_identity_pubkey(id_key))
        self.assertFalse(m.verify_prime_subgroup_key(zero_key))
        self.assertFalse(m.verify_prime_subgroup_key(id_key))

    def test_valid_key_passes_prime_subgroup_and_strict_verify(self) -> None:
        seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        pub = m.ed25519_public_key(seed)
        msg = b"EYLEM-61419 coset parity"
        sig = m.ed25519_sign(seed, msg)
        self.assertFalse(m.is_zero_or_identity_pubkey(pub))
        self.assertTrue(m.verify_prime_subgroup_key(pub))
        self.assertTrue(m.ed25519_verify_strict(pub, msg, sig))

    def test_torsion_coset_key_rejected(self) -> None:
        # Order-2 point (0, -1 mod p) -> y = p - 1
        p_minus_1 = (m._P - 1).to_bytes(32, "little")
        self.assertFalse(m.verify_prime_subgroup_key(p_minus_1))
        # Order-8 torsion point injected into a valid key: A' = A + T_2
        seed = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
        pub_pt = m._decode_point_strict(m.ed25519_public_key(seed))
        t2_pt = m._decode_point_strict(p_minus_1)
        self.assertIsNotNone(pub_pt)
        self.assertIsNotNone(t2_pt)
        coset_key = m._encode_point(m._point_add(pub_pt, t2_pt))
        self.assertFalse(m.verify_prime_subgroup_key(coset_key))

    def test_odd_scalar_batch_and_even_weight_forcing(self) -> None:
        items = []
        for i in range(4):
            seed = bytes([(i + 1) * 17]) * 32
            pub = m.ed25519_public_key(seed)
            msg = f"batch-msg-{i}".encode("utf-8")
            sig = m.ed25519_sign(seed, msg)
            items.append({"pub32": pub, "msg": msg, "sig64": sig})
        self.assertTrue(m.verify_subgroup_odd_scalar_batch(items))
        self.assertTrue(m.verify_subgroup_odd_scalar_batch(items, custom_weights=[2, 4, 6, 8], enforce_odd_weights=True))
        # Flip one byte in message -> batch fails
        bad_items = [dict(x) for x in items]
        bad_items[2]["msg"] = b"tampered"
        self.assertFalse(m.verify_subgroup_odd_scalar_batch(bad_items))

    def test_zero_chr36(self) -> None:
        with open(m.__file__, "rb") as fh:
            self.assertEqual(fh.read().count(36), 0)


if __name__ == "__main__":
    unittest.main()
