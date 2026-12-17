# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""
OP-K4 Odd-Batch Merkle & Ed25519 Subgroup-R Hardened Verifier Test Suite.

Properties:
  - Zero ast.Assert statements (unittest.TestCase assertions only).
  - Zero chr(36) characters anywhere in source.
  - Fully compatible with: python3 -O -W error::DeprecationWarning
"""

from __future__ import annotations

import ast
import hashlib
import pathlib
import unittest

from proofgate.opk4_merkle_hardened import (
    BASE_POINT,
    ED25519_L,
    ED25519_TORSION8_HEX,
    EMPTY_TREE_HASH,
    LEAF_PREFIX,
    NODE_PREFIX,
    RFC6962MerkleTree,
    WEIGHT_MAX_EXCLUSIVE,
    WEIGHT_MAX_INCLUSIVE,
    WEIGHT_MIN,
    _decode_point_strict,
    _encode_point,
    _point_add,
    _scalar_mult,
    build_paired_t2_r_cancellation_counterexample,
    build_s_cancellation_counterexample,
    compute_full_batch_transcript_v73,
    derive_hardened_weight_128,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
    hash_children,
    hash_leaf,
    pippenger_msm_128,
    validate_128bit_weight,
    verify_inclusion_proof,
    verify_merkle_batch_strict,
    verify_merkle_signed_batch,
    verify_prime_subgroup_key,
    verify_prime_subgroup_r,
    verify_subgroup_odd_scalar_batch_hardened,
    vulnerable_legacy_batch_verify,
    vulnerable_naive_merkle_root,
)


def _det_seed(tag: bytes) -> bytes:
    return hashlib.sha256(b"OPK4-TEST-SEED:" + tag).digest()


class TestStaticHygiene(unittest.TestCase):
    """Verify zero ast.Assert and zero chr(36) in both implementation and tests."""

    def test_zero_ast_assert_and_zero_chr36(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        for rel in (
            "proofgate/opk4_merkle_hardened.py",
            "proofgate/rfc6962_olean_merkle.py",
            "tests/test_opk4_merkle_hardened.py",
        ):
            path = repo_root / rel
            source = path.read_text(encoding="utf-8")
            self.assertEqual(
                source.count(chr(36)),
                0,
                f"Forbidden chr(36) found in {rel}",
            )
            tree = ast.parse(source, filename=rel)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                len(assert_nodes),
                0,
                f"Forbidden ast.Assert found in {rel}: {len(assert_nodes)}",
            )


class TestCounterexampleSCancellation(unittest.TestCase):
    """Counterexample #1: Legacy two-signature rogue-batch s-cancellation forgery."""

    def test_legacy_accepts_forged_pair_and_hardened_rejects(self) -> None:
        seed0 = _det_seed(b"s-cancel-0")
        seed1 = _det_seed(b"s-cancel-1")
        msg0 = b"opk4-tx-alpha-001"
        msg1 = b"opk4-tx-beta-002"

        forged_items = build_s_cancellation_counterexample(seed0, seed1, msg0, msg1)
        self.assertEqual(len(forged_items), 2)

        # Both forged signatures MUST fail individual Ed25519 verification
        for pk, msg, sig in forged_items:
            self.assertFalse(ed25519_verify(pk, msg, sig, enforce_subgroup_r=False))
            self.assertFalse(ed25519_verify(pk, msg, sig, enforce_subgroup_r=True))

        # Legacy verifier (z_i unbound to s_i) accepts the forged batch (100% bypass)
        self.assertTrue(vulnerable_legacy_batch_verify(forged_items))

        # Hardened verifier binds full transcript (pk, msg, R, s) -> rejects forgery
        res = verify_subgroup_odd_scalar_batch_hardened(forged_items)
        self.assertFalse(res.accepted)
        self.assertEqual(res.code, "BATCH_EQUATION_FAILED")


class TestCounterexamplePairedT2RCancellation(unittest.TestCase):
    """Counterexample #2: Paired T_2 torsion R-cancellation under odd weights."""

    def test_odd_weights_without_subgroup_r_bypassed_and_hardened_rejects(self) -> None:
        seed = _det_seed(b"paired-t2-signer")
        msg0 = b"opk4-torsion-msg-0"
        msg1 = b"opk4-torsion-msg-1"

        poisoned_items = build_paired_t2_r_cancellation_counterexample(seed, msg0, msg1)
        self.assertEqual(len(poisoned_items), 2)

        # Both poisoned signatures fail individual verification
        for pk, msg, sig in poisoned_items:
            self.assertFalse(ed25519_verify(pk, msg, sig, enforce_subgroup_r=False))
            self.assertFalse(ed25519_verify(pk, msg, sig, enforce_subgroup_r=True))
            self.assertFalse(verify_prime_subgroup_r(sig[:32]))

        # Without enforce_subgroup_r, odd weights z0, z1 cancel T_2 since z0+z1 is even!
        res_vuln = verify_subgroup_odd_scalar_batch_hardened(
            poisoned_items,
            enforce_subgroup_r=False,
        )
        self.assertTrue(res_vuln.accepted)

        # With default enforce_subgroup_r=True, [L]R_i == O fails immediately
        res_hard = verify_subgroup_odd_scalar_batch_hardened(poisoned_items)
        self.assertFalse(res_hard.accepted)
        self.assertEqual(res_hard.code, "SUBGROUP_R_REJECTED")
        self.assertTrue(res_hard.enforced_subgroup_r)

    def test_single_t2_poisoned_item_rejected_even_without_subgroup_r(self) -> None:
        seed = _det_seed(b"single-t2-signer")
        poisoned_pair = build_paired_t2_r_cancellation_counterexample(
            seed, b"single-0", b"single-1"
        )
        honest_seed = _det_seed(b"honest-partner")
        honest_pk = ed25519_public_key(honest_seed)
        honest_msg = b"honest-partner-msg"
        honest_sig = ed25519_sign(honest_seed, honest_msg)

        mixed = [poisoned_pair[0], (honest_pk, honest_msg, honest_sig)]
        # Odd weight catches single T_2 even when enforce_subgroup_r=False
        res_no_r = verify_subgroup_odd_scalar_batch_hardened(
            mixed, enforce_subgroup_r=False
        )
        self.assertFalse(res_no_r.accepted)
        # Default enforce_subgroup_r=True catches it earlier at subgroup check
        res_hard = verify_subgroup_odd_scalar_batch_hardened(mixed)
        self.assertFalse(res_hard.accepted)
        self.assertEqual(res_hard.code, "SUBGROUP_R_REJECTED")


class TestCounterexampleCVE20122459AndRFC6962(unittest.TestCase):
    """Counterexample #3: Odd-batch leaf duplication & domain separation."""

    def test_naive_merkle_collides_on_odd_leaf_duplication(self) -> None:
        leaves_odd = [b"leaf-0", b"leaf-1", b"leaf-2"]
        leaves_dup = [b"leaf-0", b"leaf-1", b"leaf-2", b"leaf-2"]

        # Vulnerable naive Bitcoin-style Merkle collides!
        self.assertEqual(
            vulnerable_naive_merkle_root(leaves_odd),
            vulnerable_naive_merkle_root(leaves_dup),
        )

        # RFC 6962 dyadic tree produces distinct roots
        tree_odd = RFC6962MerkleTree(leaves_odd)
        tree_dup = RFC6962MerkleTree(leaves_dup)
        self.assertNotEqual(tree_odd.root, tree_dup.root)

        # Strict odd-batch gate rejects odd batch AND duplicate leaves
        res_odd = verify_merkle_batch_strict(leaves_odd, tree_odd.root)
        self.assertFalse(res_odd.accepted)
        self.assertEqual(res_odd.code, "ODD_BATCH_REJECTED")

        res_dup = verify_merkle_batch_strict(leaves_dup, tree_dup.root)
        self.assertFalse(res_dup.accepted)
        self.assertEqual(res_dup.code, "DUPLICATE_LEAF_REJECTED")

    def test_domain_separation_blocks_second_preimage_64byte_leaf(self) -> None:
        self.assertEqual(LEAF_PREFIX, b"\x00")
        self.assertEqual(NODE_PREFIX, b"\x01")
        h0 = hash_leaf(b"alpha")
        h1 = hash_leaf(b"beta")
        internal = hash_children(h0, h1)
        forged_leaf = hash_leaf(h0 + h1)
        self.assertNotEqual(internal, forged_leaf)

        # Single-leaf tree with payload (h0 || h1) != 2-leaf tree [alpha, beta]
        t2 = RFC6962MerkleTree([b"alpha", b"beta"])
        t1_forged = RFC6962MerkleTree([h0 + h1])
        self.assertNotEqual(t2.root, t1_forged.root)

    def test_empty_tree_and_inclusion_proofs_1_to_16(self) -> None:
        self.assertEqual(RFC6962MerkleTree([]).root, EMPTY_TREE_HASH)
        for n in range(1, 17):
            leaves = [f"item-{n}-{i}".encode("utf-8") for i in range(n)]
            tree = RFC6962MerkleTree(leaves)
            root = tree.root
            for idx, leaf in enumerate(leaves):
                proof = tree.inclusion_proof(idx)
                self.assertTrue(
                    verify_inclusion_proof(leaf, idx, n, proof, root)
                )
                self.assertFalse(
                    verify_inclusion_proof(leaf + b"!", idx, n, proof, root)
                )

    def test_even_unique_batches_accepted_and_root_mismatch_rejected(self) -> None:
        leaves = [f"rec-{i}".encode("utf-8") for i in range(4)]
        root = RFC6962MerkleTree(leaves).root
        ok = verify_merkle_batch_strict(leaves, root)
        self.assertTrue(ok.accepted)
        self.assertEqual(ok.code, "MERKLE_BATCH_VERIFIED")

        bad_root = bytes([root[0] ^ 0x01]) + root[1:]
        fail = verify_merkle_batch_strict(leaves, bad_root)
        self.assertFalse(fail.accepted)
        self.assertEqual(fail.code, "MERKLE_ROOT_MISMATCH")


class TestCounterexample128BitBound(unittest.TestCase):
    """Counterexample #4: 128-bit weight boundary and Pippenger truncation guard."""

    def test_validate_128bit_weight_boundaries(self) -> None:
        self.assertEqual(WEIGHT_MIN, 1)
        self.assertEqual(WEIGHT_MAX_EXCLUSIVE, 1 << 128)
        self.assertEqual(WEIGHT_MAX_INCLUSIVE, (1 << 128) - 1)

        # Valid boundaries return (True, value)
        self.assertEqual(validate_128bit_weight(1, require_odd=True), (True, 1))
        self.assertEqual(
            validate_128bit_weight(WEIGHT_MAX_INCLUSIVE, require_odd=True),
            (True, WEIGHT_MAX_INCLUSIVE),
        )
        self.assertEqual(validate_128bit_weight(2, require_odd=False), (True, 2))

        # Invalid: zero, negative, >= 2^128, even when odd required, bool
        for bad in (
            0,
            -1,
            -(1 << 128),
            WEIGHT_MAX_EXCLUSIVE,
            WEIGHT_MAX_EXCLUSIVE + 1,
            True,
            False,
        ):
            ok, _reason = validate_128bit_weight(bad, require_odd=False)
            self.assertFalse(ok, f"Expected rejection for weight={bad!r}")
        ok_even, _reason_even = validate_128bit_weight(2, require_odd=True)
        self.assertFalse(ok_even)

    def test_pippenger_msm_128_rejects_truncating_scalars(self) -> None:
        for bad_scalar in (-1, 0, WEIGHT_MAX_EXCLUSIVE, WEIGHT_MAX_EXCLUSIVE + 7):
            with self.assertRaises(ValueError):
                pippenger_msm_128([BASE_POINT], [bad_scalar])

        # Exact match against naive scalar_mult on boundary scalar (2^128 - 1)
        expected = _scalar_mult(WEIGHT_MAX_INCLUSIVE, BASE_POINT)
        actual = pippenger_msm_128([BASE_POINT], [WEIGHT_MAX_INCLUSIVE])
        self.assertEqual(_encode_point(actual), _encode_point(expected))

    def test_batch_verifier_rejects_out_of_bound_custom_weights(self) -> None:
        items = []
        for i in range(2):
            seed = _det_seed(f"w-bound-{i}".encode("utf-8"))
            pk = ed25519_public_key(seed)
            msg = f"weight-msg-{i}".encode("utf-8")
            sig = ed25519_sign(seed, msg)
            items.append((pk, msg, sig))

        # Valid boundary weights: 1 and (2^128 - 1)
        res_ok = verify_subgroup_odd_scalar_batch_hardened(
            items, custom_weights=[1, WEIGHT_MAX_INCLUSIVE]
        )
        self.assertTrue(res_ok.accepted)
        self.assertTrue(res_ok.enforced_128bit_bound)

        # Out-of-bound weights must be rejected
        for bad_weights in (
            [0, 1],
            [-1, 3],
            [WEIGHT_MAX_EXCLUSIVE, 1],
            [WEIGHT_MAX_EXCLUSIVE + 1, 3],
            [2, 3],
        ):
            res_bad = verify_subgroup_odd_scalar_batch_hardened(
                items, custom_weights=bad_weights
            )
            self.assertFalse(res_bad.accepted)
            self.assertEqual(res_bad.code, "WEIGHT_OUT_OF_128BIT_BOUND")

        # Mismatched count must be rejected
        res_len = verify_subgroup_odd_scalar_batch_hardened(
            items, custom_weights=[1]
        )
        self.assertFalse(res_len.accepted)
        self.assertEqual(res_len.code, "WEIGHT_COUNT_MISMATCH")


class TestSubgroupCosetAndUnifiedGate(unittest.TestCase):
    """Property tests for E[8] torsion keys, transcript binding, and unified gate."""

    def test_all_torsion_points_and_coset_keys_rejected(self) -> None:
        seed = _det_seed(b"coset-base-key")
        pk_honest = ed25519_public_key(seed)
        self.assertTrue(verify_prime_subgroup_key(pk_honest))
        a0_pt = _decode_point_strict(pk_honest)
        self.assertIsNotNone(a0_pt)

        # Pure torsion points E[8] are all rejected as public keys
        for hx in ED25519_TORSION8_HEX:
            self.assertFalse(verify_prime_subgroup_key(bytes.fromhex(hx)))

        # Non-trivial cosets A0 + T_k (k=1..7) are all rejected
        msg = b"coset-attack-message"
        sig = ed25519_sign(seed, msg)
        for k in range(1, 8):
            tk = _decode_point_strict(bytes.fromhex(ED25519_TORSION8_HEX[k]))
            self.assertIsNotNone(tk)
            coset_pk = _encode_point(_point_add(a0_pt, tk))
            self.assertFalse(verify_prime_subgroup_key(coset_pk))
            res = verify_subgroup_odd_scalar_batch_hardened([(coset_pk, msg, sig)])
            self.assertFalse(res.accepted)
            self.assertEqual(res.code, "SUBGROUP_KEY_REJECTED")

    def test_transcript_sensitivity_and_derived_weights_in_128bit_odd_range(self) -> None:
        items = []
        for i in range(4):
            seed = _det_seed(f"tx-sens-{i}".encode("utf-8"))
            pk = ed25519_public_key(seed)
            msg = f"payload-{i}".encode("utf-8")
            sig = ed25519_sign(seed, msg)
            items.append((pk, msg, sig))

        d_base = compute_full_batch_transcript_v73(items)
        d_nonce = compute_full_batch_transcript_v73(items, batch_nonce=b"epoch-42")
        self.assertNotEqual(d_base, d_nonce)

        # Mutating s_0 changes transcript digest
        pk0, msg0, sig0 = items[0]
        s0_int = int.from_bytes(sig0[32:], "little")
        sig0_mut = sig0[:32] + ((s0_int + 1) % ED25519_L).to_bytes(32, "little")
        d_mut_s = compute_full_batch_transcript_v73([(pk0, msg0, sig0_mut)] + items[1:])
        self.assertNotEqual(d_base, d_mut_s)

        # All derived weights satisfy 1 <= z_i < 2^128 and z_i % 2 == 1
        for idx in range(16):
            w = derive_hardened_weight_128(d_base, idx, enforce_odd_weights=True)
            self.assertGreaterEqual(w, WEIGHT_MIN)
            self.assertLess(w, WEIGHT_MAX_EXCLUSIVE)
            self.assertEqual(w & 1, 1)

    def test_unified_merkle_signed_batch_gate(self) -> None:
        leaves = [f"audit-record-{i}".encode("utf-8") for i in range(4)]
        root = RFC6962MerkleTree(leaves).root
        signed_items = []
        for i, leaf in enumerate(leaves):
            seed = _det_seed(f"unified-{i}".encode("utf-8"))
            pk = ed25519_public_key(seed)
            sig = ed25519_sign(seed, leaf)
            signed_items.append((pk, leaf, sig))

        ok_all, code_all, m_res, b_res = verify_merkle_signed_batch(
            leaves, root, signed_items
        )
        self.assertTrue(ok_all)
        self.assertEqual(code_all, "OPK4_MERKLE_SIGNED_BATCH_VERIFIED")
        self.assertTrue(m_res.accepted)
        self.assertIsNotNone(b_res)
        self.assertTrue(b_res.accepted)
        self.assertEqual(b_res.checked_items, 4)

        # Odd Merkle batch is rejected BEFORE signature batch runs
        odd_leaves = leaves[:3]
        odd_root = RFC6962MerkleTree(odd_leaves).root
        ok_odd, code_odd, m_odd, b_odd = verify_merkle_signed_batch(
            odd_leaves, odd_root, signed_items[:3]
        )
        self.assertFalse(ok_odd)
        self.assertEqual(code_odd, "ODD_BATCH_REJECTED")
        self.assertFalse(m_odd.accepted)
        self.assertIsNone(b_odd)

        # Valid even Merkle batch + paired T_2 forged signatures -> Merkle OK, Batch REJECTED
        t2_items = build_paired_t2_r_cancellation_counterexample(
            _det_seed(b"unified-t2"), leaves[0], leaves[1]
        )
        leaves2 = leaves[:2]
        root2 = RFC6962MerkleTree(leaves2).root
        ok_t2, code_t2, m_res2, b_res2 = verify_merkle_signed_batch(
            leaves2, root2, t2_items
        )
        self.assertFalse(ok_t2)
        self.assertEqual(code_t2, "SUBGROUP_R_REJECTED")
        self.assertTrue(m_res2.accepted)
        self.assertIsNotNone(b_res2)
        self.assertFalse(b_res2.accepted)
        self.assertEqual(b_res2.code, "SUBGROUP_R_REJECTED")




class TestLiveRfc6962OleanMerkleHardening(unittest.TestCase):
    """Direct regression tests against proofgate.rfc6962_olean_merkle OP-K4 V73 patch."""

    def test_paired_t2_r_cancellation_blocked_by_default_in_live_module(self) -> None:
        from proofgate import rfc6962_olean_merkle as live_pg

        seed = _det_seed(b"live-rfc6962-paired-t2")
        items = build_paired_t2_r_cancellation_counterexample(seed, b"live-t2-msg-0", b"live-t2-msg-1")
        pub = items[0][0]
        self.assertFalse(live_pg.ed25519_verify(pub, items[0][1], items[0][2]))
        self.assertFalse(live_pg.ed25519_verify(pub, items[1][1], items[1][2]))
        self.assertFalse(live_pg.verify_prime_subgroup_r(items[0][2][:32]))
        self.assertFalse(live_pg.verify_prime_subgroup_r(items[1][2][:32]))
        # Legacy bypass reproduced when enforce_subgroup_r=False
        self.assertTrue(
            live_pg.verify_subgroup_odd_scalar_batch(
                items,
                enforce_odd_weights=True,
                enforce_subgroup_key=True,
                enforce_subgroup_r=False,
            )
        )
        # Hardened default (enforce_subgroup_r=True) REJECTS
        self.assertFalse(live_pg.verify_subgroup_odd_scalar_batch(items))

    def test_live_pippenger_and_custom_weights_128bit_bound(self) -> None:
        from proofgate import rfc6962_olean_merkle as live_pg

        seed = _det_seed(b"live-rfc6962-128bit")
        pub = live_pg.ed25519_public_key(seed)
        m0, m1 = b"clean-bound-0", b"clean-bound-1"
        s0, s1 = live_pg.ed25519_sign(seed, m0), live_pg.ed25519_sign(seed, m1)
        clean_items = [(pub, m0, s0), (pub, m1, s1)]

        # Exact 128-bit odd boundary weights accepted (zero false rejects)
        self.assertTrue(
            live_pg.verify_subgroup_odd_scalar_batch(
                clean_items,
                custom_weights=[live_pg.WEIGHT_MIN, live_pg.WEIGHT_MAX_INCLUSIVE],
            )
        )
        # Out-of-range, bool, even, and length-mismatched weights rejected
        self.assertFalse(live_pg.verify_subgroup_odd_scalar_batch(clean_items, custom_weights=[3]))
        self.assertFalse(live_pg.verify_subgroup_odd_scalar_batch(clean_items, custom_weights=[0, 3]))
        self.assertFalse(live_pg.verify_subgroup_odd_scalar_batch(clean_items, custom_weights=[2, 3]))
        self.assertFalse(live_pg.verify_subgroup_odd_scalar_batch(clean_items, custom_weights=[True, 3]))
        self.assertFalse(
            live_pg.verify_subgroup_odd_scalar_batch(
                clean_items,
                custom_weights=[live_pg.WEIGHT_MAX_EXCLUSIVE + 1, 3],
            )
        )
        for bad_sc in (0, -1, True, live_pg.WEIGHT_MAX_EXCLUSIVE, live_pg.WEIGHT_MAX_EXCLUSIVE + 1):
            with self.assertRaises(ValueError):
                live_pg.pippenger_msm_128([live_pg._BASE_POINT], [bad_sc])

    def test_live_clean_batches_zero_false_rejects(self) -> None:
        from proofgate import rfc6962_olean_merkle as live_pg

        for batch_size in (1, 2, 4, 8):
            items = []
            for idx in range(batch_size):
                seed = _det_seed(b"clean-batch-" + str(batch_size).encode() + b"-" + str(idx).encode())
                pub = live_pg.ed25519_public_key(seed)
                msg = b"clean-msg-" + str(idx).encode()
                sig = live_pg.ed25519_sign(seed, msg)
                self.assertTrue(live_pg.verify_prime_subgroup_r(sig[:32]))
                items.append((pub, msg, sig))
            self.assertTrue(live_pg.verify_subgroup_odd_scalar_batch(items))


if __name__ == "__main__":
    unittest.main(verbosity=2)
