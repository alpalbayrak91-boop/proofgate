# SPDX-License-Identifier: MIT
"""Regression tests for OP-K4 Merkle-to-signature leaf binding, strict boolean
Merkle policy flags, fail-closed odd-weight enforcement, enforce_subgroup_r
paired-T2 rejection, and 128-bit weight boundary parity (Python + JS Worker).
"""

import hashlib
import json
import shutil
import subprocess
import unittest
from pathlib import Path

from proofgate import opk4_merkle_hardened as opk4
from proofgate import rfc6962_olean_merkle as rfc

REPO_ROOT = Path(__file__).resolve().parent.parent
JS_WORKER = REPO_ROOT / "tools" / "cf_vaieg_v2_webcrypto_worker.js"


def _det_seed(label: bytes) -> bytes:
    return hashlib.sha256(b"opk4-leaf-binding-seed:" + label).digest()


class TestOpk4MerkleLeafBindingAndPolicyHardening(unittest.TestCase):
    def setUp(self) -> None:
        self.seed0 = _det_seed(b"signer-0")
        self.seed1 = _det_seed(b"signer-1")
        self.pk0 = opk4.ed25519_public_key(self.seed0)
        self.pk1 = opk4.ed25519_public_key(self.seed1)

    def test_01_forged_merkle_batch_with_two_unrelated_sigs_rejected(self) -> None:
        forged_leaves = [("forged-tx-" + str(i)).encode("utf-8") for i in range(4)]
        forged_root = opk4.RFC6962MerkleTree(forged_leaves).root
        unrelated_2sigs = [
            (self.pk0, b"unrelated-0", opk4.ed25519_sign(self.seed0, b"unrelated-0")),
            (self.pk1, b"unrelated-1", opk4.ed25519_sign(self.seed1, b"unrelated-1")),
        ]
        ok, code, m_res, b_res = opk4.verify_merkle_signed_batch(
            forged_leaves, forged_root, unrelated_2sigs
        )
        self.assertFalse(ok)
        self.assertEqual(code, "MERKLE_SIGNED_COUNT_MISMATCH")
        self.assertTrue(m_res.accepted)
        self.assertIsNone(b_res)

    def test_02_same_length_forged_or_reordered_leaf_binding_rejected(self) -> None:
        leaves2 = [b"leaf-alpha", b"leaf-beta"]
        root2 = opk4.RFC6962MerkleTree(leaves2).root
        wrong_msg_sigs = [
            (self.pk0, b"other-alpha", opk4.ed25519_sign(self.seed0, b"other-alpha")),
            (self.pk1, b"other-beta", opk4.ed25519_sign(self.seed1, b"other-beta")),
        ]
        ok_w, code_w, _, b_w = opk4.verify_merkle_signed_batch(leaves2, root2, wrong_msg_sigs)
        self.assertFalse(ok_w)
        self.assertEqual(code_w, "MERKLE_LEAF_SIGNATURE_BINDING_MISMATCH")
        self.assertIsNone(b_w)

        swapped_sigs = [
            (self.pk1, b"leaf-beta", opk4.ed25519_sign(self.seed1, b"leaf-beta")),
            (self.pk0, b"leaf-alpha", opk4.ed25519_sign(self.seed0, b"leaf-alpha")),
        ]
        ok_s, code_s, _, b_s = opk4.verify_merkle_signed_batch(leaves2, root2, swapped_sigs)
        self.assertFalse(ok_s)
        self.assertEqual(code_s, "MERKLE_LEAF_SIGNATURE_BINDING_MISMATCH")
        self.assertIsNone(b_s)

    def test_03_nonbool_merkle_policy_flags_rejected_fail_closed(self) -> None:
        odd_leaves = [b"a", b"b", b"c"]
        odd_root = opk4.RFC6962MerkleTree(odd_leaves).root
        m_odd = opk4.verify_merkle_batch_strict(odd_leaves, odd_root, reject_odd_batch=0)  # type: ignore[arg-type]
        self.assertFalse(m_odd.accepted)
        self.assertEqual(m_odd.code, "INVALID_POLICY_FLAG")

        dup_leaves = [b"dup", b"dup"]
        dup_root = opk4.RFC6962MerkleTree(dup_leaves).root
        m_dup = opk4.verify_merkle_batch_strict(dup_leaves, dup_root, reject_duplicate_leaves=0)  # type: ignore[arg-type]
        self.assertFalse(m_dup.accepted)
        self.assertEqual(m_dup.code, "INVALID_POLICY_FLAG")

    def test_04_even_custom_weights_rejected_not_coerced_py_and_js(self) -> None:
        valid_2sigs = [
            (self.pk0, b"m0", opk4.ed25519_sign(self.seed0, b"m0")),
            (self.pk1, b"m1", opk4.ed25519_sign(self.seed1, b"m1")),
        ]
        b_opk4 = opk4.verify_subgroup_odd_scalar_batch_hardened(
            valid_2sigs,
            custom_weights=[2, 4],
            enforce_odd_weights=True,
            enforce_128bit_bound=False,
        )
        self.assertFalse(b_opk4.accepted)
        self.assertEqual(b_opk4.code, "EVEN_WEIGHT_REJECTED")

        b_rfc = rfc.verify_subgroup_odd_scalar_batch(
            valid_2sigs,
            custom_weights=[2, 4],
            enforce_odd_weights=True,
            enforce_128bit_bound=False,
        )
        self.assertFalse(b_rfc)

        if shutil.which("node") and JS_WORKER.is_file():
            payload = [
                {"pub32": p.hex(), "msg": m.hex(), "sig64": s.hex()}
                for p, m, s in valid_2sigs
            ]
            js_code = (
                "import worker from " + json.dumps(str(JS_WORKER)) + ";"
                "const raw = " + json.dumps(payload) + ";"
                "const items = raw.map(x => ({"
                "  pub32: Uint8Array.from(Buffer.from(x.pub32, 'hex')),"
                "  msg: Uint8Array.from(Buffer.from(x.msg, 'hex')),"
                "  sig64: Uint8Array.from(Buffer.from(x.sig64, 'hex')),"
                "}));"
                "const evenRes = await worker.verifySubgroupOddScalarBatch(items, {"
                "  customWeights: [2n, 4n], enforceOddWeights: true, enforce128BitBound: false"
                "});"
                "const oddRes = await worker.verifySubgroupOddScalarBatch(items, {"
                "  customWeights: [3n, 5n], enforceOddWeights: true, enforce128BitBound: false"
                "});"
                "console.log(JSON.stringify({evenRes, oddRes}));"
            )
            proc = subprocess.run(
                ["node", "--input-type=module", "-e", js_code],
                capture_output=True,
                text=True,
                check=True,
            )
            parsed = json.loads(proc.stdout.strip())
            self.assertFalse(parsed["evenRes"])
            self.assertTrue(parsed["oddRes"])

    def test_05_enforce_subgroup_r_t2_and_128bit_bound_plus_clean_zero_fp(self) -> None:
        # Paired T2 R-cancellation rejected under enforce_subgroup_r=True
        t2_items = opk4.build_paired_t2_r_cancellation_counterexample(
            self.seed0, b"t2-leaf-0", b"t2-leaf-1"
        )
        leaves_t2 = [b"t2-leaf-0", b"t2-leaf-1"]
        root_t2 = opk4.RFC6962MerkleTree(leaves_t2).root
        ok_t2, code_t2, _, _ = opk4.verify_merkle_signed_batch(leaves_t2, root_t2, t2_items)
        self.assertFalse(ok_t2)
        self.assertEqual(code_t2, "SUBGROUP_R_REJECTED")

        # 128-bit weight boundary enforcement
        valid_2sigs = [
            (self.pk0, b"w0", opk4.ed25519_sign(self.seed0, b"w0")),
            (self.pk1, b"w1", opk4.ed25519_sign(self.seed1, b"w1")),
        ]
        for bad_w in ([0, 1], [1 << 128, 1], [(1 << 128) + 1, 3]):
            res_w = opk4.verify_subgroup_odd_scalar_batch_hardened(
                valid_2sigs, custom_weights=bad_w, enforce_128bit_bound=True
            )
            self.assertFalse(res_w.accepted)
            self.assertEqual(res_w.code, "WEIGHT_OUT_OF_128BIT_BOUND")

        # Clean controls: n=1, 2, 4 valid bound Merkle signed batches -> FP=0
        for n_leaves in (1, 2, 4):
            leaves = [("clean-leaf-" + str(n_leaves) + "-" + str(i)).encode("utf-8") for i in range(n_leaves)]
            root = opk4.RFC6962MerkleTree(leaves).root
            items = []
            for i, leaf in enumerate(leaves):
                sd = _det_seed(("clean-" + str(n_leaves) + "-" + str(i)).encode("utf-8"))
                items.append((opk4.ed25519_public_key(sd), leaf, opk4.ed25519_sign(sd, leaf)))
            ok_c, code_c, m_c, b_c = opk4.verify_merkle_signed_batch(leaves, root, items)
            self.assertTrue(ok_c)
            self.assertEqual(code_c, "OPK4_MERKLE_SIGNED_BATCH_VERIFIED")
            self.assertTrue(m_c.accepted)
            self.assertIsNotNone(b_c)
            self.assertTrue(b_c.accepted)

        # Clean odd custom weights with enforce_128bit_bound=False -> accepted
        b_odd_ok = opk4.verify_subgroup_odd_scalar_batch_hardened(
            valid_2sigs, custom_weights=[3, 5], enforce_odd_weights=True, enforce_128bit_bound=False
        )
        self.assertTrue(b_odd_ok.accepted)


if __name__ == "__main__":
    unittest.main()
