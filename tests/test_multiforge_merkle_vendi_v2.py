import json
import unittest
from pathlib import Path

from proofgate.multiforge_merkle_vendi_v2 import (
    ED25519_L,
    compute_vendi_ecosystem_scores,
    hash_leaf_rfc9162,
    hash_node_rfc9162,
    verify_attestation_bundle,
    verify_ed25519_edgeguard,
    verify_merkle_proof_rfc9162,
)


class TestProofGateMultiForgeV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        att_path = Path(__file__).resolve().parent.parent / "benchmarks" / "attestation_2fad65_v2.json"
        cls.att = json.loads(att_path.read_text(encoding="utf-8"))

    def test_01_full_webcrypto_bundle_parity(self) -> None:
        res = verify_attestation_bundle(self.att, min_vendi_q1=3.5)
        self.assertTrue(res["ed25519_valid"])
        self.assertEqual(res["merkle_proofs_valid_count"], 8)
        self.assertEqual(res["vendi_q1"], 4.0)
        self.assertEqual(res["vendi_q2"], 4.0)
        self.assertTrue(res["overall_valid"])

    def test_02_rfc9162_leaf_vs_node_domain_separation(self) -> None:
        left = b"\xaa" * 32
        right = b"\xbb" * 32
        node_digest = hash_node_rfc9162(left, right)
        forged_leaf_digest = hash_leaf_rfc9162(left + right)
        self.assertNotEqual(node_digest, forged_leaf_digest)

    def test_03_tampered_leaf_rejected(self) -> None:
        p0 = self.att["proofs"][0]
        root_hex = self.att["merkle_tree"]["merkle_root_hex"]
        self.assertFalse(
            verify_merkle_proof_rfc9162(p0["canonical_descriptor"] + "|x", p0["steps"], root_hex)
        )

    def test_04_tampered_sibling_direction_rejected(self) -> None:
        p0 = self.att["proofs"][0]
        root_hex = self.att["merkle_tree"]["merkle_root_hex"]
        flipped = [dict(st) for st in p0["steps"]]
        flipped[0]["sibling_position"] = "left" if flipped[0]["sibling_position"] == "right" else "right"
        self.assertFalse(verify_merkle_proof_rfc9162(p0["canonical_descriptor"], flipped, root_hex))

    def test_05_malleable_ed25519_s_plus_l_rejected(self) -> None:
        pub = bytes.fromhex(self.att["edge_guard"]["public_key_hex"])
        sig = bytearray.fromhex(self.att["edge_guard"]["signature_hex"])
        root = bytes.fromhex(self.att["merkle_tree"]["merkle_root_hex"])
        s_orig = int.from_bytes(sig[32:], "little")
        s_mal = s_orig + ED25519_L
        sig[32:] = s_mal.to_bytes(32, "little")
        self.assertFalse(verify_ed25519_edgeguard(pub, root, bytes(sig)))

    def test_06_vendi_monoculture_rejected(self) -> None:
        mono = compute_vendi_ecosystem_scores(["github"] * 8)
        self.assertEqual(mono["q1"], 1.0)
        self.assertEqual(mono["q2"], 1.0)
        monoculture_att = json.loads(json.dumps(self.att))
        for a in monoculture_att["artifacts"]:
            a["ecosystem"] = "github"
        res = verify_attestation_bundle(monoculture_att, min_vendi_q1=3.5)
        self.assertFalse(res["vendi_gate_passed"])
        self.assertFalse(res["overall_valid"])


if __name__ == "__main__":
    unittest.main()
