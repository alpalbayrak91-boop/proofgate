import copy
import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from proofgate import multiforge_consistency_attest_v3 as m  # noqa: E402


class TestMultiForgeConsistencyAttestV3(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        att_path = ROOT / "vitrin" / "attestation_v3.json"
        cls.att = json.loads(att_path.read_text(encoding="utf-8"))

    def test_01_full_bundle_valid_and_vendi_4(self) -> None:
        res = m.verify_attestation_document(self.att)
        self.assertTrue(res["all_valid"])
        self.assertEqual(res["verified_leaf_count"], 8)
        self.assertAlmostEqual(res["vendi_q1"], 4.0, places=5)
        self.assertAlmostEqual(res["vendi_q2"], 4.0, places=5)

    def test_02_reject_tampered_merkle_root(self) -> None:
        bad = copy.deepcopy(self.att)
        r = bytearray.fromhex(bad["merkle_root"])
        r[0] ^= 0x01
        bad["merkle_root"] = bytes(r).hex()
        res = m.verify_attestation_document(bad)
        self.assertFalse(res["ed25519_root_valid"])
        self.assertFalse(res["all_valid"])

    def test_03_reject_malleable_ed25519_scalar_s_plus_l(self) -> None:
        pub = bytes.fromhex(self.att["crypto_profile"]["public_key_hex"])
        sig = bytes.fromhex(self.att["crypto_profile"]["signature_hex"])
        msg = bytes.fromhex(self.att["merkle_root"])
        s_int = int.from_bytes(sig[32:], "little") + m.ED25519_L
        malleable_sig = sig[:32] + s_int.to_bytes(32, "little")
        self.assertFalse(m.verify_ed25519_rfc8032(pub, msg, malleable_sig))

    def test_04_reject_tampered_sibling_in_proof(self) -> None:
        bad = copy.deepcopy(self.att)
        sib = bytearray.fromhex(bad["proofs"][5]["audit_path"][1]["sibling_hash"])
        sib[15] ^= 0x80
        bad["proofs"][5]["audit_path"][1]["sibling_hash"] = bytes(sib).hex()
        res = m.verify_attestation_document(bad)
        self.assertEqual(res["verified_leaf_count"], 7)
        self.assertFalse(res["all_valid"])

    def test_05_reject_tampered_consistency_sibling(self) -> None:
        bad = copy.deepcopy(self.att)
        cs = bytearray.fromhex(bad["consistency_rollover_4_to_8"]["consistency_sibling_hash"])
        cs[0] ^= 0x04
        bad["consistency_rollover_4_to_8"]["consistency_sibling_hash"] = bytes(cs).hex()
        res = m.verify_attestation_document(bad)
        self.assertFalse(res["consistency_4_to_8_valid"])
        self.assertFalse(res["all_valid"])

    def test_06_monoculture_vs_balanced_vendi(self) -> None:
        mono = m.compute_forge_vendi_scores(["github"] * 8)
        bal = m.compute_forge_vendi_scores(["github", "gitlab", "huggingface", "zenodo"] * 2)
        self.assertAlmostEqual(mono["vendi_q2"], 1.0, places=5)
        self.assertAlmostEqual(bal["vendi_q2"], 4.0, places=5)


if __name__ == "__main__":
    unittest.main(verbosity=2)
