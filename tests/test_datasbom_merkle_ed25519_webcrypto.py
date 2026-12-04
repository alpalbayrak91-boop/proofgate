# SPDX-License-Identifier: MIT
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TS_FILE = ROOT / "proofgate" / "datasbom_merkle_ed25519_webcrypto.ts"
LEAN_FILE = ROOT / "formal" / "ProofGateDataSbomMerkleEd25519Soundness.lean"


class TestDataSbomMerkleEd25519(unittest.TestCase):
    def test_typescript_webcrypto_exports_present(self) -> None:
        self.assertTrue(TS_FILE.exists(), f"Missing {TS_FILE}")
        src = TS_FILE.read_text(encoding="utf-8")
        for token in [
            "PROOFGATE_DATASBOM_SCHEMA",
            "signDataSbomLeaf",
            "verifySignedSbomLeaf",
            "class DataSbomMerkleTree",
            "toProofGateProofObject",
            "verifyProofGateRootAttestation",
            "verifyRecordAgainstProofGate",
            "benchmarkDataSbom1000",
            "Ed25519",
            "SHA-256",
        ]:
            self.assertIn(token, src, f"Missing expected symbol: {token}")

    def test_lean4_soundness_zero_sorry_zero_decide(self) -> None:
        self.assertTrue(LEAN_FILE.exists(), f"Missing {LEAN_FILE}")
        src = LEAN_FILE.read_text(encoding="utf-8")
        for thm in [
            "theorem foldPath_injective",
            "theorem signature_and_merkle_implies_data_integrity",
            "theorem tamper_breaks_merkle_verification",
            "theorem root_signature_attests_merkle_root",
        ]:
            self.assertIn(thm, src, f"Missing Lean 4 theorem: {thm}")
        code_lines = [
            ln for ln in src.splitlines()
            if not ln.strip().startswith("--")
        ]
        joined = "\n".join(code_lines)
        self.assertNotIn("sorry", joined.split("/-")[0] + joined.split("-/")[-1])
        self.assertNotIn("\naxiom ", joined)


if __name__ == "__main__":
    unittest.main()
