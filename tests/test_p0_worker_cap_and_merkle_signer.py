# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Tests for GPT-FILO-20261204-360C14 P0 fixes:
1. Strict CPU worker ceiling in resolve_lean_max_workers (2-vCPU override clamping).
2. Cryptographically bound signedAt + fail-closed trustedPublicKeyJwks in merkle_attest_7c9b7d.
"""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from proofgate import portfolio_repo_ci_gate, repo_ci_gate
from proofgate.slsa_provenance import strip_lean4_nested_comments

REPO_ROOT = Path(__file__).resolve().parents[1]
ATTEST_MJS = REPO_ROOT / "merkle_attest_7c9b7d" / "attest.mjs"
VERIFY_MJS = REPO_ROOT / "merkle_attest_7c9b7d" / "verify.mjs"
LEAN_PROOF = REPO_ROOT / "formal" / "ProofGateP0WorkerCapAndMerkleSignerSoundness.lean"


class TestP0WorkerCapAndMerkleSigner(unittest.TestCase):
    def test_2vcpu_override_strictly_clamped(self) -> None:
        for req in (3, 4, 8, 64, 1024):
            self.assertEqual(
                portfolio_repo_ci_gate.resolve_lean_max_workers(
                    file_count=10, cpu_count=2, requested_max_workers=req
                ),
                2,
                f"2-vCPU runner must never exceed 2 workers for req={req}",
            )
        self.assertEqual(
            repo_ci_gate.resolve_lean_max_workers(
                file_count=10, cpu_count=2, requested_max_workers=1
            ),
            1,
        )

    def test_single_cpu_and_bool_edge_cases(self) -> None:
        self.assertEqual(
            portfolio_repo_ci_gate.resolve_lean_max_workers(
                file_count=10, cpu_count=1, requested_max_workers=4
            ),
            1,
        )
        self.assertEqual(
            portfolio_repo_ci_gate.resolve_lean_max_workers(
                file_count=10, cpu_count=8, requested_max_workers=3
            ),
            3,
        )
        self.assertEqual(
            portfolio_repo_ci_gate.resolve_lean_max_workers(
                file_count=10, cpu_count=8, requested_max_workers=16
            ),
            4,
        )
        self.assertEqual(
            portfolio_repo_ci_gate.resolve_lean_max_workers(
                file_count=0, cpu_count=2, requested_max_workers=4
            ),
            1,
        )
        self.assertEqual(
            portfolio_repo_ci_gate.resolve_lean_max_workers(
                file_count=True, cpu_count=2, requested_max_workers=True
            ),
            1,
        )

    def test_merkle_bound_timestamp_and_trusted_signer_pinning(self) -> None:
        if shutil.which("node") is None:
            self.skipTest("node runtime not available")
        with tempfile.TemporaryDirectory(prefix="pg_merkle_p0_") as tmp:
            tmp_dir = Path(tmp)
            f1 = tmp_dir / "weights.bin"
            f2 = tmp_dir / "manifest.json"
            f3 = tmp_dir / "prompt.txt"
            f1.write_bytes(b"weights-payload-v1")
            f2.write_text('{"tool": "proofgate"}', encoding="utf-8")
            f3.write_text("verify strict invariants", encoding="utf-8")

            node_script = """
import { createAttestation } from %s;
import { verifyAttestationObject } from %s;

const specs = [
  { role: "model_weights", path: %s },
  { role: "tool_manifest", path: %s },
  { role: "prompt", path: %s },
];

const fixedTs = "2026-12-04T22:00:00.000Z";
const { attestation } = await createAttestation(specs, null, { signedAt: fixedTs });

// 1. Valid attestation with pinned trusted key passes
const rValid = await verifyAttestationObject(attestation, {
  trustedPublicKeyJwks: [attestation.publicKeyJwk],
  nowMs: Date.parse("2026-12-04T22:05:00.000Z"),
  maxAgeMs: 3600_000,
  maxFutureSkewMs: 60_000,
});

// 2. Fail-closed when no trustedPublicKeyJwks provided
const rNoTrust = await verifyAttestationObject(attestation);

// 3. Tampered signedAt fails signature verification
const tamperedTs = { ...attestation, signedAt: "1999-01-01T00:00:00.000Z" };
const rTamperedTs = await verifyAttestationObject(tamperedTs, {
  trustedPublicKeyJwks: [attestation.publicKeyJwk],
});

// 4. Different attacker key re-signing identical artifacts is rejected
const { attestation: attackerAtt } = await createAttestation(specs, null, { signedAt: fixedTs });
const rAttacker = await verifyAttestationObject(attackerAtt, {
  trustedPublicKeyJwks: [attestation.publicKeyJwk],
});

// 5. Legacy v1.0.0 attestation is rejected fail-closed
const legacyV1 = { ...attestation, version: "1.0.0" };
const rLegacy = await verifyAttestationObject(legacyV1, {
  trustedPublicKeyJwks: [attestation.publicKeyJwk],
});

// 6. Expired timestamp exceeds maxAgeMs
const rExpired = await verifyAttestationObject(attestation, {
  trustedPublicKeyJwks: [attestation.publicKeyJwk],
  nowMs: Date.parse("2026-12-05T00:00:00.000Z"),
  maxAgeMs: 60_000,
});

// 7. Future-dated timestamp exceeds maxFutureSkewMs
const rFuture = await verifyAttestationObject(attestation, {
  trustedPublicKeyJwks: [attestation.publicKeyJwk],
  nowMs: Date.parse("2026-12-04T21:50:00.000Z"),
  maxFutureSkewMs: 60_000,
});

console.log(JSON.stringify({
  rValid, rNoTrust, rTamperedTs, rAttacker, rLegacy, rExpired, rFuture
}));
""" % (
                json.dumps(ATTEST_MJS.as_uri()),
                json.dumps(VERIFY_MJS.as_uri()),
                json.dumps(str(f1)),
                json.dumps(str(f2)),
                json.dumps(str(f3)),
            )
            proc = subprocess.run(
                ["node", "--input-type=module", "-e", node_script],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            data = json.loads(proc.stdout)
            self.assertTrue(data["rValid"]["ok"], data["rValid"])
            self.assertFalse(data["rNoTrust"]["ok"])
            self.assertFalse(data["rTamperedTs"]["ok"])
            self.assertFalse(data["rAttacker"]["ok"])
            self.assertFalse(data["rLegacy"]["ok"])
            self.assertFalse(data["rExpired"]["ok"])
            self.assertFalse(data["rFuture"]["ok"])

    def test_lean_soundness_file_spdx_and_hygiene(self) -> None:
        self.assertTrue(LEAN_PROOF.is_file())
        txt = LEAN_PROOF.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", txt)
        self.assertNotIn(chr(36), txt)
        stripped = strip_lean4_nested_comments(txt)
        self.assertNotIn("sorry", stripped)
        self.assertNotIn("native_decide", stripped)


if __name__ == "__main__":
    unittest.main()
