# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate v2.2 finite_orbit_exhaustion gate, schema, CLI & trust boundary."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from itertools import combinations
from pathlib import Path

from proofgate import orbit_exhaustion_gate as gate

REPO_ROOT = Path(__file__).resolve().parent.parent
GATE_PATH = REPO_ROOT / "proofgate" / "orbit_exhaustion_gate.py"
EX_DIR = REPO_ROOT / "examples" / "orbit_exhaustion_e643"
RECEIPT_PATH = EX_DIR / "e643_c0_a00_ref05_receipt.json"
ADAPTER_PATH = EX_DIR / "e643_c0_a00_adapter.py"
SIDECAR_PATH = EX_DIR / "e643_c0_a00_semantic_sidecar.json"
SCHEMA_PATH = REPO_ROOT / "proofgate" / "schemas" / "orbit_exhaustion_receipt.v2.2.schema.json"


class TestOrbitExhaustionGateV22(unittest.TestCase):
    def test_schema_file_and_receipt_valid(self) -> None:
        schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
        self.assertIs(schema["properties"]["qed_accept_allowed"]["const"], False)
        receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(gate.validate_receipt_schema(receipt), [])
        self.assertIs(receipt["qed_accept_allowed"], False)
        self.assertIs(receipt["trust_boundary"]["semantic_encoding_verified"], False)

    def test_sidecar_remains_pending_us2_review(self) -> None:
        sidecar = json.loads(SIDECAR_PATH.read_text(encoding="utf-8"))
        self.assertEqual(sidecar["referee_status"], "PENDING_US2_REVIEW")
        self.assertIs(sidecar["semantic_encoding_verified"], False)
        self.assertIs(sidecar["qed_accept_allowed"], False)
        self.assertIs(sidecar["ALL_SIDECAR_CHECKS_PASSED"], True)

    def test_cli_validate_schema_and_replay_verify(self) -> None:
        r1 = subprocess.run(
            [sys.executable, "-O", "-IB", "-W", "error", str(GATE_PATH),
             "validate-schema", "--receipt", str(RECEIPT_PATH)],
            cwd=REPO_ROOT, capture_output=True, text=True, check=False,
        )
        self.assertEqual(r1.returncode, 0, r1.stderr)
        self.assertIs(json.loads(r1.stdout)["schema_valid"], True)

        r2 = subprocess.run(
            [sys.executable, "-O", "-IB", "-W", "error", str(GATE_PATH),
             "verify", "--receipt", str(RECEIPT_PATH), "--adapter", str(ADAPTER_PATH),
             "--replay-from-adapter"],
            cwd=REPO_ROOT, capture_output=True, text=True, check=False,
        )
        self.assertEqual(r2.returncode, 0, r2.stderr)
        out = json.loads(r2.stdout)
        self.assertEqual(out["outcome"], "VERIFIED")
        self.assertIs(out["qed_accept_allowed"], False)
        self.assertEqual(out["orbit_stabilizer_sum"], 37179)

    def test_offline_fail_closed_and_ref04_cells(self) -> None:
        sys.path.insert(0, str(EX_DIR))
        import e643_c0_a00_adapter as adp
        adapter = adp.build_domain_adapter()
        clauses = adp.compute_5set_clauses()
        edge_perms = adp.build_edge_perm_tables(adp.compute_aut_f0())
        enum_res = adp.enumerate_valid_ms_by_size([16, 18], clauses)
        valid_16, valid_18 = enum_res[16], enum_res[18]
        sup_18 = set()
        for m16 in valid_16:
            miss = [b for b in range(36) if not ((m16 >> b) & 1)]
            for b1, b2 in combinations(miss, 2):
                sup_18.add(m16 | (1 << b1) | (1 << b2))
        reps_889 = sorted({adp.canonical_and_stab(m, edge_perms)[0] for m in sup_18})
        reps_1474 = sorted({adp.canonical_and_stab(m, edge_perms)[0] for m in valid_18})
        m_miss = adp.edges_to_mask(adp.US2_MISSING_WITNESS_EDGES)
        kw = {
            "group_order_expected": adapter["group_order"],
            "is_valid_fn": adapter["is_valid_fn"],
            "canonical_and_stab_fn": adapter["canonical_and_stab_fn"],
            "expand_orbits_fn": adapter["expand_orbits_fn"],
            "build_missing_orbit_cnf_fn": adapter["build_missing_orbit_cnf_fn"],
            "eval_cnf_on_mask_fn": adapter["eval_cnf_on_mask_fn"],
        }
        base = {
            "schema_version": "proofgate.precheck.v2.2",
            "claim_id": "ERDOS-643-N13-C0-A00-200",
            "status": "NO_COUNTEREXAMPLE",
            "qed_accept_allowed": False,
            "domain_spec": {
                "kind": "finite_orbit_exhaustion",
                "group_order": 32,
                "coverage_mode": "exhaustive",
                "generation_method": "direct_exact",
                "hereditary_closure_proved": True,
                "declared_orbit_count": len(reps_889),
                "declared_labeled_count": 22923,
                "canonical_orbit_masks": reps_889,
            },
        }
        r24 = gate.verify_orbit_exhaustion_receipt(base, **kw)
        self.assertEqual(r24["outcome"], "UNVERIFIABLE_LOCAL_DATA")
        self.assertEqual(r24["exit_code"], 2)

        r22 = gate.verify_orbit_exhaustion_receipt(base, challenge_witness_mask=m_miss, **kw)
        self.assertEqual(r22["outcome"], "REJECTED")
        self.assertEqual(r22["exit_code"], 2)

        ref04 = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        ref04["domain_spec"].pop("completeness_certificate", None)
        r04 = gate.verify_orbit_exhaustion_receipt(ref04, expected_full_orbits=set(reps_1474), **kw)
        self.assertEqual(r04["outcome"], "VERIFIED")
        self.assertEqual(r04["exit_code"], 0)
        self.assertIs(r04["qed_accept_allowed"], False)


if __name__ == "__main__":
    unittest.main()
