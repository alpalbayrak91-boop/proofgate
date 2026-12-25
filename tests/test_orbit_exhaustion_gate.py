# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate v2.2 finite_orbit_exhaustion gate, schema, CLI & trust boundary."""

from __future__ import annotations

import copy
import json
import subprocess
import sys
import tempfile
import unittest
from itertools import combinations
from pathlib import Path

from proofgate import orbit_exhaustion_gate as gate

REPO_ROOT = Path(__file__).resolve().parent.parent
GATE_PATH = REPO_ROOT / "proofgate" / "orbit_exhaustion_gate.py"
EX_DIR = REPO_ROOT / "examples" / "orbit_exhaustion_e643"
RECEIPT_PATH = EX_DIR / "e643_c0_a00_ref05_receipt.json"
PR86_PARTIAL_PATH = EX_DIR / "pr86_s11_ext_ge11_partial_lrat_receipt.json"
ADAPTER_PATH = EX_DIR / "e643_c0_a00_adapter.py"
SIDECAR_PATH = EX_DIR / "e643_c0_a00_semantic_sidecar.json"
SCHEMA_PATH = REPO_ROOT / "proofgate" / "schemas" / "orbit_exhaustion_receipt.v2.2.schema.json"


def _minimal_receipt(cert: dict, *, status: str = "NO_COUNTEREXAMPLE", coverage_mode: str = "exhaustive") -> dict:
    return {
        "schema_version": "proofgate.precheck.v2.2",
        "claim_id": "TEST-ORBIT-GATE",
        "status": status,
        "qed_accept_allowed": False,
        "trust_boundary": {
            "drat_lrat_proves_cnf_unsat_only": True,
            "semantic_encoding_verified": False,
            "scope_note": gate.TRUST_BOUNDARY_NOTE,
        },
        "domain_spec": {
            "kind": "finite_orbit_exhaustion",
            "group_order": 1,
            "coverage_mode": coverage_mode,
            "generation_method": "direct_exact",
            "hereditary_closure_proved": True,
            "declared_orbit_count": 1,
            "declared_labeled_count": 1,
            "canonical_orbit_masks": [0],
            "completeness_certificate": cert,
        },
    }


class TestOrbitExhaustionGateV22(unittest.TestCase):
    def test_schema_file_and_receipt_valid(self) -> None:
        schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
        self.assertIs(schema["properties"]["qed_accept_allowed"]["const"], False)
        receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(gate.validate_receipt_schema(receipt), [])
        self.assertIs(receipt["qed_accept_allowed"], False)
        self.assertIs(receipt["trust_boundary"]["semantic_encoding_verified"], False)
        self.assertEqual(
            receipt["domain_spec"]["completeness_certificate"]["certificate_scope"],
            "exhaustive_missing_orbit",
        )
        pr86 = json.loads(PR86_PARTIAL_PATH.read_text(encoding="utf-8"))
        self.assertEqual(gate.validate_receipt_schema(pr86), [])
        self.assertIs(pr86["qed_accept_allowed"], False)
        self.assertIs(pr86["trust_boundary"]["semantic_encoding_verified"], False)

    def test_sidecar_remains_pending_us2_review(self) -> None:
        sidecar = json.loads(SIDECAR_PATH.read_text(encoding="utf-8"))
        self.assertEqual(sidecar["referee_status"], "PENDING_US2_REVIEW")
        self.assertIs(sidecar["semantic_encoding_verified"], False)
        self.assertIs(sidecar["qed_accept_allowed"], False)
        self.assertIs(sidecar["ALL_SIDECAR_CHECKS_PASSED"], True)

    def test_lrat_drat_trim_mismatch_rejected_before_subprocess(self) -> None:
        rec = _minimal_receipt(
            {
                "format": "lrat",
                "cnf_sha256": "a" * 64,
                "proof_sha256": "b" * 64,
                "verifier_cmd": "drat-trim -L",
                "certificate_scope": "exhaustive_missing_orbit",
            }
        )
        errs = gate.validate_receipt_schema(rec)
        self.assertTrue(any("INCOMPATIBLE_VERIFIER_CMD_FOR_LRAT" in e for e in errs), errs)
        res = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
        )
        self.assertEqual(res["outcome"], "REJECTED")
        self.assertEqual(res["exit_code"], 2)
        self.assertIs(res["cert_meta"]["subprocess_called"], False)
        self.assertTrue(any("INCOMPATIBLE_VERIFIER_CMD_FOR_LRAT" in r for r in res["reasons"]))

    def test_certificate_scope_required_and_partial_rejected_in_exhaustive(self) -> None:
        # Missing certificate_scope must fail closed
        rec_missing = _minimal_receipt(
            {
                "format": "drat",
                "cnf_sha256": "a" * 64,
                "proof_sha256": "b" * 64,
                "verifier_cmd": "drat-trim -L",
            }
        )
        errs = gate.validate_receipt_schema(rec_missing)
        self.assertIn("MISSING_CERTIFICATE_SCOPE", errs)
        res_missing = gate.verify_orbit_exhaustion_receipt(
            rec_missing,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
        )
        self.assertEqual(res_missing["outcome"], "REJECTED")
        self.assertIs(res_missing["cert_meta"]["subprocess_called"], False)

        # PR #86 partial LRAT receipt upgraded to exhaustive must fail closed BEFORE subprocess
        pr86 = json.loads(PR86_PARTIAL_PATH.read_text(encoding="utf-8"))
        pr86_bad = copy.deepcopy(pr86)
        pr86_bad["domain_spec"]["coverage_mode"] = "exhaustive"
        errs_p = gate.validate_receipt_schema(pr86_bad)
        self.assertTrue(any("PARTIAL_CERTIFICATE_SCOPE_FOR_EXHAUSTIVE" in e for e in errs_p), errs_p)
        res_p = gate.verify_orbit_exhaustion_receipt(
            pr86_bad,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
        )
        self.assertEqual(res_p["outcome"], "REJECTED")
        self.assertIs(res_p["cert_meta"]["subprocess_called"], False)
        self.assertTrue(any("PARTIAL_CERTIFICATE_SCOPE_FOR_EXHAUSTIVE" in r for r in res_p["reasons"]))

    def test_unrelated_cnf_bypass_and_cnf_path_injection_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_p = td_p / "trivial.cnf"
            other_cnf_p = td_p / "other.cnf"
            drat_p = td_p / "trivial.drat"
            cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
            other_cnf_p.write_text("p cnf 1 3\n1 0\n-1 0\n1 0\n", encoding="ascii")
            drat_p.write_text("0\n", encoding="ascii")
            cnf_sha = gate.sha256_file(cnf_p)
            drat_sha = gate.sha256_file(drat_p)

            rec = _minimal_receipt(
                {
                    "format": "drat",
                    "cnf_sha256": cnf_sha,
                    "proof_sha256": drat_sha,
                    "verifier_cmd": "drat-trim",
                    "certificate_scope": "exhaustive_missing_orbit",
                }
            )
            # Case A: no build_missing_orbit_cnf_fn under exhaustive must NOT self-hash bypass
            res_no_bundle = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=1,
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m: (m, 1),
                cnf_path=cnf_p,
                proof_path=drat_p,
            )
            self.assertEqual(res_no_bundle["outcome"], "REJECTED")
            self.assertIs(res_no_bundle["cert_meta"]["subprocess_called"], False)
            self.assertTrue(any("MISSING_ORBIT_CNF_BINDING_REQUIRED" in r for r in res_no_bundle["reasons"]))

            # Case B: bundle matches receipt cnf_sha256, but --cnf injects a different file
            bundle = {"num_vars": 1, "num_clauses": 2, "clauses": [[1], [-1]], "cnf_sha256": cnf_sha}
            res_inject = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=1,
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m: (m, 1),
                cnf_bundle=bundle,
                cnf_path=other_cnf_p,
                proof_path=drat_p,
            )
            self.assertEqual(res_inject["outcome"], "REJECTED")
            self.assertIs(res_inject["cert_meta"]["subprocess_called"], False)
            self.assertTrue(
                any("CNF_PATH_MISMATCH_WITH_MISSING_ORBIT_CNF" in r for r in res_inject["reasons"])
            )

    def test_trust_boundary_validation_fail_closed(self) -> None:
        rec = _minimal_receipt(
            {
                "format": "drat",
                "cnf_sha256": "a" * 64,
                "proof_sha256": "b" * 64,
                "verifier_cmd": "drat-trim",
                "certificate_scope": "exhaustive_missing_orbit",
            }
        )
        rec["trust_boundary"]["drat_lrat_proves_cnf_unsat_only"] = False
        rec["trust_boundary"]["semantic_encoding_verified"] = "yes"
        rec["trust_boundary"]["scope_note"] = ""
        errs = gate.validate_receipt_schema(rec)
        self.assertIn("INVALID_TRUST_BOUNDARY_UNSAT_ONLY_FLAG", errs)
        self.assertIn("INVALID_TRUST_BOUNDARY_SEMANTIC_FLAG", errs)
        self.assertIn("INVALID_TRUST_BOUNDARY_SCOPE_NOTE", errs)
        res = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
        )
        self.assertEqual(res["outcome"], "REJECTED")
        self.assertIn("INVALID_TRUST_BOUNDARY_UNSAT_ONLY_FLAG", res["reasons"])

    def test_live_drat_and_lrat_verifiers_if_installed(self) -> None:
        drat_bin = gate.find_binary("drat-trim")
        lrat_bin = gate.find_binary("lrat-check")
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_p = td_p / "t.cnf"
            drat_p = td_p / "t.drat"
            lrat_p = td_p / "t.lrat"
            forged_lrat_p = td_p / "forged.lrat"
            cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
            drat_p.write_text("0\n", encoding="ascii")
            lrat_p.write_text("3 0 1 2 0\n", encoding="ascii")
            forged_lrat_p.write_text("3 1 0 1 0\n", encoding="ascii")
            cnf_sha = gate.sha256_file(cnf_p)
            bundle = {"num_vars": 1, "num_clauses": 2, "clauses": [[1], [-1]], "cnf_sha256": cnf_sha}

            if drat_bin is not None:
                rec_drat = _minimal_receipt(
                    {
                        "format": "drat",
                        "cnf_sha256": cnf_sha,
                        "proof_sha256": gate.sha256_file(drat_p),
                        "verifier_cmd": "drat-trim",
                        "certificate_scope": "exhaustive_missing_orbit",
                    }
                )
                r_drat = gate.verify_orbit_exhaustion_receipt(
                    rec_drat,
                    group_order_expected=1,
                    is_valid_fn=lambda m: True,
                    canonical_and_stab_fn=lambda m: (m, 1),
                    cnf_bundle=bundle,
                    cnf_path=cnf_p,
                    proof_path=drat_p,
                )
                self.assertEqual(r_drat["outcome"], "VERIFIED", r_drat)
                self.assertIs(r_drat["qed_accept_allowed"], False)
                self.assertIs(r_drat["cert_meta"]["subprocess_called"], True)

            if lrat_bin is not None:
                rec_lrat = _minimal_receipt(
                    {
                        "format": "lrat",
                        "cnf_sha256": cnf_sha,
                        "proof_sha256": gate.sha256_file(lrat_p),
                        "verifier_cmd": "lrat-check",
                        "certificate_scope": "per_leaf_partial",
                    },
                    status="INCOMPLETE",
                    coverage_mode="partial_superset_only",
                )
                r_lrat = gate.verify_orbit_exhaustion_receipt(
                    rec_lrat,
                    group_order_expected=1,
                    is_valid_fn=lambda m: True,
                    canonical_and_stab_fn=lambda m: (m, 1),
                    cnf_path=cnf_p,
                    proof_path=lrat_p,
                )
                self.assertEqual(r_lrat["outcome"], "INCOMPLETE_VERIFIED_PARTIAL", r_lrat)
                self.assertEqual(r_lrat["exit_code"], 2, r_lrat)
                self.assertIs(r_lrat["qed_accept_allowed"], False)

                rec_forged = copy.deepcopy(rec_lrat)
                rec_forged["domain_spec"]["completeness_certificate"]["proof_sha256"] = gate.sha256_file(
                    forged_lrat_p
                )
                r_forged = gate.verify_orbit_exhaustion_receipt(
                    rec_forged,
                    group_order_expected=1,
                    is_valid_fn=lambda m: True,
                    canonical_and_stab_fn=lambda m: (m, 1),
                    cnf_path=cnf_p,
                    proof_path=forged_lrat_p,
                )
                self.assertEqual(r_forged["outcome"], "REJECTED", r_forged)
                self.assertEqual(r_forged["exit_code"], 2)

    def test_cli_validate_schema_and_replay_verify(self) -> None:
        r1 = subprocess.run(
            [sys.executable, "-O", "-IB", "-W", "error", str(GATE_PATH),
             "validate-schema", "--receipt", str(RECEIPT_PATH)],
            cwd=REPO_ROOT, capture_output=True, text=True, check=False,
        )
        self.assertEqual(r1.returncode, 0, r1.stderr)
        self.assertIs(json.loads(r1.stdout)["schema_valid"], True)

        r1b = subprocess.run(
            [sys.executable, "-O", "-IB", "-W", "error", str(GATE_PATH),
             "validate-schema", "--receipt", str(PR86_PARTIAL_PATH)],
            cwd=REPO_ROOT, capture_output=True, text=True, check=False,
        )
        self.assertEqual(r1b.returncode, 0, r1b.stderr)
        self.assertIs(json.loads(r1b.stdout)["schema_valid"], True)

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
