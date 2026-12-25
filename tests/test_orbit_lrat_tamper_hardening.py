# SPDX-License-Identifier: MIT
"""Tamper-rejection and trust-boundary tests for builtin-lrat, leaf conservation, and upstream pins."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from proofgate import lrat_checker
from proofgate import orbit_exhaustion_gate as gate

REPO_ROOT = Path(__file__).resolve().parents[1]

# Minimal UNSAT DIMACS CNF (2 vars, 4 clauses): (1 v 2), (1 v -2), (-1 v 2), (-1 v -2)
SAMPLE_CNF = (
    "p cnf 2 4\n"
    "1 2 0\n"
    "1 -2 0\n"
    "-1 2 0\n"
    "-1 -2 0\n"
)

# Valid pure-RUP LRAT proof (2 add steps + 1 delete step + empty clause):
# 5: (1) from 1, 2
# 6: (-1) from 3, 4
# 6 d 1 2 0
# 7: () from 5, 6
SAMPLE_LRAT_PURE_RUP = (
    "5 1 0 1 2 0\n"
    "6 -1 0 3 4 0\n"
    "6 d 1 2 0\n"
    "7 0 5 6 0\n"
)

# Minimal UNSAT CNF + RAT step (adds tautological/blocked unit with negative hint, then RUP empty clause):
# CNF: (1 2), (-1 2), (-2)
SAMPLE_RAT_CNF = (
    "p cnf 2 3\n"
    "1 2 0\n"
    "-1 2 0\n"
    "-2 0\n"
)
# Step 4: add (2) via RUP? Even simpler: add (-1) via RAT on pivot -1 (resolves with clause 1: (1 2) -> (2), RUP with 3: (-2) -> conflict!)
# Wait: clause 4 = (-1): clauses with +1 is clause 1 (1 2). Resolvent is (-1 2), wait (-1) U (2) = (-1 2) which is clause 2 (not conflict).
# Let's use CNF: (1 2), (1 -2), (-1 2), (-1 -2) with a redundant RAT clause on var 3 (pure literal 3, no -3 clauses!)
SAMPLE_RAT_CNF_3 = (
    "p cnf 3 4\n"
    "1 2 0\n"
    "1 -2 0\n"
    "-1 2 0\n"
    "-1 -2 0\n"
)
# Clause 5: (3) has no clause containing -3; wait RAT with negative hint needs a clause with -3:
# CNF: (1 2), (1 -2), (-1 2), (-1 -2), (1 -3)
SAMPLE_RAT_CNF_NEG = (
    "p cnf 3 5\n"
    "1 2 0\n"
    "1 -2 0\n"
    "-1 2 0\n"
    "-1 -2 0\n"
    "1 -3 0\n"
)
# Step 6: (1) via RUP 1 2
# Step 7: (3) via RAT on pivot 3: only active clause with -3 is clause 5 (1 -3).
#   Resolvent of (3) and (1 -3) is (3 1); negated literals {-3, -1} + clause 6 (1) -> conflict! Hint: -5 6
# Step 8: (-1) via RUP 3 4
# Step 9: () via RUP 6 8
SAMPLE_LRAT_WITH_RAT = (
    "6 1 0 1 2 0\n"
    "7 3 0 -5 6 0\n"
    "8 -1 0 3 4 0\n"
    "9 0 6 8 0\n"
)


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def _make_c4_receipt(
    cnf_text: str = SAMPLE_CNF,
    proof_text: str = SAMPLE_LRAT_PURE_RUP,
    *,
    upstream_sha: str | None = None,
    coverage_mode: str = "exhaustive",
    certificate_scope: str = "exhaustive_missing_orbit",
    certified_leaves: int | None = None,
    bnb_only_leaves: int | None = None,
    remaining_open_leaves: int | None = None,
    total_canonical_leaves: int | None = None,
) -> dict:
    cert: dict = {
        "format": "lrat",
        "cnf_sha256": _sha(cnf_text),
        "proof_sha256": _sha(proof_text),
        "verifier_cmd": "builtin-lrat",
        "certificate_scope": certificate_scope,
    }
    if upstream_sha is not None:
        cert["upstream_receipt_sha256"] = upstream_sha
    if certified_leaves is not None:
        cert["certified_leaves"] = certified_leaves
    if bnb_only_leaves is not None:
        cert["bnb_only_leaves"] = bnb_only_leaves
    if remaining_open_leaves is not None:
        cert["remaining_open_leaves"] = remaining_open_leaves
    if total_canonical_leaves is not None:
        cert["total_canonical_leaves"] = total_canonical_leaves
    return {
        "schema_version": "proofgate.precheck.v2.2",
        "claim_id": "test-orbit-lrat-hardening",
        "status": "NO_COUNTEREXAMPLE" if coverage_mode == "exhaustive" else "INCOMPLETE",
        "qed_accept_allowed": False,
        "trust_boundary": {
            "drat_lrat_proves_cnf_unsat_only": True,
            "semantic_encoding_verified": False,
            "scope_note": gate.TRUST_BOUNDARY_NOTE,
        },
        "domain_spec": {
            "kind": "finite_orbit_exhaustion",
            "group_order": 4,
            "coverage_mode": coverage_mode,
            "generation_method": "direct_exact",
            "hereditary_closure_proved": True,
            "declared_orbit_count": 1,
            "declared_labeled_count": 1,
            "canonical_orbit_masks": [0],
            "completeness_certificate": cert,
        },
    }


class TestLratCheckerTamperVectors(unittest.TestCase):
    def test_pure_rup_pass_and_step_count(self) -> None:
        res = lrat_checker.verify_lrat_text(
            SAMPLE_CNF,
            SAMPLE_LRAT_PURE_RUP,
            require_pure_rup=True,
            expected_add_steps=3,
        )
        self.assertTrue(res["verified"], res)
        self.assertEqual(res["add_steps"], 3)
        self.assertEqual(res["delete_steps"], 1)
        self.assertEqual(res["rat_steps"], 0)
        self.assertTrue(res["pure_rup_verified"])

    def test_t5_rat_negative_hint_rejected_when_pure_rup_required(self) -> None:
        # Allowed when pure-RUP policy is False
        ok = lrat_checker.verify_lrat_text(SAMPLE_RAT_CNF_NEG, SAMPLE_LRAT_WITH_RAT, require_pure_rup=False)
        self.assertTrue(ok["verified"], ok)
        self.assertEqual(ok["rat_steps"], 1)
        self.assertFalse(ok["pure_rup_verified"])
        # Rejected when trusted pure-RUP policy is True
        bad = lrat_checker.verify_lrat_text(SAMPLE_RAT_CNF_NEG, SAMPLE_LRAT_WITH_RAT, require_pure_rup=True)
        self.assertFalse(bad["verified"])
        self.assertIn("LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY", bad["reason"])

    def test_t6_use_after_delete_rejected(self) -> None:
        tampered = (
            "5 1 0 1 2 0\n"
            "5 d 1 0\n"
            "6 -1 0 3 4 0\n"
            "7 0 1 5 6 0\n"
        )
        res = lrat_checker.verify_lrat_text(SAMPLE_CNF, tampered)
        self.assertFalse(res["verified"])
        self.assertIn("LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE", res["reason"])

    def test_t7_no_empty_clause_rejected(self) -> None:
        tampered = (
            "5 1 0 1 2 0\n"
            "6 -1 0 3 4 0\n"
        )
        res = lrat_checker.verify_lrat_text(SAMPLE_CNF, tampered)
        self.assertFalse(res["verified"])
        self.assertEqual(res["reason"], "LRAT_NO_EMPTY_CLAUSE_DERIVED")

    def test_t8_wrong_add_step_count_rejected(self) -> None:
        res = lrat_checker.verify_lrat_text(SAMPLE_CNF, SAMPLE_LRAT_PURE_RUP, expected_add_steps=4)
        self.assertFalse(res["verified"])
        self.assertIn("LRAT_ADD_STEPS_MISMATCH", res["reason"])

    def test_literal_out_of_range_and_missing_zero_rejected(self) -> None:
        bad_lit = "5 99 0 1 2 0\n7 0 5 0\n"
        r1 = lrat_checker.verify_lrat_text(SAMPLE_CNF, bad_lit)
        self.assertFalse(r1["verified"])
        self.assertIn("LRAT_LITERAL_OUT_OF_RANGE", r1["reason"])

        bad_zero = "5 1 0 1 2\n7 0 5 6 0\n"
        r2 = lrat_checker.verify_lrat_text(SAMPLE_CNF, bad_zero)
        self.assertFalse(r2["verified"])
        self.assertIn("LRAT_MISSING_ZERO_TERMINATOR", r2["reason"])


class TestOrbitGateTrustBoundaryAndConservation(unittest.TestCase):
    def _verify_c4(self, receipt: dict, **kwargs) -> dict:
        bundle = {
            "num_vars": 2,
            "num_clauses": 4,
            "clauses": [[1, 2], [1, -2], [-1, 2], [-1, -2]],
            "cnf_sha256": _sha(SAMPLE_CNF),
        }
        return gate.verify_orbit_exhaustion_receipt(
            receipt,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            cnf_bundle=bundle,
            proof_text=SAMPLE_LRAT_PURE_RUP,
            **kwargs,
        )

    def test_t1_bad_schema_and_t2_63hex_rejected(self) -> None:
        rec = _make_c4_receipt(upstream_sha="a" * 63)
        errs = gate.validate_receipt_schema(rec)
        self.assertIn("INVALID_UPSTREAM_RECEIPT_SHA256", errs)
        rec["schema_version"] = "proofgate.precheck.v999"
        errs2 = gate.validate_receipt_schema(rec)
        self.assertTrue(any(e.startswith("INVALID_SCHEMA_VERSION:") for e in errs2))

    def test_t2_field_stripping_downgrade_blocked_by_trusted_pin(self) -> None:
        pin = "b" * 64
        # Receipt strips upstream_receipt_sha256: internal pass without pin, REJECTED with trusted pin
        rec_stripped = _make_c4_receipt(upstream_sha=None)
        res_no_pin = self._verify_c4(rec_stripped)
        self.assertEqual(res_no_pin["outcome"], "VERIFIED", res_no_pin)
        self.assertEqual(res_no_pin["cert_meta"]["verification_level"], "INTERNAL_CONSISTENCY_PASS")

        res_with_pin = self._verify_c4(rec_stripped, upstream_pin_sha256=pin)
        self.assertEqual(res_with_pin["outcome"], "REJECTED")
        self.assertTrue(any("MISSING_UPSTREAM_RECEIPT_SHA256_FOR_PIN" in r for r in res_with_pin["reasons"]))

    def test_t2_real_upstream_artifact_binding_and_upgrade_level(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            up_file = Path(td) / "upstream_artifact.bin"
            up_file.write_bytes(b"pr93-canonical-payload")
            up_sha = hashlib.sha256(b"pr93-canonical-payload").hexdigest()

            rec_ok = _make_c4_receipt(upstream_sha=up_sha)
            res_ok = self._verify_c4(rec_ok, upstream_pin_sha256=up_sha, upstream_artifact_path=up_file)
            self.assertEqual(res_ok["outcome"], "VERIFIED", res_ok)
            self.assertEqual(res_ok["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")
            self.assertTrue(res_ok["cert_meta"]["upstream_verified"])

            # Tamper artifact bytes on disk -> rejected
            up_file.write_bytes(b"tampered-payload")
            res_bad = self._verify_c4(rec_ok, upstream_pin_sha256=up_sha, upstream_artifact_path=up_file)
            self.assertEqual(res_bad["outcome"], "REJECTED")
            self.assertTrue(any("UPSTREAM_ARTIFACT_PIN_MISMATCH" in r for r in res_bad["reasons"]))

    def test_t10_leaf_conservation_and_exhaustive_open_leaf_rejection(self) -> None:
        # Partial scope: 2 + 1 + 4 = 7 -> valid
        rec_ok = _make_c4_receipt(
            coverage_mode="partial_superset_only",
            certificate_scope="per_leaf_partial",
            certified_leaves=2,
            bnb_only_leaves=1,
            remaining_open_leaves=4,
            total_canonical_leaves=7,
        )
        self.assertEqual(gate.validate_receipt_schema(rec_ok), [])

        # Tampered remaining_open_leaves: 2 + 1 + 5 != 7 -> rejected
        rec_bad = _make_c4_receipt(
            coverage_mode="partial_superset_only",
            certificate_scope="per_leaf_partial",
            certified_leaves=2,
            bnb_only_leaves=1,
            remaining_open_leaves=5,
            total_canonical_leaves=7,
        )
        self.assertTrue(any("LEAF_CONSERVATION_MISMATCH" in e for e in gate.validate_receipt_schema(rec_bad)))
        res_bad = self._verify_c4(rec_bad)
        self.assertEqual(res_bad["outcome"], "REJECTED")
        self.assertTrue(any("LEAF_CONSERVATION_MISMATCH" in r for r in res_bad["reasons"]))

        # Stripping remaining_open_leaves when certified + bnb < total -> also caught by conservation
        rec_strip = _make_c4_receipt(
            coverage_mode="partial_superset_only",
            certificate_scope="per_leaf_partial",
            certified_leaves=2,
            bnb_only_leaves=1,
            remaining_open_leaves=None,
            total_canonical_leaves=7,
        )
        self.assertTrue(any("LEAF_CONSERVATION_MISMATCH" in e for e in gate.validate_receipt_schema(rec_strip)))

        # Exhaustive mode with remaining_open_leaves > 0 -> rejected
        rec_exh_open = _make_c4_receipt(
            coverage_mode="exhaustive",
            certificate_scope="exhaustive_missing_orbit",
            certified_leaves=6,
            bnb_only_leaves=0,
            remaining_open_leaves=1,
            total_canonical_leaves=7,
        )
        self.assertTrue(any("OPEN_LEAVES_REMAIN_FOR_EXHAUSTIVE" in e for e in gate.validate_receipt_schema(rec_exh_open)))
        res_exh_open = self._verify_c4(rec_exh_open)
        self.assertEqual(res_exh_open["outcome"], "REJECTED")
        self.assertTrue(any("OPEN_LEAVES_REMAIN_FOR_EXHAUSTIVE" in r for r in res_exh_open["reasons"]))

    def test_cli_check_orbit_verify_with_builtin_lrat_and_trusted_flags(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            cnf_p = tdir / "missing.cnf"
            lrat_p = tdir / "proof.lrat"
            up_p = tdir / "upstream.xz"
            rec_p = tdir / "receipt.json"
            adp_p = tdir / "adapter.py"

            cnf_p.write_text(SAMPLE_CNF, encoding="ascii")
            lrat_p.write_text(SAMPLE_LRAT_PURE_RUP, encoding="ascii")
            up_p.write_bytes(b"upstream-xz-bytes")
            up_sha = hashlib.sha256(b"upstream-xz-bytes").hexdigest()

            rec = _make_c4_receipt(
                upstream_sha=up_sha,
                certified_leaves=7,
                bnb_only_leaves=0,
                remaining_open_leaves=0,
                total_canonical_leaves=7,
            )
            rec_p.write_text(json.dumps(rec), encoding="utf-8")
            adp_p.write_text(
                "def build_domain_adapter():\n"
                "    return {\n"
                "        'group_order': 4,\n"
                "        'is_valid_fn': lambda m: m == 0,\n"
                "        'canonical_and_stab_fn': lambda m: (0, 4),\n"
                "        'expand_orbits_fn': lambda reps: list(reps),\n"
                "        'build_missing_orbit_cnf_fn': lambda masks: {\n"
                "            'num_vars': 2, 'num_clauses': 4,\n"
                "            'clauses': [[1, 2], [1, -2], [-1, 2], [-1, -2]],\n"
                f"            'cnf_sha256': '{_sha(SAMPLE_CNF)}',\n"
                "        },\n"
                "    }\n",
                encoding="utf-8",
            )

            proc = subprocess.run(
                [
                    sys.executable, "-m", "proofgate.cli", "check-orbit", "--verify",
                    "--receipt", str(rec_p),
                    "--adapter", str(adp_p),
                    "--cnf", str(cnf_p),
                    "--proof", str(lrat_p),
                    "--upstream-pin", up_sha,
                    "--upstream-artifact", str(up_p),
                    "--require-pure-rup",
                    "--expected-add-steps", "3",
                ],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            out = json.loads(proc.stdout)
            self.assertEqual(out["outcome"], "VERIFIED")
            self.assertEqual(out["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")
            self.assertTrue(out["cert_meta"]["builtin_lrat"])
            self.assertEqual(out["cert_meta"]["lrat_add_steps"], 3)

            # Wrong --expected-add-steps -> exit 2
            proc_bad = subprocess.run(
                [
                    sys.executable, "-m", "proofgate.cli", "check-orbit", "--verify",
                    "--receipt", str(rec_p),
                    "--adapter", str(adp_p),
                    "--cnf", str(cnf_p),
                    "--proof", str(lrat_p),
                    "--expected-add-steps", "99",
                ],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 2)
            out_bad = json.loads(proc_bad.stdout)
            self.assertEqual(out_bad["outcome"], "REJECTED")
            self.assertTrue(any("LRAT_ADD_STEPS_MISMATCH" in r for r in out_bad["reasons"]))


if __name__ == "__main__":
    unittest.main()
