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

    def test_literal_out_of_range_bva_extension_and_missing_zero(self) -> None:
        bad_lit = "5 99 0 1 2 0\n7 0 5 0\n"
        r1_rup = lrat_checker.verify_lrat_text(SAMPLE_CNF, bad_lit, require_pure_rup=True)
        self.assertFalse(r1_rup["verified"])
        self.assertIn("LRAT_LITERAL_OUT_OF_RANGE", r1_rup["reason"])
        r1_rat = lrat_checker.verify_lrat_text(SAMPLE_CNF, bad_lit)
        self.assertFalse(r1_rat["verified"])
        huge_lit = "5 10000001 0 0\n"
        r_huge = lrat_checker.verify_lrat_text(SAMPLE_CNF, huge_lit)
        self.assertFalse(r_huge["verified"])
        self.assertIn("LRAT_LITERAL_OUT_OF_RANGE", r_huge["reason"])
        bva_valid = "5 99 -1 0 0\n6 -99 -1 0 -5 3 4 0\n7 -1 0 5 6 0\n8 1 0 1 2 0\n9 0 7 8 0\n"
        r_bva = lrat_checker.verify_lrat_text(SAMPLE_CNF, bva_valid)
        self.assertTrue(r_bva["verified"], r_bva)
        self.assertEqual(r_bva["rat_steps"], 2)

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



    def test_k2_drat_format_downgrade_blocked_when_lrat_policy_requested(self) -> None:
        sample_drat = "0\n"
        rec = _make_c4_receipt(proof_text=sample_drat, upstream_sha="a" * 64)
        rec["domain_spec"]["completeness_certificate"]["format"] = "drat"
        rec["domain_spec"]["completeness_certificate"]["verifier_cmd"] = "drat-trim"
        res_rup = self._verify_c4(rec, upstream_pin_sha256="a" * 64, require_pure_rup=True)
        self.assertEqual(res_rup["outcome"], "REJECTED")
        self.assertNotEqual(res_rup["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")
        self.assertTrue(any("LRAT_FORMAT_REQUIRED_FOR_POLICY" in r for r in res_rup["reasons"]))

        res_steps = self._verify_c4(rec, upstream_pin_sha256="a" * 64, expected_add_steps=3)
        self.assertEqual(res_steps["outcome"], "REJECTED")
        self.assertTrue(any("LRAT_FORMAT_REQUIRED_FOR_POLICY" in r for r in res_steps["reasons"]))

    def test_k3_missing_proof_offline_fallback_blocked_when_lrat_policy_requested(self) -> None:
        rec = _make_c4_receipt(upstream_sha="b" * 64)
        bundle = {
            "num_vars": 2,
            "num_clauses": 4,
            "clauses": [[1, 2], [1, -2], [-1, 2], [-1, -2]],
            "cnf_sha256": _sha(SAMPLE_CNF),
        }
        res = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            cnf_bundle=bundle,
            proof_text=None,
            exact_valid_space_masks={0},
            expand_orbits_fn=lambda reps: list(reps),
            upstream_pin_sha256="b" * 64,
            require_pure_rup=True,
            expected_add_steps=999,
        )
        self.assertEqual(res["outcome"], "REJECTED")
        self.assertNotEqual(res["cert_meta"]["verification_level"], "UPSTREAM_AND_POLICY_VERIFIED")
        self.assertTrue(any("PROOF_REQUIRED_FOR_LRAT_POLICY" in r for r in res["reasons"]))

    def test_k4_utf8_comment_in_cnf_verified_and_bad_bytes_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            utf8_cnf = "c Erdos-643 UTF-8 comment: \u0151\u00fc\u015f\u011f\n" + SAMPLE_CNF
            cnf_p = tdir / "utf8.cnf"
            lrat_p = tdir / "proof.lrat"
            cnf_p.write_text(utf8_cnf, encoding="utf-8")
            lrat_p.write_text(SAMPLE_LRAT_PURE_RUP, encoding="utf-8")
            cnf_sha = hashlib.sha256(cnf_p.read_bytes()).hexdigest()
            rec = _make_c4_receipt(cnf_text=SAMPLE_CNF, proof_text=SAMPLE_LRAT_PURE_RUP)
            rec["domain_spec"]["completeness_certificate"]["cnf_sha256"] = cnf_sha
            bundle = {
                "num_vars": 2,
                "num_clauses": 4,
                "clauses": [[1, 2], [1, -2], [-1, 2], [-1, -2]],
                "cnf_sha256": cnf_sha,
            }
            res = gate.verify_orbit_exhaustion_receipt(
                rec,
                group_order_expected=4,
                is_valid_fn=lambda m: m == 0,
                canonical_and_stab_fn=lambda m: (0, 4),
                cnf_bundle=bundle,
                cnf_path=cnf_p,
                proof_path=lrat_p,
                require_pure_rup=True,
                expected_add_steps=3,
            )
            self.assertEqual(res["outcome"], "VERIFIED", res)

            bad_p = tdir / "bad.lrat"
            bad_p.write_bytes(b"\xff\xfe5 0 1 2 0\n")
            rec_bad = _make_c4_receipt(cnf_text=SAMPLE_CNF, proof_text=SAMPLE_LRAT_PURE_RUP)
            rec_bad["domain_spec"]["completeness_certificate"]["cnf_sha256"] = cnf_sha
            rec_bad["domain_spec"]["completeness_certificate"]["proof_sha256"] = hashlib.sha256(bad_p.read_bytes()).hexdigest()
            res_bad = gate.verify_orbit_exhaustion_receipt(
                rec_bad,
                group_order_expected=4,
                is_valid_fn=lambda m: m == 0,
                canonical_and_stab_fn=lambda m: (0, 4),
                cnf_bundle=bundle,
                cnf_path=cnf_p,
                proof_path=bad_p,
            )
            self.assertEqual(res_bad["outcome"], "REJECTED")
            self.assertTrue(any("UNREADABLE_OR_INVALID_UTF8_PROOF_INPUT" in r for r in res_bad["reasons"]))

    def test_k5_leaf_partition_without_total_canonical_leaves_rejected(self) -> None:
        rec = _make_c4_receipt(
            coverage_mode="partial_superset_only",
            certificate_scope="per_leaf_partial",
            certified_leaves=2,
            bnb_only_leaves=1,
            remaining_open_leaves=5,
            total_canonical_leaves=None,
        )
        errs = gate.validate_receipt_schema(rec)
        self.assertIn("MISSING_TOTAL_CANONICAL_LEAVES_FOR_LEAF_PARTITION", errs)
        res = self._verify_c4(rec)
        self.assertEqual(res["outcome"], "REJECTED")
        self.assertTrue(any("MISSING_TOTAL_CANONICAL_LEAVES_FOR_LEAF_PARTITION" in r for r in res["reasons"]))



    def test_k6_trailing_rat_or_garbage_after_empty_clause_rejected(self) -> None:
        tampered = SAMPLE_LRAT_PURE_RUP + "8 -2 0 -999 0\nMALFORMED_TRAILING_LINE\n"
        res = lrat_checker.verify_lrat_text(
            SAMPLE_CNF,
            tampered,
            require_pure_rup=True,
            expected_add_steps=3,
        )
        self.assertFalse(res["verified"])

    def test_k7_tautology_with_deleted_or_unknown_hint_rejected(self) -> None:
        tampered_rup = (
            "5 1 0 1 2 0\n"
            "5 d 1 0\n"
            "6 2 -2 0 1 999999 0\n"
            "7 -1 0 3 4 0\n"
            "8 0 5 7 0\n"
        )
        res = lrat_checker.verify_lrat_text(SAMPLE_CNF, tampered_rup, require_pure_rup=True)
        self.assertFalse(res["verified"])
        self.assertIn("LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE", res["reason"])

    def test_k8_json_schema_enforces_hex64_pattern_and_exhaustive_zero_open_leaves(self) -> None:
        schema_path = Path(gate.__file__).resolve().parent / "schemas" / "orbit_exhaustion_receipt.v2.2.schema.json"
        schema = json.loads(schema_path.read_text(encoding="utf-8"))
        cert_props = schema["properties"]["domain_spec"]["properties"]["completeness_certificate"]["properties"]
        for sha_field in ("cnf_sha256", "proof_sha256", "lrat_sha256", "upstream_receipt_sha256"):
            self.assertEqual(cert_props[sha_field].get("pattern"), "^[0-9a-f]{64}")
        ds_then = schema["properties"]["domain_spec"]["allOf"][0]["then"]["properties"]["completeness_certificate"]["properties"]
        self.assertEqual(ds_then["bnb_only_leaves"]["maximum"], 0)
        self.assertEqual(ds_then["remaining_open_leaves"]["maximum"], 0)
        bad_hex = _make_c4_receipt(upstream_sha="Z" * 64)
        self.assertIn("INVALID_UPSTREAM_RECEIPT_SHA256", gate.validate_receipt_schema(bad_hex))
        bad_open = _make_c4_receipt(
            coverage_mode="exhaustive",
            certificate_scope="exhaustive_missing_orbit",
            certified_leaves=2,
            bnb_only_leaves=0,
            remaining_open_leaves=5,
            total_canonical_leaves=7,
        )
        self.assertTrue(any("OPEN_LEAVES_REMAIN_FOR_EXHAUSTIVE" in e for e in gate.validate_receipt_schema(bad_open)))
        try:
            import jsonschema
        except ImportError:
            jsonschema = None
        if jsonschema is not None:
            with self.assertRaises(jsonschema.ValidationError):
                jsonschema.validate(bad_hex, schema)
            with self.assertRaises(jsonschema.ValidationError):
                jsonschema.validate(bad_open, schema)



    def test_k9_trusted_policy_never_bypassed_by_bounded_replay_or_stripped_certificate(self) -> None:
        # K9a: --replay-from-adapter (expected_full_orbits) must NOT bypass --upstream-pin or LRAT policy
        rec_forged = _make_c4_receipt(upstream_sha="0" * 64)
        res_replay = gate.verify_orbit_exhaustion_receipt(
            rec_forged,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            expected_full_orbits={0},
            upstream_pin_sha256="f" * 64,
            require_pure_rup=True,
            expected_add_steps=99999,
        )
        self.assertEqual(res_replay["outcome"], "REJECTED")
        self.assertEqual(res_replay["exit_code"], 2)

        # K9b: Stripping completeness_certificate in sampled/INCOMPLETE mode must NOT bypass --upstream-pin
        rec_stripped = _make_c4_receipt(coverage_mode="sampled", certificate_scope="per_leaf_partial")
        del rec_stripped["domain_spec"]["completeness_certificate"]
        res_stripped = gate.verify_orbit_exhaustion_receipt(
            rec_stripped,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            upstream_pin_sha256="f" * 64,
        )
        self.assertEqual(res_stripped["outcome"], "REJECTED")
        self.assertIn("MISSING_COMPLETENESS_CERTIFICATE_FOR_TRUSTED_POLICY", res_stripped["reasons"])

    def test_k10_rat_rup_prefix_unit_propagation_matches_c_lrat_check(self) -> None:
        # Valid UNSAT CNF + RAT step where rup_prefix=[1] derives unit +2 under ~C={-1},
        # and resolvent with clause 2=(-1 -2 3) already negates -2 -> +2 (verified RC=0 by C lrat-check).
        cnf_rat_prefix = (
            "p cnf 3 6\n"
            "1 2 0\n"
            "-1 -2 3 0\n"
            "-1 -3 0\n"
            "-2 -3 0\n"
            "-2 3 0\n"
            "-1 2 0\n"
        )
        lrat_rat_prefix = (
            "7 1 0 1 -2 5 -3 4 -6 1 0\n"
            "8 2 0 7 6 0\n"
            "9 3 0 8 5 0\n"
            "10 0 8 9 4 0\n"
        )
        res = lrat_checker.verify_lrat_text(cnf_rat_prefix, lrat_rat_prefix, require_pure_rup=False)
        self.assertTrue(res["verified"], res)
        self.assertEqual(res["rat_steps"], 1)
        self.assertEqual(res["add_steps"], 4)

        # Still rejects deleted/unknown sub_hint even when resolvent is already conflicted by rup_prefix
        bad_del_subhint = (
            "7 1 0 1 -2 5 -3 4 -6 999999 0\n"
            "8 2 0 7 6 0\n"
            "9 3 0 8 5 0\n"
            "10 0 8 9 4 0\n"
        )
        res_bad = lrat_checker.verify_lrat_text(cnf_rat_prefix, bad_del_subhint, require_pure_rup=False)
        self.assertFalse(res_bad["verified"])
        self.assertIn("LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE", res_bad["reason"])

    def test_k11_total_canonical_leaves_without_leaf_partition_rejected(self) -> None:
        rec_no_parts = _make_c4_receipt(total_canonical_leaves=1000)
        errs = gate.validate_receipt_schema(rec_no_parts)
        self.assertIn("MISSING_LEAF_PARTITION_FOR_TOTAL_CANONICAL_LEAVES", errs)
        res = self._verify_c4(rec_no_parts)
        self.assertEqual(res["outcome"], "REJECTED")
        self.assertTrue(any("MISSING_LEAF_PARTITION_FOR_TOTAL_CANONICAL_LEAVES" in r for r in res["reasons"]))

    def test_k12_builtin_lrat_without_proof_never_falls_back_to_fake_proof_offline_pass(self) -> None:
        rec_fake_proof = _make_c4_receipt(proof_text="COMPLETELY_FAKE_NOT_EVEN_LRAT")
        bundle = {
            "num_vars": 2,
            "num_clauses": 4,
            "clauses": [[1, 2], [1, -2], [-1, 2], [-1, -2]],
            "cnf_sha256": _sha(SAMPLE_CNF),
        }
        res = gate.verify_orbit_exhaustion_receipt(
            rec_fake_proof,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            expand_orbits_fn=lambda reps: [0],
            build_missing_orbit_cnf_fn=lambda masks: bundle,
            exact_valid_space_masks={0},
            proof_text=None,
        )
        self.assertNotEqual(res["outcome"], "VERIFIED")
        self.assertEqual(res["exit_code"], 2)
        self.assertTrue(any("PROOF_REQUIRED_FOR_BUILTIN_LRAT" in r for r in res["reasons"]))



    def test_k13_top_level_schema_and_counterexample_status_never_fail_open_on_verify(self) -> None:
        bad_schema_rec = {
            "schema_version": "proofgate.precheck.v999",
            "claim_id": "",
            "status": "HACKED_STATUS",
            "qed_accept_allowed": False,
            "domain_spec": {
                "kind": "finite_orbit_exhaustion",
                "group_order": 4,
                "coverage_mode": "HACKED_MODE",
                "generation_method": "HACKED_GEN",
                "hereditary_closure_proved": "NOT_A_BOOL",
                "declared_orbit_count": 1,
                "declared_labeled_count": 1,
                "canonical_orbit_masks": [0],
            },
        }
        res_bad = gate.verify_orbit_exhaustion_receipt(
            bad_schema_rec,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
        )
        self.assertEqual(res_bad["outcome"], "REJECTED")
        self.assertEqual(res_bad["exit_code"], 2)
        self.assertTrue(any(r.startswith("INVALID_SCHEMA_VERSION:") for r in res_bad["reasons"]))
        self.assertIn("MISSING_CLAIM_ID", res_bad["reasons"])
        self.assertTrue(any(r.startswith("INVALID_STATUS:") for r in res_bad["reasons"]))

        bad_ce = _make_c4_receipt(
            certified_leaves=1,
            bnb_only_leaves=1,
            remaining_open_leaves=99,
            total_canonical_leaves=7,
        )
        bad_ce["status"] = "COUNTEREXAMPLE_FOUND"
        res_ce = gate.verify_orbit_exhaustion_receipt(
            bad_ce,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
        )
        self.assertEqual(res_ce["outcome"], "REJECTED")
        self.assertEqual(res_ce["exit_code"], 2)
        self.assertTrue(any("LEAF_CONSERVATION_MISMATCH" in r for r in res_ce["reasons"]))

    def test_k14_comment_smuggling_and_non_ascii_digits_rejected_matching_c_lrat_check(self) -> None:
        for sep_code in (0x0D, 0x0C, 0x85, 0x2028):
            smuggled = "5 1 0 1 2 0\n6 -1 0 3 4 0\nc comment" + chr(sep_code) + "7 0 5 6 0\n"
            res_s = lrat_checker.verify_lrat_text(SAMPLE_CNF, smuggled)
            self.assertFalse(res_s["verified"], hex(sep_code))

        crlf_lrat = SAMPLE_LRAT_PURE_RUP.replace("\n", "\r\n")
        res_crlf = lrat_checker.verify_lrat_text(SAMPLE_CNF, crlf_lrat, require_pure_rup=True, expected_add_steps=3)
        self.assertTrue(res_crlf["verified"], res_crlf)

        unicode_digit_lrat = chr(0xFF15) + " 1 0 1 2 0\n6 -1 0 3 4 0\n7 0 5 6 0\n"
        res_u = lrat_checker.verify_lrat_text(SAMPLE_CNF, unicode_digit_lrat)
        self.assertFalse(res_u["verified"])

    def test_k15_forged_lrat_sha256_rejected_and_standalone_gate_cli_flags_work(self) -> None:
        rec_forged_lrat_sha = _make_c4_receipt()
        rec_forged_lrat_sha["domain_spec"]["completeness_certificate"]["lrat_sha256"] = "0" * 64
        errs = gate.validate_receipt_schema(rec_forged_lrat_sha)
        self.assertTrue(any("LRAT_SHA256_PROOF_MISMATCH" in e for e in errs))
        res = self._verify_c4(rec_forged_lrat_sha)
        self.assertEqual(res["outcome"], "REJECTED")
        self.assertTrue(any("LRAT_SHA256_PROOF_MISMATCH" in r for r in res["reasons"]))

        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            cnf_p = tdir / "missing.cnf"
            lrat_p = tdir / "proof.lrat"
            rec_p = tdir / "receipt.json"
            adp_p = tdir / "adapter.py"
            cnf_p.write_text(SAMPLE_CNF, encoding="utf-8")
            lrat_p.write_text(SAMPLE_LRAT_PURE_RUP, encoding="utf-8")
            rec_ok = _make_c4_receipt(upstream_sha="c" * 64)
            rec_p.write_text(json.dumps(rec_ok), encoding="utf-8")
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
            rc_ok = gate.cli_main([
                "verify",
                "--receipt", str(rec_p),
                "--adapter", str(adp_p),
                "--cnf", str(cnf_p),
                "--proof", str(lrat_p),
                "--upstream-pin", "c" * 64,
                "--require-pure-rup",
                "--expected-add-steps", "3",
            ])
            self.assertEqual(rc_ok, 0)
            rc_bad = gate.cli_main([
                "verify",
                "--receipt", str(rec_p),
                "--adapter", str(adp_p),
                "--cnf", str(cnf_p),
                "--proof", str(lrat_p),
                "--upstream-pin", "d" * 64,
            ])
            self.assertEqual(rc_bad, 2)



    def test_atk27_unknown_keys_incomplete_fail_closed_and_drat_lrat_sha_mismatch(self) -> None:
        # ATK-27C: unknown root and domain_spec keys rejected
        rec_extra = _make_c4_receipt()
        rec_extra["forged_root_semantic_verified"] = True
        rec_extra["domain_spec"]["forged_domain_extra"] = "bypass"
        errs_extra = gate.validate_receipt_schema(rec_extra)
        self.assertTrue(any(e.startswith("UNKNOWN_RECEIPT_KEYS:") for e in errs_extra))
        self.assertTrue(any(e.startswith("UNKNOWN_DOMAIN_SPEC_KEYS:") for e in errs_extra))

        # ATK-27A2: schema-valid INCOMPLETE receipt without or with partial cert never exits 0 / VERIFIED
        rec_inc = _make_c4_receipt(coverage_mode="partial_superset_only", certificate_scope="per_leaf_partial")
        res_inc_cert = self._verify_c4(rec_inc)
        self.assertEqual(res_inc_cert["outcome"], "INCOMPLETE_VERIFIED_PARTIAL")
        self.assertEqual(res_inc_cert["exit_code"], 2)

        del rec_inc["domain_spec"]["completeness_certificate"]
        res_inc_nocert = gate.verify_orbit_exhaustion_receipt(
            rec_inc,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
        )
        self.assertEqual(res_inc_nocert["outcome"], "INCOMPLETE_UNPROVED")
        self.assertEqual(res_inc_nocert["exit_code"], 2)

        # ATK-27D: offline exact_valid_space_masks without proof never validates fake proof_sha256
        rec_fake_drat = _make_c4_receipt(proof_text="FAKE_DRAT_BYTES")
        rec_fake_drat["domain_spec"]["completeness_certificate"]["format"] = "drat"
        rec_fake_drat["domain_spec"]["completeness_certificate"]["verifier_cmd"] = "drat-trim -L"
        bundle = {
            "num_vars": 2,
            "num_clauses": 4,
            "clauses": [[1, 2], [1, -2], [-1, 2], [-1, -2]],
            "cnf_sha256": _sha(SAMPLE_CNF),
        }
        res_27d = gate.verify_orbit_exhaustion_receipt(
            rec_fake_drat,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            cnf_bundle=bundle,
            exact_valid_space_masks={0},
            expand_orbits_fn=lambda reps: [0],
            proof_text=None,
        )
        self.assertEqual(res_27d["outcome"], "UNVERIFIABLE_LOCAL_DATA")
        self.assertEqual(res_27d["exit_code"], 2)
        self.assertTrue(any("PROOF_ARTIFACT_NOT_PROVIDED" in r for r in res_27d["reasons"]))



    def test_k16_k17_full_320_cell_cartesian_policy_and_verification_level_matrix(self) -> None:
        """Exhaustive 320-cell matrix: (drat, lrat_rup, lrat_rat, lrat_ext) x proof_mode x require_pure_rup x expected_add_steps x upstream_pin."""
        drat_bin = gate.find_binary("drat-trim")
        lrat_bin = gate.find_binary("lrat-check")
        pin = "d" * 64
        sample_drat = "1 0\n0\n"

        rat_info = lrat_checker.verify_lrat_text(SAMPLE_RAT_CNF_NEG, SAMPLE_LRAT_WITH_RAT, require_pure_rup=False)
        self.assertTrue(rat_info["verified"], rat_info)
        fmt_specs = [
            ("drat", "drat", "drat-trim", SAMPLE_CNF, sample_drat, 1, False),
            ("lrat_rup", "lrat", "builtin-lrat", SAMPLE_CNF, SAMPLE_LRAT_PURE_RUP, 3, True),
            ("lrat_rat", "lrat", "builtin-lrat", SAMPLE_RAT_CNF_NEG, SAMPLE_LRAT_WITH_RAT, int(rat_info["add_steps"]), False),
            ("lrat_ext", "lrat", "lrat-check", SAMPLE_CNF, SAMPLE_LRAT_PURE_RUP, 3, True),
        ]
        proof_modes = (
            "proof_only",
            "replay_from_adapter_no_proof",
            "exact_space_no_proof",
            "proof_plus_replay_from_adapter",
            "neither_proof_nor_replay",
        )

        checked_cells = 0
        for label, fmt, vcmd, cnf_txt, prf_txt, true_steps, is_pure_rup in fmt_specs:
            parsed_cnf, cnf_err = lrat_checker.parse_dimacs_cnf(cnf_txt)
            self.assertIsNone(cnf_err)
            if parsed_cnf is None:
                self.fail("parsed_cnf is None")
            cnf_sha = _sha(cnf_txt)
            prf_sha = _sha(prf_txt)
            bundle = {
                "num_vars": parsed_cnf["num_vars"],
                "num_clauses": parsed_cnf["num_clauses"],
                "clauses": [list(parsed_cnf["clauses"][i]) for i in range(1, parsed_cnf["num_clauses"] + 1)],
                "cnf_sha256": cnf_sha,
            }
            for pmode in proof_modes:
                for req_rup in (False, True):
                    for step_case in (None, "match", 999, 0):
                        exp_steps = true_steps if step_case == "match" else step_case
                        for use_pin in (False, True):
                            checked_cells += 1
                            rec = _make_c4_receipt(
                                cnf_text=cnf_txt,
                                proof_text=prf_txt,
                                upstream_sha=pin if use_pin else None,
                            )
                            rec["domain_spec"]["completeness_certificate"]["format"] = fmt
                            rec["domain_spec"]["completeness_certificate"]["verifier_cmd"] = vcmd
                            rec["domain_spec"]["completeness_certificate"]["cnf_sha256"] = cnf_sha
                            rec["domain_spec"]["completeness_certificate"]["proof_sha256"] = prf_sha

                            has_proof = pmode in ("proof_only", "proof_plus_replay_from_adapter")
                            has_replay = pmode in ("replay_from_adapter_no_proof", "proof_plus_replay_from_adapter")
                            has_exact_space = pmode == "exact_space_no_proof"

                            res = gate.verify_orbit_exhaustion_receipt(
                                rec,
                                group_order_expected=4,
                                is_valid_fn=lambda m: m == 0,
                                canonical_and_stab_fn=lambda m: (0, 4),
                                expand_orbits_fn=lambda reps: list(reps),
                                cnf_bundle=bundle,
                                expected_full_orbits={0} if has_replay else None,
                                exact_valid_space_masks={0} if has_exact_space else None,
                                proof_text=prf_txt if has_proof else None,
                                upstream_pin_sha256=pin if use_pin else None,
                                require_pure_rup=req_rup,
                                expected_add_steps=exp_steps,
                            )
                            ctx = f"cell=({label},{pmode},rup={req_rup},steps={exp_steps},pin={use_pin}) -> {res}"
                            reasons_joined = " | ".join(res.get("reasons", []))
                            vlevel = res.get("cert_meta", {}).get("verification_level")
                            policy_req = req_rup or (exp_steps is not None)

                            if exp_steps == 0:
                                self.assertEqual(res["outcome"], "REJECTED", ctx)
                                self.assertIn("INVALID_EXPECTED_ADD_STEPS_POLICY:0", reasons_joined, ctx)
                            elif policy_req and fmt != "lrat":
                                self.assertEqual(res["outcome"], "REJECTED", ctx)
                                self.assertIn("LRAT_FORMAT_REQUIRED_FOR_POLICY:fmt=drat", reasons_joined, ctx)
                            elif policy_req and not has_proof:
                                self.assertEqual(res["outcome"], "REJECTED", ctx)
                                self.assertIn("PROOF_REQUIRED_FOR_LRAT_POLICY", reasons_joined, ctx)
                            elif has_proof and fmt == "lrat":
                                if req_rup and not is_pure_rup:
                                    self.assertEqual(res["outcome"], "REJECTED", ctx)
                                    self.assertIn("LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY", reasons_joined, ctx)
                                elif exp_steps == 999:
                                    self.assertEqual(res["outcome"], "REJECTED", ctx)
                                    self.assertIn(f"LRAT_ADD_STEPS_MISMATCH:expected=999,got={true_steps}", reasons_joined, ctx)
                                elif vcmd == "lrat-check" and lrat_bin is None:
                                    self.assertEqual(res["outcome"], "UNVERIFIABLE_LOCAL_DATA", ctx)
                                    self.assertIn("VERIFIER_BINARY_UNAVAILABLE:lrat-check", reasons_joined, ctx)
                                else:
                                    self.assertEqual(res["outcome"], "VERIFIED", ctx)
                            elif has_proof and fmt == "drat":
                                if drat_bin is not None:
                                    self.assertEqual(res["outcome"], "VERIFIED", ctx)
                                else:
                                    self.assertEqual(res["outcome"], "UNVERIFIABLE_LOCAL_DATA", ctx)
                                    self.assertIn("VERIFIER_BINARY_UNAVAILABLE:drat-trim", reasons_joined, ctx)
                            else:
                                if has_replay:
                                    self.assertEqual(res["outcome"], "VERIFIED", ctx)
                                else:
                                    self.assertEqual(res["outcome"], "UNVERIFIABLE_LOCAL_DATA", ctx)
                                    expected_unver_code = (
                                        "PROOF_REQUIRED_FOR_BUILTIN_LRAT"
                                        if vcmd == "builtin-lrat"
                                        else "PROOF_ARTIFACT_NOT_PROVIDED"
                                    )
                                    self.assertIn(expected_unver_code, reasons_joined, ctx)

                            expect_live_proof = (
                                res["outcome"] == "VERIFIED"
                                and has_proof
                                and (
                                    vcmd == "builtin-lrat"
                                    or (vcmd == "lrat-check" and lrat_bin is not None)
                                    or (fmt == "drat" and drat_bin is not None)
                                )
                            )
                            self.assertEqual(bool(res.get("cert_meta", {}).get("live_proof_verified")), expect_live_proof, ctx)
                            if expect_live_proof and use_pin:
                                self.assertEqual(vlevel, "UPSTREAM_AND_POLICY_VERIFIED", ctx)
                            else:
                                self.assertEqual(vlevel, "INTERNAL_CONSISTENCY_PASS", ctx)

        self.assertEqual(checked_cells, 320)

    def test_k16_k18_replay_from_adapter_never_masks_tamper_and_external_utf8_guard(self) -> None:
        c4_bundle = {
            "num_vars": 2,
            "num_clauses": 4,
            "clauses": [[1, 2], [1, -2], [-1, 2], [-1, -2]],
            "cnf_sha256": _sha(SAMPLE_CNF),
        }
        rec_leaf_bad = _make_c4_receipt(certified_leaves=2, total_canonical_leaves=999)
        res_leaf_bad = self._verify_c4(rec_leaf_bad, expected_full_orbits={0})
        self.assertEqual(res_leaf_bad["outcome"], "REJECTED")
        self.assertTrue(any("LEAF_CONSERVATION_MISMATCH" in r for r in res_leaf_bad["reasons"]))

        rec_ok = _make_c4_receipt()
        res_forged_prf = gate.verify_orbit_exhaustion_receipt(
            rec_ok,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            cnf_bundle=c4_bundle,
            expected_full_orbits={0},
            proof_text="FORGED_PROOF_BYTES",
        )
        self.assertEqual(res_forged_prf["outcome"], "REJECTED")
        self.assertTrue(any("PROOF_SHA256_MISMATCH" in r for r in res_forged_prf["reasons"]))

        # Even without cnf_bundle/cnf_path, replay_from_adapter + require_pure_rup without proof MUST reject
        res_no_cnf_pol = gate.verify_orbit_exhaustion_receipt(
            _make_c4_receipt(),
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            expected_full_orbits=[0],
            require_pure_rup=True,
        )
        self.assertEqual(res_no_cnf_pol["outcome"], "REJECTED")
        self.assertTrue(any("PROOF_REQUIRED_FOR_LRAT_POLICY" in r for r in res_no_cnf_pol["reasons"]))

        # Without cnf_bundle on exhaustive receipt with cert, missing CNF binding rejects even under replay
        pin_p = "b" * 64
        res_replay_no_bundle = gate.verify_orbit_exhaustion_receipt(
            _make_c4_receipt(upstream_sha=pin_p),
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            expected_full_orbits=[0],
            upstream_pin_sha256=pin_p,
        )
        self.assertEqual(res_replay_no_bundle["outcome"], "REJECTED")
        self.assertTrue(any("MISSING_ORBIT_CNF_BINDING_REQUIRED" in r for r in res_replay_no_bundle["reasons"]))

        # With cnf_bundle bound, replay + upstream_pin without proof passes as INTERNAL_CONSISTENCY_PASS
        res_replay_pin_no_prf = gate.verify_orbit_exhaustion_receipt(
            _make_c4_receipt(upstream_sha=pin_p),
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            cnf_bundle=c4_bundle,
            expected_full_orbits=[0],
            upstream_pin_sha256=pin_p,
        )
        self.assertEqual(res_replay_pin_no_prf["outcome"], "VERIFIED", res_replay_pin_no_prf)
        self.assertEqual(res_replay_pin_no_prf["cert_meta"]["verification_level"], "INTERNAL_CONSISTENCY_PASS")
        self.assertFalse(res_replay_pin_no_prf["cert_meta"]["live_proof_verified"])

        rec_no_cert = _make_c4_receipt()
        rec_no_cert["domain_spec"].pop("completeness_certificate", None)
        res_no_cert_prf = gate.verify_orbit_exhaustion_receipt(
            rec_no_cert,
            group_order_expected=4,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 4),
            expected_full_orbits={0},
            proof_text=SAMPLE_LRAT_PURE_RUP,
        )
        self.assertEqual(res_no_cert_prf["outcome"], "REJECTED")
        self.assertTrue(any("MISSING_COMPLETENESS_CERTIFICATE_FOR_PROOF_OR_CNF" in r for r in res_no_cert_prf["reasons"]))

        if gate.find_binary("cake_lpr") is None:
            pin_c = "c" * 64
            rec_cake = _make_c4_receipt(upstream_sha=pin_c)
            rec_cake["domain_spec"]["completeness_certificate"]["verifier_cmd"] = "cake_lpr"
            res_cake = self._verify_c4(rec_cake, expected_full_orbits=[0], upstream_pin_sha256=pin_c)
            self.assertEqual(res_cake["outcome"], "UNVERIFIABLE_LOCAL_DATA", res_cake)
            self.assertEqual(res_cake["cert_meta"]["verification_level"], "INTERNAL_CONSISTENCY_PASS")

        res_bad_orbits = self._verify_c4(_make_c4_receipt(), expected_full_orbits=[True])
        self.assertEqual(res_bad_orbits["outcome"], "REJECTED")
        self.assertIn("INVALID_EXPECTED_FULL_ORBITS_FROM_ADAPTER", res_bad_orbits["reasons"])

        # K18: External verifier non-UTF-8 proof_path fails closed cleanly without UnicodeDecodeError
        if gate.find_binary("lrat-check") is not None:
            with tempfile.TemporaryDirectory() as td:
                bad_bytes = b"\xff\xfe\x00\x81"
                p_bad = Path(td) / "bad.lrat"
                p_bad.write_bytes(bad_bytes)
                rec_ext_bad = _make_c4_receipt()
                rec_ext_bad["domain_spec"]["completeness_certificate"]["verifier_cmd"] = "lrat-check"
                rec_ext_bad["domain_spec"]["completeness_certificate"]["proof_sha256"] = hashlib.sha256(bad_bytes).hexdigest()
                res_ext_bad = gate.verify_orbit_exhaustion_receipt(
                    rec_ext_bad,
                    group_order_expected=4,
                    is_valid_fn=lambda m: m == 0,
                    canonical_and_stab_fn=lambda m: (0, 4),
                    cnf_bundle=c4_bundle,
                    proof_path=p_bad,
                )
                self.assertEqual(res_ext_bad["outcome"], "REJECTED")
                self.assertTrue(any("UNREADABLE_OR_INVALID_UTF8_PROOF_INPUT" in r for r in res_ext_bad["reasons"]))


if __name__ == "__main__":
    unittest.main()
