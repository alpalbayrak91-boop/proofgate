# SPDX-License-Identifier: MIT
"""Regression tests for ATK-27 fail-closed orbit-exhaustion gate, DIMACS sidecar & Lean 4 soundness."""

from __future__ import annotations

import ast
import copy
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any

from proofgate import cli as pg_cli
from proofgate import orbit_exhaustion_gate as gate
from proofgate.lean_gate import strip_lean_comments_and_strings

REPO_ROOT = Path(__file__).resolve().parent.parent
EX_DIR = REPO_ROOT / "examples" / "orbit_exhaustion_e643"
RECEIPT_PATH = EX_DIR / "e643_c0_a00_ref05_receipt.json"
ADAPTER_PATH = EX_DIR / "e643_c0_a00_adapter.py"
CHECKER_PATH = EX_DIR / "independent_dimacs_semantic_checker.py"
LEAN_SOUNDNESS_PATH = EX_DIR / "OrbitExhaustionSoundness.lean"


def _run_cli(argv: list[str]) -> tuple[int, dict[str, Any]]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = pg_cli.main(argv)
    return rc, json.loads(buf.getvalue())


def _load_semantic_checker() -> Any:
    spec = importlib.util.spec_from_file_location("e643_semantic_checker_test", str(CHECKER_PATH))
    if spec is None or spec.loader is None:
        raise RuntimeError("Unable to load independent_dimacs_semantic_checker.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _base_receipt() -> dict[str, Any]:
    return {
        "schema_version": "proofgate.precheck.v2.2",
        "claim_id": "ATK-27-FAILCLOSED-TEST",
        "status": "NO_COUNTEREXAMPLE",
        "qed_accept_allowed": False,
        "trust_boundary": {
            "drat_lrat_proves_cnf_unsat_only": True,
            "semantic_encoding_verified": False,
            "scope_note": gate.TRUST_BOUNDARY_NOTE,
        },
        "domain_spec": {
            "kind": "finite_orbit_exhaustion",
            "group_order": 1,
            "coverage_mode": "exhaustive",
            "generation_method": "direct_exact",
            "hereditary_closure_proved": True,
            "declared_orbit_count": 1,
            "declared_labeled_count": 1,
            "canonical_orbit_masks": [0],
        },
    }


class TestOrbitAtk27FailClosed(unittest.TestCase):
    def test_atk27a1_verify_enforces_receipt_schema_and_status_enum(self) -> None:
        bad_status = _base_receipt()
        bad_status["status"] = "MADE_UP_STATUS"
        res_status = gate.verify_orbit_exhaustion_receipt(
            bad_status,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
            expected_full_orbits={0},
        )
        self.assertEqual(res_status["outcome"], "REJECTED", res_status)
        self.assertEqual(res_status["exit_code"], 2)
        self.assertIs(res_status["qed_accept_allowed"], False)
        self.assertTrue(any("INVALID_STATUS:" in r for r in res_status["reasons"]), res_status["reasons"])

        bad_meta = _base_receipt()
        bad_meta["schema_version"] = "BOGUS_VERSION"
        bad_meta["claim_id"] = ""
        res_meta = gate.verify_orbit_exhaustion_receipt(
            bad_meta,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
            expected_full_orbits={0},
        )
        self.assertEqual(res_meta["outcome"], "REJECTED", res_meta)
        self.assertEqual(res_meta["exit_code"], 2)
        self.assertTrue(any("INVALID_SCHEMA_VERSION:" in r for r in res_meta["reasons"]))
        self.assertIn("MISSING_CLAIM_ID", res_meta["reasons"])

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            forged_rcpt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
            forged_rcpt["status"] = "MADE_UP_STATUS"
            forged_path = td_p / "forged_status.json"
            forged_path.write_text(json.dumps(forged_rcpt), encoding="utf-8")
            rc, out = _run_cli(
                [
                    "check-orbit",
                    "--verify",
                    "--receipt",
                    str(forged_path),
                    "--adapter",
                    str(ADAPTER_PATH),
                ]
            )
            self.assertEqual(rc, 2, out)
            self.assertEqual(out["outcome"], "REJECTED")
            self.assertTrue(any("INVALID_STATUS:" in r for r in out["reasons"]))

    def test_atk27a2_incomplete_and_counterexample_statuses_fail_closed_without_proof_or_witness(self) -> None:
        inc = _base_receipt()
        inc["status"] = "INCOMPLETE"
        inc["domain_spec"]["coverage_mode"] = "partial_superset_only"
        self.assertEqual(gate.validate_receipt_schema(inc), [])

        res_inc = gate.verify_orbit_exhaustion_receipt(
            inc,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
        )
        self.assertEqual(res_inc["outcome"], "UNVERIFIABLE_LOCAL_DATA", res_inc)
        self.assertEqual(res_inc["exit_code"], 2)
        self.assertIn("INCOMPLETE_RECEIPT_UNPROVED_NO_PARTIAL_CERT", res_inc["reasons"])

        inc_cert = copy.deepcopy(inc)
        inc_cert["domain_spec"]["completeness_certificate"] = {
            "format": "lrat",
            "cnf_sha256": "a" * 64,
            "proof_sha256": "b" * 64,
            "verifier_cmd": "lrat-check",
            "certificate_scope": "per_leaf_partial",
        }
        res_inc_ok = gate.verify_orbit_exhaustion_receipt(
            inc_cert,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
            completeness_certificate_verifier=lambda c, sr, s: ("VERIFIED", "partial_leaf_ok"),
        )
        self.assertEqual(res_inc_ok["outcome"], "VERIFIED", res_inc_ok)
        self.assertEqual(res_inc_ok["exit_code"], 0)
        self.assertTrue(
            all(not r.startswith("ORBIT_EXHAUSTION_VERIFIED:") for r in res_inc_ok["reasons"]),
            res_inc_ok["reasons"],
        )
        self.assertTrue(
            any(r.startswith("PARTIAL_ORBIT_CERTIFICATE_VERIFIED:") for r in res_inc_ok["reasons"]),
            res_inc_ok["reasons"],
        )

        ce = _base_receipt()
        ce["status"] = "COUNTEREXAMPLE_FOUND"
        ce["domain_spec"]["coverage_mode"] = "bounded_sample"
        self.assertEqual(gate.validate_receipt_schema(ce), [])

        res_ce_no_w = gate.verify_orbit_exhaustion_receipt(
            ce,
            group_order_expected=1,
            is_valid_fn=lambda m: m in (0, 7),
            canonical_and_stab_fn=lambda m: (m, 1),
        )
        self.assertEqual(res_ce_no_w["outcome"], "UNVERIFIABLE_LOCAL_DATA", res_ce_no_w)
        self.assertEqual(res_ce_no_w["exit_code"], 2)
        self.assertIn("COUNTEREXAMPLE_WITNESS_UNVERIFIED_NO_WITNESS_MASK", res_ce_no_w["reasons"])

        res_ce_bad_w = gate.verify_orbit_exhaustion_receipt(
            copy.deepcopy(ce),
            group_order_expected=1,
            is_valid_fn=lambda m: m in (0, 7),
            canonical_and_stab_fn=lambda m: (m, 1),
            challenge_witness_mask=99,
        )
        self.assertEqual(res_ce_bad_w["outcome"], "REJECTED", res_ce_bad_w)
        self.assertEqual(res_ce_bad_w["exit_code"], 2)
        self.assertTrue(any("INVALID_COUNTEREXAMPLE_WITNESS:" in r for r in res_ce_bad_w["reasons"]))

        res_ce_ok_w = gate.verify_orbit_exhaustion_receipt(
            copy.deepcopy(ce),
            group_order_expected=1,
            is_valid_fn=lambda m: m in (0, 7),
            canonical_and_stab_fn=lambda m: (m, 1),
            challenge_witness_mask=7,
        )
        self.assertEqual(res_ce_ok_w["outcome"], "VERIFIED", res_ce_ok_w)
        self.assertEqual(res_ce_ok_w["exit_code"], 0)
        self.assertTrue(any(r.startswith("COUNTEREXAMPLE_WITNESS_VERIFIED:") for r in res_ce_ok_w["reasons"]))

    def test_atk27b_lrat_sha256_validated_and_enforced_in_live_drat_trim_l(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_p = td_p / "t.cnf"
            drat_p = td_p / "t.drat"
            cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
            drat_p.write_text("0\n", encoding="ascii")
            cnf_sha = gate.sha256_file(cnf_p)
            drat_sha = gate.sha256_file(drat_p)
            bundle = {"num_vars": 1, "num_clauses": 2, "clauses": [[1], [-1]], "cnf_sha256": cnf_sha}

            rec_bad_hex = _base_receipt()
            rec_bad_hex["domain_spec"]["completeness_certificate"] = {
                "format": "drat",
                "cnf_sha256": cnf_sha,
                "proof_sha256": drat_sha,
                "verifier_cmd": "drat-trim -L",
                "certificate_scope": "exhaustive_missing_orbit",
                "lrat_sha256": "NOT_HEX",
            }
            res_bad_hex = gate.verify_orbit_exhaustion_receipt(
                rec_bad_hex,
                group_order_expected=1,
                is_valid_fn=lambda m: True,
                canonical_and_stab_fn=lambda m: (m, 1),
                cnf_bundle=bundle,
                cnf_path=cnf_p,
                proof_path=drat_p,
            )
            self.assertEqual(res_bad_hex["outcome"], "REJECTED", res_bad_hex)
            self.assertIs(res_bad_hex["cert_meta"]["subprocess_called"], False)
            self.assertTrue(any("INVALID_LRAT_SHA256" in r for r in res_bad_hex["reasons"]))

            drat_bin = gate.find_binary("drat-trim")
            if drat_bin is not None:
                rec_tampered_lrat = _base_receipt()
                rec_tampered_lrat["domain_spec"]["completeness_certificate"] = {
                    "format": "drat",
                    "cnf_sha256": cnf_sha,
                    "proof_sha256": drat_sha,
                    "verifier_cmd": "drat-trim -L",
                    "certificate_scope": "exhaustive_missing_orbit",
                    "lrat_sha256": "0" * 64,
                }
                res_tampered = gate.verify_orbit_exhaustion_receipt(
                    rec_tampered_lrat,
                    group_order_expected=1,
                    is_valid_fn=lambda m: True,
                    canonical_and_stab_fn=lambda m: (m, 1),
                    cnf_bundle=bundle,
                    cnf_path=cnf_p,
                    proof_path=drat_p,
                )
                self.assertEqual(res_tampered["outcome"], "REJECTED", res_tampered)
                self.assertEqual(res_tampered["exit_code"], 2)
                self.assertTrue(
                    any("LRAT_SHA256_MISMATCH:" in r for r in res_tampered["reasons"]),
                    res_tampered["reasons"],
                )

                actual_lrat_sha = res_tampered["cert_meta"]["lrat_sha256"]
                rec_matching_lrat = copy.deepcopy(rec_tampered_lrat)
                rec_matching_lrat["domain_spec"]["completeness_certificate"]["lrat_sha256"] = actual_lrat_sha
                res_ok = gate.verify_orbit_exhaustion_receipt(
                    rec_matching_lrat,
                    group_order_expected=1,
                    is_valid_fn=lambda m: True,
                    canonical_and_stab_fn=lambda m: (m, 1),
                    cnf_bundle=bundle,
                    cnf_path=cnf_p,
                    proof_path=drat_p,
                )
                self.assertEqual(res_ok["outcome"], "VERIFIED", res_ok)
                self.assertEqual(res_ok["exit_code"], 0)

    def test_atk27c_additional_properties_rejected_at_root_and_domain_spec(self) -> None:
        rec_root = _base_receipt()
        rec_root["smuggled_root_key"] = {"bypass": True}
        errs_root = gate.validate_receipt_schema(rec_root)
        self.assertIn("UNKNOWN_RECEIPT_KEYS:smuggled_root_key", errs_root)

        rec_ds = _base_receipt()
        rec_ds["domain_spec"]["smuggled_domain_key"] = 123
        errs_ds = gate.validate_receipt_schema(rec_ds)
        self.assertIn("UNKNOWN_DOMAIN_SPEC_KEYS:smuggled_domain_key", errs_ds)

        res_both = gate.verify_orbit_exhaustion_receipt(
            rec_ds,
            group_order_expected=1,
            is_valid_fn=lambda m: True,
            canonical_and_stab_fn=lambda m: (m, 1),
            expected_full_orbits={0},
        )
        self.assertEqual(res_both["outcome"], "REJECTED", res_both)
        self.assertIn("UNKNOWN_DOMAIN_SPEC_KEYS:smuggled_domain_key", res_both["reasons"])

    def test_atk27d_offline_unverified_proof_sha256_never_stamps_verified_certificate(self) -> None:
        cnf_text = "p cnf 1 2\n1 0\n-1 0\n"
        cnf_sha = gate.sha256_text(cnf_text)
        bundle = {"num_vars": 1, "num_clauses": 2, "clauses": [[1], [-1]], "cnf_sha256": cnf_sha}
        rec = _base_receipt()
        rec["domain_spec"]["completeness_certificate"] = {
            "format": "drat",
            "cnf_sha256": cnf_sha,
            "proof_sha256": "f" * 64,
            "verifier_cmd": "drat-trim -L",
            "certificate_scope": "exhaustive_missing_orbit",
        }
        res_no_proof = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=1,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (m, 1),
            expand_orbits_fn=lambda reps: list(reps),
            cnf_bundle=bundle,
            exact_valid_space_masks={0},
        )
        self.assertEqual(res_no_proof["outcome"], "UNVERIFIABLE_LOCAL_DATA", res_no_proof)
        self.assertEqual(res_no_proof["exit_code"], 2)
        self.assertTrue(
            any("PROOF_ARTIFACT_REQUIRED_FOR_CERTIFICATE_VERIFICATION" in r for r in res_no_proof["reasons"]),
            res_no_proof["reasons"],
        )

        res_unblocked = gate.verify_orbit_exhaustion_receipt(
            rec,
            group_order_expected=1,
            is_valid_fn=lambda m: m in (0, 1),
            canonical_and_stab_fn=lambda m: (m, 1),
            expand_orbits_fn=lambda reps: list(reps),
            cnf_bundle=bundle,
            exact_valid_space_masks={0, 1},
        )
        self.assertEqual(res_unblocked["outcome"], "REJECTED", res_unblocked)
        self.assertTrue(any("UNBLOCKED_MODELS_REMAIN:1" in r for r in res_unblocked["reasons"]))

    def test_semantic_checker_rejects_duplicate_headers_out_of_range_lits_and_duplicate_non_blocking(self) -> None:
        chk = _load_semantic_checker()
        tree = ast.parse(CHECKER_PATH.read_text(encoding="utf-8"), filename=str(CHECKER_PATH))
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            dup_hdr = td_p / "dup_hdr.cnf"
            dup_hdr.write_text("p cnf 2 1\np cnf 2 1\n1 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(dup_hdr)

            no_hdr = td_p / "no_hdr.cnf"
            no_hdr.write_text("1 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(no_hdr)

            oob_lit = td_p / "oob.cnf"
            oob_lit.write_text("p cnf 2 1\n3 0\n", encoding="ascii")
            with self.assertRaises(ValueError):
                chk.parse_dimacs(oob_lit)

        five_set = chk.expected_5set_2cnf_clauses()
        sinz_set = chk.expected_sinz_clauses_exact_18()
        m1, m2 = chk.MANDATORY_VARS
        base_non_blocking = [(m1,), (m2,)] + sorted(five_set) + sorted(sinz_set)
        self.assertEqual(len(base_non_blocking), 2587)

        cls_clean = chk.classify_dimacs_clauses(base_non_blocking, five_set, sinz_set)
        self.assertEqual(cls_clean["non_blocking_count"], 2587)
        self.assertEqual(cls_clean["non_blocking_duplicates"], 0)

        cls_dup = chk.classify_dimacs_clauses(base_non_blocking + [(m1,)], five_set, sinz_set)
        self.assertEqual(cls_dup["non_blocking_count"], 2588)
        self.assertEqual(cls_dup["non_blocking_duplicates"], 1)

    def test_orbit_exhaustion_soundness_lean_hygiene(self) -> None:
        lean_text = LEAN_SOUNDNESS_PATH.read_text(encoding="utf-8")
        stripped, _ = strip_lean_comments_and_strings(lean_text)
        self.assertNotIn("sorry", stripped.lower())
        self.assertNotIn("axiom ", stripped.lower())
        self.assertIn("set_option autoImplicit false", lean_text)
        self.assertIn("set_option warningAsError true", lean_text)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_text)
        self.assertGreaterEqual(len(theorems), 12)
        for thm in theorems:
            self.assertIn(f"#print axioms {thm}", lean_text, thm)

        if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
            lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
            self.assertTrue(Path(lean_bin).is_file(), f"lean binary missing: {lean_bin}")
            with tempfile.TemporaryDirectory() as td:
                olean_out = Path(td) / "OrbitExhaustionSoundness.olean"
                proc = subprocess.run(
                    [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_out), str(LEAN_SOUNDNESS_PATH)],
                    capture_output=True,
                    text=True,
                    timeout=45,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
                self.assertNotIn("sorryAx", proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
