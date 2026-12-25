# SPDX-License-Identifier: MIT
"""Regression tests for US2 ATK-27A..D and U205-27E1..E3 fail-closed hardening on `check-orbit`."""

from __future__ import annotations

import copy
import io
import json
import stat
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from proofgate import cli as pg_cli
from proofgate import orbit_exhaustion_gate as gate

REPO_ROOT = Path(__file__).resolve().parent.parent
EX_DIR = REPO_ROOT / "examples" / "orbit_exhaustion_e643"
RECEIPT_PATH = EX_DIR / "e643_c0_a00_ref05_receipt.json"
ADAPTER_PATH = EX_DIR / "e643_c0_a00_adapter.py"
SCHEMA_PATH = REPO_ROOT / "proofgate" / "schemas" / "orbit_exhaustion_receipt.v2.2.schema.json"


def _run_cli(argv: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = pg_cli.main(argv)
    return rc, json.loads(buf.getvalue())


class TestOrbitAtk27FailClosed(unittest.TestCase):
    def test_atk27a1_schema_invalid_bogus_status_single_orbit_rejected(self) -> None:
        """ATK-27A1: Verify mode enforces schema gate and rejects bogus status / 1-orbit bypass."""
        bogus_receipt = {
            "schema_version": "BOGUS_VERSION",
            "claim_id": "",
            "status": "QED_PROVED_BYPASS",
            "qed_accept_allowed": False,
            "domain_spec": {
                "kind": "finite_orbit_exhaustion",
                "group_order": 32,
                "coverage_mode": "partial_superset_only",
                "generation_method": "bogus_method",
                "hereditary_closure_proved": "not_a_bool",
                "declared_orbit_count": 1,
                "declared_labeled_count": 16,
                "canonical_orbit_masks": [13898064975],
            },
        }
        with tempfile.TemporaryDirectory() as td:
            rec_p = Path(td) / "atk27a1.json"
            rec_p.write_text(json.dumps(bogus_receipt), encoding="utf-8")
            rc, out = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(rec_p),
                "--adapter",
                str(ADAPTER_PATH),
            ])
        self.assertEqual(rc, 2, out)
        self.assertEqual(out["outcome"], "REJECTED")
        self.assertIs(out["qed_accept_allowed"], False)
        self.assertFalse(any("ORBIT_EXHAUSTION_VERIFIED" in r for r in out["reasons"]))
        self.assertTrue(any(r.startswith("INVALID_SCHEMA_VERSION:") for r in out["reasons"]))
        self.assertIn("MISSING_CLAIM_ID", out["reasons"])
        self.assertTrue(any(r.startswith("INVALID_STATUS:") for r in out["reasons"]))
        self.assertTrue(any(r.startswith("INVALID_GENERATION_METHOD:") for r in out["reasons"]))
        self.assertIn("INVALID_HEREDITARY_CLOSURE_PROVED", out["reasons"])

    def test_atk27a2_schema_valid_incomplete_and_counterexample_never_emit_verified(self) -> None:
        """ATK-27A2: Schema-valid INCOMPLETE or COUNTEREXAMPLE_FOUND 1-orbit receipts exit 2."""
        inc_receipt = {
            "schema_version": "proofgate.precheck.v2.2",
            "claim_id": "ATK-27A2-INCOMPLETE-SINGLE-ORBIT",
            "status": "INCOMPLETE",
            "qed_accept_allowed": False,
            "domain_spec": {
                "kind": "finite_orbit_exhaustion",
                "group_order": 32,
                "coverage_mode": "partial_superset_only",
                "generation_method": "heuristic",
                "hereditary_closure_proved": False,
                "declared_orbit_count": 1,
                "declared_labeled_count": 16,
                "canonical_orbit_masks": [13898064975],
            },
        }
        ce_receipt = copy.deepcopy(inc_receipt)
        ce_receipt["claim_id"] = "ATK-27A2-CE-SINGLE-ORBIT"
        ce_receipt["status"] = "COUNTEREXAMPLE_FOUND"

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            inc_p = td_p / "inc.json"
            ce_p = td_p / "ce.json"
            inc_p.write_text(json.dumps(inc_receipt), encoding="utf-8")
            ce_p.write_text(json.dumps(ce_receipt), encoding="utf-8")

            rc_sch, out_sch = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(inc_p)])
            self.assertEqual(rc_sch, 0, out_sch)
            self.assertTrue(out_sch["schema_valid"])

            rc_inc, out_inc = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(inc_p),
                "--adapter",
                str(ADAPTER_PATH),
            ])
            self.assertEqual(rc_inc, 2, out_inc)
            self.assertEqual(out_inc["outcome"], "INCOMPLETE_UNPROVED")
            self.assertIs(out_inc["qed_accept_allowed"], False)
            self.assertFalse(any("ORBIT_EXHAUSTION_VERIFIED" in r for r in out_inc["reasons"]))

            rc_ce_nowit, out_ce_nowit = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(ce_p),
                "--adapter",
                str(ADAPTER_PATH),
            ])
            self.assertEqual(rc_ce_nowit, 2, out_ce_nowit)
            self.assertEqual(out_ce_nowit["outcome"], "UNVERIFIABLE_LOCAL_DATA")
            self.assertFalse(any("ORBIT_EXHAUSTION_VERIFIED" in r for r in out_ce_nowit["reasons"]))

            rc_ce_wit, out_ce_wit = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(ce_p),
                "--adapter",
                str(ADAPTER_PATH),
                "--witness-mask",
                "13898064975",
            ])
            self.assertEqual(rc_ce_wit, 2, out_ce_wit)
            self.assertNotEqual(out_ce_wit["outcome"], "VERIFIED")
            self.assertFalse(any("ORBIT_EXHAUSTION_VERIFIED" in r for r in out_ce_wit["reasons"]))

    def test_atk27b_and_u205_27e1_lrat_sha256_binding_and_downgrade_defense(self) -> None:
        """ATK-27B + U205-27E1: Forged lrat_sha256 rejected on drat-trim -L and drat-trim downgrade."""
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_p = td_p / "t.cnf"
            drat_p = td_p / "t.drat"
            fake_bin = td_p / "fake_drat_trim.py"
            cnf_p.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
            drat_p.write_text("0\n", encoding="ascii")
            cnf_sha = gate.sha256_file(cnf_p)
            drat_sha = gate.sha256_file(drat_p)
            bundle = {"num_vars": 1, "num_clauses": 2, "clauses": [[1], [-1]], "cnf_sha256": cnf_sha}

            # Portable deterministic drat-trim -L stub so CI without C drat-trim still tests Fix-27B
            emitted_lrat_text = "3 0 1 2 0\n"
            real_lrat_sha = gate.sha256_text(emitted_lrat_text)
            fake_bin.write_text(
                "#!" + sys.executable + "\n"
                "import sys\n"
                "from pathlib import Path\n"
                "if '-L' in sys.argv:\n"
                "    idx = sys.argv.index('-L')\n"
                f"    Path(sys.argv[idx + 1]).write_text({emitted_lrat_text!r}, encoding='ascii')\n"
                "print('s VERIFIED')\n"
                "raise SystemExit(0)\n",
                encoding="utf-8",
            )
            fake_bin.chmod(fake_bin.stat().st_mode | stat.S_IXUSR)

            base_rec = {
                "schema_version": "proofgate.precheck.v2.2",
                "claim_id": "ATK-27B-TEST",
                "status": "NO_COUNTEREXAMPLE",
                "qed_accept_allowed": False,
                "domain_spec": {
                    "kind": "finite_orbit_exhaustion",
                    "group_order": 1,
                    "coverage_mode": "exhaustive",
                    "generation_method": "direct_exact",
                    "hereditary_closure_proved": True,
                    "declared_orbit_count": 1,
                    "declared_labeled_count": 1,
                    "canonical_orbit_masks": [0],
                    "completeness_certificate": {
                        "format": "drat",
                        "cnf_sha256": cnf_sha,
                        "proof_sha256": drat_sha,
                        "verifier_cmd": "drat-trim -L",
                        "certificate_scope": "exhaustive_missing_orbit",
                        "lrat_sha256": "0" * 64,
                    },
                },
            }

            with mock.patch("proofgate.orbit_exhaustion_gate.find_binary", return_value=str(fake_bin)):
                res_forged = gate.verify_orbit_exhaustion_receipt(
                    base_rec,
                    group_order_expected=1,
                    is_valid_fn=lambda m: m == 0,
                    canonical_and_stab_fn=lambda m: (0, 1),
                    cnf_bundle=bundle,
                    cnf_path=cnf_p,
                    proof_path=drat_p,
                )
                self.assertEqual(res_forged["exit_code"], 2, res_forged)
                self.assertEqual(res_forged["outcome"], "REJECTED")
                self.assertTrue(any("LRAT_SHA256_MISMATCH" in r for r in res_forged["reasons"]), res_forged)

                good_rec = copy.deepcopy(base_rec)
                good_rec["domain_spec"]["completeness_certificate"]["lrat_sha256"] = real_lrat_sha
                res_good = gate.verify_orbit_exhaustion_receipt(
                    good_rec,
                    group_order_expected=1,
                    is_valid_fn=lambda m: m == 0,
                    canonical_and_stab_fn=lambda m: (0, 1),
                    cnf_bundle=bundle,
                    cnf_path=cnf_p,
                    proof_path=drat_p,
                )
                self.assertEqual(res_good["exit_code"], 0, res_good)
                self.assertEqual(res_good["outcome"], "VERIFIED")

            # Also verify against live C drat-trim if installed on host
            real_drat_bin = gate.find_binary("drat-trim")
            if real_drat_bin is not None:
                res_live_forged = gate.verify_orbit_exhaustion_receipt(
                    base_rec,
                    group_order_expected=1,
                    is_valid_fn=lambda m: m == 0,
                    canonical_and_stab_fn=lambda m: (0, 1),
                    cnf_bundle=bundle,
                    cnf_path=cnf_p,
                    proof_path=drat_p,
                )
                self.assertEqual(res_live_forged["exit_code"], 2, res_live_forged)
                self.assertEqual(res_live_forged["outcome"], "REJECTED")
                self.assertTrue(any("LRAT_SHA256_MISMATCH" in r for r in res_live_forged["reasons"]))

            # U205-27E1: Downgrading verifier_cmd from "drat-trim -L" to "drat-trim" while keeping lrat_sha256
            downgraded = copy.deepcopy(base_rec)
            downgraded["domain_spec"]["completeness_certificate"]["verifier_cmd"] = "drat-trim"
            errs_dg = gate.validate_receipt_schema(downgraded)
            self.assertTrue(any("LRAT_SHA256_REQUIRES_DRAT_TRIM_EMIT_LRAT" in e for e in errs_dg), errs_dg)
            res_dg = gate.verify_orbit_exhaustion_receipt(
                downgraded,
                group_order_expected=1,
                is_valid_fn=lambda m: m == 0,
                canonical_and_stab_fn=lambda m: (0, 1),
                cnf_bundle=bundle,
                cnf_path=cnf_p,
                proof_path=drat_p,
            )
            self.assertEqual(res_dg["exit_code"], 2, res_dg)
            self.assertEqual(res_dg["outcome"], "REJECTED")
            self.assertIs(res_dg["cert_meta"]["subprocess_called"], False)
            self.assertTrue(any("LRAT_SHA256_REQUIRES_DRAT_TRIM_EMIT_LRAT" in r for r in res_dg["reasons"]))

    def test_atk27c_additional_properties_closed_on_root_and_domain_spec(self) -> None:
        """ATK-27C: Unknown keys on root and domain_spec rejected in CLI, stdlib, and JSON Schema."""
        ref05 = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        forged = copy.deepcopy(ref05)
        forged["forged_root_semantic_verified"] = True
        forged["domain_spec"]["forged_domain_extra"] = "bypass"

        with tempfile.TemporaryDirectory() as td:
            fp = Path(td) / "atk27c.json"
            fp.write_text(json.dumps(forged), encoding="utf-8")
            rc_sch, out_sch = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(fp)])
            self.assertEqual(rc_sch, 2, out_sch)
            self.assertFalse(out_sch["schema_valid"])
            self.assertIn("UNKNOWN_RECEIPT_KEYS:forged_root_semantic_verified", out_sch["errors"])
            self.assertIn("UNKNOWN_DOMAIN_SPEC_KEYS:forged_domain_extra", out_sch["errors"])

            rc_ver, out_ver = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(fp),
                "--adapter",
                str(ADAPTER_PATH),
                "--replay-from-adapter",
            ])
            self.assertEqual(rc_ver, 2, out_ver)
            self.assertEqual(out_ver["outcome"], "REJECTED")

        # Even when domain_spec.kind is invalid, UNKNOWN_DOMAIN_SPEC_KEYS is still surfaced
        bad_kind_extra = copy.deepcopy(ref05)
        bad_kind_extra["domain_spec"]["kind"] = "wrong_kind"
        bad_kind_extra["domain_spec"]["sneaky_field"] = 1
        errs_bk = gate.validate_receipt_schema(bad_kind_extra)
        self.assertIn("UNKNOWN_DOMAIN_SPEC_KEYS:sneaky_field", errs_bk)
        self.assertIn("INVALID_DOMAIN_KIND", errs_bk)

    def test_atk27d_offline_exact_valid_space_masks_without_proof_fails_closed(self) -> None:
        """ATK-27D: Missing proof artifact with exact_valid_space_masks never validates fake proof_sha256."""
        cnf_text = "p cnf 1 2\n1 0\n-1 0\n"
        cnf_sha = gate.sha256_text(cnf_text)
        bundle = {"num_vars": 1, "num_clauses": 2, "clauses": [[1], [-1]], "cnf_sha256": cnf_sha}
        rec_27d = {
            "schema_version": "proofgate.precheck.v2.2",
            "claim_id": "ATK-27D-OFFLINE-FAKE-PROOF-SHA",
            "status": "NO_COUNTEREXAMPLE",
            "qed_accept_allowed": False,
            "domain_spec": {
                "kind": "finite_orbit_exhaustion",
                "group_order": 1,
                "coverage_mode": "exhaustive",
                "generation_method": "direct_exact",
                "hereditary_closure_proved": True,
                "declared_orbit_count": 1,
                "declared_labeled_count": 1,
                "canonical_orbit_masks": [0],
                "completeness_certificate": {
                    "format": "drat",
                    "cnf_sha256": cnf_sha,
                    "proof_sha256": "f" * 64,
                    "verifier_cmd": "drat-trim -L",
                    "certificate_scope": "exhaustive_missing_orbit",
                },
            },
        }
        res = gate.verify_orbit_exhaustion_receipt(
            rec_27d,
            group_order_expected=1,
            is_valid_fn=lambda m: m == 0,
            canonical_and_stab_fn=lambda m: (0, 1),
            cnf_bundle=bundle,
            exact_valid_space_masks={0},
            expand_orbits_fn=lambda reps: [0],
            proof_path=None,
            proof_text=None,
        )
        self.assertEqual(res["exit_code"], 2, res)
        self.assertEqual(res["outcome"], "UNVERIFIABLE_LOCAL_DATA")
        self.assertIs(res["qed_accept_allowed"], False)
        self.assertTrue(any("PROOF_ARTIFACT_NOT_PROVIDED" in r for r in res["reasons"]), res)

    def test_ref05_e643_c0_a00_receipt_passes_and_u205_27e2_blocks_replay_tampered_cert(self) -> None:
        """Bakilacaklar (2) + U205-27E2: Canonical REF-05 (7de4f657f641f334) passes; tampered cert fails even under replay."""
        ref05_sha = gate.sha256_file(RECEIPT_PATH)
        self.assertTrue(ref05_sha.startswith("7de4f657f641f334"), ref05_sha)

        rc_sch, out_sch = _run_cli(["check-orbit", "--validate-schema", "--receipt", str(RECEIPT_PATH)])
        self.assertEqual(rc_sch, 0, out_sch)
        self.assertTrue(out_sch["schema_valid"])
        self.assertEqual(out_sch["errors"], [])

        try:
            import jsonschema
        except ImportError:
            jsonschema = None
        if jsonschema is not None:
            schema_doc = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
            receipt_doc = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
            jsonschema.Draft202012Validator(schema_doc).validate(receipt_doc)

        rc_ver, out_ver = _run_cli([
            "check-orbit",
            "--verify",
            "--receipt",
            str(RECEIPT_PATH),
            "--adapter",
            str(ADAPTER_PATH),
            "--replay-from-adapter",
        ])
        self.assertEqual(rc_ver, 0, out_ver)
        self.assertEqual(out_ver["outcome"], "VERIFIED")
        self.assertEqual(out_ver["orbit_stabilizer_sum"], 37179)
        self.assertIs(out_ver["qed_accept_allowed"], False)
        self.assertEqual(out_ver["completeness_proof"], "independent_bounded_replay")

        # U205-27E2: Forged cnf_sha256 inside completeness_certificate must NOT pass via --replay-from-adapter
        tampered_cnf_rec = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        tampered_cnf_rec["domain_spec"]["completeness_certificate"]["cnf_sha256"] = "0" * 64
        with tempfile.TemporaryDirectory() as td:
            tp = Path(td) / "tampered_ref05_cnf.json"
            tp.write_text(json.dumps(tampered_cnf_rec), encoding="utf-8")
            rc_t, out_t = _run_cli([
                "check-orbit",
                "--verify",
                "--receipt",
                str(tp),
                "--adapter",
                str(ADAPTER_PATH),
                "--replay-from-adapter",
            ])
        self.assertEqual(rc_t, 2, out_t)
        self.assertEqual(out_t["outcome"], "REJECTED")
        self.assertTrue(any("CNF_NOT_BOUND_TO_MISSING_ORBIT_CNF" in r for r in out_t["reasons"]), out_t)


if __name__ == "__main__":
    unittest.main()
