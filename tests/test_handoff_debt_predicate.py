# SPDX-License-Identifier: MIT
"""Unit, adversarial, archive round-trip, CLI, and Lean 4.36.0 tests for SLSA v1.0 Handoff Debt Predicate and WACZ external-URL source-claim alignment (EYLEM-31592-12020950)."""
from __future__ import annotations

from contextlib import redirect_stdout
import copy
import io
import json
import pathlib
import random
import tempfile
import unittest
import zipfile

from proofgate import (
    HANDOFF_DEBT_REQUIRED_FIELDS,
    HANDOFF_DEBT_ROLLBACK_RISKS,
    HANDOFF_DEBT_TR_ALIASES,
    audit_wacz_citation_drift,
    build_in_toto_slsa_statement,
    build_wacz_handoff_package,
    canonical_json_bytes,
    dsse_sign_hmac_sha256,
    export_wacz_zip_bytes,
    load_wacz_zip_bytes,
    normalize_handoff_debt,
    validate_handoff_debt_schema,
    verify_slsa_provenance,
    verify_wacz_handoff_package,
)
from proofgate.cli import main as cli_main
from proofgate.lean_gate import check_lean_source
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestHandoffDebtPredicateAndWacz(unittest.TestCase):
    def test_01_slsa_predicate_embeds_five_handoff_debt_fields_en_and_tr(self) -> None:
        digest_a = "a" * 64
        stmt = build_in_toto_slsa_statement(
            [{"name": "tools/konu5_router.py", "digest": {"sha256": digest_a}}],
            handoff_debt={
                "changed_files": ["tools/konu5_router.py", "tests/test_konu5_router.py"],
                "verification_evidence": "unittest 12/12 PASS; lean --trust=0 exit=0",
                "uncertainty": "Firecrawl /extract endpoint retires 2026-12-10T15:00:00Z",
                "rollback_risk": "LOW",
                "verification_method": "LEAN4_TRUST0_AND_UNITTEST",
            },
        )
        pred = stmt["predicate"]
        self.assertIn("handoffDebt", pred)
        hd = pred["handoffDebt"]
        for req_key in HANDOFF_DEBT_REQUIRED_FIELDS:
            self.assertIn(req_key, hd)
            self.assertTrue(hd[req_key])
        for tr_key in HANDOFF_DEBT_TR_ALIASES:
            self.assertIn(tr_key, hd)
            self.assertTrue(hd[tr_key])
        self.assertEqual(hd["changed_files"], hd["degisen_dosyalar"])
        self.assertEqual(hd["verification_evidence"], hd["dogrulama_kaniti"])
        self.assertEqual(hd["uncertainty"], hd["belirsizlik"])
        self.assertEqual(hd["rollback_risk"], hd["geri_alma_riski"])
        self.assertEqual(hd["verification_method"], hd["dogrulama_yontemi"])
        self.assertEqual(validate_handoff_debt_schema(hd), [])
        self.assertEqual(pred["buildDefinition"]["internalParameters"]["handoffDebt"], hd)

        key = b"proofgate-handoff-debt-hmac-32by"
        env = dsse_sign_hmac_sha256(canonical_json_bytes(stmt), key)
        res = verify_slsa_provenance(
            env,
            key,
            expected_subjects={"tools/konu5_router.py": digest_a},
            require_handoff_debt=True,
        )
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.primary_code, "SLSA_PROVENANCE_VERIFIED")

    def test_02_turkish_handoff_debt_aliases_and_risk_levels_normalize(self) -> None:
        norm = normalize_handoff_debt(
            {
                "degisen_dosyalar": ["proofgate/slsa_provenance.py"],
                "dogrulama_kaniti": "sha256:7212eb7_verified",
                "belirsizlik": "Upstream review window pauses 2026-12-15",
                "geri_alma_riski": "DUSUK",
                "dogrulama_yontemi": "WACZ_SHA256_AND_LEAN4_TRUST0",
            }
        )
        self.assertEqual(norm["rollback_risk"], "LOW")
        self.assertEqual(norm["geri_alma_riski"], "LOW")
        self.assertIn(norm["rollback_risk"], HANDOFF_DEBT_ROLLBACK_RISKS)
        self.assertEqual(validate_handoff_debt_schema(norm), [])

    def test_03_slsa_rejects_malformed_missing_or_desynced_handoff_debt(self) -> None:
        digest_a = "b" * 64
        stmt = build_in_toto_slsa_statement(
            [{"name": "artifact.whl", "digest": {"sha256": digest_a}}],
        )
        key = b"proofgate-handoff-debt-hmac-32by"

        # Case A: empty changed_files and invalid rollback_risk
        bad_stmt = copy.deepcopy(stmt)
        bad_stmt["predicate"]["handoffDebt"]["changed_files"] = []
        bad_stmt["predicate"]["handoffDebt"]["rollback_risk"] = "EXTREME_INVALID"
        env_bad = dsse_sign_hmac_sha256(canonical_json_bytes(bad_stmt), key)
        res_bad = verify_slsa_provenance(env_bad, key, require_handoff_debt=True)
        self.assertEqual(res_bad.verdict, "REJECT")
        self.assertIn("REJECT_HANDOFF_DEBT_CHANGED_FILES", res_bad.violations)
        self.assertIn("REJECT_HANDOFF_DEBT_ROLLBACK_RISK", res_bad.violations)

        # Case B: EN/TR alias mismatch
        alias_stmt = copy.deepcopy(stmt)
        alias_stmt["predicate"]["handoffDebt"]["degisen_dosyalar"] = ["tampered_other.py"]
        env_alias = dsse_sign_hmac_sha256(canonical_json_bytes(alias_stmt), key)
        res_alias = verify_slsa_provenance(env_alias, key, require_handoff_debt=True)
        self.assertEqual(res_alias.verdict, "REJECT")
        self.assertIn("REJECT_HANDOFF_DEBT_ALIAS_MISMATCH", res_alias.violations)

        # Case C: internalParameters.handoffDebt desynced from predicate.handoffDebt
        desync_stmt = copy.deepcopy(stmt)
        desync_stmt["predicate"]["buildDefinition"]["internalParameters"]["handoffDebt"]["rollback_risk"] = "HIGH"
        desync_stmt["predicate"]["buildDefinition"]["internalParameters"]["handoffDebt"]["geri_alma_riski"] = "HIGH"
        env_desync = dsse_sign_hmac_sha256(canonical_json_bytes(desync_stmt), key)
        res_desync = verify_slsa_provenance(env_desync, key, require_handoff_debt=True)
        self.assertEqual(res_desync.verdict, "REJECT")
        self.assertIn("REJECT_HANDOFF_DEBT_INTERNAL_DESYNC", res_desync.violations)

        # Case D: missing handoffDebt when require_handoff_debt=True
        stripped_stmt = copy.deepcopy(stmt)
        del stripped_stmt["predicate"]["handoffDebt"]
        env_stripped = dsse_sign_hmac_sha256(canonical_json_bytes(stripped_stmt), key)
        res_stripped = verify_slsa_provenance(env_stripped, key, require_handoff_debt=True)
        self.assertEqual(res_stripped.verdict, "REJECT")
        self.assertIn("REJECT_HANDOFF_DEBT_MISSING", res_stripped.violations)

        # Case E: path traversal in changed_files rejected
        with self.assertRaises(ValueError):
            normalize_handoff_debt(
                {
                    "changed_files": ["../outside_repo.py"],
                    "verification_evidence": "ok",
                    "uncertainty": "none",
                    "rollback_risk": "LOW",
                    "verification_method": "UNITTEST",
                }
            )

    def test_04_wacz_package_verifies_handoff_debt_and_external_url_source_alignment(self) -> None:
        key = b"proofgate-wacz-signing-key-32byt"
        pages = [
            {
                "url": "https://zenodo.org/records/24741215",
                "title": "Spectral Braess Paradox on Trees v1.1",
                "text": (
                    "Spectral Braess Paradox on Trees v1.1 (DOI 10.5281/zenodo.24741215, concept 10.5281/zenodo.24728791). "
                    "Conjecture 4.3 is proved as Theorem 4.3 with R_inf = 3.25665 and explicit error bounds across 16 pages."
                ),
            },
            {
                "url": "https://www.renaissancephilanthropy.org/initiatives/ai-for-math-fund",
                "title": "AI for Math Fund Seed Grants",
                "text": (
                    "AI for Math Fund Seed Grants award between 1,000 USD and 100,000 USD for up to 12 months. "
                    "Independent researchers are welcome to apply. Review pause runs from December 15, 2026 to January 15, 2027."
                ),
            },
        ]
        claims = [
            {
                "source_url": "https://zenodo.org/records/24741215",
                "claim": "Conjecture 4.3 is proved as Theorem 4.3 with R_inf = 3.25665",
                "required_tokens": ["24741215", "theorem 4.3", "3.25665"],
            },
            {
                "source_url": "https://www.renaissancephilanthropy.org/initiatives/ai-for-math-fund",
                "claim": "Seed Grants award between 1,000 USD and 100,000 USD for up to 12 months",
                "required_tokens": ["100,000 usd", "12 months", "independent researchers"],
            },
        ]
        wacz = build_wacz_handoff_package(
            pages,
            handoff_debt={
                "degisen_dosyalar": [
                    "proofgate/slsa_provenance.py",
                    "tests/test_handoff_debt_predicate.py",
                ],
                "dogrulama_kaniti": "sha256:24741215_v11_verified",
                "belirsizlik": "Pause window starts 2026-12-15",
                "geri_alma_riski": "LOW",
                "dogrulama_yontemi": "WACZ_SHA256_AND_LEAN4_TRUST0",
            },
            claims=claims,
            signing_key=key,
            created_at="2026-12-05T01:00:00Z",
        )
        res_ok = verify_wacz_handoff_package(wacz, signing_key=key, require_claim_alignment=True)
        self.assertEqual(res_ok.verdict, "ACCEPT", res_ok.violations)
        self.assertEqual(res_ok.primary_code, "WACZ_HANDOFF_DEBT_VERIFIED")
        self.assertTrue(res_ok.handoff_debt_valid)
        self.assertTrue(res_ok.source_alignment_valid)
        self.assertEqual(res_ok.page_count, 2)
        self.assertEqual(res_ok.aligned_claim_count, 2)
        self.assertEqual(res_ok.drifted_claim_count, 0)

        # Adversarial 1: fabricated numeric metric not in WACZ archived page summary
        wacz_bad_num = copy.deepcopy(wacz)
        wacz_bad_num["claims"].append(
            {
                "source_url": "https://zenodo.org/records/24741215",
                "claim": "Proves R_inf = 9.99999 across 999 pages",
                "required_tokens": ["9.99999"],
            }
        )
        res_bad_num = verify_wacz_handoff_package(wacz_bad_num, signing_key=key, require_claim_alignment=True)
        self.assertEqual(res_bad_num.verdict, "REJECT")
        self.assertIn("REJECT_WACZ_SOURCE_CLAIM_MISALIGNED", res_bad_num.violations)
        self.assertIn("REJECT_WACZ_NUMERIC_ANCHOR_DRIFT", res_bad_num.violations)
        self.assertFalse(res_bad_num.source_alignment_valid)

        # Adversarial 2: cross-source attribution swap (citing URL 1 for URL 2's grant fact)
        drift_swap = audit_wacz_citation_drift(
            wacz["pages"],
            [
                {
                    "source_url": "https://zenodo.org/records/24741215",
                    "claim": "Seed Grants award between 1,000 USD and 100,000 USD for up to 12 months",
                }
            ],
        )
        self.assertFalse(drift_swap["aligned"])
        self.assertIn("REJECT_WACZ_CROSS_SOURCE_ATTRIBUTION_SWAP", drift_swap["violations"])
        self.assertEqual(
            drift_swap["claim_reports"][0]["swapped_source_candidate"],
            "https://www.renaissancephilanthropy.org/initiatives/ai-for-math-fund",
        )

        # Adversarial 3: sentence polarity inversion (ACL 2026 eligibility reversal)
        drift_pol = audit_wacz_citation_drift(
            wacz["pages"],
            [
                {
                    "source_url": "https://www.renaissancephilanthropy.org/initiatives/ai-for-math-fund",
                    "claim": "Independent researchers are not welcome to apply",
                }
            ],
        )
        self.assertFalse(drift_pol["aligned"])
        self.assertIn("REJECT_WACZ_POLARITY_INVERSION", drift_pol["violations"])

        # Adversarial 4: desynchronized handoffDebt between datapackage.json and SLSA predicate
        wacz_desync = copy.deepcopy(wacz)
        wacz_desync["datapackage"]["handoffDebt"]["rollback_risk"] = "HIGH"
        wacz_desync["datapackage"]["handoffDebt"]["geri_alma_riski"] = "HIGH"
        res_desync = verify_wacz_handoff_package(wacz_desync, signing_key=key)
        self.assertEqual(res_desync.verdict, "REJECT")
        self.assertIn("REJECT_WACZ_HANDOFF_DEBT_DESYNC", res_desync.violations)

        # Adversarial 5: localhost / non-external URL rejected
        with self.assertRaises(ValueError):
            build_wacz_handoff_package(
                [{"url": "http://localhost:8080/internal", "text": "local text"}]
            )

    def test_05_wacz_deterministic_zip_archive_roundtrip_and_zipslip_guard(self) -> None:
        key = b"proofgate-wacz-zip-secret-key-32"
        pkg = build_wacz_handoff_package(
            [
                {
                    "url": "https://arxiv.org/abs/2604.12345",
                    "title": "Bounded Continuation Contracts for Multi-Agent Verification",
                    "text": "Bounded continuation contracts reduce handoff error rate from 31.4% to 2.1% across 400 episodes.",
                }
            ],
            handoff_debt={
                "changed_files": ["proofgate/slsa_provenance.py"],
                "verification_evidence": "400/400 episodes replayed",
                "uncertainty": "Evaluated on deterministic Python/Lean benchmarks",
                "rollback_risk": "NONE",
                "verification_method": "WACZ_ZIP_ROUNDTRIP",
            },
            claims=[
                {
                    "source_url": "https://arxiv.org/abs/2604.12345",
                    "claim": "Bounded continuation contracts reduce handoff error rate from 31.4% to 2.1% across 400 episodes",
                    "required_tokens": ["31.4%", "2.1%", "400 episodes"],
                }
            ],
            signing_key=key,
            created_at="2026-12-05T01:15:00Z",
        )
        zip_b1 = export_wacz_zip_bytes(pkg)
        zip_b2 = export_wacz_zip_bytes(pkg)
        self.assertEqual(zip_b1, zip_b2)

        loaded = load_wacz_zip_bytes(zip_b1)
        res = verify_wacz_handoff_package(loaded, signing_key=key, require_claim_alignment=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)

        # Zip-slip traversal member must raise ValueError
        evil_buf = io.BytesIO()
        with zipfile.ZipFile(evil_buf, mode="w") as zf:
            zf.writestr("../evil.json", b"{}")
        with self.assertRaises(ValueError):
            load_wacz_zip_bytes(evil_buf.getvalue())

    def test_06_cli_slsa_attest_embeds_and_verifies_handoff_debt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            target = pathlib.Path(td) / "sample_module.py"
            target.write_text("# SPDX-License-Identifier: MIT\nx = 42\n", encoding="utf-8")
            hd_json = json.dumps(
                {
                    "changed_files": ["proofgate/slsa_provenance.py", "tests/test_handoff_debt_predicate.py"],
                    "verification_evidence": "unittest OK",
                    "uncertainty": "No external network required",
                    "rollback_risk": "LOW",
                    "verification_method": "CLI_SLSA_ATTEST_VERIFY",
                }
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main(
                    [
                        "slsa-attest",
                        str(target),
                        "--ephemeral-key",
                        "--verify",
                        "--handoff-debt-json",
                        hd_json,
                    ]
                )
            self.assertEqual(rc, 0)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["verification"]["verdict"], "ACCEPT")
            hd_out = out["statement"]["predicate"]["handoffDebt"]
            self.assertEqual(hd_out["rollback_risk"], "LOW")
            self.assertEqual(hd_out["dogrulama_yontemi"], "CLI_SLSA_ATTEST_VERIFY")

    def test_07_pbt_50_randomized_wacz_tamper_never_false_accepts(self) -> None:
        rng = random.Random(20261205)
        key = b"proofgate-pbt-wacz-key-32-bytes!"
        base_pkg = build_wacz_handoff_package(
            [
                {
                    "url": "https://example.org/spec/v1",
                    "title": "Protocol Spec v1",
                    "text": "Protocol Spec v1 enforces timeout 300 seconds and quorum 3 of 5 nodes.",
                }
            ],
            claims=[
                {
                    "source_url": "https://example.org/spec/v1",
                    "claim": "Protocol Spec v1 enforces timeout 300 seconds and quorum 3 of 5 nodes",
                    "required_tokens": ["300 seconds", "quorum 3"],
                }
            ],
            signing_key=key,
            created_at="2026-12-05T01:20:00Z",
        )
        self.assertEqual(verify_wacz_handoff_package(base_pkg, signing_key=key).verdict, "ACCEPT")
        for trial in range(50):
            mut = copy.deepcopy(base_pkg)
            mode = trial % 5
            if mode == 0:
                mut["pages"][0]["text"] += f" tampered-{rng.randint(1, 9999)}"
            elif mode == 1:
                mut["claims"][0]["claim"] = f"Protocol enforces timeout {rng.randint(301, 9999)} seconds"
            elif mode == 2:
                mut["datapackage"]["handoffDebt"]["uncertainty"] = ""
            elif mode == 3:
                mut["slsa_statement"]["predicate"]["handoffDebt"]["rollback_risk"] = "CRITICAL"
            else:
                mut["claims"][0]["source_url"] = f"https://unarchived-{trial}.example.org/doc"
            res = verify_wacz_handoff_package(mut, signing_key=key, require_claim_alignment=True)
            self.assertEqual(res.verdict, "REJECT", f"Unexpected ACCEPT on trial={trial}, mode={mode}")

    def test_08_formal_lean_handoff_debt_wacz_soundness_hygiene(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateHandoffDebtWaczSoundness.lean"
        self.assertTrue(lean_path.is_file())
        raw = lean_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        text = raw.decode("utf-8")
        gate_res = check_lean_source(text, strict=True)
        self.assertEqual(gate_res.verdict, "ACCEPT", gate_res.violations)
        self.assertEqual(gate_res.theorem_count, 12)
        sub_res = audit_lean_substance(text)
        self.assertEqual(sub_res["verdict"], "ACCEPT", sub_res.get("violations"))
        self.assertEqual(sub_res["substantive_count"], 12)
        self.assertEqual(sub_res["substance_bps"], 10000)


if __name__ == "__main__":
    unittest.main()
