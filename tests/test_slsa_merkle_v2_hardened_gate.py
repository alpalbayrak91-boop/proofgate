#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Adversarial regression, CE-1..CE-4 cross-audit closures, 10k PBT, CLI, Action, Cloud Run /v1/audit/slsa-merkle-v2, SARIF, and hygiene tests for ProofGate SLSA-Merkle v2.1.0."""
from __future__ import annotations

import base64
import contextlib
import copy
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest import mock

from proofgate import cloudrun_v270_adapter as cr_v270
from proofgate import live_v270_bartleby_specguard_unified_router as v270
from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.muhur_rfc6962 import MerkleTree, canonical_json_bytes, hash_node
from proofgate.slsa_merkle_v2_hardened_gate import (
    SLSA_MERKLE_V2_GET_PATHS,
    SLSA_MERKLE_V2_POST_PATHS,
    build_slsa_merkle_receipt,
    build_slsa_merkle_v2_selftest_bundle,
    decode_canonical_base64,
    dsse_verify_hmac_sha256_strict,
    hash_node_strict_32_v2,
    is_canonical_sha256_hex,
    parse_rfc3339_utc,
    parse_rfc3339_utc_ns,
    run_slsa_merkle_v2_self_test,
    sign_tree_head_dsse,
    slsa_merkle_v2_hardened_gate_bps,
    slsa_merkle_v2_to_sarif,
    verify_slsa_merkle_receipt,
    verify_slsa_provenance_v2_hardened,
    verify_tree_head_dsse,
)
from proofgate.slsa_provenance import (
    DEFAULT_BUILDER_ID,
    DEFAULT_BUILD_TYPE,
    build_in_toto_slsa_statement,
    dsse_sign_hmac_sha256,
    dsse_verify_hmac_sha256,
    verify_slsa_provenance,
)


class TestSlsaMerkleV2HardenedGate(unittest.TestCase):
    def setUp(self) -> None:
        self.slsa_key = b"proofgate-slsa-v2-signing-key-32b"
        self.log_key = b"proofgate-muhur-log-signing-key-32b"
        self.digest_a = "a" * 64
        self.digest_b = "b" * 64
        self.stmt = build_in_toto_slsa_statement(
            [{"name": "proofgate.whl", "digest": {"sha256": self.digest_a}}],
            started_on="2026-11-28T18:00:00Z",
            finished_on="2026-11-28T18:01:00Z",
            invocation_id="inv-20261128-001",
        )
        self.raw_stmt = canonical_json_bytes(self.stmt)
        self.env = dsse_sign_hmac_sha256(self.raw_stmt, self.slsa_key)

    def test_d1_canonical_base64_malleability_and_forged_sibling_closed(self) -> None:
        # Flip unused trailing padding bit on 32-byte signature (32 % 3 == 2 -> 2 unused LSBs)
        sig_orig = self.env["signatures"][0]["sig"]
        alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
        idx = alpha.index(sig_orig[-2])
        sig_malleated = sig_orig[:-2] + alpha[idx ^ 1] + "="
        self.assertNotEqual(sig_malleated, sig_orig)

        env_mal = copy.deepcopy(self.env)
        env_mal["signatures"][0]["sig"] = sig_malleated
        # Legacy v1 accepted malleated padding; hardened v2 MUST reject
        self.assertIsNotNone(dsse_verify_hmac_sha256(env_mal, self.slsa_key))
        raw_v2, viols_v2 = dsse_verify_hmac_sha256_strict(env_mal, self.slsa_key)
        self.assertIsNone(raw_v2)
        self.assertIn("REJECT_DSSE_NONCANONICAL_SIG_B64", viols_v2)

        # Malformed sibling signature smuggling
        env_sib = copy.deepcopy(self.env)
        env_sib["signatures"].insert(0, {"keyid": "attacker", "sig": "!!!NOT_B64!!!"})
        self.assertEqual(verify_slsa_provenance(env_sib, self.slsa_key).verdict, "ACCEPT")
        res_sib = verify_slsa_provenance_v2_hardened(env_sib, self.slsa_key)
        self.assertEqual(res_sib.verdict, "REJECT")
        self.assertIn("REJECT_DSSE_NONCANONICAL_SIG_B64", res_sib.violations)

        # Duplicate keyid rejection
        env_dup = copy.deepcopy(self.env)
        env_dup["signatures"].append(copy.deepcopy(env_dup["signatures"][0]))
        res_dup = verify_slsa_provenance_v2_hardened(env_dup, self.slsa_key)
        self.assertEqual(res_dup.verdict, "REJECT")
        self.assertIn("REJECT_DSSE_DUPLICATE_KEYID", res_dup.violations)

    def test_ce1_forged_32b_canonical_b64_sibling_and_extra_keys_rejected(self) -> None:
        # Forged sibling with VALID canonical Base64 and exact 32-byte length MUST be rejected
        forged_b64 = base64.b64encode(b"\x00" * 32).decode("ascii")
        env_forged = copy.deepcopy(self.env)
        env_forged["signatures"].insert(0, {"keyid": "attacker-forged", "sig": forged_b64})
        res_forged = verify_slsa_provenance_v2_hardened(env_forged, self.slsa_key)
        self.assertEqual(res_forged.verdict, "REJECT")
        self.assertIn("REJECT_DSSE_FORGED_SIBLING_SIGNATURE", res_forged.violations)

        # Even with expected_keyid pinned, unexpected keyid sibling MUST be rejected
        legit_kid = self.env["signatures"][0]["keyid"]
        res_pinned = verify_slsa_provenance_v2_hardened(env_forged, self.slsa_key, expected_keyid=legit_kid)
        self.assertEqual(res_pinned.verdict, "REJECT")
        self.assertIn("REJECT_DSSE_UNEXPECTED_KEYID_SIBLING", res_pinned.violations)

        # Extra smuggled key inside signature entry MUST be rejected
        env_extra = copy.deepcopy(self.env)
        env_extra["signatures"][0]["evil"] = "smuggled"
        res_extra = verify_slsa_provenance_v2_hardened(env_extra, self.slsa_key)
        self.assertEqual(res_extra.verdict, "REJECT")
        self.assertIn("REJECT_DSSE_MALFORMED_SIGNATURE_ENTRY", res_extra.violations)

    def test_d2_uppercase_hex_whitespace_name_empty_expected_and_extra_trojan_closed(self) -> None:
        stmt_bad = copy.deepcopy(self.stmt)
        stmt_bad["subject"] = [
            {"name": "   ", "digest": {"sha256": "A" * 64}},
            {"name": "trojan.bin", "digest": {"sha256": "B" * 64}},
        ]
        env_bad = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_bad), self.slsa_key)
        res = verify_slsa_provenance_v2_hardened(env_bad, self.slsa_key, expected_subjects={})
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_INVALID_SUBJECT_NAME", res.violations)
        self.assertIn("REJECT_SLSA_NONCANONICAL_SUBJECT_DIGEST", res.violations)
        self.assertIn("REJECT_SLSA_EMPTY_EXPECTED_SUBJECTS", res.violations)

        # Empty expected_subjects fail-open check: legacy v1 accepts valid stmt with {}
        self.assertEqual(verify_slsa_provenance(self.env, self.slsa_key, expected_subjects={}).verdict, "ACCEPT")
        res_empty = verify_slsa_provenance_v2_hardened(self.env, self.slsa_key, expected_subjects={})
        self.assertEqual(res_empty.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_EMPTY_EXPECTED_SUBJECTS", res_empty.violations)

        # Trojan extra subject alongside valid expected subject
        stmt_trojan = copy.deepcopy(self.stmt)
        stmt_trojan["subject"].append({"name": "backdoor.so", "digest": {"sha256": self.digest_b}})
        env_trojan = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_trojan), self.slsa_key)
        res_tr = verify_slsa_provenance_v2_hardened(
            env_trojan,
            self.slsa_key,
            expected_subjects={"proofgate.whl": self.digest_a},
            strict_exact_subjects=True,
        )
        self.assertEqual(res_tr.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_UNEXPECTED_EXTRA_SUBJECT", res_tr.violations)

    def test_ce3_subject_path_and_unicode_nfc_aliasing_rejected(self) -> None:
        # Path alias: proofgate.whl vs ./proofgate.whl
        stmt_path = copy.deepcopy(self.stmt)
        stmt_path["subject"].append({"name": "./proofgate.whl", "digest": {"sha256": self.digest_b}})
        env_path = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_path), self.slsa_key)
        res_path = verify_slsa_provenance_v2_hardened(env_path, self.slsa_key)
        self.assertEqual(res_path.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_DUPLICATE_SUBJECT", res_path.violations)

        # Unicode NFC vs NFD alias
        stmt_uni = copy.deepcopy(self.stmt)
        stmt_uni["subject"] = [
            {"name": "caf\u00e9.whl", "digest": {"sha256": self.digest_a}},
            {"name": "cafe\u0301.whl", "digest": {"sha256": self.digest_b}},
        ]
        env_uni = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_uni), self.slsa_key)
        res_uni = verify_slsa_provenance_v2_hardened(env_uni, self.slsa_key)
        self.assertEqual(res_uni.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_DUPLICATE_SUBJECT", res_uni.violations)

    def test_d3_temporal_inversion_build_type_and_noncanonical_jcs_closed(self) -> None:
        stmt_inv = copy.deepcopy(self.stmt)
        stmt_inv["predicate"]["runDetails"]["metadata"]["startedOn"] = "2026-11-28T20:00:00Z"
        stmt_inv["predicate"]["runDetails"]["metadata"]["finishedOn"] = "2020-01-01T00:00:00Z"
        stmt_inv["predicate"]["buildDefinition"]["buildType"] = "https://evil.invalid/v1"
        env_inv = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_inv), self.slsa_key)

        res_inv = verify_slsa_provenance_v2_hardened(
            env_inv,
            self.slsa_key,
            expected_build_type=DEFAULT_BUILD_TYPE,
        )
        self.assertEqual(res_inv.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_TEMPORAL_INVERSION", res_inv.violations)
        self.assertIn("REJECT_SLSA_BUILD_TYPE_MISMATCH", res_inv.violations)

        # Non-canonical JSON whitespace formatting rejected
        pretty_bytes = json.dumps(self.stmt, indent=2).encode("utf-8")
        env_pretty = dsse_sign_hmac_sha256(pretty_bytes, self.slsa_key)
        res_pretty = verify_slsa_provenance_v2_hardened(env_pretty, self.slsa_key, require_canonical_jcs=True)
        self.assertEqual(res_pretty.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_NONCANONICAL_JCS_PAYLOAD", res_pretty.violations)

    def test_ce2_nanosecond_temporal_inversion_and_sth_rollback_rejected(self) -> None:
        # Sub-microsecond inversion: .000000999Z -> .000000001Z (998 ns rollback)
        self.assertEqual(
            parse_rfc3339_utc("2026-11-28T18:00:00.000000999Z"),
            parse_rfc3339_utc("2026-11-28T18:00:00.000000001Z"),
        )
        self.assertGreater(
            parse_rfc3339_utc_ns("2026-11-28T18:00:00.000000999Z"),
            parse_rfc3339_utc_ns("2026-11-28T18:00:00.000000001Z"),
        )
        stmt_ns = copy.deepcopy(self.stmt)
        stmt_ns["predicate"]["runDetails"]["metadata"]["startedOn"] = "2026-11-28T18:00:00.000000999Z"
        stmt_ns["predicate"]["runDetails"]["metadata"]["finishedOn"] = "2026-11-28T18:00:00.000000001Z"
        env_ns = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_ns), self.slsa_key)
        res_ns = verify_slsa_provenance_v2_hardened(env_ns, self.slsa_key)
        self.assertEqual(res_ns.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_TEMPORAL_INVERSION", res_ns.violations)

    def test_d4_strict_32_byte_node_hash_blocks_boundary_shift_collision(self) -> None:
        a = b"X" * 32
        b = b"Y" * 32
        # Unchecked hash_node collides on (31B, 33B)
        self.assertEqual(hash_node(a[:31], a[31:] + b), hash_node(a, b))
        # Hardened v2 strictly rejects non-32B
        with self.assertRaises(ValueError):
            hash_node_strict_32_v2(a[:31], a[31:] + b)
        self.assertEqual(len(hash_node_strict_32_v2(a, b)), 32)

    def test_d5_end_to_end_slsa_merkle_transparency_receipt_and_consistency(self) -> None:
        leaves_v1 = [b"prior-leaf-0", b"prior-leaf-1", self.raw_stmt]
        tree_v1 = MerkleTree(leaves_v1)
        sth_v1 = sign_tree_head_dsse(tree_v1.size, tree_v1.root_hex, "2026-11-28T18:05:00Z", self.log_key)
        sth_ok, sth_viols = verify_tree_head_dsse(sth_v1, self.log_key)
        self.assertIsNotNone(sth_ok)
        self.assertEqual(sth_viols, [])

        # Append 2 more leaves -> size 5
        leaves_v2 = leaves_v1 + [b"later-leaf-3", b"later-leaf-4"]
        tree_v2 = MerkleTree(leaves_v2)
        receipt = build_slsa_merkle_receipt(
            self.env,
            tree_v2,
            2,
            self.log_key,
            timestamp_utc="2026-11-28T18:10:00Z",
            previous_tree_size=3,
            previous_sth_envelope=sth_v1,
        )
        res = verify_slsa_merkle_receipt(
            receipt,
            self.slsa_key,
            self.log_key,
            expected_subjects={"proofgate.whl": self.digest_a},
            expected_builder_id=DEFAULT_BUILDER_ID,
            expected_build_type=DEFAULT_BUILD_TYPE,
            require_consistency=True,
        )
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.primary_code, "SLSA_MERKLE_RECEIPT_VERIFIED")
        self.assertTrue(res.consistency_verified)

        # Tamper inclusion path -> REJECT
        tampered = copy.deepcopy(receipt)
        tampered["inclusionProof"]["auditPath"][0] = "0" * 64
        res_t = verify_slsa_merkle_receipt(tampered, self.slsa_key, self.log_key, require_consistency=True)
        self.assertEqual(res_t.verdict, "REJECT")
        self.assertIn("REJECT_RECEIPT_INCLUSION_PROOF_INVALID", res_t.violations)

        # STH timestamp rollback -> REJECT
        rollback_receipt = build_slsa_merkle_receipt(
            self.env,
            tree_v2,
            2,
            self.log_key,
            timestamp_utc="2026-11-28T18:02:00Z",
            previous_tree_size=3,
            previous_sth_envelope=sth_v1,
        )
        res_rb = verify_slsa_merkle_receipt(rollback_receipt, self.slsa_key, self.log_key, require_consistency=True)
        self.assertEqual(res_rb.verdict, "REJECT")
        self.assertIn("REJECT_RECEIPT_STH_TIMESTAMP_ROLLBACK", res_rb.violations)

        # SARIF export with zero chr(36)
        sarif = slsa_merkle_v2_to_sarif(res_rb, artifact_uri="receipts/test.json")
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(json.dumps(sarif).count(chr(36)), 0)

    def test_ce4_backdated_sth_before_build_finish_and_shared_key_rejected(self) -> None:
        tree = MerkleTree([self.raw_stmt])
        # STH timestamp precedes build finishedOn (2026-11-28T18:01:00Z)
        backdated = build_slsa_merkle_receipt(
            self.env,
            tree,
            0,
            self.log_key,
            timestamp_utc="2026-11-28T18:00:59.999999999Z",
        )
        res_bd = verify_slsa_merkle_receipt(backdated, self.slsa_key, self.log_key)
        self.assertEqual(res_bd.verdict, "REJECT")
        self.assertIn("REJECT_RECEIPT_STH_PRECEDES_BUILD", res_bd.violations)

        # Shared builder/log key MUST be rejected by default
        shared_receipt = build_slsa_merkle_receipt(
            self.env,
            tree,
            0,
            self.slsa_key,
            timestamp_utc="2026-11-28T18:05:00Z",
        )
        res_sk = verify_slsa_merkle_receipt(shared_receipt, self.slsa_key, self.slsa_key)
        self.assertEqual(res_sk.verdict, "REJECT")
        self.assertIn("REJECT_RECEIPT_SHARED_BUILDER_LOG_KEY", res_sk.violations)

    def test_pbt_10000_canonical_b64_hex_temporal_and_supermodular_gate(self) -> None:
        rng = random.Random(20261128)
        for _ in range(10000):
            n = rng.randint(0, 48)
            raw = rng.randbytes(n)
            enc = base64.b64encode(raw).decode("ascii")
            self.assertEqual(decode_canonical_base64(enc), raw)
            if n % 3 == 2:
                alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
                mal = enc[:-2] + alpha[alpha.index(enc[-2]) ^ 1] + "="
                self.assertIsNone(decode_canonical_base64(mal))
            hx = raw.hex()
            if len(hx) == 64:
                self.assertTrue(is_canonical_sha256_hex(hx))
                if any(c in "abcdef" for c in hx):
                    self.assertFalse(is_canonical_sha256_hex(hx.upper()))

        self.assertEqual(slsa_merkle_v2_hardened_gate_bps.__code__.co_names, ())
        self.assertEqual(slsa_merkle_v2_hardened_gate_bps(1, 1, 60, 60, 60), 5200)
        self.assertEqual(slsa_merkle_v2_hardened_gate_bps(1, 1, 100, 100, 100), 36160)
        self.assertEqual(slsa_merkle_v2_hardened_gate_bps(True, 1, 100, 100, 100), -30000)
        self.assertEqual(slsa_merkle_v2_hardened_gate_bps(0, 1, 100, 100, 100), -29000)
        self.assertEqual(slsa_merkle_v2_hardened_gate_bps(1, 1, 59, 100, 100), -26000)
        for x in (60, 75, 99):
            for y in (60, 80, 99):
                for z in (60, 85, 99):
                    h_xy = (
                        slsa_merkle_v2_hardened_gate_bps(1, 1, x + 1, y + 1, z)
                        - slsa_merkle_v2_hardened_gate_bps(1, 1, x + 1, y, z)
                        - slsa_merkle_v2_hardened_gate_bps(1, 1, x, y + 1, z)
                        + slsa_merkle_v2_hardened_gate_bps(1, 1, x, y, z)
                    )
                    self.assertEqual(h_xy, 2)

    def test_cli_check_slsa_merkle_v2_and_action_runner_integration(self) -> None:
        st = run_slsa_merkle_v2_self_test()
        self.assertEqual(st["status"], "PASS")
        self.assertEqual(st["verdict"], "ACCEPT")
        self.assertTrue(st["co_names_empty"])
        self.assertEqual(st["gate_score_bps"], 36160)

        for subcmd in ("check-slsa-merkle-v2", "slsa-merkle-v2", "check-slsa-v2"):
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([subcmd, "--self-test", "--format", "json"])
            self.assertEqual(rc, 0)
            raw = buf.getvalue()
            self.assertNotIn(chr(36), raw)
            payload = json.loads(raw)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["primary_code"], "SLSA_MERKLE_V2_SELFTEST_PASS")

        # Adversarial demo returns exit code 1
        adv_buf = io.StringIO()
        with contextlib.redirect_stdout(adv_buf):
            rc_adv = cli_main(["check-slsa-merkle-v2", "--adversarial-demo", "--format", "json"])
        self.assertEqual(rc_adv, 1)
        adv_obj = json.loads(adv_buf.getvalue())
        self.assertEqual(adv_obj["verdict"], "REJECT")
        self.assertIn("REJECT_DSSE_FORGED_SIBLING_SIGNATURE", adv_obj["violations"])

        # File mode + --sarif-out
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            bundle_file = td_path / "receipt_bundle.json"
            sarif_file = td_path / "out.sarif.json"
            bundle_file.write_text(json.dumps(build_slsa_merkle_v2_selftest_bundle(), indent=2), encoding="utf-8")

            f_buf = io.StringIO()
            with contextlib.redirect_stdout(f_buf):
                rc_file = cli_main([
                    "check-slsa-merkle-v2",
                    str(bundle_file),
                    "--require-consistency",
                    "--sarif-out",
                    str(sarif_file),
                    "--format",
                    "json",
                ])
            self.assertEqual(rc_file, 0)
            f_obj = json.loads(f_buf.getvalue())
            self.assertEqual(f_obj["verdict"], "ACCEPT")
            self.assertTrue(f_obj["consistency_verified"])
            self.assertTrue(sarif_file.is_file())
            sarif_txt = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_txt)
            self.assertEqual(json.loads(sarif_txt)["version"], "2.1.0")

        # GitHub Action Runner integration
        self.assertIn("check-slsa-merkle-v2", ALLOWED_ACTION_MODES)
        self.assertIn("check-slsa-merkle-v2", SARIF_OUT_MODES)
        act_buf = io.StringIO()
        with mock.patch.dict(
            os.environ,
            {
                "INPUT_MODE": "check-slsa-merkle-v2",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_STRICT": "true",
                "INPUT_SARIF_OUT": "",
            },
            clear=False,
        ):
            with contextlib.redirect_stdout(act_buf):
                rc_act = run_from_env()
        self.assertEqual(rc_act, 0)
        self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")

    def test_cloudrun_and_unified_v270_slsa_merkle_v2_endpoints(self) -> None:
        # 1. GET /v1/audit/slsa-merkle-v2/health & /rules via unified router and Cloud Run adapter
        for get_path in SLSA_MERKLE_V2_GET_PATHS:
            st, hdrs, body = v270.handle_unified_v270_http("GET", get_path, {}, b"")
            self.assertEqual(st, 200, get_path)
            self.assertNotIn(36, body)
            doc = json.loads(body.decode("utf-8"))
            self.assertEqual(doc["gate"], "ProofGate.SlsaMerkleV2HardenedGate")
            self.assertEqual(doc["currency"], "USD")
            cr_res = cr_v270.dispatch_v240_cloudrun_get(get_path, {})
            self.assertIsNotNone(cr_res)
            self.assertEqual(cr_res[0], 200)

        # 2. POST /v1/audit/slsa-merkle-v2 with clean bundle
        clean_payload = json.dumps(build_slsa_merkle_v2_selftest_bundle()).encode("utf-8")
        for post_path in ("/v1/audit/slsa-merkle-v2", "/v2/audit/slsa-merkle-v2", "/check-slsa-merkle-v2"):
            self.assertTrue(cr_v270.should_intercept_v240_raw_post(post_path))
            st, hdrs, body = v270.handle_unified_v270_http(
                "POST",
                post_path,
                {"Content-Type": "application/json"},
                clean_payload,
            )
            self.assertEqual(st, 200, post_path)
            self.assertNotIn(36, body)
            doc = json.loads(body.decode("utf-8"))
            self.assertEqual(doc["verdict"], "ACCEPT")
            self.assertEqual(doc["primary_code"], "SLSA_MERKLE_RECEIPT_VERIFIED")
            self.assertTrue(doc["consistency_verified"])
            self.assertEqual(doc["gate_score_bps"], 36160)

        # 3. POST /v1/audit/slsa-merkle-v2/sarif with adversarial preset -> HTTP 422 SARIF
        adv_payload = json.dumps({"preset": "adversarial_demo"}).encode("utf-8")
        st_s, hdrs_s, body_s = v270.handle_unified_v270_http(
            "POST",
            "/v1/audit/slsa-merkle-v2/sarif",
            {"Content-Type": "application/json"},
            adv_payload,
        )
        self.assertEqual(st_s, 422)
        self.assertTrue(hdrs_s["Content-Type"].startswith("application/sarif+json"))
        self.assertNotIn(36, body_s)
        sarif_doc = json.loads(body_s.decode("utf-8"))
        self.assertEqual(sarif_doc["version"], "2.1.0")
        rule_ids = {r["ruleId"] for r in sarif_doc["runs"][0]["results"]}
        self.assertIn("REJECT_DSSE_FORGED_SIBLING_SIGNATURE", rule_ids)
        self.assertIn("REJECT_RECEIPT_INCLUSION_PROOF_INVALID", rule_ids)

        # 4. KURAL-3 chr(36) body rejected with HTTP 422
        bad_kural3 = ("{\"note\": \"" + chr(36) + "100\"}").encode("utf-8")
        st_k3, _, body_k3 = v270.handle_unified_v270_http(
            "POST",
            "/v1/audit/slsa-merkle-v2",
            {"Content-Type": "application/json"},
            bad_kural3,
        )
        self.assertEqual(st_k3, 422)
        self.assertNotIn(36, body_k3)
        self.assertEqual(json.loads(body_k3.decode("utf-8"))["code"], "REJECT_KURAL3_CHR36_BODY")

    def test_zero_chr36_hygiene_across_all_deliverable_files(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            root / "proofgate" / "muhur_rfc6962.py",
            root / "proofgate" / "slsa_merkle_v2_hardened_gate.py",
            root / "proofgate" / "cli.py",
            root / "proofgate" / "action_runner.py",
            root / "proofgate" / "live_v270_bartleby_specguard_unified_router.py",
            root / "proofgate" / "cloudrun_v270_adapter.py",
            root / "formal" / "ProofGateSlsaMerkleV2HardenedSoundness.lean",
            root / "tests" / "test_slsa_merkle_v2_hardened_gate.py",
        ]
        for p in targets:
            self.assertEqual(p.read_text(encoding="utf-8").count(chr(36)), 0, f"chr(36) found in {p.name}")


if __name__ == "__main__":
    unittest.main()
