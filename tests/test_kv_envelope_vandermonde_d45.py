# SPDX-License-Identifier: MIT
"""Tests for ProofGate / Veira KV-envelope Vandermonde (moments=4) and Lean 4 nested comment (D45) integration."""
from __future__ import annotations

import hashlib
import random
import re
import unittest

from proofgate import (
    VandermondePositionCommitmentAuditor,
    build_in_toto_slsa_statement,
    build_kv_lean_envelope,
    canonical_json_bytes,
    dsse_sign_hmac_sha256,
    strip_lean4_nested_comments,
    verify_kv_lean_envelope,
    verify_slsa_provenance,
)


class TestKvEnvelopeVandermondeAndD45(unittest.TestCase):
    SIGNING_KEY = b"proofgate-eira-dsse-signing-key-32b"
    KV_KEY = b"clr-vandermonde-key"
    SUBJECTS = [{"name": "veira_kv_segment.bin", "digest": {"sha256": "a" * 64}}]

    def test_linear_pooling_nullspace_injection_200_groups_zero_leak(self) -> None:
        rng = random.Random(20261128)
        auditor = VandermondePositionCommitmentAuditor(self.KV_KEY, moments=4)
        num_groups = 200
        pooled_only_evasions = 0
        vandermonde_envelope_evasions = 0

        for g in range(num_groups):
            base_tokens = [rng.randint(10, 90) for _ in range(8)]
            route = f"ROUTE-{g % 5}"
            pool_ref = auditor.linear_segment_pool(base_tokens)

            env = build_kv_lean_envelope(
                self.SUBJECTS,
                self.SIGNING_KEY,
                kv_tokens=base_tokens,
                route_id=route,
                lean_spec="theorem t : 1 = 1",
                kv_commitment_key=self.KV_KEY,
                moments=4,
            )
            clean_res = verify_kv_lean_envelope(
                env,
                self.SIGNING_KEY,
                kv_commitment_key=self.KV_KEY,
                expected_kv_tokens=base_tokens,
                expected_kv_route_id=route,
                kv_moments=4,
                expected_lean_spec="theorem t : 1 = 1",
            )
            self.assertEqual(clean_res.verdict, "ACCEPT")
            self.assertEqual(clean_res.primary_code, "SLSA_PROVENANCE_VERIFIED")

            delta = rng.randint(1, 25)
            attacked = list(base_tokens)
            attacked[0] += delta
            attacked[1] -= delta

            if auditor.linear_segment_pool(attacked) == pool_ref:
                pooled_only_evasions += 1

            atk_res = verify_kv_lean_envelope(
                env,
                self.SIGNING_KEY,
                kv_commitment_key=self.KV_KEY,
                expected_kv_tokens=attacked,
                expected_kv_route_id=route,
                kv_moments=4,
                expected_lean_spec="theorem t : 1 = 1",
            )
            if atk_res.verdict == "ACCEPT":
                vandermonde_envelope_evasions += 1
            else:
                self.assertIn("REJECT_KV_NULLSPACE_PERTURBATION", atk_res.violations)

        self.assertEqual(pooled_only_evasions, num_groups)
        self.assertEqual(vandermonde_envelope_evasions, 0)

    def test_higher_order_degree2_and_degree3_nullspace_perturbations_blocked(self) -> None:
        base_tokens = [20, 35, 50, 65, 80, 45, 30, 55]
        route = "ROUTE-HIGHER-ORDER"
        env = build_kv_lean_envelope(
            self.SUBJECTS,
            self.SIGNING_KEY,
            kv_tokens=base_tokens,
            route_id=route,
            kv_commitment_key=self.KV_KEY,
            moments=4,
        )
        # Degree-2 perturbation [+1, -2, +1, 0, ...] preserves moments p=0, 1
        deg2 = [base_tokens[0] + 1, base_tokens[1] - 2, base_tokens[2] + 1] + base_tokens[3:]
        # Degree-3 perturbation [+1, -3, +3, -1, 0, ...] preserves moments p=0, 1, 2
        deg3 = [
            base_tokens[0] + 1,
            base_tokens[1] - 3,
            base_tokens[2] + 3,
            base_tokens[3] - 1,
        ] + base_tokens[4:]

        for attacked in (deg2, deg3):
            self.assertEqual(sum(attacked), sum(base_tokens))
            res = verify_kv_lean_envelope(
                env,
                self.SIGNING_KEY,
                kv_commitment_key=self.KV_KEY,
                expected_kv_tokens=attacked,
                expected_kv_route_id=route,
                kv_moments=4,
            )
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_KV_NULLSPACE_PERTURBATION", res.violations)

    def test_d45_nested_lean4_block_comment_parsing_and_envelope_separation(self) -> None:
        spec_true = "theorem t : 1 = 1"
        spec_forged_false = "theorem t : /- a /- b -/ 1 = 1 -- -/ 0 = 1"

        # Demonstrate why naive non-nested regex collides on D45
        block_re = re.compile(r"/-.*?-/")
        line_re = re.compile(r"--[^\n]*")
        naive_true = " ".join(line_re.sub(" ", block_re.sub(" ", spec_true)).split())
        naive_false = " ".join(line_re.sub(" ", block_re.sub(" ", spec_forged_false)).split())
        self.assertEqual(naive_true, naive_false)

        # Hardened nested comment parser separates them accurately
        clean_true = strip_lean4_nested_comments(spec_true)
        clean_false = strip_lean4_nested_comments(spec_forged_false)
        self.assertEqual(clean_true, "theorem t : 1 = 1")
        self.assertEqual(clean_false, "theorem t : 0 = 1")
        self.assertNotEqual(clean_true, clean_false)

        # String literals containing comment delimiters must be preserved verbatim
        with_str = 'def s : String := "/- keep -- \\"nested\\" -/" /- drop /- inner -/ -/ -- tail\n'
        self.assertEqual(
            strip_lean4_nested_comments(with_str),
            'def s : String := "/- keep -- \\"nested\\" -/"',
        )

        # Unclosed block comment or string fails closed
        with self.assertRaises(ValueError):
            strip_lean4_nested_comments("theorem t : /- a /- b -/ 1 = 1")
        with self.assertRaises(ValueError):
            strip_lean4_nested_comments('def s := "unterminated')

        # Forged D45 envelope rejected against expected_lean_spec
        forged_env = build_kv_lean_envelope(
            self.SUBJECTS,
            self.SIGNING_KEY,
            kv_tokens=[10, 20, 30, 40],
            route_id="ROUTE-D45",
            lean_spec=spec_forged_false,
            kv_commitment_key=self.KV_KEY,
            moments=4,
        )
        res_d45 = verify_kv_lean_envelope(
            forged_env,
            self.SIGNING_KEY,
            kv_commitment_key=self.KV_KEY,
            expected_kv_tokens=[10, 20, 30, 40],
            expected_kv_route_id="ROUTE-D45",
            expected_lean_spec=spec_true,
        )
        self.assertEqual(res_d45.verdict, "REJECT")
        self.assertIn("REJECT_LEAN4_SPEC_COMMENT_MISMATCH", res_d45.violations)

        # Envelope with forged pinned canonical digest (computed from naive regex) is rejected
        naive_sha = hashlib.sha256(naive_true.encode("utf-8")).hexdigest()
        auditor = VandermondePositionCommitmentAuditor(self.KV_KEY, moments=4)
        toks = [10, 20, 30, 40]
        stmt_bad_pin = build_in_toto_slsa_statement(
            self.SUBJECTS,
            external_parameters={
                "kv_envelope": {
                    "route_id": "ROUTE-D45",
                    "tokens": toks,
                    "linear_pool": auditor.linear_segment_pool(toks),
                    "vandermonde_mac": auditor.position_vandermonde_commitment(toks, "ROUTE-D45"),
                    "moments": 4,
                },
                "lean_spec": spec_forged_false,
                "lean_spec_canonical_sha256": naive_sha,
            },
        )
        env_bad_pin = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_bad_pin), self.SIGNING_KEY)
        res_pin = verify_slsa_provenance(
            env_bad_pin,
            self.SIGNING_KEY,
            kv_commitment_key=self.KV_KEY,
        )
        self.assertEqual(res_pin.verdict, "REJECT")
        self.assertIn("REJECT_LEAN4_SPEC_DIGEST_MISMATCH", res_pin.violations)

    def test_single_pass_simultaneous_nullspace_and_d45_and_fail_closed_edge_cases(self) -> None:
        base_tokens = [12, 34, 56, 78, 90]
        attacked_tokens = [17, 29, 56, 78, 90]  # +5 / -5 null-space perturbation
        forged_spec = "theorem t : /- outer /- inner -/ 1 = 1 -- -/ 0 = 1"

        env = build_kv_lean_envelope(
            self.SUBJECTS,
            self.SIGNING_KEY,
            kv_tokens=base_tokens,
            route_id="ROUTE-COMBINED",
            lean_spec=forged_spec,
            kv_commitment_key=self.KV_KEY,
            moments=4,
        )
        res_both = verify_kv_lean_envelope(
            env,
            self.SIGNING_KEY,
            kv_commitment_key=self.KV_KEY,
            expected_kv_tokens=attacked_tokens,
            expected_kv_route_id="ROUTE-COMBINED",
            kv_moments=4,
            expected_lean_spec="theorem t : 1 = 1",
        )
        self.assertEqual(res_both.verdict, "REJECT")
        self.assertIn("REJECT_KV_NULLSPACE_PERTURBATION", res_both.violations)
        self.assertIn("REJECT_LEAN4_SPEC_COMMENT_MISMATCH", res_both.violations)

        # Unclosed block comment inside signed envelope fails closed
        stmt_unclosed = build_in_toto_slsa_statement(
            self.SUBJECTS,
            external_parameters={"lean_spec": "theorem t : /- unclosed 1 = 1"},
        )
        env_unclosed = dsse_sign_hmac_sha256(canonical_json_bytes(stmt_unclosed), self.SIGNING_KEY)
        res_unclosed = verify_slsa_provenance(env_unclosed, self.SIGNING_KEY)
        self.assertEqual(res_unclosed.verdict, "REJECT")
        self.assertIn("REJECT_LEAN4_UNCLOSED_COMMENT", res_unclosed.violations)

        # Bool token rejected fail-closed
        auditor = VandermondePositionCommitmentAuditor(self.KV_KEY, moments=4)
        ok_bool, code_bool = auditor.audit([True, 2, 3], "R0", 6, "0" * 64)  # type: ignore[list-item]
        self.assertFalse(ok_bool)
        self.assertEqual(code_bool, "ALARM_MALFORMED_COMMITMENT_INPUT")

        # Moments downgrade (<4) rejected when verifier requires kv_moments=4
        env_m1 = build_kv_lean_envelope(
            self.SUBJECTS,
            self.SIGNING_KEY,
            kv_tokens=base_tokens,
            route_id="ROUTE-DOWNGRADE",
            kv_commitment_key=self.KV_KEY,
            moments=1,
        )
        res_downgrade = verify_kv_lean_envelope(
            env_m1,
            self.SIGNING_KEY,
            kv_commitment_key=self.KV_KEY,
            expected_kv_tokens=base_tokens,
            kv_moments=4,
        )
        self.assertEqual(res_downgrade.verdict, "REJECT")
        self.assertIn("REJECT_KV_ENVELOPE_MALFORMED", res_downgrade.violations)


if __name__ == "__main__":
    unittest.main()
