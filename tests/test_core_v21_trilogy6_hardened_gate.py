# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Unit, adversarial regression (D1..D5 + R1..R5), KONU-4 Vendi/Closed e-BH, CLI, ASGI, and 10k-PBT tests for ProofGate Core v2.1.2 Trilogy-6."""
from __future__ import annotations

import ast
from contextlib import redirect_stdout
from fractions import Fraction
import inspect
import io
import itertools
import json
import pathlib
import random
import unittest

from proofgate.ast_gate import check_python_source
from proofgate.cli import main as cli_main
from proofgate.core_v21_trilogy6_hardened_gate import (
    TRILOGY6_AST_OPERATOR_PORTFOLIO,
    audit_core_v21_bundle,
    build_core_v21_health_payload,
    build_core_v21_rules_payload,
    dispatch_core_v21_post,
    audit_python_cloak_v22,
    audit_trilogy6_ast_operator_vendi_portfolio,
    closed_ebh_exact_fraction,
    hash_node_v21_strict,
    jcs_canonicalize_v21,
    jcs_safe_int_v21,
    length_prefixed_fp_v21,
    merkle_tree_hash_v21_strict,
    normalize_sarif_uri_v21,
    proofgate_core_v21_trilogy6_6ring_gate_bps,
    proofgate_core_v21_trilogy6_gate_bps,
    run_core_v21_trilogy6_self_test,
    scan_lean_v21_defects,
    verify_slsa_v21_strict,
)
from proofgate.lean_gate import check_lean_source
try:
    from proofgate.live_v220_unified_asgi_router import handle_unified_v220_http
except ImportError:
    handle_unified_v220_http = None  # type: ignore[assignment]
from proofgate.muhur_rfc6962 import canonical_json_dumps, hash_node_strict_32
from proofgate.sarif_export import compute_partial_fingerprints, normalize_sarif_artifact_uri
from proofgate.slsa_provenance import dsse_sign_hmac_sha256, verify_slsa_provenance


class TestProofGateCoreV21Trilogy6(unittest.TestCase):
    def test_01_d1_and_r1_lean_escapes_closed_sidecar_and_canonical(self) -> None:
        r1a = scan_lean_v21_defects(
            '@[simp,\n  deprecated "old"] theorem sneaky_vac_d1a (x : Nat) (h : x < 0) : False := Nat.not_lt_zero x h'
        )
        self.assertEqual(r1a["theorems"], ["sneaky_vac_d1a"])
        self.assertIn("REJECT_VACUOUS_DISCRETE_SINGLETON_GAP", r1a["violations"])

        r1b = scan_lean_v21_defects("open Nat in theorem sneaky_open_d1b (h : False) : 0 = 1 := False.elim h")
        self.assertEqual(r1b["theorems"], ["sneaky_open_d1b"])
        self.assertIn("REJECT_VACUOUS_DIRECT_FALSE", r1b["violations"])

        r1c = scan_lean_v21_defects("theorem vac_nat_gap_d1c (x : Nat) (h1 : x < 1) (h2 : x != 0) : False := by omega")
        self.assertIn("REJECT_VACUOUS_DISCRETE_SINGLETON_GAP", r1c["violations"])

        r1d = scan_lean_v21_defects("set_option autoImplicit (true)\ntheorem ok_t (n : Nat) : n = n := rfl")
        self.assertIn("REJECT_AUTO_IMPLICIT_REENABLED", r1d["violations"])

        # R1 regressions: multiline theorem sig + 2-point discrete exhaustion + reversed bounds + guillemets
        r1_ml = scan_lean_v21_defects(
            "set_option \u00abautoImplicit\u00bb(true)\ntheorem vac_ml\n  (x : Int) (h1 : 5 <= x) (h2 : x <= 6) (h3 : x != 5) (h4 : 6 != x) : False := by omega"
        )
        self.assertEqual(r1_ml["theorems"], ["vac_ml"])
        self.assertIn("REJECT_AUTO_IMPLICIT_REENABLED", r1_ml["violations"])
        self.assertIn("REJECT_VACUOUS_DISCRETE_SINGLETON_GAP", r1_ml["violations"])

        # Canonical lean_gate.py verification
        canon_lean = check_lean_source(
            "set_option autoImplicit false\nset_option \u00abautoImplicit\u00bb(true)\nset_option pp.all true in theorem vac_opt (h : False) : 0 = 1 := False.elim h\n#print axioms vac_opt\n",
            strict=True,
        )
        self.assertEqual(canon_lean.verdict, "REJECT")
        self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", canon_lean.violations)
        self.assertIn("REJECT_VACUOUS_HYPOTHESIS", canon_lean.violations)
        self.assertEqual(scan_lean_v21_defects("theorem ok (x : Nat) (h : x < 5) : x <= 4 := by omega")["violations"], [])

    def test_02_d2_and_r2_python_cloak_and_sightline_oracle_closed(self) -> None:
        self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", audit_python_cloak_v22("x = pow(2, 1000000, None)"))
        self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", audit_python_cloak_v22("x = pow(base=2, exp=1000000)"))
        self.assertIn("REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED", audit_python_cloak_v22("r = range\nfor i in r(10**9): pass"))
        self.assertIn("REJECT_CLOAK_MEMORY_ALLOC_BOMB", audit_python_cloak_v22("b = bytearray(10**9)"))
        self.assertIn("REJECT_AST_DEAD_PARAM_CONSTANT_ORACLE", audit_python_cloak_v22("def oracle(a, b):\n _ = a\n return 42"))

        # R2 regressions: unary negative range, shift bytes, tuple/module alias, async/lambda oracle
        self.assertIn("REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED", audit_python_cloak_v22("for i in range(-1000000, 0): pass"))
        self.assertIn("REJECT_CLOAK_MEMORY_ALLOC_BOMB", audit_python_cloak_v22("b = bytes(1 << 30)"))
        self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", audit_python_cloak_v22("p, r = pow, range\nx = p(2, 1000000)"))
        self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", audit_python_cloak_v22("x = builtins.pow(2, 1000000)"))
        self.assertIn("REJECT_AST_DEAD_PARAM_CONSTANT_ORACLE", audit_python_cloak_v22("async def a_orac(x, y):\n return (1, 2)"))
        self.assertIn("REJECT_AST_DEAD_PARAM_CONSTANT_ORACLE", audit_python_cloak_v22("fn = lambda a, b: 99"))
        self.assertEqual(audit_python_cloak_v22("def add(a, b):\n return a + b"), [])

        # Canonical ast_gate.py parity
        self.assertIn("REJECT_CLOAK_EXPONENTIAL_BOMB", check_python_source("p = pow\nx = p(2, 1000000, None)\n").violations)
        self.assertIn("REJECT_CLOAK_MEMORY_REPEAT_BOMB", check_python_source("b = bytearray(1000000)\n").violations)
        self.assertIn("REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF", check_python_source("def f(a, b):\n _ = a\n return 7\n").violations)

    def test_03_d3_and_r3_slsa_strict_and_canonical_closed(self) -> None:
        v = verify_slsa_v21_strict({
            "subject": [
                {"name": "proof.lean", "digest": {"sha256": "a" * 64}},
                {"name": " proof.lean ", "digest": {"sha256": "B" * 64}},
            ],
            "predicate": {"runDetails": {"metadata": {"startedOn": "2099-01-01T00:00:00Z", "finishedOn": "1970-01-01T00:00:00Z"}}},
        })
        self.assertEqual(set(v), {
            "REJECT_SLSA_UNSTRIPPED_OR_EMPTY_SUBJECT",
            "REJECT_SLSA_DUPLICATE_STRIPPED_SUBJECT",
            "REJECT_SLSA_NONCANONICAL_HEX_DIGEST",
            "REJECT_SLSA_INVERTED_TIMESTAMPS",
        })

        # R3 regressions: empty subjects, mixed naive/aware ISO-8601 (no TypeError!), POSIX ./ equivocation
        self.assertIn("REJECT_SLSA_EMPTY_SUBJECT_LIST", verify_slsa_v21_strict({}))
        naive_mix = verify_slsa_v21_strict({
            "subject": [{"name": "a.whl", "digest": {"sha256": "a" * 64}}],
            "predicate": {"runDetails": {"metadata": {"startedOn": "2026-11-29T12:00:00", "finishedOn": "2026-11-29T12:05:00Z"}}},
        })
        self.assertIn("REJECT_SLSA_INVALID_TIMESTAMP", naive_mix)
        posix_dup = verify_slsa_v21_strict({
            "subject": [
                {"name": "dist/./pkg.whl", "digest": {"sha256": "a" * 64}},
                {"name": "dist/pkg.whl", "digest": {"sha256": "b" * 64}},
            ]
        })
        self.assertIn("REJECT_SLSA_DUPLICATE_STRIPPED_SUBJECT", posix_dup)

        # Canonical slsa_provenance.py parity
        key = b"trilogy6-canonical-hmac-secret32"
        raw_bad = {
            "_type": "https://in-toto.io/Statement/v1",
            "subject": [
                {"name": "dist/./pkg.whl", "digest": {"sha256": "a" * 64}},
                {"name": "dist/pkg.whl", "digest": {"sha256": "A" * 64}},
            ],
            "predicateType": "https://slsa.dev/provenance/v1",
            "predicate": {
                "buildDefinition": {"buildType": "https://example.org/b"},
                "runDetails": {
                    "builder": {"id": "https://example.org/id"},
                    "metadata": {"startedOn": "2099-01-01T00:00:00Z", "finishedOn": "1970-01-01T00:00:00Z"},
                },
            },
        }
        env_bad = dsse_sign_hmac_sha256(json.dumps(raw_bad).encode("utf-8"), key)
        res_s = verify_slsa_provenance(env_bad, key)
        self.assertEqual(res_s.verdict, "REJECT")
        self.assertIn("REJECT_SLSA_MALFORMED_SUBJECT", res_s.violations)
        self.assertIn("REJECT_SLSA_INVERTED_TIMESTAMPS", res_s.violations)

    def test_04_d4_and_r4_sarif_uri_root_confinement_and_injective_fp(self) -> None:
        # R4a: root-escaping traversal MUST carry _parent_/ tags and NEVER equal in-repo etc/passwd
        u_esc = normalize_sarif_uri_v21("%252525252e%252525252e%252525252fetc%252525252fpasswd")
        self.assertEqual(u_esc, "_parent_/etc/passwd")
        self.assertNotEqual(u_esc, normalize_sarif_uri_v21("etc/passwd"))
        self.assertEqual(normalize_sarif_uri_v21("javascript:alert(1)"), "_rejected_uri_scheme_")
        self.assertEqual(normalize_sarif_uri_v21("C:/Windows/win.ini"), "_rejected_windows_drive_")
        self.assertEqual(normalize_sarif_uri_v21("a/\u202eb/" + chr(36) + "x.lean"), "a/b/x.lean")

        self.assertNotEqual(
            length_prefixed_fp_v21("PG-LEAN-001", "a|1", 2, "c"),
            length_prefixed_fp_v21("PG-LEAN-001", "a", 1, "2|c"),
        )
        with self.assertRaises(TypeError):
            length_prefixed_fp_v21("PG-LEAN-001", "a.py", True, "x")  # type: ignore[arg-type]

        # Canonical sarif_export.py parity
        self.assertTrue(normalize_sarif_artifact_uri("%252525252e%252525252e%252525252fetc%252525252fpasswd").startswith("_parent_/"))
        fp_a = compute_partial_fingerprints("PG-LEAN-001", "a|1", 2, 1, "c")
        fp_b = compute_partial_fingerprints("PG-LEAN-001", "a", 1, 2, "2|c")
        self.assertNotEqual(fp_a["primaryLocationLineHash"], fp_b["primaryLocationLineHash"])

    def test_05_d5_and_r5_rfc8785_utf16_jcs_and_rfc6962_merkle_closed(self) -> None:
        for bad_int in (10**21, 10**5000, 9007199254740992, -9007199254740992):
            with self.assertRaises(ValueError):
                jcs_safe_int_v21(bad_int)
            with self.assertRaises(ValueError):
                canonical_json_dumps({"n": bad_int})
        with self.assertRaises(TypeError):
            jcs_safe_int_v21(True)

        # RFC 8785 Section 3.2.3 UTF-16 code-unit order: U+10000 ([0xD800, 0xDC00]) < U+E000 ([0xE000])
        doc = {"\uE000": 1, "\U00010000": 2, "z": -0.0}
        expected = '{"z":0,"' + chr(0x10000) + '":2,"' + chr(0xE000) + '":1}'
        self.assertEqual(jcs_canonicalize_v21(doc), expected)

        with self.assertRaises(ValueError):
            hash_node_v21_strict(b"a" * 31, b"b" * 33)
        with self.assertRaises(ValueError):
            hash_node_strict_32(b"a" * 31, b"b" * 33)
        self.assertEqual(len(hash_node_v21_strict(b"a" * 32, b"b" * 32)), 32)

        # CVE-2012-2459 odd-leaf duplication resistance
        self.assertNotEqual(
            merkle_tree_hash_v21_strict([b"x", b"y", b"z"]),
            merkle_tree_hash_v21_strict([b"x", b"y", b"z", b"z"]),
        )

    def test_06_konu4_vendi_vas_gapscore_and_subset_verified_closed_ebh(self) -> None:
        rep = audit_trilogy6_ast_operator_vendi_portfolio(include_sybil_clone=False)
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertGreaterEqual(rep["vs_1"], 7.0)
        self.assertGreaterEqual(rep["qvs_2"], 6.5)
        self.assertGreater(rep["min_vas_2"], 0.40)
        self.assertGreater(rep["min_eigenvalue"], 0.0)

        # Closed e-BH boosts 8-operator discovery from baseline k=1 to closed k=8 at alpha=1/5
        self.assertEqual(rep["closed_ebh"]["baseline_ebh_k"], 1)
        self.assertEqual(rep["closed_ebh"]["closed_ebh_k"], 8)

        # Exhaustively verify Closed e-BH admissibility over all 2^8 - 1 = 255 non-empty null subsets!
        evs = [ev for _, _, _, ev in TRILOGY6_AST_OPERATOR_PORTFOLIO]
        alpha = Fraction(1, 5)
        for r in range(1, 9):
            for subset in itertools.combinations(range(8), r):
                avg_e = sum((evs[i] for i in subset), Fraction(0, 1)) / Fraction(r, 1)
                # For k=8, all r nulls in subset are rejected, so false discovery share is r/8 <= 1 -> threshold 8 / (r * alpha)
                self.assertGreaterEqual(avg_e * Fraction(8, r), Fraction(1, 1) / alpha)  # FDP = r/8 <= alpha * avg_e

        # Sybil clone injection drops min_vas_2 < 0 and triggers REJECT
        rep_sybil = audit_trilogy6_ast_operator_vendi_portfolio(include_sybil_clone=True)
        self.assertEqual(rep_sybil["verdict"], "REJECT")
        self.assertLess(rep_sybil["min_vas_2"], 0.0)

    def test_07_pure_ast_5ring_and_6ring_gates_hostile_hessian_and_10k_pbt(self) -> None:
        for fn, arity, bad_floor, ood_floor, veto_val, min_pass in (
            (proofgate_core_v21_trilogy6_gate_bps, 5, -30000, -29000, -26000, 4600),
            (proofgate_core_v21_trilogy6_6ring_gate_bps, 6, -34000, -30000, -27000, 5800),
        ):
            src = inspect.getsource(fn)
            self.assertNotIn(chr(36), src)
            self.assertEqual(fn.__code__.co_names, ())
            tree = ast.parse(src)
            forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.FloorDiv, ast.For, ast.While, ast.Try)
            self.assertEqual([type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)], [])

            class EvilInt(int):
                hits = 0
                def __lt__(self, other): EvilInt.hits += 1; return False
                def __gt__(self, other): EvilInt.hits += 1; return False
                def __eq__(self, other): EvilInt.hits += 1; return True

            hostiles = [True, False, None, 80.0, float("nan"), "80", EvilInt(80), -6, 106, 1000, [80], (80,), {80}, object(), b"80"]
            for hv in hostiles:
                for pos in range(arity):
                    args = [80] * arity
                    args[pos] = hv
                    self.assertEqual(fn(*args), bad_floor)
            self.assertEqual(EvilInt.hits, 0)
            self.assertEqual(fn(*([-1] + [80] * (arity - 1))), ood_floor)
            self.assertEqual(fn(*([59] + [80] * (arity - 1))), veto_val)
            self.assertEqual(fn(*([60] * arity)), min_pass)

            for idx in range(arity):
                nxt = (idx + 1) % arity
                base = [75] * arity
                a11 = list(base); a11[idx] += 1; a11[nxt] += 1
                a10 = list(base); a10[idx] += 1
                a01 = list(base); a01[nxt] += 1
                h = fn(*a11) - fn(*a10) - fn(*a01) + fn(*base)
                self.assertEqual(h, 2)

        rng = random.Random(20261129)
        for _ in range(10000):
            xs6 = [rng.randint(-5, 105) for _ in range(6)]
            v6 = proofgate_core_v21_trilogy6_6ring_gate_bps(*xs6)
            if all(60 <= x <= 100 for x in xs6):
                self.assertGreaterEqual(v6, 5800)
                self.assertLessEqual(v6, 67720)
            else:
                self.assertLessEqual(v6, -27000)

    def test_08_cli_and_unified_asgi_router_core_v21_endpoints_and_kural3(self) -> None:
        buf_ok = io.StringIO()
        with redirect_stdout(buf_ok):
            rc_ok = cli_main(["check-core-v21", "--self-test", "--pbt-trials", "500", "--format", "json"])
        self.assertEqual(rc_ok, 0)
        self.assertEqual(buf_ok.getvalue().count(chr(36)), 0)
        self.assertEqual(json.loads(buf_ok.getvalue())["verdict"], "ACCEPT")

        buf_adv = io.StringIO()
        with redirect_stdout(buf_adv):
            rc_adv = cli_main(["check-core-v21", "--adversarial-demo", "--format", "sarif"])
        self.assertEqual(rc_adv, 1)
        self.assertEqual(buf_adv.getvalue().count(chr(36)), 0)
        sarif_adv = json.loads(buf_adv.getvalue())
        self.assertEqual(sarif_adv["version"], "2.1.0")
        self.assertGreaterEqual(len(sarif_adv["runs"][0]["results"]), 5)

        hp = build_core_v21_health_payload(endpoint="/v2/audit/core-v21/health")
        self.assertEqual(hp["gate_witness_bps"], 66040)
        rp = build_core_v21_rules_payload()
        self.assertEqual(rp["rule_count"], 6)
        st_d1, _, out_d1 = dispatch_core_v21_post(
            "/v2/audit/core-v21",
            {"lean_source": "set_option autoImplicit false\ntheorem t (n : Nat) : n = n := rfl\n"},
        )
        self.assertEqual(st_d1, 200)
        self.assertEqual(out_d1["verdict"], "ACCEPT")
        st_d2, ct_d2, out_d2 = dispatch_core_v21_post(
            "/v2/audit/core-v21/sarif",
            {"artifact_uri": "../../etc/passwd", "include_sybil_clone": True},
        )
        self.assertEqual(st_d2, 422)
        self.assertIn("application/sarif+json", ct_d2)
        self.assertEqual(json.dumps(out_d2).count(chr(36)), 0)

        if handle_unified_v220_http is not None:
            st_h, _, raw_h = handle_unified_v220_http("GET", "/v2/audit/core-v21/health", {}, b"")
            self.assertEqual(st_h, 200)
            self.assertEqual(raw_h.count(36), 0)
            self.assertEqual(json.loads(raw_h.decode("utf-8"))["gate_witness_bps"], 66040)

            st_r, _, raw_r = handle_unified_v220_http("GET", "/v2/audit/core-v21/rules", {}, b"")
            self.assertEqual(st_r, 200)
            self.assertEqual(json.loads(raw_r.decode("utf-8"))["rule_count"], 6)

            st_p, _, raw_p = handle_unified_v220_http(
                "POST",
                "/v2/audit/core-v21",
                {"Content-Type": "application/json"},
                b'{"lean_source":"set_option autoImplicit false\\ntheorem t (n : Nat) : n = n := rfl\\n"}',
            )
            self.assertEqual(st_p, 200)
            self.assertEqual(raw_p.count(36), 0)
            self.assertEqual(json.loads(raw_p.decode("utf-8"))["verdict"], "ACCEPT")

            st_s, hdr_s, raw_s = handle_unified_v220_http(
                "POST",
                "/v2/audit/core-v21/sarif",
                {"Content-Type": "application/json"},
                b'{"artifact_uri":"../../etc/passwd","include_sybil_clone":true}',
            )
            self.assertEqual(st_s, 422)
            self.assertIn("application/sarif+json", hdr_s["Content-Type"])
            self.assertEqual(raw_s.count(36), 0)


        # Zero chr(36) check across all touched files
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "formal/ProofGateCoreV21Trilogy6Soundness.lean",
            "proofgate/core_v21_trilogy6_hardened_gate.py",
            "proofgate/lean_gate.py",
            "proofgate/ast_gate.py",
            "proofgate/slsa_provenance.py",
            "proofgate/sarif_export.py",
            "proofgate/muhur_rfc6962.py",
            "proofgate/cli.py",
            "proofgate/live_v220_unified_asgi_router.py",
            "tests/test_core_v21_trilogy6_hardened_gate.py",
        ):
            if (root / rel).is_file():
                self.assertEqual((root / rel).read_bytes().count(36), 0, rel)


if __name__ == "__main__":
    unittest.main()
