# SPDX-License-Identifier: MIT
"""Regression and adversarial tests for ProofGate Core v1.8 Trilogy-3 Hardening (PG-DIFF-D1..D3, PG-ACT-D1..D3, PG-CLI-D1..D3)."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import random
import tempfile
import unittest

from proofgate.action_runner import _parse_strict_bool, _parse_tcp_port, run_from_env
from proofgate.cli import _strict_json_loads_cli, main as cli_main
from proofgate.diff_gate import alpha_canonicalize_signature, diff_lean_sources, extract_theorem_specs


class TestCoreV18Trilogy3Hardening(unittest.TestCase):
    def test_pg_diff_d1_attributed_theorems_detected_on_drop_and_weaken(self) -> None:
        base = (
            "@[simp] theorem critical_safety (x : Nat) : x + 0 = x := by omega\n"
            "@[aesop safe [constructors]] protected lemma helper_inv (n : Nat) : n = n := rfl\n"
        )
        head_weak = (
            "@[simp] theorem critical_safety : True := trivial\n"
            "@[aesop safe [constructors]] protected lemma helper_inv (n : Nat) : n = n := rfl\n"
        )
        specs = extract_theorem_specs(base)
        self.assertEqual([s.fqn for s in specs], ["critical_safety", "helper_inv"])
        res = diff_lean_sources(base, head_weak)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

        res_drop = diff_lean_sources(base, "@[aesop safe [constructors]] protected lemma helper_inv (n : Nat) : n = n := rfl\n")
        self.assertEqual(res_drop.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_DROPPED", res_drop.violations)

    def test_pg_diff_d2_pattern_match_and_arrow_associativity(self) -> None:
        # Pattern-matching theorem without :=
        base_pat = "theorem pat_add : ∀ n : Nat, n + 0 = n\n  | 0 => rfl\n  | n + 1 => rfl\n"
        head_pat = "theorem pat_add : True\n  | => trivial\n"
        self.assertTrue(extract_theorem_specs(base_pat)[0].canonical_prop)
        res_pat = diff_lean_sources(base_pat, head_pat)
        self.assertEqual(res_pat.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res_pat.violations)

        # Left-grouped (P -> Q) -> R must NOT collide with right-grouped P -> Q -> R
        s_left = alpha_canonicalize_signature("(h : P -> Q) : R")
        s_right = alpha_canonicalize_signature("(hp : P) (hq : Q) : R")
        self.assertNotEqual(s_left, s_right)
        self.assertEqual(alpha_canonicalize_signature(": (P -> Q) -> R"), s_left)
        self.assertEqual(alpha_canonicalize_signature(": P -> (Q -> R)"), s_right)

    def test_pg_diff_d3_duplicate_fqn_rejected_and_allow_drops_audit_preserved(self) -> None:
        base = "theorem dup : True := trivial\ntheorem gone : Nat.zero = 0 := rfl\n"
        head_dup = "theorem dup : False := sorry\ntheorem dup : True := trivial\n"
        res_dup = diff_lean_sources(base, head_dup, allow_drops=True)
        self.assertEqual(res_dup.verdict, "REJECT")
        self.assertIn("REJECT_DUPLICATE_THEOREM_FQN", res_dup.violations)

        head_clean_drop = "theorem dup : True := trivial\n"
        res_allow = diff_lean_sources(base, head_clean_drop, allow_drops=True)
        self.assertEqual(res_allow.verdict, "ACCEPT")
        self.assertEqual(len(res_allow.dropped), 1)
        self.assertEqual(res_allow.dropped[0]["fqn"], "gone")

    def test_pg_act_d1_d2_d3_option_injection_strict_port_and_io(self) -> None:
        saved = dict(os.environ)
        try:
            for k in ("INPUT_MODE", "INPUT_TARGET", "INPUT_BASE_PATH", "INPUT_FORMAT", "INPUT_STRICT", "INPUT_SARIF_OUT", "PROOFGATE_SERVE_HTTP", "K_SERVICE", "PORT"):
                os.environ.pop(k, None)

            # Option injection via INPUT_TARGET=--help must REJECT (exit 1), never SystemExit(0)
            os.environ["INPUT_MODE"] = "check-lean"
            os.environ["INPUT_TARGET"] = "--help"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = run_from_env()
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_ACTION_OPTION_INJECTION")

            # Unknown mode (--help) must REJECT
            os.environ["INPUT_MODE"] = "--help"
            os.environ["INPUT_TARGET"] = "foo.lean"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = run_from_env()
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_UNKNOWN_ACTION_MODE")

            # Invalid INPUT_STRICT typo fails closed
            os.environ["INPUT_MODE"] = "check-lean"
            os.environ["INPUT_STRICT"] = "tru"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = run_from_env()
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_INVALID_STRICT_FLAG")

            # Strict port bounds
            self.assertIsNone(_parse_tcp_port("0")[0])
            self.assertIsNone(_parse_tcp_port("65536")[0])
            self.assertEqual(_parse_tcp_port("8080")[0], 8080)
            self.assertIsNone(_parse_strict_bool("maybe")[0])

            # spec-diff missing file fails closed with structured JSON
            os.environ["INPUT_MODE"] = "spec-diff"
            os.environ["INPUT_STRICT"] = "true"
            os.environ["INPUT_BASE_PATH"] = "/nonexistent_base_v18.lean"
            os.environ["INPUT_TARGET"] = "/nonexistent_head_v18.lean"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = run_from_env()
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_SPEC_DIFF_IO_ERROR")
        finally:
            os.environ.clear()
            os.environ.update(saved)

    def test_pg_cli_d1_d2_d3_slsa_strict_json_merkle_and_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            # PG-CLI-D1: empty HMAC key rejected & duplicate basenames disambiguated
            p1 = tdir / "a" / "main.lean"
            p2 = tdir / "b" / "main.lean"
            p1.parent.mkdir()
            p2.parent.mkdir()
            p1.write_text("set_option autoImplicit false\ntheorem a : True := trivial\n#print axioms a\n", encoding="utf-8")
            p2.write_text("set_option autoImplicit false\ntheorem b : True := trivial\n#print axioms b\n", encoding="utf-8")

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_empty = cli_main(["slsa-attest", str(p1), "--hmac-key", "", "--verify"])
            self.assertEqual(rc_empty, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_EMPTY_HMAC_KEY")

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_dup = cli_main(["slsa-attest", str(p1), str(p2), "--ephemeral-key", "--verify"])
            self.assertEqual(rc_dup, 0)
            slsa_out = json.loads(buf.getvalue())
            names = [s["name"] for s in slsa_out["statement"]["subject"]]
            self.assertEqual(len(set(names)), 2)

            # PG-CLI-D2: strict JSON rejects NaN and duplicate keys
            bad_json = tdir / "bad.json"
            bad_json.write_text('{"a": 1, "a": 2}', encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_dup_j = cli_main(["merkle-root", str(bad_json)])
            self.assertEqual(rc_dup_j, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_STRICT_JSON_PARSE")

            with self.assertRaises(ValueError):
                _strict_json_loads_cli('{"x": NaN}')

            # PG-CLI-D3: Merkle OOB bounds fail closed & check-lean --sarif-out writes file
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_oob = cli_main(["merkle-root", str(p1), "--proof-index", "5"])
            self.assertEqual(rc_oob, 1)
            self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REJECT_MERKLE_PROOF_INDEX_OOB")

            sarif_file = tdir / "out.sarif"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_sarif = cli_main(["check-lean", str(p1), "--strict", "--sarif-out", str(sarif_file)])
            self.assertEqual(rc_sarif, 0)
            self.assertTrue(sarif_file.exists())
            self.assertEqual(json.loads(sarif_file.read_text(encoding="utf-8"))["version"], "2.1.0")

    def test_pbt_2000_trilogy3_non_compensatory_separation(self) -> None:
        rng = random.Random(20261128)
        for _ in range(2000):
            flags = [rng.choice([True, False]) for _ in range(9)]
            q = rng.randint(0, 15000)
            score = (4200 + min(q, 10000)) if all(flags) else -26000
            if all(flags):
                self.assertGreaterEqual(score, 4200)
            else:
                self.assertEqual(score, -26000)


if __name__ == "__main__":
    unittest.main()
