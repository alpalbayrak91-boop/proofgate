# SPDX-License-Identifier: MIT
"""Regression, hostile-probe, 10k-PBT, KONU-3 Counter-Model (CM1..CM6), CLI & Cloud Run HTTP
integration tests for ProofGate Gate 4.6 -> v4.7.0 Hardened (rev 4.7.1-cm6).
"""
from __future__ import annotations

import ast
from contextlib import redirect_stdout
import hashlib
import inspect
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
import urllib.parse
from unittest.mock import patch

from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.g46_v47_hardened_guardaware_schurvendi_gate import (
    COUNTERMODELS_CLOSED,
    FORMAL_SOUNDNESS_LEAN_PATH,
    FORMAL_SOUNDNESS_LEAN_SHA256,
    G46_V47_RULE_CATALOG,
    HARDENED_REVISION,
    ProofGateG46V47GuardAwareAuditor,
    audit_g46_v47_guardaware_bundle,
    build_g46_v47_adversarial_d1_d5_demo_bundle,
    build_g46_v47_selftest_bundle,
    build_g46_v47_spectral_mirage_demo_bundle,
    export_g46_v47_guardaware_sarif_v210,
    handle_g46_v47_guardaware_http,
    normalize_g46_v47_sarif_uri,
    proofgate_g46_v47_hardened_gate_bps,
    schur_safe_vendi_vs2_v47,
    strip_lean4_comments_and_strings_v47,
)


class EvilInt(int):
    calls = 0

    def __lt__(self, other):
        EvilInt.calls += 1
        return super().__lt__(other)

    def __gt__(self, other):
        EvilInt.calls += 1
        return super().__gt__(other)

    def __eq__(self, other):
        EvilInt.calls += 1
        return super().__eq__(other)

    def __ne__(self, other):
        EvilInt.calls += 1
        return super().__ne__(other)


class TestProofGateG46V47Hardened(unittest.TestCase):
    def test_01_d1_lexer_char_literal_unclosed_zwsp(self) -> None:
        aud = ProofGateG46V47GuardAwareAuditor()
        src = 'def q : Char := \'"\'\ntheorem bad_log (x : Real) : Real.log x = 0 := rfl\ntheorem vac : True := trivial\n'
        rep = aud.audit(src)
        self.assertFalse(rep.passed)
        rules = {f.rule_id for f in rep.findings}
        self.assertIn("LogNonPosGuard", rules)
        self.assertIn("VacuousGoalGuard", rules)

        _, errs = strip_lean4_comments_and_strings_v47("/- unclosed comment\ntheorem ok : 1 = 1 := rfl")
        self.assertIn("UNCLOSED_BLOCK_COMMENT", errs)

        zw = "theorem bad (x : Real) : Real.lo\u200bg x = 0 := rfl"
        self.assertFalse(aud.audit(zw).passed)

    def test_02_d2_per_decl_guard_isolation_nat_neg_unicode_tsum_recip(self) -> None:
        aud = ProofGateG46V47GuardAwareAuditor()
        leak = "lemma decoy (x : Real) (h : 0 < x) : 0 < x := h\ntheorem unguarded_log (x : Real) : Real.log x = 0 := rfl\n"
        rep_leak = aud.audit(leak)
        self.assertFalse(rep_leak.passed)
        self.assertIn("LogNonPosGuard", {f.rule_id for f in rep_leak.findings})

        nat_neg = "theorem nat_neg (n : Nat) (h : n < 0) : False := by omega"
        rep_nat = aud.audit(nat_neg)
        self.assertFalse(rep_nat.passed)
        self.assertIn("BidirectionalIntervalUnsatGuard", {f.rule_id for f in rep_nat.findings})

        recip = "theorem r (x : Real) : x\u207b\u00b9 = 0 := rfl"
        self.assertFalse(aud.audit(recip).passed)

        utsum = "theorem u (f : Nat -> Real) : \u2211' n, f n = 0 := rfl"
        self.assertFalse(aud.audit(utsum).passed)

        clean_lambda = "theorem ok (f : Nat -> Real) (hf : Summable f) : tsum (fun n => f n) = 0 := rfl"
        self.assertTrue(aud.audit(clean_lambda).passed)

    def test_03_d3_schur_vendi_fail_closed_and_convergence(self) -> None:
        self.assertFalse(schur_safe_vendi_vs2_v47([[1.0, 0.0], [0.0, float("nan")]], norms_sq=[1.0, float("nan")])["valid"])
        self.assertFalse(schur_safe_vendi_vs2_v47([[-10.0]], norms_sq=[1.0])["valid"])
        self.assertFalse(schur_safe_vendi_vs2_v47([[1.0]], norms_sq=[-2.0])["valid"])
        k20 = [[1.0 / (1.0 + abs(i - j)) for j in range(20)] for i in range(20)]
        res20 = schur_safe_vendi_vs2_v47(k20)
        self.assertTrue(res20["valid"])
        self.assertGreater(res20["vs2"], 5.0)

    def test_04_d4_zero_dunder_ast_hostile_and_10k_pbt(self) -> None:
        fn = proofgate_g46_v47_hardened_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        tree = ast.parse(inspect.getsource(fn))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, (ast.Call, ast.Attribute, ast.Subscript, ast.FloorDiv, ast.For, ast.While, ast.Try))

        EvilInt.calls = 0
        hostile_vals = [True, False, 1.0, float("nan"), float("inf"), "1", None, [], {}, EvilInt(1), EvilInt(95), 106, -6, 999, -999]
        for slot in range(5):
            for hv in hostile_vals:
                args = [1, 1, 95, 98, 92]
                args[slot] = hv  # type: ignore[assignment]
                self.assertEqual(fn(*args), -30000)
        self.assertEqual(EvilInt.calls, 0)

        self.assertEqual(fn(1, 1, 95, 98, 92), 27282)
        self.assertEqual(fn(1, 1, 60, 60, 60), 4200)
        self.assertEqual(fn(1, 1, 100, 100, 100), 31800)
        self.assertEqual(fn(0, 1, 95, 98, 92), -28000)
        self.assertEqual(fn(1, 0, 95, 98, 92), -27000)
        self.assertEqual(fn(1, 1, 59, 98, 92), -26000)
        self.assertEqual(fn(2, 1, 95, 98, 92), -29000)
        self.assertEqual(fn(1, 1, 101, 98, 92), -29000)

        rng = random.Random(20261128)
        for _ in range(10000):
            v = rng.randint(60, 99)
            f = rng.randint(60, 99)
            d = rng.randint(60, 99)
            s0 = fn(1, 1, v, f, d)
            self.assertGreaterEqual(s0, 4200)
            self.assertLessEqual(s0, 31800)
            self.assertGreaterEqual(fn(1, 1, v + 1, f, d) - s0, 150)
            self.assertGreaterEqual(fn(1, 1, v, f + 1, d) - s0, 150)
            self.assertGreaterEqual(fn(1, 1, v, f, d + 1) - s0, 150)
            self.assertEqual(fn(1, 1, v + 1, f + 1, d) - fn(1, 1, v + 1, f, d) - fn(1, 1, v, f + 1, d) + s0, 2)
            self.assertEqual(fn(1, 1, v + 1, f, d + 1) - fn(1, 1, v + 1, f, d) - fn(1, 1, v, f, d + 1) + s0, 2)
            self.assertEqual(fn(1, 1, v, f + 1, d + 1) - fn(1, 1, v, f + 1, d) - fn(1, 1, v, f, d + 1) + s0, 2)

    def test_05_d5_sarif_uri_double_encoding_and_schemes(self) -> None:
        for bad in ["%252e%252e/etc/passwd", "javascript:alert(1)", "data:text/html,hi", "foo\nbar.lean", "a%00b.lean", "c:/win.lean"]:
            canon, err = normalize_g46_v47_sarif_uri(bad)
            self.assertIsNone(canon, f"Expected None for {bad!r}")
            self.assertIsNotNone(err)
        canon_ok, err_ok = normalize_g46_v47_sarif_uri("formal/g46_v47.lean")
        self.assertEqual(canon_ok, "formal/g46_v47.lean")
        self.assertIsNone(err_ok)

    def test_06_bundle_audit_sarif_v210_and_formal_lean_pin(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        lean_file = repo_root / FORMAL_SOUNDNESS_LEAN_PATH
        self.assertTrue(lean_file.is_file(), f"Missing Lean file: {lean_file}")
        actual_sha = hashlib.sha256(lean_file.read_bytes()).hexdigest()
        self.assertEqual(actual_sha, FORMAL_SOUNDNESS_LEAN_SHA256)

        res_ok = audit_g46_v47_guardaware_bundle(build_g46_v47_selftest_bundle())
        self.assertEqual(res_ok["schema"], "proofgate.audit.g46_guardaware_schurvendi.v4_7")
        self.assertEqual(res_ok["tool_version"], "4.7.0")
        self.assertEqual(res_ok["hardened_revision"], HARDENED_REVISION)
        self.assertEqual(tuple(res_ok["countermodels_closed"]), COUNTERMODELS_CLOSED)
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertGreaterEqual(res_ok["vs2"], 3.0)
        self.assertGreaterEqual(res_ok["gate_bps"], 4200)
        self.assertEqual(res_ok["formal_soundness_lean"], FORMAL_SOUNDNESS_LEAN_PATH)
        self.assertEqual(res_ok["formal_soundness_sha256"], FORMAL_SOUNDNESS_LEAN_SHA256)
        self.assertTrue(res_ok["kural3_zero_chr36"])

        res_d15 = audit_g46_v47_guardaware_bundle(build_g46_v47_adversarial_d1_d5_demo_bundle())
        self.assertEqual(res_d15["verdict"], "REJECT")
        self.assertIn("LogNonPosGuard", res_d15["violations"])
        self.assertIn("BidirectionalIntervalUnsatGuard", res_d15["violations"])
        self.assertIn("DivByZeroGuard", res_d15["violations"])
        self.assertIn("JunkTsumGuard", res_d15["violations"])

        sarif = export_g46_v47_guardaware_sarif_v210(res_d15)
        self.assertEqual(sarif["version"], "2.1.0")
        run = sarif["runs"][0]
        self.assertEqual(run["tool"]["driver"]["semanticVersion"], "4.7.0")
        self.assertEqual(len(run["tool"]["driver"]["rules"]), len(G46_V47_RULE_CATALOG))
        self.assertEqual(run["properties"]["formal_soundness_sha256"], FORMAL_SOUNDNESS_LEAN_SHA256)
        self.assertNotIn(chr(36), json.dumps(sarif))

    def test_07_cloudrun_http_v47_endpoints_and_d1_d5_hardening(self) -> None:
        st_h, _, b_h = handle_g46_v47_guardaware_http("GET", "/v1/audit/g46-guardaware/health", {}, b"")
        self.assertEqual(st_h, 200)
        h_obj = json.loads(b_h.decode("utf-8"))
        self.assertEqual(h_obj["version"], "4.7.0")
        self.assertEqual(h_obj["hardened_revision"], HARDENED_REVISION)
        self.assertEqual(h_obj["formal_soundness_lean"], FORMAL_SOUNDNESS_LEAN_PATH)
        self.assertEqual(h_obj["formal_soundness_sha256"], FORMAL_SOUNDNESS_LEAN_SHA256)
        self.assertEqual(h_obj["rule_count"], len(G46_V47_RULE_CATALOG))

        st_ok, hdr_ok, b_ok = handle_g46_v47_guardaware_http(
            "POST",
            "/v1/audit/g46-guardaware",
            {"Content-Type": "application/json"},
            json.dumps(build_g46_v47_selftest_bundle()).encode("utf-8"),
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(hdr_ok["X-Content-Type-Options"], "nosniff")
        body_ok = json.loads(b_ok.decode("utf-8"))
        self.assertEqual(body_ok["tool_version"], "4.7.0")
        self.assertGreaterEqual(body_ok["gate_bps"], 4200)

        d5_uri_payload = json.dumps({"lean_source": "theorem ok : 1 = 1 := rfl", "artifact_uri": "%252e%252e/etc/passwd"}).encode("utf-8")
        st_d5, _, b_d5 = handle_g46_v47_guardaware_http("POST", "/v1/audit/g46-guardaware", {"Content-Type": "application/json"}, d5_uri_payload)
        self.assertEqual(st_d5, 422)
        self.assertEqual(json.loads(b_d5.decode("utf-8"))["primary_code"], "PG-G46-013")

        st_d15, hdr_d15, b_d15 = handle_g46_v47_guardaware_http(
            "POST",
            "/v1/audit/g46-guardaware/sarif",
            {"Content-Type": "application/json"},
            json.dumps(build_g46_v47_adversarial_d1_d5_demo_bundle()).encode("utf-8"),
        )
        self.assertEqual(st_d15, 422)
        self.assertIn("application/sarif+json", hdr_d15["Content-Type"])
        self.assertNotIn(chr(36), b_d15.decode("utf-8"))
        sarif_d15 = json.loads(b_d15.decode("utf-8"))
        self.assertEqual(sarif_d15["runs"][0]["tool"]["driver"]["semanticVersion"], "4.7.0")

    def test_08_cli_v47_and_action_runner_integration(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_out = pathlib.Path(td) / "g46_v47.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_ok = cli_main(["check-g46-guardaware", "--self-test", "--format", "json", "--sarif-out", str(sarif_out)])
            self.assertEqual(rc_ok, 0)
            out_obj = json.loads(buf.getvalue())
            self.assertEqual(out_obj["tool_version"], "4.7.0")
            self.assertGreaterEqual(out_obj["gate_bps"], 4200)
            self.assertTrue(sarif_out.exists())
            self.assertNotIn(chr(36), sarif_out.read_text(encoding="utf-8"))

            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-g46-guardaware", "--adversarial-d1-d5-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            adv_sarif = json.loads(buf_adv.getvalue())
            self.assertEqual(adv_sarif["runs"][0]["tool"]["driver"]["semanticVersion"], "4.7.0")
            self.assertGreaterEqual(len(adv_sarif["runs"][0]["results"]), 5)

            buf_mir = io.StringIO()
            with redirect_stdout(buf_mir):
                rc_mir = cli_main(["check-g46-guardaware", "--spectral-mirage-demo", "--format", "json"])
            self.assertEqual(rc_mir, 1)
            self.assertEqual(json.loads(buf_mir.getvalue())["verdict"], "REJECT")

        with patch.dict(os.environ, {"INPUT_MODE": "check-g46-guardaware", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json"}, clear=False):
            buf_act = io.StringIO()
            with redirect_stdout(buf_act):
                self.assertEqual(run_from_env(), 0)
            self.assertEqual(json.loads(buf_act.getvalue())["tool_version"], "4.7.0")

    def test_09_konu3_cm1_to_cm6_countermodel_closures(self) -> None:
        aud = ProofGateG46V47GuardAwareAuditor()

        # CM1a: Valid Lean 4 #^k raw strings must NOT cloak active junk theorems between them
        cm1_cloak = (
            'def r1 : String := #"\\"#\n'
            "theorem cloaked_junk (x : Real) : Real.log x = 0 := rfl\n"
            "theorem cloaked_div : (1 : Real) / 0 = 0 := rfl\n"
            'def r2 : String := ##"x"y"##\n'
        )
        rep_cm1 = aud.audit(cm1_cloak)
        self.assertFalse(rep_cm1.passed)
        cm1_rules = {f.rule_id for f in rep_cm1.findings}
        self.assertIn("LogNonPosGuard", cm1_rules)
        self.assertIn("DivByZeroGuard", cm1_rules)

        # CM1b: Valid single Lean 4 raw string with trailing backslash + hex char escape + guillemet de-obfuscation
        cm1_valid_raw = (
            'def winDir : String := #"C:\\Lean\\"#\n'
            "def quoteHex : Char := '\\x22'\n"
            "theorem clean_pos (x : Real) (hx : 0 < x) : 0 < 1 / x := by positivity\n"
        )
        self.assertTrue(aud.audit(cm1_valid_raw).passed)
        self.assertFalse(aud.audit("theorem guil_log (x : Real) : Real.\u00ablog\u00bb x = 0 := rfl").passed)

        # CM2: Negated / implication guard spoofing rejected; valid disjunctive bounds NOT falsely flagged
        self.assertFalse(aud.audit("theorem neg_spoof (x : Real) (h : \u00ac (0 < x)) : Real.log x = 0 := by simp").passed)
        self.assertFalse(aud.audit("theorem imp_spoof (x : Real) (h : 0 < x -> True) : Real.log x = 0 := by simp").passed)
        self.assertTrue(aud.audit("theorem disj_valid (x : Int) (h : x < 0 \u2228 x > 5) : x \u2260 2 := by omega").passed)

        # CM3: Parenthesized / (0), multiline ': True' goal, and binder '(h : False)' rejected
        self.assertFalse(aud.audit("theorem paren_zero : (1 : Real) / (0) = 0 := by norm_num").passed)
        self.assertFalse(aud.audit("theorem ml_true (n : Nat)\n  : True := trivial").passed)
        self.assertFalse(aud.audit("theorem binder_false (h : False) : 1 = 2 := False.elim h").passed)

        # CM4a: 2 clone candidates + 4x4 kernel_matrix dimension mismatch rejected
        res_cm4a = audit_g46_v47_guardaware_bundle({
            "artifact_uri": "formal/cm4_clone_mismatch.lean",
            "min_vs2": 3.0,
            "kernel_matrix": [
                [1.0, 0.0, 0.0, 0.0],
                [0.0, 1.0, 0.0, 0.0],
                [0.0, 0.0, 1.0, 0.0],
                [0.0, 0.0, 0.0, 1.0],
            ],
            "candidates": [
                {"candidate_id": "c1", "code": "theorem t1 (x : Real) (hx : 0 < x) : 0 < 1 / x := by positivity"},
                {"candidate_id": "c2", "code": "theorem t1 (x : Real) (hx : 0 < x) : 0 < 1 / x := by positivity"},
            ],
        })
        self.assertEqual(res_cm4a["verdict"], "REJECT")
        self.assertIn("SchurVendiInvalid", res_cm4a["violations"])
        self.assertEqual(res_cm4a["gate_bps"], -27000)

        # CM4b: Zero-norm dummy padding (3 active + 7 zero-norm items) yields dur = 0.3, NOT 1.0
        k10 = [[0.0] * 10 for _ in range(10)]
        for i in range(3):
            k10[i][i] = 1.0
        v_cm4b = schur_safe_vendi_vs2_v47(k10, norms_sq=[1.0, 1.0, 1.0] + [0.0] * 7)
        self.assertEqual(v_cm4b["diversity_utilization_ratio"], 0.3)

        # CM5: Split-brain eliminated: when vs2 >= 3.0 but dur < 0.60 (gate_bps == -26000), verdict MUST be REJECT (HTTP 422)
        k6_r65 = [
            [1.0, 0.65, 0.65, 0.0, 0.0, 0.0],
            [0.65, 1.0, 0.65, 0.0, 0.0, 0.0],
            [0.65, 0.65, 1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, 0.65, 0.65],
            [0.0, 0.0, 0.0, 0.65, 1.0, 0.65],
            [0.0, 0.0, 0.0, 0.65, 0.65, 1.0],
        ]
        cands6 = [
            {"candidate_id": f"c{i}", "code": f"theorem ok_{i} (x : Real) (hx : 0 < x) : 0 < 1 / x := by positivity"}
            for i in range(6)
        ]
        res_cm5 = audit_g46_v47_guardaware_bundle({
            "artifact_uri": "formal/cm5_split_brain.lean",
            "min_vs2": 3.0,
            "kernel_matrix": k6_r65,
            "candidates": cands6,
        })
        self.assertEqual(res_cm5["gate_bps"], -26000)
        self.assertEqual(res_cm5["verdict"], "REJECT")
        self.assertFalse(res_cm5["passed"])
        self.assertIn("SchurVendiBelowFloor", res_cm5["violations"])

        # CM6: 5-round and 10-round percent-encoded '../etc/passwd' rejected fail-closed
        for rounds in (5, 10, 20):
            enc_u = "../etc/passwd"
            for _ in range(rounds):
                enc_u = urllib.parse.quote(enc_u, safe="")
            canon_u, err_u = normalize_g46_v47_sarif_uri(enc_u)
            self.assertIsNone(canon_u)
            self.assertIsNotNone(err_u)


if __name__ == "__main__":
    unittest.main()
