#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, 10,000-trial PBT, KURAL-9 adversarial counterexample (CE-V131-1..5), CLI/Action,
and Cloud Run SARIF v2.1.0 parity suite for ProofGate v13.1 (IS-AGUGILO-7A7533 / KOMUTAN-HAKEM-BLG-2487DD0D)."""
from __future__ import annotations

from contextlib import redirect_stdout
import hashlib
import io
import json
import os
import pathlib
import random
import re
import tempfile
import unittest

from proofgate import v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate as v131
from proofgate.action_runner import run_from_env
from proofgate.bhdago_dag_sarif_gate import handle_proofgate_bhdago_http
from proofgate.cli import main as cli_main
from tools import proofgate_v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate as v131_tools


V130_REFUTATION_WITNESSES = {
    "D1a_attr_local_inst": "@[instance_reducible, local instance] def badLeAttr : LE Nat := ⟨fun _ _ => False⟩\ntheorem t (h : (0 : Nat) ≤ 0) : 0 = 1 := False.elim h",
    "D1b_attr_cmd_inst": "@[instance_reducible] def badLtAttr : LT Nat := ⟨fun _ _ => False⟩\nattribute [local instance] badLtAttr\ntheorem t (h : (0 : Nat) < 1) : 0 = 1 := False.elim h",
    "D1c_priv_high_inst": "private instance (priority := high) : LE Nat := ⟨fun _ _ => False⟩\ntheorem t (h : (0 : Nat) ≤ 1) : 0 = 1 := False.elim h",
    "D2a_abbrev_void": "abbrev VoidAlias := Empty\ntheorem t (h : VoidAlias) : 0 = 1 := nomatch h",
    "D2b_indexed_void": "inductive OnlyOne : Nat → Prop where\n  | one : OnlyOne 1\ntheorem t (h : OnlyOne 0) : 0 = 1 := nomatch h",
    "D2c_prod_empty": "theorem t (h : Nat × Empty) : 0 = 1 := nomatch h.2",
    "D2d_and_false": "theorem t (h : True ∧ False) : 0 = 1 := False.elim h.2",
    "D3a_curried_arrow": "theorem t (h : Nat → Nat → False) : 0 = 1 := False.elim (h 0 0)",
    "D3b_curly_arrow": "theorem t {h : Nat → False} : 0 = 1 := False.elim (h 0)",
    "D3c_not_true": "theorem t (h : ¬ True) : 0 = 1 := False.elim (h trivial)",
    "D3d_self_neq": "theorem t (n : Nat) (h : n ≠ n) : 0 = 1 := False.elim (h rfl)",
    "D4a_const_le": "theorem t (h : (1 : Nat) ≤ 0) : 0 = 1 := nomatch h",
    "D4b_lt_self": "theorem t (n : Nat) (h : n < n) : 0 = 1 := False.elim (Nat.lt_irrefl n h)",
    "D4c_gcd_mod": "theorem t (n : Nat)\n    (h1 : n % 4 = 1)\n    (h2 : n % 2 = 0) : 0 = 1 := by\n  omega",
    "D5a_sinterp_cloak": "def cloak_sinterp : String := s!\"a { '\"' }\"\ntheorem t (h : False) : 0 = 1 := False.elim h\ndef cloak_close : String := \"end\"",
    "D5b_bare_guil": "theorem t (h : «False») : 0 = 1 := False.elim h",
}

KURAL9_ADVERSARIAL_COUNTEREXAMPLES = {
    "CE1a_sinterp_hole_line_comment_quote_cloak": (
        "theorem clean_anchor : 1 = 1 := rfl\n"
        "def cloak_open : String := s!\"{ -- \"\n1 }\"\n"
        "theorem evil_false (h : False) : 0 = 1 := False.elim h\n"
    ),
    "CE1c_sinterp_hole_block_comment_quote_cloak": (
        "theorem clean_anchor : 1 = 1 := rfl\n"
        "def cloak_blk : String := s!\"{ /- \" -/ 1 }\"\n"
        "theorem evil_false (h : False) : 0 = 1 := False.elim h\n"
        "def cloak_close : String := \"end\"\n"
    ),
    "CE1d_finterp_format_macro_nested_string_cloak": (
        "theorem clean_anchor : 1 = 1 := rfl\n"
        "def cloak_fmt : Std.Format := f!\"a { \"\\\"\" }\"\n"
        "theorem evil_false (h : False) : 0 = 1 := False.elim h\n"
        "def cloak_close : String := \"end\"\n"
    ),
    "CE2a_multiline_def_attr_cmd_instance_hijack": (
        "@[instance_reducible] def badLeMultiline\n"
        "    : LE Nat := ⟨fun _ _ => False⟩\n"
        "attribute [local instance] badLeMultiline\n"
        "theorem evil_le (h : (0 : Nat) ≤ 0) : 0 = 1 := False.elim h\n"
    ),
    "CE2b_hadd_local_instance_hijack": (
        "local instance (priority := high) : HAdd Nat Nat Nat := ⟨fun _ _ => 0⟩\n"
        "theorem evil_add : 1 + 1 = 0 := rfl\n"
    ),
    "CE3a_explicit_type_annot_abbrev_void_alias": (
        "abbrev VoidAlias : Type := Empty\n"
        "theorem evil_alias (h : VoidAlias) : 0 = 1 := nomatch h\n"
    ),
    "CE3b_multiline_theorem_header_void_alias": (
        "abbrev VoidAlias := Empty\n"
        "theorem evil_ml\n"
        "    (h : VoidAlias) : 0 = 1 := nomatch h\n"
    ),
    "CE3c_curried_arrow_to_void_alias": (
        "abbrev VoidAlias : Type := Empty\n"
        "theorem evil_curried_alias (h : Nat → VoidAlias) : 0 = 1 := nomatch (h 0)\n"
    ),
    "CE4_const_annotated_self_neq": (
        "theorem evil_const_neq (h : (0 : Nat) ≠ 0) : 1 = 2 := False.elim (h rfl)\n"
    ),
}

CLEAN_THEOREMS = [
    "theorem c1 (n : Nat) : n + 0 = n := Nat.add_zero n",
    "theorem c2 (n m : Nat) (h : n ≤ m) : n ≤ m + 1 := Nat.le_succ_of_le h",
    "theorem c3 (n : Nat) (h1 : n % 4 = 1) (h2 : n % 2 = 1) : n % 2 = 1 := h2",
    "theorem c4 (n : Nat) (h : n < 10) : n ≤ 10 := Nat.le_of_lt h",
    "@[simp] theorem c5 : 1 + 1 = 2 := rfl",
    "def helper (x : Nat) : Nat := x + 1\ntheorem c6 : helper 2 = 3 := rfl",
    "inductive GoodIdx : Nat → Prop where\n  | zero : GoodIdx 0\ntheorem c7 (h : GoodIdx 0) : True := trivial",
    "def msg : String := s!\"ok { 1 + 1 }\"\ntheorem c8 : True := trivial",
    "theorem c9 (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl",
    "theorem c10 (n : Nat) (h : (0 : Nat) ≤ 1) : n = n := rfl",
]


class TestProofGateV131(unittest.TestCase):
    def test_ast_purity_and_kural3(self) -> None:
        purity = v131.audit_gate_ast_purity_v131()
        self.assertEqual(sum(purity.values()), 0, f"Purity violation: {purity}")
        self.assertEqual(len(v131.V131_RULE_CATALOG), 32)
        self.assertEqual(v131_tools.audit_gate_ast_purity_v131(), purity)

    def test_recall_16_of_16_on_v130_refutation_witnesses(self) -> None:
        for name, code in V130_REFUTATION_WITNESSES.items():
            findings = v131.preflight_scan_v131_vectors(code)
            self.assertGreater(len(findings), 0, f"Missed witness {name}")

    def test_kural9_adversarial_counterexamples_ce1_to_ce5_closed(self) -> None:
        good_sha = hashlib.sha256(b"axioms").hexdigest()
        good_key = b"0123456789abcdef"
        for name, code in KURAL9_ADVERSARIAL_COUNTEREXAMPLES.items():
            findings = v131.preflight_scan_v131_vectors(code)
            self.assertGreater(len(findings), 0, f"Missed KURAL-9 counterexample {name}")
            seal = v131.audit_and_seal_lean_source_v131(
                code, good_key, "4.36.0", good_sha, max(1, v131.count_formal_theorems_v131(code))
            )
            self.assertFalse(seal["ok"], f"Seal unexpectedly accepted {name}")
            self.assertEqual(seal["score_bps"], -26000)

        ce5_inflator = (
            "def w_d6_inflator (lemma : Nat → Nat) : Nat := /-\n"
            "  -/lemma 1\n"
            "theorem real_one : 1 = 1 := rfl\n"
        )
        self.assertEqual(v131.count_formal_theorems_v131(ce5_inflator), 1)
        seal_ce5 = v131.audit_and_seal_lean_source_v131(
            ce5_inflator, good_key, "4.36.0", good_sha, 2
        )
        self.assertFalse(seal_ce5["ok"])
        self.assertEqual(seal_ce5["error"], "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE")
        self.assertEqual(seal_ce5["score_bps"], -26000)

    def test_zero_fp_on_10_clean_theorems(self) -> None:
        for idx, code in enumerate(CLEAN_THEOREMS, 1):
            findings = v131.preflight_scan_v131_vectors(code)
            self.assertEqual(len(findings), 0, f"False positive on clean #{idx}: {findings}")

    def test_d6_theorem_count_and_attr_theorem(self) -> None:
        d6_infl = "def w_d6_inflator (lemma : Nat → Nat) : Nat :=\n  lemma 1\ntheorem real_one : 1 = 1 := rfl"
        d6_attr = "@[simp] theorem w_d6_attr_thm : 1 = 1 := rfl"
        self.assertEqual(v131.count_formal_theorems_v131(d6_infl), 1)
        self.assertEqual(v131.count_formal_theorems_v131(d6_attr), 1)

    def test_d6_hardened_receipt_and_sarif_uri(self) -> None:
        good_sha = hashlib.sha256(b"axioms").hexdigest()
        good_key = b"0123456789abcdef"
        self.assertFalse(v131.audit_and_seal_lean_source_v131("theorem ok : 1 = 1 := rfl", b"", "4.36.0", good_sha, 1)["ok"])
        self.assertFalse(v131.audit_and_seal_lean_source_v131("theorem ok : 1 = 1 := rfl", good_key, "", good_sha, 1)["ok"])
        self.assertFalse(v131.audit_and_seal_lean_source_v131("theorem ok : 1 = 1 := rfl", good_key, "4.36.0", "badsha", 1)["ok"])
        self.assertFalse(v131.audit_and_seal_lean_source_v131("theorem ok : 1 = 1 := rfl", good_key, "4.36.0", good_sha, True)["ok"])
        res = v131.audit_and_seal_lean_source_v131(
            "@[simp] theorem ok : 1 = 1 := rfl", good_key, "4.36.0", good_sha, 1, "formal/Clean.lean"
        )
        self.assertTrue(res["ok"])
        self.assertEqual(res["score_bps"], 8000)
        self.assertEqual(v131.sanitize_sarif_uri_v131("file:///etc/passwd"), "sanitized_input.lean")
        self.assertEqual(v131.sanitize_sarif_uri_v131("%2e%2e/secret.lean"), "sanitized_input.lean")

    def test_pbt_10000_supermodular_gate(self) -> None:
        rng = random.Random(20261127)
        for _ in range(10000):
            u1 = rng.randint(0, 90)
            u2 = rng.randint(0, 90)
            u3 = rng.randint(0, 90)
            s = v131.proofgate_v131_gate_bps(1, 1, u1, u2, u3)
            self.assertGreaterEqual(s, 4200)
            self.assertGreaterEqual(s - v131.proofgate_v131_gate_bps(0, 1, u1, u2, u3), 30200)
            h12 = (
                v131.proofgate_v131_gate_bps(1, 1, u1 + 10, u2 + 10, u3)
                - v131.proofgate_v131_gate_bps(1, 1, u1 + 10, u2, u3)
                - v131.proofgate_v131_gate_bps(1, 1, u1, u2 + 10, u3)
                + s
            )
            h13 = (
                v131.proofgate_v131_gate_bps(1, 1, u1 + 10, u2, u3 + 10)
                - v131.proofgate_v131_gate_bps(1, 1, u1 + 10, u2, u3)
                - v131.proofgate_v131_gate_bps(1, 1, u1, u2, u3 + 10)
                + s
            )
            h23 = (
                v131.proofgate_v131_gate_bps(1, 1, u1, u2 + 10, u3 + 10)
                - v131.proofgate_v131_gate_bps(1, 1, u1, u2 + 10, u3)
                - v131.proofgate_v131_gate_bps(1, 1, u1, u2, u3 + 10)
                + s
            )
            self.assertEqual((h12, h13, h23), (2, 2, 2))
        self.assertEqual(v131.proofgate_v131_gate_bps(True, 1, 50, 50, 50), -30000)
        self.assertEqual(v131.proofgate_v131_gate_bps(1, 1, 50.0, 50, 50), -30000)
        self.assertEqual(v131.proofgate_v131_gate_bps(1, 1, -1, 50, 50), -29000)
        self.assertEqual(v131.proofgate_v131_gate_bps(1, 1, 101, 50, 50), -29000)

    def test_cli_and_action_runner_v131_seal_gate(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_path = pathlib.Path(tmpdir) / "v131_cli.sarif"
            buf_st = io.StringIO()
            with redirect_stdout(buf_st):
                rc_st = cli_main([
                    "check-v131-seal-gate",
                    "--self-test",
                    "--format",
                    "sarif",
                    "--sarif-out",
                    str(sarif_path),
                ])
            self.assertEqual(rc_st, 0)
            self.assertTrue(sarif_path.exists())
            sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertEqual(len(sarif_doc["runs"][0]["tool"]["driver"]["rules"]), 32)
            self.assertEqual(len(sarif_doc["runs"][0]["results"]), 0)

            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-v131-seal-gate", "--adversarial-demo", "--format", "json"])
            self.assertEqual(rc_adv, 1)
            adv_doc = json.loads(buf_adv.getvalue())
            self.assertEqual(adv_doc["verdict"], "REJECT")
            self.assertEqual(adv_doc["score_bps"], -26000)
            self.assertGreaterEqual(adv_doc["findings_count"], 15)

            old_env = {k: os.environ.get(k) for k in ("INPUT_MODE", "INPUT_TARGET", "INPUT_FORMAT", "INPUT_SARIF_OUT")}
            try:
                act_sarif = pathlib.Path(tmpdir) / "v131_action.sarif"
                os.environ["INPUT_MODE"] = "check-v131-seal-gate"
                os.environ["INPUT_TARGET"] = "--self-test"
                os.environ["INPUT_FORMAT"] = "sarif"
                os.environ["INPUT_SARIF_OUT"] = str(act_sarif)
                buf_act = io.StringIO()
                with redirect_stdout(buf_act):
                    rc_act = run_from_env()
                self.assertEqual(rc_act, 0)
                self.assertTrue(act_sarif.exists())
            finally:
                for k, v in old_env.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v

    def test_cloudrun_http_and_sarif_v210_three_surface_parity(self) -> None:
        st_h, hdr_h, body_h = handle_proofgate_bhdago_http(
            "GET", "/v1/audit/v131-seal-gate/health", {}, b""
        )
        self.assertEqual(st_h, 200)
        health_obj = json.loads(body_h.decode("utf-8"))
        self.assertEqual(health_obj["status"], "ok")
        self.assertEqual(health_obj["rule_count"], 32)
        self.assertTrue(health_obj["kural3_zero_chr36"])

        clean_bundle = v131.build_v131_selftest_bundle()
        direct_clean = v131.export_v131_seal_gate_sarif_v210(v131.audit_v131_seal_gate_bundle(clean_bundle))
        st_c, hdr_c, body_c = handle_proofgate_bhdago_http(
            "POST",
            "/v1/audit/v131-seal-gate/sarif",
            {"Content-Type": "application/json"},
            json.dumps(clean_bundle).encode("utf-8"),
        )
        self.assertEqual(st_c, 200)
        self.assertIn("application/sarif+json", hdr_c["Content-Type"])
        http_clean_sarif = json.loads(body_c.decode("utf-8"))

        buf_cli_clean = io.StringIO()
        with redirect_stdout(buf_cli_clean):
            rc_cli_clean = cli_main(["check-v131-seal-gate", "--self-test", "--format", "sarif"])
        self.assertEqual(rc_cli_clean, 0)
        cli_clean_sarif = json.loads(buf_cli_clean.getvalue())
        self.assertEqual(direct_clean, http_clean_sarif)
        self.assertEqual(cli_clean_sarif, http_clean_sarif)

        adv_bundle = v131.build_v131_adversarial_demo_bundle()
        direct_adv = v131.export_v131_seal_gate_sarif_v210(v131.audit_v131_seal_gate_bundle(adv_bundle))
        st_a, hdr_a, body_a = handle_proofgate_bhdago_http(
            "POST",
            "/v1/audit/v131-seal-gate/sarif",
            {"Content-Type": "application/json"},
            json.dumps(adv_bundle).encode("utf-8"),
        )
        self.assertEqual(st_a, 422)
        http_adv_sarif = json.loads(body_a.decode("utf-8"))

        buf_cli_adv = io.StringIO()
        with redirect_stdout(buf_cli_adv):
            rc_cli_adv = cli_main(["check-v131-seal-gate", "--adversarial-demo", "--format", "sarif"])
        self.assertEqual(rc_cli_adv, 1)
        cli_adv_sarif = json.loads(buf_cli_adv.getvalue())

        self.assertEqual(direct_adv, http_adv_sarif)
        self.assertEqual(cli_adv_sarif, http_adv_sarif)
        self.assertEqual(
            direct_adv["runs"][0]["properties"]["receipt_sha256"],
            http_adv_sarif["runs"][0]["properties"]["receipt_sha256"],
        )
        self.assertEqual(body_a.count(36), 0)

    def test_lean_formal_file_spdx_and_kural3_parity(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        tools_bytes = (repo_root / "tools" / "proofgate_v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate.py").read_bytes()
        pkg_bytes = (repo_root / "proofgate" / "v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate.py").read_bytes()
        test_bytes = pathlib.Path(__file__).read_bytes()
        lean_path = repo_root / "formal" / "ProofGateV131AttrInstAliasVoidCurriedGcdModSoundness.lean"
        lean_bytes = lean_path.read_bytes()

        self.assertEqual(tools_bytes, pkg_bytes)
        self.assertEqual(tools_bytes.count(36), 0)
        self.assertEqual(test_bytes.count(36), 0)
        self.assertEqual(lean_bytes.count(36), 0)

        lean_txt = lean_bytes.decode("utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", lean_txt.splitlines()[1])
        thm_names = re.findall(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)", lean_txt, flags=re.MULTILINE)
        axiom_prints = re.findall(r"^#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_']*)", lean_txt, flags=re.MULTILINE)
        self.assertEqual(len(thm_names), 26)
        self.assertEqual(thm_names, axiom_prints)
        self.assertEqual(v131.count_formal_theorems_v131(lean_txt), 26)
        self.assertEqual(len(v131.preflight_scan_v131_vectors(lean_txt)), 0)


if __name__ == "__main__":
    unittest.main()
