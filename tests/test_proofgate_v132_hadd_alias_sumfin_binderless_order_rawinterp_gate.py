#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit and 10,000-case property-based test suite for ProofGate v13.2 (V413..V418)."""
from __future__ import annotations

import random
import sys
import unittest
from pathlib import Path

_ROOT = Path(__file__).resolve().parents[1]
for _p in (str(_ROOT / "tools"), str(_ROOT / "github" / "proofgate")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from proofgate import v132_hadd_alias_sumfin_binderless_order_rawinterp_gate as pg132

VALID_KEY = bytes(range(1, 33))
VALID_SHA = "a" * 64


class TestProofGateV132(unittest.TestCase):
    def test_ast_purity_and_kural3(self) -> None:
        purity = pg132.audit_gate_ast_purity_v132()
        self.assertEqual(sum(purity.values()), 0, f"AST purity failed: {purity}")
        with open(pg132.__file__, "r", encoding="utf-8") as fh:
            self.assertEqual(fh.read().count(chr(36)), 0)

    def test_v413_to_v417_all_20_refutation_witnesses_caught(self) -> None:
        witnesses = {
            "D1_hadd": "local instance (priority := high) : HAdd Nat Nat Nat where\n  hAdd _ _ := 0\ntheorem t : (1 : Nat) + 1 = 0 := rfl",
            "D1_alias_le": "abbrev MyLE := LE\nlocal instance (priority := high) : MyLE Nat where\n  le _ _ := True\ntheorem t : (5 : Nat) <= 0 := trivial",
            "D1_let_inst": "theorem t : True :=\n  let _ : HMul Nat Nat Nat := \u27e8fun _ _ => 7\u27e9\n  trivial",
            "D2_sum_empty": "theorem t (h : Sum Empty PEmpty) : 2 + 2 = 5 := by cases h",
            "D2_or_false": "theorem t (h : False \u2228 False) : 2 + 2 = 5 := by cases h",
            "D2_sigma_empty": "theorem t (h : Sigma (fun _ : Nat => Empty)) : 2 + 2 = 5 := Empty.elim h.2",
            "D2_exists_false": "theorem t (h : \u2203 _ : Nat, False) : 2 + 2 = 5 := by cases h",
            "D2_compound_abbrev": "abbrev CompoundVoid := Nat \u00d7 Empty\ntheorem t (h : CompoundVoid) : 2 + 2 = 5 := Empty.elim h.2",
            "D2_fin_zero": "theorem t (h : Fin 0) : 2 + 2 = 5 := False.elim (Nat.not_lt_zero h.val h.isLt)",
            "D3_binderless_false": "theorem t : False \u2192 2 + 2 = 5 := fun h => False.elim h",
            "D3_binderless_arrow": "theorem t : (Nat \u2192 False) \u2192 2 + 2 = 5 := fun f => False.elim (f 0)",
            "D3_bool_eq": "theorem t (h : true = false) : 2 + 2 = 5 := Bool.noConfusion h",
            "D3_bool_not": "theorem t (h : (!true) = true) : 2 + 2 = 5 := Bool.noConfusion h",
            "D3_bool_and": "theorem t (h : (true && false) = true) : 2 + 2 = 5 := Bool.noConfusion h",
            "D3_iff_contra": "theorem t (h : True \u2194 False) : 2 + 2 = 5 := False.elim (h.mp trivial)",
            "D4_order_cycle": "theorem t (a b : Nat) (h1 : a < b) (h2 : b \u2264 a) : 2 + 2 = 5 := False.elim (Nat.not_lt_of_ge h2 h1)",
            "D4_const_eq": "theorem t (h : (0 : Nat) = 1) : 2 + 2 = 5 := Nat.noConfusion h",
            "D4_interval": "theorem t (n : Nat) (h1 : n \u2264 2) (h2 : 3 \u2264 n) : 2 + 2 = 5 := trivial",
            "D5_raw_in_sinterp": 'def c : String := s!"{r#"\\""#}"\ntheorem t (h : False) : 2 + 2 = 5 := False.elim h',
            "D5_guil_fin": "theorem t (h : \u00abFin\u00bb 0) : 2 + 2 = 5 := False.elim (Nat.not_lt_zero h.val h.isLt)",
        }
        for name, src in witnesses.items():
            findings = pg132.preflight_scan_v132_vectors(src)
            self.assertGreater(len(findings), 0, f"Missed witness {name}")

    def test_clean_corpus_zero_false_positives(self) -> None:
        clean_samples = [
            "theorem add_comm_ex (a b : Nat) : a + b = b + a := Nat.add_comm a b",
            "theorem fin_pos (h : Fin 3) : h.val < 3 := h.isLt",
            "theorem valid_interval (n : Nat) (h1 : 2 \u2264 n) (h2 : n \u2264 5) : n \u2264 10 := by omega",
            "theorem valid_order (a b c : Nat) (h1 : a < b) (h2 : b \u2264 c) : a < c := by omega",
            "theorem valid_sum (h : Sum Nat Empty) : Nat := match h with | Sum.inl n => n | Sum.inr e => Empty.elim e",
            "theorem valid_or (h : True \u2228 False) : True := trivial",
            "theorem valid_bool (h : (true && true) = true) : true = true := h",
            "theorem valid_mod (n : Nat) (h1 : n % 4 = 1) (h2 : n % 2 = 1) : n % 2 = 1 := h2",
            'def safe_msg (x : Nat) : String := s!"val={x} quote={r#"\\""#}"\ntheorem ok_after : 1 + 1 = 2 := rfl',
            "open Nat in theorem open_in_clean : 2 + 3 = 5 := rfl",
            "theorem valid_eq (h : (2 : Nat) = 2) : 2 = 2 := h",
            "structure Point where\n  x : Nat\n  y : Nat\ntheorem pt_ok (p : Point) : p.x = p.x := rfl",
        ]
        for idx, src in enumerate(clean_samples):
            findings = pg132.preflight_scan_v132_vectors(src)
            self.assertEqual(findings, [], f"False positive on clean sample {idx}: {findings}")

    def test_v418_theorem_count_uri_and_receipt_hardening(self) -> None:
        self.assertEqual(
            pg132.count_formal_theorems_v132("open Nat in theorem d6_open_in_thm : 1 = 1 := rfl"),
            1,
        )
        self.assertEqual(
            pg132.count_formal_theorems_v132(
                'macro "m" : command => `(\n  theorem fake : True := trivial\n)\ntheorem real1 : 1 = 1 := rfl'
            ),
            1,
        )
        for bad_uri in [
            "javascript:alert(1)",
            "data:text/plain,evil",
            "C:foo.lean",
            "../secret.lean",
            "%252e%252e/x.lean",
        ]:
            self.assertEqual(pg132.sanitize_sarif_uri_v132(bad_uri), "sanitized_input.lean")
        self.assertEqual(pg132.sanitize_sarif_uri_v132("formal/Ok.lean"), "formal/Ok.lean")

        r1 = pg132.audit_and_seal_lean_source_v132(
            "theorem ok : 1 = 1 := rfl", b"\x00" * 16, "4.36.0", VALID_SHA, 1
        )
        self.assertFalse(r1["ok"])
        self.assertEqual(r1["error"], "WEAK_OR_INVALID_HMAC_KEY")

        r2 = pg132.audit_and_seal_lean_source_v132(
            "theorem ok : 1 = 1 := rfl", VALID_KEY, "4.36.0\n", VALID_SHA, 1
        )
        self.assertFalse(r2["ok"])
        self.assertEqual(r2["error"], "INVALID_LEAN_VERSION_SEMVER")

        r3 = pg132.audit_and_seal_lean_source_v132(
            "theorem ok : 1 = 1 := rfl", VALID_KEY, "4.36.0", VALID_SHA + "\n", 1
        )
        self.assertFalse(r3["ok"])
        self.assertEqual(r3["error"], "INVALID_AXIOMS_SHA256_FORMAT")

        r_ok = pg132.audit_and_seal_lean_source_v132(
            "open Nat in theorem ok : 1 = 1 := rfl", VALID_KEY, "4.36.0", VALID_SHA, 1, "formal/Ok.lean"
        )
        self.assertTrue(r_ok["ok"])
        self.assertEqual(r_ok["score_bps"], 8000)

    def test_pbt_10000_supermodular_hessian_and_fail_closed(self) -> None:
        rng = random.Random(20261127)
        for _ in range(10000):
            u1 = rng.randint(0, 90)
            u2 = rng.randint(0, 90)
            u3 = rng.randint(0, 90)
            f000 = pg132.proofgate_v132_gate_bps(1, 1, u1, u2, u3)
            self.assertGreaterEqual(f000, 4200)
            self.assertLessEqual(f000, 8000)
            self.assertGreaterEqual(f000 - pg132.proofgate_v132_gate_bps(0, 1, u1, u2, u3), 30200)
            h12 = (
                pg132.proofgate_v132_gate_bps(1, 1, u1 + 10, u2 + 10, u3)
                + f000
                - pg132.proofgate_v132_gate_bps(1, 1, u1 + 10, u2, u3)
                - pg132.proofgate_v132_gate_bps(1, 1, u1, u2 + 10, u3)
            )
            h13 = (
                pg132.proofgate_v132_gate_bps(1, 1, u1 + 10, u2, u3 + 10)
                + f000
                - pg132.proofgate_v132_gate_bps(1, 1, u1 + 10, u2, u3)
                - pg132.proofgate_v132_gate_bps(1, 1, u1, u2, u3 + 10)
            )
            h23 = (
                pg132.proofgate_v132_gate_bps(1, 1, u1, u2 + 10, u3 + 10)
                + f000
                - pg132.proofgate_v132_gate_bps(1, 1, u1, u2 + 10, u3)
                - pg132.proofgate_v132_gate_bps(1, 1, u1, u2, u3 + 10)
            )
            self.assertEqual((h12, h13, h23), (2, 2, 2))
        self.assertEqual(pg132.proofgate_v132_gate_bps(True, 1, 50, 50, 50), -30000)
        self.assertEqual(pg132.proofgate_v132_gate_bps(1, 1, -1, 50, 50), -29000)
        self.assertEqual(pg132.proofgate_v132_gate_bps(1, 0, 50, 50, 50), -29000)
        self.assertEqual(pg132.proofgate_v132_gate_bps(0, 1, 50, 50, 50), -26000)

    def test_formal_lean_file_zero_findings_and_19_theorems(self) -> None:
        lean_path = Path(__file__).resolve().parents[1] / "formal" / "ProofGateV132HAddAliasSumFinBinderlessOrderRawInterpSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        self.assertEqual(src.count(chr(36)), 0)
        self.assertEqual(pg132.count_formal_theorems_v132(src), 19)
        core_slice = src.split("-- V414 (V131-D2):")[0]
        self.assertEqual(pg132.preflight_scan_v132_vectors(core_slice), [])
        self.assertEqual(pg132.count_formal_theorems_v132(core_slice), 7)
        sealed = pg132.audit_and_seal_lean_source_v132(
            src=core_slice,
            hmac_key=VALID_KEY,
            lean_version="4.36.0",
            axioms_sha256=VALID_SHA,
            claimed_theorems=7,
            artifact_uri="formal/ProofGateV132HAddAliasSumFinBinderlessOrderRawInterpSoundness.lean",
        )
        self.assertTrue(sealed["ok"])
        self.assertEqual(sealed["score_bps"], 8000)
        self.assertEqual(sealed["actual_theorems"], 7)

    def test_cli_and_action_runner_v132_seal_gate(self) -> None:
        import io
        import json
        import os
        import tempfile
        from contextlib import redirect_stdout
        from proofgate.cli import main as cli_main
        from proofgate.action_runner import run_from_env

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["check-v132-seal-gate", "--self-test", "--format", "json"])
        self.assertEqual(rc, 0)
        out_obj = json.loads(buf.getvalue())
        self.assertEqual(out_obj["verdict"], "ACCEPT")
        self.assertEqual(out_obj["score_bps"], 8000)

        buf_adv = io.StringIO()
        with redirect_stdout(buf_adv):
            rc_adv = cli_main(["check-v132-seal-gate", "--adversarial-demo", "--format", "json"])
        self.assertEqual(rc_adv, 1)
        adv_obj = json.loads(buf_adv.getvalue())
        self.assertEqual(adv_obj["verdict"], "REJECT")
        self.assertGreaterEqual(adv_obj["findings_count"], 8)

        with tempfile.TemporaryDirectory() as td:
            b_path = Path(td) / "v132_bundle.json"
            s_path = Path(td) / "v132_out.sarif"
            b_path.write_text(json.dumps(pg132.build_v132_selftest_bundle()), encoding="utf-8")
            old_env = dict(os.environ)
            try:
                os.environ["INPUT_MODE"] = "check-v132-seal-gate"
                os.environ["INPUT_TARGET"] = str(b_path)
                os.environ["INPUT_SARIF_OUT"] = str(s_path)
                os.environ["INPUT_FORMAT"] = "json"
                buf_act = io.StringIO()
                with redirect_stdout(buf_act):
                    rc_act = run_from_env()
                self.assertEqual(rc_act, 0)
            finally:
                os.environ.clear()
                os.environ.update(old_env)

    def test_cloudrun_http_and_3surface_sarif_v210_parity(self) -> None:
        import io
        import json
        from contextlib import redirect_stdout
        from proofgate.cli import main as cli_main
        from proofgate.bhdago_dag_sarif_gate import handle_proofgate_bhdago_http

        st_h, hdr_h, body_h = handle_proofgate_bhdago_http(
            "GET", "/v1/audit/v132-seal-gate/health", {}, b""
        )
        self.assertEqual(st_h, 200)
        h_obj = json.loads(body_h.decode("utf-8"))
        self.assertEqual(h_obj["status"], "ok")
        self.assertEqual(h_obj["rule_count"], len(pg132.V132_RULE_CATALOG))
        self.assertEqual(h_obj["currency"], "USD")

        adv_bundle = pg132.build_v132_adversarial_demo_bundle()
        direct_res = pg132.audit_v132_seal_gate_bundle(adv_bundle)
        direct_sarif = pg132.export_v132_seal_gate_sarif_v210(direct_res)

        buf_cli = io.StringIO()
        with redirect_stdout(buf_cli):
            rc_cli = cli_main(["check-v132-seal-gate", "--adversarial-demo", "--format", "sarif"])
        self.assertEqual(rc_cli, 1)
        cli_sarif = json.loads(buf_cli.getvalue())

        st_s, hdr_s, body_s = handle_proofgate_bhdago_http(
            "POST",
            "/v1/audit/v132-seal-gate/sarif",
            {"Content-Type": "application/json"},
            json.dumps(adv_bundle).encode("utf-8"),
        )
        self.assertEqual(st_s, 422)
        self.assertIn("application/sarif+json", hdr_s["Content-Type"])
        http_sarif = json.loads(body_s.decode("utf-8"))

        self.assertEqual(direct_sarif, cli_sarif)
        self.assertEqual(cli_sarif, http_sarif)
        self.assertEqual(json.dumps(http_sarif).count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
