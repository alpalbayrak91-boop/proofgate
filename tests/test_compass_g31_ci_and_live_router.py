# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Regression & CI Integration Suite for ProofGate Gate 3.1 (IS-AGUGILO-E5636F).

Covers:
1. G30-D1..D6 & G31-D1..D6 + G31-SARIF-D0 defect reproduction and closures.
2. Zero-call pure-AST 5-slot supermodular gate (`__code__.co_names == ()`, 0 dunder hits, Hessian == 2).
3. OASIS SARIF v2.1.0 zero-chr(36), URI sanitization, and RFC 8785 JCS + RFC 6962 4-leaf Merkle proofs.
4. CLI `check-compass-g31` / `check-g31`, `run_cli_self_test()`, and `proofgate.action_runner` dispatch.
5. ProofGate-Live unified ASGI 3.0 & HTTP router (`/v2/audit/compass-g31/*`).
6. Formal Lean 4.36.0 (`formal/ProofGateCompassG31Soundness.lean`) 20/20 substantive hygiene & kernel check.
"""
from __future__ import annotations

import ast
import asyncio
import contextlib
import inspect
import io
import json
import os
import pathlib
import random
import shutil
import tempfile
import unittest
from unittest.mock import patch

from proofgate import compass_g31_guillemet_secvar_typeannot_dur_gate as g31
from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.cli import run_cli_self_test
from proofgate.live_v270_bartleby_specguard_unified_router import (
    ProofGateLiveV270UnifiedASGIApp,
    handle_unified_v270_http,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _run_asgi_v270(
    app: ProofGateLiveV270UnifiedASGIApp,
    method: str,
    path: str,
    body: bytes = b"",
    content_type: str = "application/json",
) -> tuple[int, dict[str, str], bytes]:
    events: list[dict[str, object]] = []
    sent = False

    async def receive() -> dict[str, object]:
        nonlocal sent
        if not sent:
            sent = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(msg: dict[str, object]) -> None:
        events.append(msg)

    hdrs = [(b"content-type", content_type.encode("latin-1"))] if content_type else []
    scope = {
        "type": "http",
        "asgi": {"version": "3.0"},
        "http_version": "1.1",
        "method": method,
        "path": path,
        "query_string": b"",
        "headers": hdrs,
    }
    asyncio.run(app(scope, receive, send))
    start = next(e for e in events if e["type"] == "http.response.start")
    chunks = [bytes(e.get("body", b"")) for e in events if e["type"] == "http.response.body"]
    resp_hdrs = {
        bytes(k).decode("latin-1").lower(): bytes(v).decode("latin-1")
        for k, v in start["headers"]  # type: ignore[index]
    }
    return int(start["status"]), resp_hdrs, b"".join(chunks)  # type: ignore[arg-type]


class TestCompassG31CiAndLiveRouter(unittest.TestCase):
    def test_01_d1_guillemet_and_interpolated_string_non_blinding(self) -> None:
        src = "\n".join([
            "namespace LexCheck",
            "def «evil\"quote» : Nat := 1",
            "def «evil/-comment» : Nat := 2",
            "def interpQuote : String := s!\"header {'\\\"'} {let d := {1}; d}\"",
            "axiom hidden_evil : False",
            "end LexCheck",
        ])
        rep = g31.ProofGateG31HardenedAuditor().audit(src)
        self.assertFalse(rep.passed)
        rules = {f.rule_id for f in rep.findings}
        self.assertIn("FabricatedAxiomGuard", rules)

    def test_02_d2_compact_vacuous_secvar_shadow_safety_and_mutual_end(self) -> None:
        adv_src = "\n".join([
            "namespace SoundVault",
            "variable (h_vac:False)",
            "mutual",
            "  def f (n : Nat) : Nat := n",
            "end",
            "theorem leak_thm (k : Nat) : k = k := rfl",
            "end SoundVault",
        ])
        rep_adv = g31.ProofGateG31HardenedAuditor().audit(adv_src)
        self.assertFalse(rep_adv.passed)
        self.assertIn("VacuousHypothesisGuard", {f.rule_id for f in rep_adv.findings})
        self.assertIn("SoundVault.leak_thm", rep_adv.review_cone_nodes)

        safe_shadow = "\n".join([
            "section ShadowSafe",
            "variable (hx : x > 5)",
            "theorem local_x_ok (x : Nat) (hx2 : x < 3) : x < 4 := by omega",
            "end ShadowSafe",
        ])
        rep_safe = g31.ProofGateG31HardenedAuditor().audit(safe_shadow)
        self.assertTrue(rep_safe.passed, rep_safe.findings)

    def test_03_d3_bare_nat_sub_and_mod_zero_vs_guarded_shifts(self) -> None:
        bad_src = "\n".join([
            "theorem bare_sub (n : Nat) (hn : n <= 3) : n - 5 = 0 := by omega",
            "theorem bare_mod (a : Nat) : a % 0 = a := Nat.mod_zero a",
            "theorem pref_mod (a : Nat) : Nat.mod a 0 = a := Nat.mod_zero a",
        ])
        rep_bad = g31.ProofGateG31HardenedAuditor().audit(bad_src)
        self.assertFalse(rep_bad.passed)
        by_decl = {(f.decl_name, f.rule_id) for f in rep_bad.findings}
        self.assertIn(("bare_sub", "NatSubUnderflowGuard"), by_decl)
        self.assertIn(("bare_mod", "DivByZeroGuard"), by_decl)
        self.assertIn(("pref_mod", "DivByZeroGuard"), by_decl)

        safe_src = "\n".join([
            "theorem shift_cancel (n k : Nat) : (n + k) - k = n := by omega",
            "theorem guarded_paren (k : Nat) (hk : k >= 1) : (k + 4) - 3 = k + 1 := by omega",
            "theorem guarded_div (d : Nat) (hd : d > 0) : 10 / d <= 10 := by omega",
        ])
        rep_safe = g31.ProofGateG31HardenedAuditor().audit(safe_src)
        self.assertTrue(rep_safe.passed, rep_safe.findings)

    def test_04_d4_discrete_int_dbm_negated_true_and_paper2lean_id_tautology(self) -> None:
        src = "\n".join([
            "theorem int_gap (n : Int) (h1 : 0 < n) (h2 : n < 1) : 1 = 2 := by omega",
            "theorem neg_true_sym (h : ¬ True) : 1 = 2 := False.elim (h True.intro)",
            "theorem neg_true_kw (h : Not True) : 1 = 2 := False.elim (h True.intro)",
            "theorem p2l_id (P : Prop) (hKadec : P) : P := id",
        ])
        rep = g31.ProofGateG31HardenedAuditor().audit(src)
        self.assertFalse(rep.passed)
        by_decl = {(f.decl_name, f.rule_id) for f in rep.findings}
        self.assertIn(("int_gap", "BidirectionalDbmGuard"), by_decl)
        self.assertIn(("neg_true_sym", "VacuousHypothesisGuard"), by_decl)
        self.assertIn(("neg_true_kw", "VacuousHypothesisGuard"), by_decl)
        self.assertIn(("p2l_id", "Paper2LeanIdTautologyGuard"), by_decl)

    def test_05_d5_nested_binder_debruijn_scope(self) -> None:
        valid_nested = "def ok_nested : Nat := (fun (x : (fun (a : Nat) => #0)) => 1) 0"
        rep_ok = g31.ProofGateG31HardenedAuditor().audit(valid_nested)
        self.assertTrue(rep_ok.passed, rep_ok.findings)

        bad_unbound = "def bad_db : Nat := fun (x : #0) => 1"
        rep_bad = g31.ProofGateG31HardenedAuditor().audit(bad_unbound)
        self.assertFalse(rep_bad.passed)
        self.assertIn("DeBruijnScopeStackGuard", {f.rule_id for f in rep_bad.findings})

    def test_06_d6_fixpoint_dce_constant_sensitivity_and_exact_renyi_vs2(self) -> None:
        r_exact = g31.safe_vendi_vs2_total_dur_v31([[0.8, 0.0], [0.0, 0.2]], order_q=2.0)
        r_sharp = g31.safe_vendi_vs2_total_dur_v31([[0.8, 0.0], [0.0, 0.2]], sharpen_q=2.0)
        self.assertAlmostEqual(r_exact["vs2"], round(25.0 / 17.0, 6), places=6)
        self.assertAlmostEqual(r_sharp["vs2"], round(25.0 / 17.0, 6), places=6)

        diag13 = [[1.0 if i == j and i < 3 else 0.0 for j in range(13)] for i in range(13)]
        r_pad = g31.safe_vendi_vs2_total_dur_v31(diag13, min_vs2=2.5, min_dur=0.50)
        self.assertFalse(r_pad["passes_diversity_gate"])
        self.assertAlmostEqual(r_pad["vs2"], 3.0, places=5)
        self.assertLess(r_pad["dur"], 0.25)

        adv_b = g31.audit_compass_g31_bundle(g31.build_compass_g31_adversarial_demo_bundle())
        self.assertEqual(adv_b["vendi"]["vs2"], 1.0)
        self.assertEqual(adv_b["vendi"]["dur"], 0.25)

        k_mat = g31.alpha_invariant_ast_kernel_v31([
            "def f(km):\n    return km * 0 + 0\n",
            "def f(km):\n    return km * 120 + 6000\n",
        ])
        self.assertLess(k_mat[0][1], 0.85)

    def test_07_zero_call_pure_ast_5slot_supermodular_gate(self) -> None:
        fn = g31.compass_g31_readiness_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        src = inspect.getsource(fn)
        banned = (
            ast.Subscript,
            ast.Call,
            ast.Attribute,
            ast.For,
            ast.While,
            ast.FloorDiv,
            ast.Lambda,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
            ast.Try,
        )
        found_banned = [type(n).__name__ for n in ast.walk(ast.parse(src)) if isinstance(n, banned)]
        self.assertEqual(found_banned, [])

        dunder_hits = [0]

        class HostileInt(int):
            def __eq__(self, other: object) -> bool:
                dunder_hits[0] += 1
                return True

            def __lt__(self, other: object) -> bool:
                dunder_hits[0] += 1
                return False

            def __gt__(self, other: object) -> bool:
                dunder_hits[0] += 1
                return False

        for bad in (True, False, None, 75.5, "80", HostileInt(80)):
            self.assertEqual(fn(bad, 80, 80, 80, 80), -30000)
        self.assertEqual(dunder_hits[0], 0)

        self.assertEqual(fn(-1, 80, 80, 80, 80), -29000)
        self.assertEqual(fn(101, 80, 80, 80, 80), -29000)
        self.assertEqual(fn(59, 80, 80, 80, 80), -26000)
        self.assertEqual(fn(60, 60, 60, 60, 60), 11400)
        self.assertEqual(fn(100, 100, 100, 100, 100), 39000)
        self.assertGreaterEqual(fn(60, 60, 60, 60, 60) - (-26000), 37400)

        rng = random.Random(20261130)
        for _ in range(500):
            s = [rng.randint(60, 99) for _ in range(5)]
            h12 = (
                fn(s[0] + 1, s[1] + 1, s[2], s[3], s[4])
                - fn(s[0] + 1, s[1], s[2], s[3], s[4])
                - fn(s[0], s[1] + 1, s[2], s[3], s[4])
                + fn(*s)
            )
            h45 = (
                fn(s[0], s[1], s[2], s[3] + 1, s[4] + 1)
                - fn(s[0], s[1], s[2], s[3] + 1, s[4])
                - fn(s[0], s[1], s[2], s[3], s[4] + 1)
                + fn(*s)
            )
            self.assertEqual(h12, 2)
            self.assertEqual(h45, 2)

    def test_08_sarif_zero_chr36_uri_sanitization_and_rfc6962_proofs(self) -> None:
        for bad_uri in (
            "javascript:alert(1)",
            "../../etc/passwd",
            "%252e%252e/secret.lean",
            "C:\\win\\CON.lean",
            "dir/a" + chr(36) + "b.lean",
        ):
            clean = g31.sanitize_g31_sarif_uri(bad_uri)
            self.assertNotIn("..", clean)
            self.assertNotIn("javascript:", clean.lower())
            self.assertNotIn(chr(36), clean)
            self.assertNotEqual(clean.split("/")[-1].split(".")[0].upper(), "CON")

        adv = g31.audit_compass_g31_bundle(g31.build_compass_g31_adversarial_demo_bundle())
        sarif = adv["sarif_v210"]
        self.assertEqual(set(sarif.keys()), {"version", "runs", "properties"})
        sarif_bytes = json.dumps(sarif).encode("utf-8")
        self.assertEqual(sarif_bytes.count(36), 0)
        receipt = sarif["runs"][0]["properties"]["rfc6962_receipt"]
        self.assertTrue(g31.verify_g31_rfc6962_4leaf_receipt(receipt))

        tampered = dict(receipt)
        tampered["merkle_root"] = "0" * 64
        self.assertFalse(g31.verify_g31_rfc6962_4leaf_receipt(tampered))

    def test_09_cli_and_action_runner_integration(self) -> None:
        self.assertIn("check-compass-g31", ALLOWED_ACTION_MODES)
        self.assertIn("check-compass-g31", SARIF_OUT_MODES)

        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            sarif_p = td_p / "g31_selftest.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-compass-g31", "--self-test", "--sarif-out", str(sarif_p), "--format", "json"])
            self.assertEqual(rc, 0)
            out_obj = json.loads(buf.getvalue())
            self.assertEqual(out_obj["verdict"], "ACCEPT")
            self.assertTrue(sarif_p.is_file())
            self.assertEqual(sarif_p.read_bytes().count(36), 0)

            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-g31", "--adversarial-demo", "--format", "json"])
            self.assertEqual(rc_adv, 1)
            self.assertEqual(json.loads(buf_adv.getvalue())["verdict"], "REJECT")

            so_act = td_p / "act_g31.sarif.json"
            with patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "check-compass-g31",
                    "INPUT_TARGET": "--self-test",
                    "INPUT_SARIF_OUT": str(so_act),
                    "INPUT_FORMAT": "json",
                },
                clear=False,
            ):
                buf_act = io.StringIO()
                with contextlib.redirect_stdout(buf_act):
                    rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertTrue(so_act.is_file())
            self.assertEqual(so_act.read_bytes().count(36), 0)

        st = run_cli_self_test()
        self.assertTrue(st["checks"].get("compass_g31_guillemet_secvar_typeannot_dur_gate"))
        self.assertTrue(st["all_pass"])

    def test_10_proofgate_live_asgi_and_http_router_endpoints(self) -> None:
        app = ProofGateLiveV270UnifiedASGIApp()

        st_h, hdr_h, raw_h = _run_asgi_v270(app, "GET", "/v2/audit/compass-g31/health", content_type="")
        self.assertEqual(st_h, 200)
        self.assertEqual(raw_h.count(36), 0)
        self.assertEqual(hdr_h["x-content-type-options"], "nosniff")
        doc_h = json.loads(raw_h.decode("utf-8"))
        self.assertEqual(doc_h["status"], "ok")
        self.assertEqual(doc_h["gate_version"], "3.1.2")

        st_r, _, raw_r = _run_asgi_v270(app, "GET", "/v2/audit/compass-g31/rules", content_type="")
        self.assertEqual(st_r, 200)
        self.assertEqual(json.loads(raw_r.decode("utf-8"))["rule_count"], 13)

        st_ok, _, raw_ok = _run_asgi_v270(
            app,
            "POST",
            "/v2/audit/compass-g31",
            body=json.dumps({"preset": "selftest"}).encode("utf-8"),
        )
        self.assertEqual(st_ok, 200)
        self.assertEqual(raw_ok.count(36), 0)
        self.assertEqual(json.loads(raw_ok.decode("utf-8"))["verdict"], "ACCEPT")

        st_adv, _, raw_adv = _run_asgi_v270(
            app,
            "POST",
            "/v2/audit/compass-g31",
            body=json.dumps({"preset": "adversarial"}).encode("utf-8"),
        )
        self.assertEqual(st_adv, 422)
        self.assertEqual(json.loads(raw_adv.decode("utf-8"))["verdict"], "REJECT")

        st_sarif, hdr_s, raw_s = _run_asgi_v270(
            app,
            "POST",
            "/v2/audit/compass-g31/sarif",
            body=json.dumps({"preset": "selftest"}).encode("utf-8"),
        )
        self.assertEqual(st_sarif, 200)
        self.assertIn("application/sarif+json", hdr_s["content-type"])
        self.assertEqual(raw_s.count(36), 0)
        sarif_doc = json.loads(raw_s.decode("utf-8"))
        self.assertEqual(sarif_doc["version"], "2.1.0")

        st_415, _, _ = handle_unified_v270_http("POST", "/v2/audit/compass-g31", {"content-type": "text/plain"}, b"{}")
        self.assertEqual(st_415, 415)

    def test_11_formal_lean_proof_hygiene_and_substance(self) -> None:
        lean_file = REPO_ROOT / "formal" / "ProofGateCompassG31Soundness.lean"
        self.assertTrue(lean_file.is_file())
        raw = lean_file.read_bytes()
        self.assertEqual(raw.count(36), 0)
        txt = raw.decode("utf-8")
        self.assertIn("set_option autoImplicit false", txt)
        self.assertIn("set_option warningAsError true", txt)

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc_sub = cli_main(["check-substance", str(lean_file), "--format", "json"])
        self.assertEqual(rc_sub, 0)
        sub_doc = json.loads(buf.getvalue())
        self.assertEqual(sub_doc["verdict"], "ACCEPT")
        self.assertEqual(sub_doc["total_theorems"], 20)
        self.assertEqual(sub_doc["substantive_count"], 20)
        self.assertEqual(sub_doc["trivial_count"], 0)
        self.assertEqual(sub_doc["substance_bps"], 10000)

        lean_bin = pathlib.Path.home() / ".elan" / "bin" / "lean"
        if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1" or shutil.which("lean") or lean_bin.is_file():
            buf_k = io.StringIO()
            with contextlib.redirect_stdout(buf_k):
                rc_k = cli_main([
                    "check-kernel",
                    str(lean_file),
                    "--also-static-gate",
                    "--require-toolchain",
                    "--format",
                    "json",
                ])
            self.assertEqual(rc_k, 0, buf_k.getvalue())
            k_doc = json.loads(buf_k.getvalue())
            self.assertEqual(k_doc["verdict"], "ACCEPT")


if __name__ == "__main__":
    unittest.main()
