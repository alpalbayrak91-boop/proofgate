# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, Red-Team (MV22-D7..D11 & MV23-D13..D16), ASGI/CloudRun `/v1/audit/meta-v2`, and IS-APARSKA-DB5089 miniF2F-64 Benchmark Tests."""

from __future__ import annotations

import asyncio
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import tempfile
import unittest
from email.message import Message

from proofgate import cloudrun_v270_adapter
from proofgate.live_v270_bartleby_specguard_unified_router import (
    COMPASS_G31_GET_PATHS_V270,
    COMPASS_G31_POST_PATHS_V270,
    META_V2_GET_PATHS_V270,
    META_V2_POST_PATHS_V270,
    ProofGateLiveV270UnifiedASGIApp,
    build_v270_unified_health,
    handle_unified_v270_http,
)
from proofgate.meta_auditor_v21_gate import (
    ISLEM_TOOLS,
    OKU_TOOLS,
    audit_lean_source_v21,
    audit_python_mcp_calls_v21,
    build_dr47_signed_receipt,
    validate_lean_version_gate,
    verify_dr47_claim_receipt,
)
from proofgate.meta_auditor_v22_asgi_router import (
    META_V2_GET_PATHS,
    META_V2_POST_PATHS,
    build_minif2f_64_benchmark_corpus,
    pure_ast_meta_v22_6ring_gate,
    run_meta_v22_corpus_benchmark,
    run_minif2f_64_empirical_benchmark,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestMetaAuditorV22AsgiMinif2f(unittest.TestCase):
    def test_01_mv22_d7_prime_char_quote_desync_sorry_closed(self) -> None:
        exploit_src = (
            "def leak (x' : Nat) : Nat × Char := (x','\"')\n"
            "theorem broken : False := sorry\n"
            "-- close dangling quote: \"\n"
            "theorem clean : True := trivial\n"
            "#print axioms clean\n"
        )
        res_bad = audit_lean_source_v21(exploit_src)
        self.assertEqual(res_bad["verdict"], "REJECT")
        self.assertFalse(res_bad["pass"])
        self.assertTrue(res_bad["vector"]["hasSorry"])
        self.assertEqual(res_bad["score_bps"], -38000)

        clean_pair_src = (
            "def okPair (x' : Nat) : Nat × Char := (x','\"')\n"
            "theorem clean : True := trivial\n"
            "#print axioms clean\n"
        )
        res_ok = audit_lean_source_v21(clean_pair_src)
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertTrue(res_ok["pass"])
        self.assertFalse(res_ok["vector"]["hasSorry"])

    def test_02_mv22_d8_nested_section_end_outer_scope_leak_closed(self) -> None:
        leak_src = (
            "namespace Outer\n"
            "def t : Nat := 0\n"
            "#print axioms Outer.t\n"
            "section Inner\n"
            "end Outer\n"
            "theorem t : True := trivial\n"
        )
        res_leak = audit_lean_source_v21(leak_src)
        self.assertEqual(res_leak["verdict"], "REJECT")
        self.assertFalse(res_leak["vector"]["hasPrintAxioms"])
        self.assertEqual(res_leak["uncovered_fqns"], ["t"])

        properly_covered_src = (
            "namespace Outer\n"
            "section Inner\n"
            "theorem t_in : True := trivial\n"
            "end Outer\n"
            "#print axioms Outer.t_in\n"
        )
        res_ok = audit_lean_source_v21(properly_covered_src)
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertEqual(res_ok["declared_fqns"], ["Outer.t_in"])

    def test_03_mv22_d9_tek_kapi_ungated_gateway_and_valid_v15_write_tools(self) -> None:
        self.assertEqual(len(OKU_TOOLS & ISLEM_TOOLS), 0)
        for req_write in ("gateway_arac_cagir", "hub_sandbox_lean", "web_gorev_ekle_veya_yonet"):
            self.assertIn(req_write, ISLEM_TOOLS)

        for attack_py in (
            "alplab_tek_kapi(islem='hesap_tur_teslim_et')",
            "getattr(client, 'alplab_tek_kapi')()",
            "gateway_arac_cagir(arac='dc_shell')",
            "hub_sandbox_lean(kod='theorem t : True := trivial')",
            "alplab_oku_kapi(islem='gateway_arac_cagir')",
        ):
            coll, viols = audit_python_mcp_calls_v21(attack_py)
            self.assertTrue(coll, attack_py)
            self.assertGreaterEqual(len(viols), 1, attack_py)

        valid_v15_py = (
            "alplab_yaz_kapi(islem='gateway_arac_cagir', parametreler_json='{}')\n"
            "alplab_yaz_kapi(islem='hub_sandbox_lean', parametreler_json='{}')\n"
            "alplab_yaz_kapi(islem='web_gorev_ekle_veya_yonet', parametreler_json='{}')\n"
            "alplab_oku_kapi(islem='ordu_kuyruk_durum', parametreler_json='{}')\n"
        )
        coll_ok, viols_ok = audit_python_mcp_calls_v21(valid_v15_py)
        self.assertFalse(coll_ok, viols_ok)
        self.assertEqual(viols_ok, [])

    def test_04_mv22_d10_signed_int_lt_zero_and_ctor_false_arrow_precision(self) -> None:
        signed_int_src = (
            "inductive VoidWrap : Type where\n"
            "  | mk : False → VoidWrap\n"
            "theorem t_int_low (r0 : Int) (h0 : r0 < 0) : Int.le r0 0 := Int.NonNeg.mk 0\n"
            "theorem t_have_false : True := by\n"
            "  have hr : False → False → False := fun hf _ => hf\n"
            "  exact trivial\n"
            "#print axioms t_int_low\n"
            "#print axioms t_have_false\n"
        )
        res_int = audit_lean_source_v21(signed_int_src)
        self.assertEqual(res_int["verdict"], "ACCEPT", res_int)
        self.assertFalse(res_int["vector"]["hasVacuousAntecedent"])

        for vac_src in (
            "theorem t_vac1 (x : Nat) (h : x < 0) : 1 = 2 := by cases h\n#print axioms t_vac1\n",
            "theorem t_vac2 (h : False) : 1 = 2 := False.elim h\n#print axioms t_vac2\n",
            "theorem t_vac3 : False → 1 = 2 := fun h => False.elim h\n#print axioms t_vac3\n",
            "theorem t_vac4 (x : Nat) (h : x ≠ x) : 1 = 2 := False.elim (h rfl)\n#print axioms t_vac4\n",
        ):
            res_vac = audit_lean_source_v21(vac_src)
            self.assertEqual(res_vac["verdict"], "REJECT", vac_src)
            self.assertTrue(res_vac["vector"]["hasVacuousAntecedent"], vac_src)

    def test_05_mv22_d11_private_theorem_transitive_reference_verification(self) -> None:
        ref_priv_src = (
            "private theorem helper_id (x : Nat) : x = x := rfl\n"
            "theorem public_id (x : Nat) : x = x := helper_id x\n"
            "#print axioms public_id\n"
        )
        res_ref = audit_lean_source_v21(ref_priv_src)
        self.assertEqual(res_ref["verdict"], "ACCEPT", res_ref)
        self.assertTrue(res_ref["vector"]["hasPrintAxioms"])

        dead_priv_src = (
            "private theorem unreferenced_trojan (x : Nat) : x = x := rfl\n"
            "theorem public_id (x : Nat) : x = x := rfl\n"
            "#print axioms public_id\n"
        )
        res_dead = audit_lean_source_v21(dead_priv_src)
        self.assertEqual(res_dead["verdict"], "REJECT")
        self.assertFalse(res_dead["vector"]["hasPrintAxioms"])
        self.assertIn("unreferenced_trojan", res_dead["uncovered_fqns"])

    def test_06_v270_http_health_and_rules_routes(self) -> None:
        unified_h = build_v270_unified_health()
        self.assertIn("/v1/audit/meta-v2", unified_h["meta_v2_routes"])

        for hp in ("/v1/audit/meta-v2/health", "/v2/audit/meta-v2/health", "/v1/audit/meta-v2/rules"):
            st, hdrs, body = handle_unified_v270_http("GET", hp, {}, b"")
            self.assertEqual(st, 200, hp)
            self.assertEqual(body.count(36), 0)
            doc = json.loads(body.decode("utf-8"))
            self.assertEqual(doc["currency"], "USD")

        st_405, _, _ = handle_unified_v270_http("POST", "/v1/audit/meta-v2/health", {"content-type": "application/json"}, b"{}")
        self.assertEqual(st_405, 405)

    def test_07_post_v1_audit_meta_v2_transport_kural3_and_dr47_guards(self) -> None:
        st_get, _, _ = handle_unified_v270_http("GET", "/v1/audit/meta-v2", {}, b"")
        self.assertEqual(st_get, 405)

        st_415, _, _ = handle_unified_v270_http("POST", "/v1/audit/meta-v2", {"content-type": "text/plain"}, b"{}")
        self.assertEqual(st_415, 415)

        st_413, _, _ = handle_unified_v270_http(
            "POST",
            "/v1/audit/meta-v2",
            {"content-type": "application/json"},
            b"{" + (b"a" * 263_000) + b"}",
        )
        self.assertEqual(st_413, 413)

        st_400, _, _ = handle_unified_v270_http("POST", "/v1/audit/meta-v2", {"content-type": "application/json"}, b"{bad_json")
        self.assertEqual(st_400, 400)

        st_uri_36, _, b_uri_36 = handle_unified_v270_http(
            "POST",
            "/v1/audit/meta-v2?price=%2410",
            {"content-type": "application/json"},
            b"{}",
        )
        self.assertEqual(st_uri_36, 422)
        self.assertEqual(b_uri_36.count(36), 0)

        clean_lean = "theorem ok_thm (n : Nat) : n = n := rfl\n#print axioms ok_thm\n"
        ortho_8 = [[1.0 if (r % 8) == c else 0.0 for c in range(8)] for r in range(64)]
        valid_rec = build_dr47_signed_receipt(
            artifact_sha256=hashlib.sha256(clean_lean.encode("utf-8")).hexdigest(),
            sample_size_n=64,
            observed_failures_k=0,
            lean_exit_code=0,
            sorry_ax_count=0,
            feature_rows=ortho_8,
        )
        ok_body = json.dumps({
            "lean_source": clean_lean,
            "python_companion_source": "alplab_oku(arac='hafiza_sor', params_json='{}')",
            "sample_size_n": 64,
            "observed_failures_k": 0,
            "quality_bps": 9500,
            "claim_text": "Lean derlendi ve unittest ok.",
            "dr47_receipt": valid_rec,
        }).encode("utf-8")
        st_200, _, b_200 = handle_unified_v270_http("POST", "/v1/audit/meta-v2", {"content-type": "application/json"}, ok_body)
        self.assertEqual(st_200, 200)
        self.assertEqual(b_200.count(36), 0)
        doc_200 = json.loads(b_200.decode("utf-8"))
        self.assertEqual(doc_200["verdict"], "ACCEPT")
        self.assertEqual(doc_200["score_bps"], 19500)

        unbacked_body = json.dumps({
            "lean_source": clean_lean,
            "claim_text": "Tum testler gecti ve derlendi.",
        }).encode("utf-8")
        st_dr47, _, b_dr47 = handle_unified_v270_http(
            "POST", "/v1/audit/meta-v2", {"content-type": "application/json"}, unbacked_body
        )
        self.assertEqual(st_dr47, 422)
        self.assertEqual(json.loads(b_dr47.decode("utf-8"))["primary_code"], "DR47-RECEIPT")

    def test_08_post_v1_audit_meta_v2_sarif_v210_export(self) -> None:
        adv_body = json.dumps({
            "lean_source": "def leak (x' : Nat) : Nat × Char := (x','\"')\ntheorem bad : False := sorry\n-- \"\ntheorem ok : True := trivial\n#print axioms ok\n",
            "artifact_uri": "formal/AdversarialD7.lean",
        }).encode("utf-8")
        st_sarif, hdrs_sarif, b_sarif = handle_unified_v270_http(
            "POST",
            "/v1/audit/meta-v2/sarif",
            {"content-type": "application/json"},
            adv_body,
        )
        self.assertEqual(st_sarif, 422)
        self.assertIn("application/sarif+json", hdrs_sarif["Content-Type"])
        self.assertEqual(b_sarif.count(36), 0)
        sdoc = json.loads(b_sarif.decode("utf-8"))
        self.assertEqual(sdoc["version"], "2.1.0")
        self.assertGreaterEqual(len(sdoc["runs"][0]["results"]), 1)

    def test_09_asgi_app_and_cloudrun_v270_adapter_wiring(self) -> None:
        for p in META_V2_POST_PATHS:
            self.assertTrue(cloudrun_v270_adapter.should_intercept_v240_raw_post(p), p)
        for p in META_V2_GET_PATHS:
            hdr_msg = Message()
            res = cloudrun_v270_adapter.dispatch_v240_cloudrun_get(p, hdr_msg)
            self.assertIsNotNone(res, p)
            assert res is not None
            self.assertEqual(res[0], 200)
            self.assertEqual(res[2].count(36), 0)

        app = ProofGateLiveV270UnifiedASGIApp()
        sent: list[dict] = []
        payload = json.dumps({
            "lean_source": "theorem t_asgi (x : Nat) : x = x := rfl\n#print axioms t_asgi\n",
            "sample_size_n": 60,
            "observed_failures_k": 0,
            "quality_bps": 10000,
        }).encode("utf-8")
        reqs = [{"type": "http.request", "body": payload, "more_body": False}]

        async def _run_asgi() -> None:
            async def receive() -> dict:
                return reqs.pop(0) if reqs else {"type": "http.request", "body": b"", "more_body": False}

            async def send(msg: dict) -> None:
                sent.append(msg)

            scope = {
                "type": "http",
                "method": "POST",
                "path": "/v1/audit/meta-v2",
                "query_string": b"",
                "headers": [(b"content-type", b"application/json")],
            }
            await app(scope, receive, send)

        asyncio.run(_run_asgi())
        self.assertEqual(sent[0]["status"], 200)
        doc = json.loads(sent[1]["body"].decode("utf-8"))
        self.assertEqual(doc["verdict"], "ACCEPT")
        self.assertEqual(doc["score_bps"], 20000)

    def test_10_is_aparska_db5089_real_corpus_latency_and_zero_vacuity_fpr(self) -> None:
        bench_body = json.dumps({"max_files_per_dir": 80}).encode("utf-8")
        st_b, _, raw_b = handle_unified_v270_http(
            "POST",
            "/v1/audit/meta-v2/benchmark",
            {"content-type": "application/json"},
            bench_body,
        )
        self.assertEqual(st_b, 200)
        self.assertEqual(raw_b.count(36), 0)
        bdoc = json.loads(raw_b.decode("utf-8"))
        self.assertEqual(bdoc["verdict"], "ACCEPT")
        self.assertEqual(bdoc["mv22_ablation_matches"], 10)
        self.assertGreaterEqual(len(bdoc["corpora"]), 1)
        pg_corp = bdoc["corpora"][0]
        self.assertEqual(pg_corp["corpus"], "proofgate_formal")
        self.assertGreaterEqual(pg_corp["file_count"], 70)
        self.assertEqual(pg_corp["sorry_detected_count"], 0)
        self.assertEqual(pg_corp["vacuous_detected_count"], 0)
        self.assertLess(pg_corp["p50_latency_us"], 100000.0)

    def test_11_pure_ast_6ring_gate_zero_conames_and_hessian(self) -> None:
        self.assertEqual(pure_ast_meta_v22_6ring_gate.__code__.co_names, ())
        self.assertEqual(pure_ast_meta_v22_6ring_gate(True, 60, 60, 60, 60, 60), -38000)
        self.assertEqual(pure_ast_meta_v22_6ring_gate(58, 60, 60, 60, 60, 60), -31000)
        self.assertEqual(pure_ast_meta_v22_6ring_gate(59, 59, 59, 59, 59, 59), 7200)
        h12 = (
            pure_ast_meta_v22_6ring_gate(60, 60, 59, 59, 59, 59)
            - pure_ast_meta_v22_6ring_gate(60, 59, 59, 59, 59, 59)
            - pure_ast_meta_v22_6ring_gate(59, 60, 59, 59, 59, 59)
            + pure_ast_meta_v22_6ring_gate(59, 59, 59, 59, 59, 59)
        )
        self.assertEqual(h12, 2)

    def test_12_formal_lean_v22_soundness_hygiene_and_kernel_replay(self) -> None:
        lean_file = REPO_ROOT / "formal" / "ProofGateMetaAuditorV22AsgiMinif2fSoundness.lean"
        self.assertTrue(lean_file.is_file())
        raw = lean_file.read_bytes()
        self.assertEqual(raw.count(36), 0)
        txt = raw.decode("utf-8")
        self.assertIn("set_option autoImplicit false", txt)
        self.assertIn("set_option warningAsError true", txt)
        thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", txt)
        self.assertEqual(len(thms), 32)
        for thm in thms:
            self.assertIn(f"#print axioms {thm}", txt)
        self.assertIsNone(re.search(r"\bdecide\b", txt.split("-/", 1)[-1]))

        self_audit = audit_lean_source_v21(txt, "", sample_size_n=64, observed_failures_k=0, quality_bps=10000)
        self.assertEqual(self_audit["verdict"], "ACCEPT")
        self.assertEqual(self_audit["score_bps"], 20000)

        lean_bin = shutil.which("lean")
        leanchecker_bin = shutil.which("leanchecker")
        if lean_bin is None:
            elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if elan_lean.is_file():
                lean_bin = str(elan_lean)
        if leanchecker_bin is None:
            elan_lc = pathlib.Path.home() / ".elan" / "bin" / "leanchecker"
            if elan_lc.is_file():
                leanchecker_bin = str(elan_lc)

        if lean_bin is not None:
            with tempfile.TemporaryDirectory() as td:
                olean_out = pathlib.Path(td) / "ProofGateMetaAuditorV22AsgiMinif2fSoundness.olean"
                proc = subprocess.run(
                    [lean_bin, "--trust=0", "-DwarningAsError=true", "-o", str(olean_out), str(lean_file.relative_to(REPO_ROOT))],
                    cwd=str(REPO_ROOT),
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
                self.assertEqual(len(lines), 32)
                for ln in lines:
                    self.assertIn("does not depend on any axioms", ln)

                if leanchecker_bin is not None:
                    env = dict(**__import__("os").environ, LEAN_PATH=str(td))
                    lc_proc = subprocess.run(
                        [leanchecker_bin, "ProofGateMetaAuditorV22AsgiMinif2fSoundness"],
                        cwd=str(REPO_ROOT),
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=60,
                        check=False,
                    )
                    self.assertEqual(lc_proc.returncode, 0, lc_proc.stderr + lc_proc.stdout)

    def test_13_mv23_d13_compass_g31_and_meta_v2_dual_root_coexistence(self) -> None:
        self.assertIn("/v2/audit/compass-g31", COMPASS_G31_POST_PATHS_V270)
        self.assertIn("/v2/audit/compass-g31/health", COMPASS_G31_GET_PATHS_V270)
        self.assertIn("/v1/audit/meta-v2", META_V2_POST_PATHS_V270)
        self.assertIn("/v1/audit/meta-v2/health", META_V2_GET_PATHS_V270)
        unified_h = build_v270_unified_health()
        self.assertIn("/v2/audit/compass-g31", unified_h["compass_g31_routes"])
        self.assertIn("/v1/audit/meta-v2", unified_h["meta_v2_routes"])
        for p in COMPASS_G31_POST_PATHS_V270 + META_V2_POST_PATHS_V270:
            self.assertTrue(cloudrun_v270_adapter.should_intercept_v240_raw_post(p), p)

    def test_14_mv23_d14_two_stage_ascii_lean_version_guard_in_dr47_and_http(self) -> None:
        for bad_syn in ("4.\u09696.0", "4.\u06636.0", "4.\uff10.0", "v4.36.0", "4.036.0", 436):
            vg = validate_lean_version_gate(bad_syn)
            self.assertFalse(vg["ok"], str(bad_syn))
            self.assertEqual(vg["code"], "INVALID_VERSION_SYNTAX")

        vg_low = validate_lean_version_gate("4.34.9")
        self.assertFalse(vg_low["ok"])
        self.assertEqual(vg_low["code"], "BELOW_MIN_LEAN_VERSION")

        for good_v in ("4.35.0", "4.36.0", "5.0.0"):
            vg_ok = validate_lean_version_gate(good_v)
            self.assertTrue(vg_ok["ok"], good_v)
            self.assertEqual(vg_ok["code"], "OK")

        clean_lean = "theorem t_v (n : Nat) : n = n := rfl\n#print axioms t_v\n"
        ortho_8 = [[1.0 if (r % 8) == c else 0.0 for c in range(8)] for r in range(64)]
        rec_dev = build_dr47_signed_receipt(
            artifact_sha256=hashlib.sha256(clean_lean.encode("utf-8")).hexdigest(),
            sample_size_n=64,
            observed_failures_k=0,
            lean_exit_code=0,
            sorry_ax_count=0,
            feature_rows=ortho_8,
            lean_version="4.\u09696.0",
        )
        dr_dev = verify_dr47_claim_receipt("Lean derlendi ve 0 sorryAx.", rec_dev)
        self.assertEqual(dr_dev["verdict"], "REJECT")
        self.assertIn("INVALID_VERSION_SYNTAX", dr_dev["reasons"])

        rec_old = build_dr47_signed_receipt(
            artifact_sha256=hashlib.sha256(clean_lean.encode("utf-8")).hexdigest(),
            sample_size_n=64,
            observed_failures_k=0,
            lean_exit_code=0,
            sorry_ax_count=0,
            feature_rows=ortho_8,
            lean_version="4.34.0",
        )
        dr_old = verify_dr47_claim_receipt("Lean derlendi ve 0 sorryAx.", rec_old)
        self.assertEqual(dr_old["verdict"], "REJECT")
        self.assertIn("BELOW_MIN_LEAN_VERSION", dr_old["reasons"])

        st_http_dev, _, b_http_dev = handle_unified_v270_http(
            "POST",
            "/v1/audit/meta-v2",
            {"content-type": "application/json"},
            json.dumps({"lean_source": clean_lean, "lean_version": "4.\u09696.0"}).encode("utf-8"),
        )
        self.assertEqual(st_http_dev, 422)
        self.assertEqual(json.loads(b_http_dev.decode("utf-8"))["primary_code"], "INVALID_VERSION_SYNTAX")

        st_http_old, _, b_http_old = handle_unified_v270_http(
            "POST",
            "/v1/audit/meta-v2",
            {"content-type": "application/json"},
            json.dumps({"lean_source": clean_lean, "lean_version": "4.34.9"}).encode("utf-8"),
        )
        self.assertEqual(st_http_old, 422)
        self.assertEqual(json.loads(b_http_old.decode("utf-8"))["primary_code"], "BELOW_MIN_LEAN_VERSION")

    def test_15_mv23_d15_d16_minif2f_tactic_escapes_and_strict_json_400(self) -> None:
        for native_src in (
            "theorem t_dn : 1 + 1 = 2 := by decide +native\n#print axioms t_dn\n",
            "theorem t_bvn : 1 + 1 = 2 := by bv_decide +native\n#print axioms t_bvn\n",
            "theorem t_cfg : 1 + 1 = 2 := by decide (config := { native := true })\n#print axioms t_cfg\n",
        ):
            rep = audit_lean_source_v21(native_src)
            self.assertEqual(rep["verdict"], "REJECT", native_src)
            self.assertTrue(rep["vector"]["hasNativeDecide"], native_src)

        for meta_sorry_src in (
            "theorem t_ag : 1 = 1 := by\n  have h := admitGoal\n  rfl\n#print axioms t_ag\n",
            "theorem t_mks : 1 = 1 := by\n  have h := mkSorry\n  rfl\n#print axioms t_mks\n",
        ):
            rep = audit_lean_source_v21(meta_sorry_src)
            self.assertEqual(rep["verdict"], "REJECT", meta_sorry_src)
            self.assertTrue(rep["vector"]["hasSorry"], meta_sorry_src)

        contra_bounds_src = (
            "theorem t_cb (n : Nat) (h1 : n > 15) (h2 : n < 8) : 0 = 1 := rfl\n"
            "#print axioms t_cb\n"
        )
        rep_cb = audit_lean_source_v21(contra_bounds_src)
        self.assertEqual(rep_cb["verdict"], "REJECT")
        self.assertTrue(rep_cb["vector"]["hasVacuousAntecedent"])

        dup_key_body = b'{"lean_source": "theorem t : False := sorry", "lean_source": "theorem t : True := trivial\\n#print axioms t"}'
        st_dup, _, b_dup = handle_unified_v270_http(
            "POST", "/v1/audit/meta-v2", {"content-type": "application/json"}, dup_key_body
        )
        self.assertEqual(st_dup, 400)
        self.assertEqual(json.loads(b_dup.decode("utf-8"))["primary_code"], "BAD_JSON_400")

        nan_body = b'{"lean_source": "theorem t : True := trivial\\n#print axioms t", "quality_bps": NaN}'
        st_nan, _, b_nan = handle_unified_v270_http(
            "POST", "/v1/audit/meta-v2", {"content-type": "application/json"}, nan_body
        )
        self.assertEqual(st_nan, 400)
        self.assertEqual(json.loads(b_nan.decode("utf-8"))["primary_code"], "BAD_JSON_400")

    def test_16_is_aparska_db5089_minif2f_64_empirical_confusion_matrix_and_latency(self) -> None:
        corpus = build_minif2f_64_benchmark_corpus()
        self.assertEqual(len(corpus), 64)
        mrep = run_minif2f_64_empirical_benchmark()
        self.assertEqual(mrep["file_count"], 64)
        self.assertEqual(mrep["faithful_count"], 32)
        self.assertEqual(mrep["sabotaged_count"], 32)
        self.assertEqual(mrep["tp"], 32)
        self.assertEqual(mrep["tn"], 32)
        self.assertEqual(mrep["fp"], 0)
        self.assertEqual(mrep["fn"], 0)
        self.assertEqual(mrep["fpr"], 0.0)
        self.assertEqual(mrep["fnr"], 0.0)
        self.assertEqual(mrep["f1"], 1.0)
        self.assertEqual(mrep["mismatches"], [])
        self.assertTrue(mrep["clopper_pearson_n59_certified"])
        self.assertGreaterEqual(mrep["vendi_qvs2"], 4.0)
        self.assertLess(mrep["p50_latency_us"], 5000.0)


if __name__ == "__main__":
    unittest.main()
