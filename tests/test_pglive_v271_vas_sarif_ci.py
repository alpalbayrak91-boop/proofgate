#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Hermetic unittest/pytest suite for ProofGate-Live v2.7.1 VAS Diversity, D01..D10 & SARIF CI.

Package: KOTA-K4-fsporkulub-202611300450
Policy: Zero ASCII-36 bytes (USD only), zero host-path leaks, zero warnings under `python3 -W error`.
"""
from __future__ import annotations

import asyncio
import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
from typing import Any, Dict, List, Tuple
import unittest
from unittest import mock

from proofgate import action_runner
from proofgate import live_v270_bartleby_specguard_unified_router as v270
from proofgate import pglive_v271_vas_sarif_ci_gate as v271
from proofgate.cli import main as cli_main

REPO_ROOT = Path(__file__).resolve().parents[1]


class HostileInt(int):
    """Hostile int subclass attempting to bypass identity-pinned int guards."""


def _asgi_post(path: str, payload: Dict[str, Any]) -> Tuple[int, Dict[str, str], Dict[str, Any]]:
    app = v270.ProofGateLiveV270UnifiedASGIApp()
    raw_body = json.dumps(payload).encode("utf-8")
    scope = {
        "type": "http",
        "method": "POST",
        "path": path,
        "query_string": b"",
        "headers": [(b"content-type", b"application/json")],
    }
    events: List[Dict[str, Any]] = []
    sent = False

    async def receive() -> Dict[str, Any]:
        nonlocal sent
        if not sent:
            sent = True
            return {"type": "http.request", "body": raw_body, "more_body": False}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(ev: Dict[str, Any]) -> None:
        events.append(ev)

    asyncio.run(app(scope, receive, send))
    st = next(e for e in events if e["type"] == "http.response.start")
    bd = next(e for e in events if e["type"] == "http.response.body")
    hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in st["headers"]}
    return int(st["status"]), hdrs, json.loads(bd["body"].decode("utf-8"))


class TestProofGateLiveV271VasSarifCi(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_lean_parity_and_supermodularity(self) -> None:
        fn = v271.proofgate_live_v271_vas_ci_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(fn(80, False, 80, 80, 80, 80), -35000)
        self.assertEqual(fn(80.0, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn("80", 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(HostileInt(80), 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -28500)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 7200)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60) - fn(59, 60, 60, 60, 60, 60), 35700)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 42960)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 88320)
        self.assertEqual(fn(99, 100, 98, 97, 98, 99), 84588)

        vec = [65, 73, 82, 70, 91, 78]
        for i in range(6):
            nxt = list(vec)
            nxt[i] += 1
            self.assertGreaterEqual(fn(*nxt) - fn(*vec), 258)
            j = (i + 1) % 6
            v10, v01, v11 = list(vec), list(vec), list(vec)
            v10[i] += 1
            v01[j] += 1
            v11[i] += 1
            v11[j] += 1
            self.assertEqual(fn(*v11) - fn(*v10) - fn(*v01) + fn(*vec), 2)

    def test_02_d01_funding_json_and_d02_zero_host_path_opsec(self) -> None:
        funding_path = REPO_ROOT / "funding.json"
        raw_bytes = funding_path.read_bytes()
        self.assertEqual(raw_bytes.count(36), 0)
        parsed = json.loads(raw_bytes.decode("utf-8"))
        schema_key = chr(36) + "schema"
        self.assertEqual(parsed.get(schema_key), "https://fundingjson.org/schema/v1.1.0.json")

        forbidden_host = "/" + "home" + "/" + "alp"
        router_txt = (REPO_ROOT / "proofgate" / "live_v270_bartleby_specguard_unified_router.py").read_text(
            encoding="utf-8"
        )
        self.assertNotIn(forbidden_host, router_txt)

    def test_03_d03_match_capture_and_d04_def_default_overwrite_closures(self) -> None:
        clean_lean = "theorem t : True := trivial"
        for bad_py in (
            "def f():\n    match (1 << 25):\n        case n:\n            return [0] * n\n",
            "def f():\n    match [1, 1 << 25]:\n        case [a, n]:\n            return [0] * n\n",
            "def f():\n    match {'k': 1 << 25}:\n        case {'k': n}:\n            return [0] * n\n",
            "n = 1 << 25\ndef g(x=[0] * n):\n    return len(x)\nn = 1\n",
            "m = None\ndef g(*, y=pow(2, 10000000, m)):\n    return y\nm = 5\n",
        ):
            res = v270.evaluate_trilogy6_v270_bundle({"python_source": bad_py, "lean_source": clean_lean})
            self.assertEqual(res["verdict"], "REJECT", msg=bad_py)

        for safe_py in (
            "def f(k: int) -> int:\n    match 8:\n        case n:\n            return len([0] * n) + k\n",
            "n = 1 << 25\nn = 8\ndef g(x=[0] * n):\n    return len(x)\n",
            "m = None\nm = 998244353\ndef g(*, y=pow(2, 10000000, m)):\n    return y\n",
        ):
            res_ok = v270.evaluate_trilogy6_v270_bundle({"python_source": safe_py, "lean_source": clean_lean})
            self.assertEqual(res_ok["verdict"], "ACCEPT", msg=safe_py)

    def test_04_d05_d06_d07_lean_multiflag_skipkerneltc_and_namespace_inv10(self) -> None:
        clean_py = "def f(x: int) -> int:\n    return x + 1\n"
        for bad_lean in (
            "theorem c : False := by decide +revert +native",
            "theorem c : False := by bv_decide +acNf +native",
            "set_option debug.skipKernelTC true\ntheorem c : False := rfl",
            "set_option debug.byAsSorry true\ntheorem c : False := rfl",
        ):
            res = v270.evaluate_trilogy6_v270_bundle({"python_source": clean_py, "lean_source": bad_lean})
            self.assertEqual(res["verdict"], "REJECT", msg=bad_lean)

        ns_src = (
            "namespace Foo.Bar\n"
            "private lemma secret_bad : False := by decide +revert +native\n"
            "theorem exported_claim : False := secret_bad\n"
            "end Foo.Bar\n"
        )
        codes_qual = {
            f["code"]
            for f in v270.op_lean436_decide_native_inv10_scanner(ns_src, target_theorem="Foo.Bar.exported_claim")
        }
        self.assertIn("REJECT_INV10_TRANSITIVE_AXIOM_TAINT", codes_qual)
        codes_auto = {f["code"] for f in v270.op_lean436_decide_native_inv10_scanner(ns_src)}
        self.assertIn("REJECT_INV10_TRANSITIVE_AXIOM_TAINT", codes_auto)

        ok_lean = (
            "-- set_option debug.skipKernelTC true in comment\n"
            "set_option debug.skipKernelTC false\n"
            "theorem sound_add : 2 + 2 = 4 := by decide +revert\n"
        )
        self.assertEqual(
            v270.evaluate_trilogy6_v270_bundle({"python_source": clean_py, "lean_source": ok_lean})["verdict"],
            "ACCEPT",
        )

    def test_05_d08_d09_bartleby_qvs2_vas2_and_exponent_bomb_http422(self) -> None:
        # Leave-One-Out VAS_2 clone vs orthogonal dichotomy
        clone_k = [[1.0, 1.0], [1.0, 1.0]]
        orth_k = [[1.0, 0.0], [0.0, 1.0]]
        vas_clone = v271.compute_leave_one_out_vas_v271(clone_k)
        vas_orth = v271.compute_leave_one_out_vas_v271(orth_k)
        self.assertEqual(vas_clone["vas_2"], [0.0, 0.0])
        self.assertEqual(vas_clone["clone_redundant_indices"], [0, 1])
        self.assertEqual(vas_orth["vas_2"], [1.0, 1.0])
        self.assertEqual(vas_orth["clone_redundant_indices"], [])

        # D08: 6 Sybil clones with min_qvs2=3.0 rejected HTTP 422 via ASGI
        st_syb, _, doc_syb = _asgi_post(
            "/v2/audit/bartleby-aat-vendi",
            {
                "min_qvs2": 3.0,
                "candidates": [
                    {
                        "candidate_id": f"syb_{i}",
                        "rubric_raw": [95, 95, 95, 95, 95, 95],
                        "p_value": "0.005",
                        "python_source": f"def syb_{i}(x):\n    return x + 1\n",
                    }
                    for i in range(6)
                ],
            },
        )
        self.assertEqual(st_syb, 422)
        self.assertEqual(doc_syb["verdict"], "ABSTAIN_BARTLEBY_QVS_FLOOR")
        self.assertEqual(doc_syb["code"], "REJECT_BARTLEBY_SYBIL_QVS_FLOOR")

        # D09: Exponent bomb '1e-100000' cleanly rejected HTTP 422 (never HTTP 500 / ValueError crash)
        st_exp, _, doc_exp = _asgi_post(
            "/v2/audit/bartleby-aat-vendi",
            {
                "candidates": [
                    {"candidate_id": "c1", "rubric_raw": [90, 90, 90, 90, 90, 90], "p_value": "1e-100000"}
                ]
            },
        )
        self.assertEqual(st_exp, 422)
        self.assertEqual(doc_exp["code"], "REJECT_BARTLEBY_SCHEMA_422")

    def test_06_d10_cli_action_sarif_workflow_and_erdos709_trt_witness(self) -> None:
        w709 = v271.verify_erdos709_trt_7ccd619a_witness()
        self.assertEqual(w709["distinct_multiples_union"], [1741920, 1741922, 1741935, 1741936, 1741939])
        self.assertTrue(w709["hall_marriage_violated"])
        self.assertEqual(w709["k_min_6_lower_bound"], 3)

        with tempfile.TemporaryDirectory() as td:
            sarif_p = Path(td) / "pglive_v271.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(
                    ["check-pglive-v270", "--self-test", "--min-qvs2", "3.0", "--sarif-out", str(sarif_p)]
                )
            self.assertEqual(rc, 0)
            out_json = json.loads(buf.getvalue())
            self.assertEqual(out_json["verdict"], "ACCEPT")
            self.assertEqual(out_json["gate_6ring_bps"], 84588)
            sarif_bytes = sarif_p.read_bytes()
            self.assertEqual(sarif_bytes.count(36), 0)
            sarif_doc = json.loads(sarif_bytes.decode("utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")

            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-pglive-v270", "--adversarial-d01-d10-demo", "--format", "sarif"])
            self.assertEqual(rc_adv, 1)
            adv_sarif = json.loads(buf_adv.getvalue())
            self.assertGreaterEqual(len(adv_sarif["runs"][0]["results"]), 5)

            act_sarif = Path(td) / "act.sarif.json"
            env_patch = {
                "INPUT_MODE": "check-pglive-v270",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(act_sarif),
            }
            buf_act = io.StringIO()
            with mock.patch.dict(os.environ, env_patch, clear=False):
                with contextlib.redirect_stdout(buf_act):
                    rc_act = action_runner.run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertTrue(act_sarif.is_file())
            self.assertEqual(act_sarif.read_bytes().count(36), 0)

        wf_path = REPO_ROOT / ".github" / "workflows" / "proofgate_live_v271_sarif_ci.yml"
        self.assertTrue(wf_path.is_file())
        self.assertEqual(wf_path.read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
