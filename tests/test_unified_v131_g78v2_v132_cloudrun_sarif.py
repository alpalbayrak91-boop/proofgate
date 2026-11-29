"""Unified Cross-Gate Integration Suite: ProofGate v13.1 + G78 v2.0.0 + v13.2 on origin/main.

Verifies CLI, GitHub Action Runner, and single-server Cloud Run HTTP 3-surface
OASIS SARIF v2.1.0 parity and strict zero-chr(36) compliance.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import threading
import unittest
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from unittest import mock
from urllib import request as urllib_request

from proofgate.action_runner import ALLOWED_ACTION_MODES, ALLOWED_SELF_TEST_MODES, run_from_env
from proofgate.bhdago_dag_sarif_gate import handle_proofgate_bhdago_http
from proofgate.cli import main as cli_main
from proofgate.g78_v2_hardened_flashprove_sarif_gate import build_g78_v2_selftest_bundle
from proofgate.v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate import build_v131_selftest_bundle
from proofgate.v132_hadd_alias_sumfin_binderless_order_rawinterp_gate import build_v132_selftest_bundle

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class _UnifiedHandler(BaseHTTPRequestHandler):
    def _dispatch(self) -> None:
        length = int(self.headers.get("Content-Length", "0") or "0")
        body = self.rfile.read(length) if length > 0 else b""
        status, hdrs, out = handle_proofgate_bhdago_http(self.command, self.path, self.headers, body)
        self.send_response(status)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        self.wfile.write(out)

    def do_GET(self) -> None:
        self._dispatch()

    def do_POST(self) -> None:
        self._dispatch()

    def log_message(self, format: str, *args: object) -> None:
        return


class TestUnifiedV131G78V2V132Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), _UnifiedHandler)
        cls.port = cls.server.server_address[1]
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.server.shutdown()
        cls.server.server_close()
        cls.thread.join(timeout=5)

    def _http_json(self, method: str, path: str, payload: dict | None = None) -> tuple[int, dict, str]:
        url = f"http://127.0.0.1:{self.port}{path}"
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        req = urllib_request.Request(url, data=data, method=method)
        if data is not None:
            req.add_header("Content-Type", "application/json")
        with urllib_request.urlopen(req, timeout=10) as resp:
            raw = resp.read().decode("utf-8")
            return resp.status, json.loads(raw), raw

    def test_cloudrun_health_advertises_all_three_gate_families(self) -> None:
        status, body, raw = self._http_json("GET", "/healthz")
        self.assertEqual(status, 200)
        self.assertNotIn(chr(36), raw)
        endpoints = set(body.get("endpoints", []))
        for prefix in ("/v1/audit/v131-seal-gate", "/v1/audit/g78-v2", "/v1/audit/v132-seal-gate"):
            self.assertIn(prefix, endpoints)
            self.assertIn(f"{prefix}/sarif", endpoints)
            self.assertIn(f"{prefix}/health", endpoints)
            h_status, h_body, h_raw = self._http_json("GET", f"{prefix}/health")
            self.assertEqual(h_status, 200)
            self.assertNotIn(chr(36), h_raw)
            self.assertTrue(h_body.get("ok", True))

    def test_three_surface_sarif_v210_parity_across_all_three_gates(self) -> None:
        cases = [
            ("check-v131-seal-gate", "/v1/audit/v131-seal-gate/sarif", build_v131_selftest_bundle()),
            ("check-g78-v2", "/v1/audit/g78-v2/sarif", build_g78_v2_selftest_bundle()),
            ("check-v132-seal-gate", "/v1/audit/v132-seal-gate/sarif", build_v132_selftest_bundle()),
        ]
        for mode, http_path, bundle in cases:
            with self.subTest(mode=mode):
                self.assertIn(mode, ALLOWED_ACTION_MODES)
                self.assertIn(mode, ALLOWED_SELF_TEST_MODES)

                cli_buf = io.StringIO()
                with contextlib.redirect_stdout(cli_buf):
                    rc_cli = cli_main([mode, "--self-test", "--format", "sarif"])
                self.assertEqual(rc_cli, 0)
                cli_raw = cli_buf.getvalue()
                self.assertNotIn(chr(36), cli_raw)
                cli_sarif = json.loads(cli_raw)
                self.assertEqual(cli_sarif.get("version"), "2.1.0")

                act_buf = io.StringIO()
                env = {"INPUT_MODE": mode, "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "sarif"}
                with mock.patch.dict(os.environ, env, clear=True):
                    with contextlib.redirect_stdout(act_buf):
                        rc_act = run_from_env()
                self.assertEqual(rc_act, 0)
                act_raw = act_buf.getvalue()
                self.assertNotIn(chr(36), act_raw)
                act_sarif = json.loads(act_raw)
                self.assertEqual(act_sarif.get("version"), "2.1.0")

                http_status, http_sarif, http_raw = self._http_json("POST", http_path, bundle)
                self.assertEqual(http_status, 200)
                self.assertNotIn(chr(36), http_raw)
                self.assertEqual(http_sarif.get("version"), "2.1.0")

                # 3-surface parity: same rule IDs and zero findings on clean self-test
                cli_rules = [r["id"] for r in cli_sarif["runs"][0]["tool"]["driver"]["rules"]]
                act_rules = [r["id"] for r in act_sarif["runs"][0]["tool"]["driver"]["rules"]]
                http_rules = [r["id"] for r in http_sarif["runs"][0]["tool"]["driver"]["rules"]]
                self.assertEqual(cli_rules, act_rules)
                self.assertEqual(cli_rules, http_rules)
                self.assertEqual(cli_sarif["runs"][0]["results"], [])
                self.assertEqual(act_sarif["runs"][0]["results"], [])
                self.assertEqual(http_sarif["runs"][0]["results"], [])

    def test_adversarial_demos_fail_closed_across_all_three_gates(self) -> None:
        for mode in ("check-v131-seal-gate", "check-g78-v2", "check-v132-seal-gate"):
            with self.subTest(mode=mode):
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cli_main([mode, "--adversarial-demo", "--format", "json"])
                self.assertEqual(rc, 1)
                raw = buf.getvalue()
                self.assertNotIn(chr(36), raw)
                obj = json.loads(raw)
                self.assertEqual(obj.get("verdict"), "REJECT")

    def test_zero_chr36_across_unified_lean_and_python_files(self) -> None:
        files = [
            "formal/ProofGateV131AttrInstAliasVoidCurriedGcdModSoundness.lean",
            "formal/ProofGateG78V2HardenedSoundness.lean",
            "formal/ProofGateV132HAddAliasSumFinBinderlessOrderRawInterpSoundness.lean",
            "formal/ProofGateUnifiedV131G78V2V132ParitySoundness.lean",
            "proofgate/v131_attrinst_aliasvoid_curried_gcdmod_sinterp_seal_gate.py",
            "proofgate/g78_v2_hardened_flashprove_sarif_gate.py",
            "proofgate/v132_hadd_alias_sumfin_binderless_order_rawinterp_gate.py",
            "proofgate/bhdago_dag_sarif_gate.py",
            "proofgate/action_runner.py",
        ]
        for rel in files:
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"chr(36) violation in {rel}")


if __name__ == "__main__":
    unittest.main()
