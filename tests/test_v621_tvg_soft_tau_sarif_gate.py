# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate v6.2.1 Soft tau=0.65 / C_i>=0.33 TVG SARIF Gate."""
from __future__ import annotations

import json
import pathlib
import unittest

from proofgate.v621_tvg_soft_tau_sarif_gate import (
    DEFAULT_SOFT_TAU_V621,
    DEFAULT_SYBIL_CLUSTERING_V621,
    DEFAULT_TAU_MODE_V621,
    TVG_POLICY_VERSION_V621,
    evaluate_tvg_v621_payload,
    handle_v621_tvg_sarif_http,
)


class TestV621TvgSoftTauSarifGate(unittest.TestCase):
    def test_01_health_endpoint_v621_defaults(self) -> None:
        st, hdrs, body = handle_v621_tvg_sarif_http("GET", "/v1/audit/v62/health", {}, b"")
        self.assertEqual(st, 200)
        self.assertEqual(body.count(36), 0)
        data = json.loads(body.decode("utf-8"))
        self.assertEqual(data["tvg_policy_version"], TVG_POLICY_VERSION_V621)
        self.assertAlmostEqual(data["default_tau"], DEFAULT_SOFT_TAU_V621, places=6)
        self.assertEqual(data["default_tau_mode"], DEFAULT_TAU_MODE_V621)
        self.assertAlmostEqual(data["default_sybil_clustering_threshold"], DEFAULT_SYBIL_CLUSTERING_V621, places=6)
        self.assertTrue(data["fail_closed_psd"])
        self.assertEqual(hdrs["X-Content-Type-Options"], "nosniff")

    def test_02_stealth_sybil_clique_blocked_by_soft_tau065(self) -> None:
        stealth_k = [
            [1.00, 0.78, 0.78, 0.30, 0.30, 0.30],
            [0.78, 1.00, 0.78, 0.30, 0.30, 0.30],
            [0.78, 0.78, 1.00, 0.30, 0.30, 0.30],
            [0.30, 0.30, 0.30, 1.00, 0.30, 0.30],
            [0.30, 0.30, 0.30, 0.30, 1.00, 0.30],
            [0.30, 0.30, 0.30, 0.30, 0.30, 1.00],
        ]
        payload = {
            "K": stealth_k,
            "names": ["syb_1", "syb_2", "syb_3", "bg_1", "bg_2", "bg_3"],
            "demands": [1.0] * 6,
        }
        res = evaluate_tvg_v621_payload(payload)
        self.assertFalse(res["passed"])
        self.assertEqual(set(res["sybil_flagged"]), {"syb_1", "syb_2", "syb_3"})
        self.assertEqual(res["sarif"]["version"], "2.1.0")
        self.assertEqual(json.dumps(res).encode("utf-8").count(36), 0)

    def test_03_fail_closed_non_psd_returns_422(self) -> None:
        non_psd = [[1.0, 0.9, 0.9], [0.9, 1.0, 0.0], [0.9, 0.0, 1.0]]
        raw = json.dumps({"K": non_psd, "names": ["a", "b", "c"], "demands": [1.0, 1.0, 1.0]}).encode("utf-8")
        st, _, body = handle_v621_tvg_sarif_http(
            "POST", "/v1/audit/v62/tvg-sarif", {"Content-Type": "application/json"}, raw
        )
        self.assertEqual(st, 422)
        self.assertEqual(body.count(36), 0)
        self.assertIn("Non-PSD", json.loads(body.decode("utf-8"))["error"])

    def test_04_orthogonal_pool_passes_with_sarif_format(self) -> None:
        eye4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        raw = json.dumps({"K": eye4, "names": ["o1", "o2", "o3", "o4"], "demands": [1.0] * 4}).encode("utf-8")
        st, hdrs, body = handle_v621_tvg_sarif_http(
            "POST", "/v1/audit/v62/tvg-sarif/sarif", {"Content-Type": "application/json"}, raw
        )
        self.assertEqual(st, 200)
        self.assertIn("application/sarif+json", hdrs["Content-Type"])
        self.assertEqual(json.loads(body.decode("utf-8"))["version"], "2.1.0")

    def test_05_kural3_zero_chr36_in_module(self) -> None:
        mod_path = pathlib.Path(__file__).resolve().parent.parent / "proofgate" / "v621_tvg_soft_tau_sarif_gate.py"
        self.assertEqual(mod_path.read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
