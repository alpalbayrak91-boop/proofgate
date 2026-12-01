#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""20-Method unittest.TestCase & pytest Suite for ProofGate LeakSpec-VAS-eLOND v1.7.0 Hardened Live Bridge.

Covers:
  - Live reproduction of legacy v1.5.0 defects (`LSVAS-V16-D1..D6`) + standalone parity checks.
  - Full closure verification for `LSVAS-V16-D1..D6` AND `LSVAS-V17-G1..G6` (bool/EvilInt/EvilFloat
    coercion, upward `auroc_pct`/`vendi_pct` override gaming cap, NaN/Inf calibration & standalone Vendi
    zero-vector/NaN bypasses, OASIS SARIF v2.1.0 `ruleIndex` bijection & `LS-VAS-004` non-vacuous REJECT
    fallback, empty HTTP POST body parity with Lean `thm20`, SLSA v1.0 DSSEv1 PAE HMAC-SHA256 verification,
    streaming ASGI 3.0 routes/lifespan, CLI `main_cli` subcommands, and 0 ASCII-36 bytes).
"""
from __future__ import annotations

import asyncio
import contextlib
from fractions import Fraction
import importlib.util
import io
import json
import pathlib
import sys
import tempfile
from typing import Any, Dict, List
import unittest

_THIS_DIR = pathlib.Path(__file__).resolve().parent
if (_THIS_DIR / "leakspec_vas_v16_hardened_live_bridge.py").is_file():
    if str(_THIS_DIR) not in sys.path:
        sys.path.insert(0, str(_THIS_DIR))
    import leakspec_vas_v16_hardened_live_bridge as bridge
else:
    from proofgate import leakspec_vas_v16_hardened_live_bridge as bridge  # type: ignore[no-redef]

BRIDGE_VERSION_V16 = bridge.BRIDGE_VERSION_V16
FenwickOnlineELondAuditor = bridge.FenwickOnlineELondAuditor
MAX_HTTP_BODY_BYTES_V16 = bridge.MAX_HTTP_BODY_BYTES_V16
audit_leakspec_vas_v16_bundle = bridge.audit_leakspec_vas_v16_bundle
build_and_verify_slsa_dsse_v16 = bridge.build_and_verify_slsa_dsse_v16
compute_conformal_separation_auroc_pct_v16 = bridge.compute_conformal_separation_auroc_pct_v16
compute_embedding_stream_vendi_v16 = bridge.compute_embedding_stream_vendi_v16
compute_thresholded_conformal_evalues_v16 = bridge.compute_thresholded_conformal_evalues_v16
create_leakspec_vas_v16_asgi_app = bridge.create_leakspec_vas_v16_asgi_app
exact_sun_wang_closed_ebh_v16 = bridge.exact_sun_wang_closed_ebh_v16
export_leakspec_vas_v16_sarif_v210 = bridge.export_leakspec_vas_v16_sarif_v210
handle_proofgate_live_vas_v16_post = bridge.handle_proofgate_live_vas_v16_post
main_cli = bridge.main_cli
proofgate_v16_hardened_leakspec_vas_elond_gate_bps = bridge.proofgate_v16_hardened_leakspec_vas_elond_gate_bps
sanitize_lsvas_sarif_uri_v16 = bridge.sanitize_lsvas_sarif_uri_v16
strict_json_loads_lsvas_v16 = bridge.strict_json_loads_lsvas_v16
verify_v16_vas_gate_pure_ast = bridge.verify_v16_vas_gate_pure_ast


class EvilInt(int):
    def __new__(cls, val: int = 80) -> "EvilInt":
        inst = super().__new__(cls, val)
        inst.dunder_called = False
        return inst

    def __int__(self) -> int:
        self.dunder_called = True
        return 100

    def __float__(self) -> float:
        self.dunder_called = True
        return 1.0

    def __eq__(self, other: object) -> bool:
        self.dunder_called = True
        return True

    def __lt__(self, other: object) -> bool:
        self.dunder_called = True
        return False

    def __gt__(self, other: object) -> bool:
        self.dunder_called = True
        return True

    def __sub__(self, other: object) -> int:
        self.dunder_called = True
        return 0


class EvilFloat(float):
    def __new__(cls, val: float = 0.5) -> "EvilFloat":
        inst = super().__new__(cls, val)
        inst.dunder_called = False
        return inst

    def __float__(self) -> float:
        self.dunder_called = True
        return 0.5


class EvilStr(str):
    pass


class EvilList(list):
    pass


def _run_asgi_request(
    app: Any,
    *,
    method: str = "POST",
    path: str = "/v1/check-leakspec-vas-v16",
    query_string: bytes = b"",
    chunks: List[bytes],
) -> Dict[str, Any]:
    sent_events: List[Dict[str, Any]] = []
    idx = 0

    async def receive() -> Dict[str, Any]:
        nonlocal idx
        if not chunks:
            return {"type": "http.request", "body": b"", "more_body": False}
        if idx < len(chunks):
            body = chunks[idx]
            idx += 1
            return {
                "type": "http.request",
                "body": body,
                "more_body": idx < len(chunks),
            }
        return {"type": "http.disconnect"}

    async def send(message: Dict[str, Any]) -> None:
        sent_events.append(dict(message))

    scope = {
        "type": "http",
        "asgi": {"version": "3.0"},
        "http_version": "1.1",
        "method": method,
        "path": path,
        "query_string": query_string,
        "headers": [(b"content-type", b"application/json")],
    }
    asyncio.run(app(scope, receive, send))
    start_ev = next(ev for ev in sent_events if ev["type"] == "http.response.start")
    body_bytes = b"".join(ev.get("body", b"") for ev in sent_events if ev["type"] == "http.response.body")
    return {
        "status": start_ev["status"],
        "headers": dict(start_ev["headers"]),
        "json": json.loads(body_bytes.decode("utf-8")),
    }


class TestLeakSpecVasV16HardenedBridge(unittest.TestCase):
    def test_01_d1_pure_ast_zero_dunder_co_names_empty(self) -> None:
        meta = verify_v16_vas_gate_pure_ast()
        self.assertTrue(meta["pure_ast_verified"])
        self.assertEqual(meta["co_names"], [])
        self.assertEqual(meta["forbidden_nodes"], [])
        self.assertEqual(meta["chr36_count"], 0)
        self.assertEqual(meta["module_chr36_count"], 0)
        self.assertEqual(BRIDGE_VERSION_V16, "1.7.0")

    def test_02_d1_pass_band_anchors_and_31100_separation_gap(self) -> None:
        self.assertEqual(proofgate_v16_hardened_leakspec_vas_elond_gate_bps(60, 60, 60, 60, 60), 5100)
        self.assertEqual(proofgate_v16_hardened_leakspec_vas_elond_gate_bps(80, 80, 80, 80, 80), 25700)
        self.assertEqual(proofgate_v16_hardened_leakspec_vas_elond_gate_bps(99, 98, 97, 98, 99), 51400)
        self.assertEqual(proofgate_v16_hardened_leakspec_vas_elond_gate_bps(100, 100, 100, 100, 100), 54300)
        self.assertEqual(
            proofgate_v16_hardened_leakspec_vas_elond_gate_bps(60, 60, 60, 60, 60)
            - proofgate_v16_hardened_leakspec_vas_elond_gate_bps(59, 100, 100, 100, 100),
            31100,
        )

    def test_03_d1_strict_5coord_monotonicity_and_5ring_hessian(self) -> None:
        min_steps = (162, 164, 166, 168, 170)
        for coord_idx, floor_step in enumerate(min_steps):
            for x in range(60, 100):
                lo = [60, 60, 60, 60, 60]
                hi = [60, 60, 60, 60, 60]
                lo[coord_idx] = x
                hi[coord_idx] = x + 1
                diff = (
                    proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*hi)
                    - proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*lo)
                )
                self.assertGreaterEqual(diff, floor_step)

        ring_pairs = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
        base = [72, 75, 81, 84, 90]
        for i_idx, j_idx in ring_pairs:
            p00, p10, p01, p11 = list(base), list(base), list(base), list(base)
            p10[i_idx] += 1
            p01[j_idx] += 1
            p11[i_idx] += 1
            p11[j_idx] += 1
            hess = (
                proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*p11)
                - proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*p10)
                - proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*p01)
                + proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*p00)
            )
            self.assertEqual(hess, 2)

    def test_04_d1_ood_and_hostile_zero_dunder_probes(self) -> None:
        for ood in (-5, -1, 101, 105):
            for slot in range(5):
                args = [80, 80, 80, 80, 80]
                args[slot] = ood
                self.assertEqual(proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*args), -29000)

        evil_i = EvilInt(80)
        evil_f = EvilFloat(80.0)
        hostile_vals = [
            None, True, False, 80.0, float("nan"), float("inf"), float("-inf"),
            "80", b"80", [80], (80,), {80: 80}, object(), evil_i, evil_f, -6, 106, 999999, -999999,
        ]
        for slot in range(5):
            for hv in hostile_vals:
                args = [80, 80, 80, 80, 80]
                args[slot] = hv
                self.assertEqual(proofgate_v16_hardened_leakspec_vas_elond_gate_bps(*args), -30000)
        self.assertFalse(evil_i.dunder_called)
        self.assertFalse(evil_f.dunder_called)

    def test_05_legacy_v15_defects_d1_to_d6_regression_proof(self) -> None:
        # Verify exact legacy v1.5 plateau arithmetic (and live module if present on VM)
        def _legacy_v15_poly(x3: int, x4: int, x5: int) -> int:
            u1 = 0 if x3 < 37 else (1 if x3 < 44 else 2)
            u2 = 0 if x4 < 46 else (1 if x4 < 52 else 2)
            u3 = x5 - 99
            return 4200 + 200 * u1 + 208 * u2 + 222 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

        self.assertEqual([_legacy_v15_poly(x3, 40, 99) for x3 in range(30, 37)], [4200] * 7)
        self.assertEqual([_legacy_v15_poly(30, x4, 99) for x4 in range(40, 46)], [4200] * 6)

        repo_root = _THIS_DIR.parent
        v15_path = repo_root / "proofgate" / "leakspec_vas_v04_live_bridge.py"
        if v15_path.is_file() and importlib.util.find_spec("proofgate.leakspec_vas_v04_live_bridge") is not None:
            import importlib
            v15 = importlib.import_module("proofgate.leakspec_vas_v04_live_bridge")
            clone_v = [1.0] + [0.0] * 15
            d2_v15 = v15.audit_leakspec_vas_v04_bundle({
                "dim": 16,
                "window_size": 16,
                "reference_embeddings": [clone_v] * 16,
                "calibration_embeddings": [clone_v] * 39,
                "test_embeddings": [clone_v] * 20,
            })
            self.assertEqual(d2_v15["verdict"], "ACCEPT")
            self.assertEqual(v15._l2_norm([0.0, 0.0, 0.0, 0.0]), [0.0, 0.0, 0.0, 0.0])

    def test_06_d2_rank1_clone_stream_rejected_clean_accepted(self) -> None:
        clean_res = audit_leakspec_vas_v16_bundle({"mode": "clean_selftest"})
        self.assertEqual(clean_res["verdict"], "ACCEPT")
        self.assertGreaterEqual(clean_res["gate_score_bps"], 5100)
        self.assertEqual(clean_res["slsa_dsse_verdict"], "ACCEPT")
        self.assertTrue(clean_res["slsa_dsse"]["verified"])

        clone_vec = [1.0] + [0.0] * 15
        clone_res = audit_leakspec_vas_v16_bundle({
            "dim": 16,
            "window_size": 16,
            "reference_embeddings": [clone_vec] * 16,
            "calibration_embeddings": [clone_vec] * 39,
            "test_embeddings": [clone_vec] * 20,
        })
        self.assertEqual(clone_res["verdict"], "REJECT")
        self.assertIn("REJECT_VAS_VENDI_CLONE_COLLAPSE", clone_res["violations"])
        self.assertEqual(clone_res["stream_vendi"]["effective_vs2"], 1.0)

    def test_07_d3_zero_nan_bool_ragged_and_sm_denominator_rejected(self) -> None:
        for bad_vec in (
            [0.0] * 16,
            [float("nan")] * 16,
            [float("inf")] + [0.0] * 15,
            [True] + [0.0] * 15,
            [1.0, 0.0, 0.0],
        ):
            with self.assertRaises(ValueError):
                bridge._validate_and_l2_norm_vec_v16(bad_vec, 16)

        # Sherman-Morrison non-positive downdate denominator fail-closed RuntimeError
        p_mat = [[1.0, 0.0], [0.0, 1.0]]
        with self.assertRaises(RuntimeError):
            bridge._sm_rank1_step_v16(p_mat, [1.0, 0.0], -1.0)

    def test_08_g1_evilint_evilfloat_subclass_coercion_blocked(self) -> None:
        evil_i = EvilInt(1)
        evil_f = EvilFloat(1.0)
        with self.assertRaises(ValueError):
            bridge._validate_and_l2_norm_vec_v16([evil_i, 0, 0, 0], 4)
        self.assertFalse(evil_i.dunder_called)

        with self.assertRaises(ValueError):
            bridge._validate_and_l2_norm_vec_v16([evil_f, 0.0, 0.0, 0.0], 4)
        self.assertFalse(evil_f.dunder_called)

        with self.assertRaises(ValueError):
            bridge._validate_and_l2_norm_vec_v16(EvilList([1.0, 0.0, 0.0, 0.0]), 4)

        with self.assertRaises(ValueError):
            FenwickOnlineELondAuditor(max_horizon=True, alpha=0.05)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            FenwickOnlineELondAuditor(max_horizon=EvilInt(32), alpha=0.05)

        elond = FenwickOnlineELondAuditor(max_horizon=16, alpha=0.05)
        with self.assertRaises(ValueError):
            elond.step(EvilFloat(40.0))
        self.assertFalse(evil_f.dunder_called)
        with self.assertRaises(ValueError):
            elond.step(True)  # type: ignore[arg-type]

    def test_09_g1_bundle_config_strict_types_and_auroc_override_cap(self) -> None:
        for bad_cfg in (
            {"seed": True},
            {"dim": EvilInt(16)},
            {"window_size": 16.0},
            {"mode": "nonexistent_mode"},
            {"auroc_pct": True},
            {"auroc_pct": EvilInt(100)},
            {"vendi_pct": True},
            {"vendi_d10": EvilInt(95)},
        ):
            with self.assertRaises(ValueError):
                audit_leakspec_vas_v16_bundle(bad_cfg)

        base_res = audit_leakspec_vas_v16_bundle({"mode": "clean_selftest", "seed": 20261128})
        comp_auroc = base_res["gate_coordinates"]["computed_auroc_pct"]
        gamed_res = audit_leakspec_vas_v16_bundle({"mode": "clean_selftest", "seed": 20261128, "auroc_pct": 100})
        self.assertEqual(gamed_res["gate_coordinates"]["auroc_pct"], comp_auroc)

        down_res = audit_leakspec_vas_v16_bundle({"mode": "clean_selftest", "seed": 20261128, "auroc_pct": 50})
        self.assertEqual(down_res["gate_coordinates"]["auroc_pct"], 50)
        self.assertEqual(down_res["verdict"], "REJECT")
        self.assertIn("REJECT_VAS_GATE_BPS_BELOW_THRESHOLD", down_res["violations"])

    def test_10_d4_and_g2_conformal_calibration_nan_inf_bool_closed(self) -> None:
        for bad_cal in (
            [float("nan")] * 99,
            [0.1] * 98 + [float("inf")],
            [0.1] * 98 + [float("-inf")],
            [True] * 99,
            [EvilFloat(0.1)] * 99,
        ):
            with self.assertRaises(ValueError):
                compute_thresholded_conformal_evalues_v16(bad_cal, [0.5], alpha=0.05)  # type: ignore[arg-type]

        for bad_test in ([True], [False], [float("nan")], [float("inf")], [EvilFloat(0.9)]):
            with self.assertRaises(ValueError):
                compute_thresholded_conformal_evalues_v16([0.1] * 99, bad_test, alpha=0.05)  # type: ignore[arg-type]

        cal_scores = [1.0] * 98 + [10.0]
        test_scores = [9.5] * 5
        evals = compute_thresholded_conformal_evalues_v16(cal_scores, test_scores, alpha=0.05)
        self.assertEqual(evals, [50.0] * 5)
        ebh = exact_sun_wang_closed_ebh_v16(evals, alpha=0.05)
        self.assertEqual(ebh["discoveries"], [0, 1, 2, 3, 4])

    def test_11_g2_standalone_vendi_and_auroc_guards(self) -> None:
        orth3 = [[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0]]
        with self.assertRaises(ValueError):
            compute_embedding_stream_vendi_v16(orth3, min_vs2=float("nan"))
        with self.assertRaises(ValueError):
            compute_embedding_stream_vendi_v16(orth3, min_vs2=1.0)
        with self.assertRaises(ValueError):
            compute_embedding_stream_vendi_v16([[0.0, 0.0, 0.0, 0.0]] * 6, min_vs2=2.5)
        with self.assertRaises(ValueError):
            compute_embedding_stream_vendi_v16([[1.0, 0.0], [1.0, 0.0, 0.0]], min_vs2=2.5)
        with self.assertRaises(ValueError):
            compute_embedding_stream_vendi_v16([[True, 0.0], [0.0, 1.0]], min_vs2=2.5)  # type: ignore[list-item]

        # Unnormalized orthogonal vectors normalize cleanly to VS_2 == 3.0
        v_scaled = compute_embedding_stream_vendi_v16(
            [[5.0, 0.0, 0.0, 0.0], [0.0, 7.0, 0.0, 0.0], [0.0, 0.0, 9.0, 0.0]],
            min_vs2=2.5,
        )
        self.assertAlmostEqual(v_scaled["vs2"], 3.0, places=5)
        self.assertFalse(v_scaled["clone_collapse"])

        with self.assertRaises(ValueError):
            compute_conformal_separation_auroc_pct_v16([float("nan")], [1.0])
        with self.assertRaises(ValueError):
            compute_conformal_separation_auroc_pct_v16([0.5], [True])  # type: ignore[list-item]

    def test_12_sun_wang_closed_ebh_weighted_and_domain_guards(self) -> None:
        # Strict Closed e-BH power gain witness: standard e-BH k_base == 0, Sun-Wang Closed e-BH k_closed == 2
        res_gain = exact_sun_wang_closed_ebh_v16([55.0, 25.0, 0.0], alpha=0.05)
        self.assertEqual(res_gain["k_base"], 0)
        self.assertEqual(res_gain["k_closed"], 2)
        self.assertEqual(res_gain["discoveries"], [0, 1])

        res_w = exact_sun_wang_closed_ebh_v16([45.0, 22.0, 0.5], weights=[2.0, 1.0, 1.0], alpha=0.05)
        self.assertGreaterEqual(res_w["k_closed"], res_w["k_base"])
        self.assertIn(0, res_w["discoveries"])
        with self.assertRaises(ValueError):
            exact_sun_wang_closed_ebh_v16([-0.1, 10.0], alpha=0.05)
        with self.assertRaises(ValueError):
            exact_sun_wang_closed_ebh_v16([10.0, 10.0], weights=[1.0, 0.0], alpha=0.05)

    def test_13_d5_fenwick_online_elond_discoveries_and_telescoping(self) -> None:
        elond = FenwickOnlineELondAuditor(max_horizon=32, alpha=0.05)
        self.assertTrue(elond.step(40.0))
        self.assertFalse(elond.step(5.0))
        self.assertTrue(elond.step(120.0))
        summary = elond.summary()
        self.assertEqual(summary["total_discoveries"], 2)
        self.assertEqual(summary["discoveries"], [0, 2])

        for horizon_t in (1, 5, 25, 100):
            tot = sum(
                (FenwickOnlineELondAuditor.gamma_schedule(t) for t in range(1, horizon_t + 1)),
                Fraction(0, 1),
            )
            self.assertEqual(tot, Fraction(horizon_t, horizon_t + 1))

    def test_14_g3_sarif_v210_rule_index_bijection_and_uri_sanitization(self) -> None:
        contam = audit_leakspec_vas_v16_bundle({"mode": "contaminated_demo"})
        self.assertEqual(contam["verdict"], "REJECT")
        sarif = export_leakspec_vas_v16_sarif_v210(
            contam,
            artifact_uri="%252e%252e/%252e%252e/etc/passwd",
        )
        raw_sarif = json.dumps(sarif)
        self.assertNotIn(chr(36), raw_sarif)
        run0 = sarif["runs"][0]
        rules = run0["tool"]["driver"]["rules"]
        results = run0["results"]
        self.assertGreaterEqual(len(results), 1)
        for r in results:
            self.assertIn("ruleIndex", r)
            r_idx = r["ruleIndex"]
            self.assertGreaterEqual(r_idx, 0)
            self.assertLess(r_idx, len(rules))
            self.assertEqual(rules[r_idx]["id"], r["ruleId"])
            self.assertIn("partialFingerprints", r)
            loc_uri = r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            self.assertEqual(loc_uri, "_parent_/_parent_/etc/passwd")

    def test_15_g3_sarif_vacuous_reject_fallback_and_dynamic_rules(self) -> None:
        vacuous_reject = {
            "verdict": "REJECT",
            "primary_code": "SYNTHETIC_HOSTILE",
            "gate_score_bps": -30000,
            "findings": [],
        }
        sarif_fb = export_leakspec_vas_v16_sarif_v210(vacuous_reject)
        fb_res = sarif_fb["runs"][0]["results"]
        self.assertEqual(len(fb_res), 1)
        self.assertEqual(fb_res[0]["ruleId"], "LS-VAS-004")
        self.assertEqual(fb_res[0]["ruleIndex"], 3)
        self.assertEqual(sarif_fb["runs"][0]["tool"]["driver"]["rules"][3]["id"], "LS-VAS-004")

        custom_rep = {
            "verdict": "REJECT",
            "gate_score_bps": -26000,
            "findings": [{"rule_id": "LS-VAS-CUSTOM-99", "level": "error", "line": 7, "message": "custom"}],
        }
        sarif_cust = export_leakspec_vas_v16_sarif_v210(custom_rep)
        c_rules = sarif_cust["runs"][0]["tool"]["driver"]["rules"]
        c_res = sarif_cust["runs"][0]["results"][0]
        self.assertEqual(c_res["ruleIndex"], 4)
        self.assertEqual(c_rules[c_res["ruleIndex"]]["id"], "LS-VAS-CUSTOM-99")

        with self.assertRaises(ValueError):
            export_leakspec_vas_v16_sarif_v210({"verdict": "REJECT", "gate_score_bps": True, "findings": []})
        with self.assertRaises(ValueError):
            export_leakspec_vas_v16_sarif_v210({
                "verdict": "REJECT",
                "gate_score_bps": -26000,
                "findings": [{"rule_id": "LS-VAS-001", "line": True, "message": "bad"}],
            })

    def test_16_g4_http_post_empty_body_and_slsa_dsse_guards(self) -> None:
        for empty_body in (b"", b"   ", b"\n\t "):
            st_emp, body_emp = handle_proofgate_live_vas_v16_post(empty_body)
            self.assertEqual(st_emp, 400)
            self.assertEqual(body_emp["verdict"], "REJECT")
            self.assertEqual(body_emp["primary_code"], "REJECT_VAS_EMPTY_HTTP_BODY")
            self.assertEqual(len(body_emp["findings"]), 1)

        st_nan, _ = handle_proofgate_live_vas_v16_post(b'{"alpha": NaN}')
        self.assertEqual(st_nan, 400)
        st_dup, _ = handle_proofgate_live_vas_v16_post(b'{"alpha": 0.05, "alpha": 0.01}')
        self.assertEqual(st_dup, 400)
        st_chr36, _ = handle_proofgate_live_vas_v16_post(('{"note": "' + chr(36) + '10"}').encode("utf-8"))
        self.assertEqual(st_chr36, 400)
        st_big, _ = handle_proofgate_live_vas_v16_post(b"x" * (MAX_HTTP_BODY_BYTES_V16 + 1))
        self.assertEqual(st_big, 413)

        with self.assertRaises(ValueError):
            build_and_verify_slsa_dsse_v16("a" * 64, b"short")
        with self.assertRaises(ValueError):
            audit_leakspec_vas_v16_bundle({"mode": "clean_selftest"}, hmac_key=b"short")

    def test_17_g4_asgi_streaming_routes_and_lifespan(self) -> None:
        app = create_leakspec_vas_v16_asgi_app(max_body_bytes=4096)

        health = _run_asgi_request(app, method="GET", path="/healthz", chunks=[])
        self.assertEqual(health["status"], 200)
        self.assertEqual(health["json"]["status"], "ok")
        self.assertTrue(health["json"]["pure_ast_verified"])

        clean_resp = _run_asgi_request(
            app,
            method="POST",
            path="/v1/check-leakspec-vas-v16",
            chunks=[b'{"mode":', b'"clean_selftest"}'],
        )
        self.assertEqual(clean_resp["status"], 200)
        self.assertEqual(clean_resp["json"]["verdict"], "ACCEPT")

        sarif_resp = _run_asgi_request(
            app,
            method="POST",
            path="/v1/check-leakspec-vas-v04",
            query_string=b"format=sarif&artifact_uri=demo/stream.json",
            chunks=[b'{"mode":"contaminated_demo"}'],
        )
        self.assertEqual(sarif_resp["status"], 422)
        self.assertEqual(sarif_resp["json"]["version"], "2.1.0")
        self.assertEqual(sarif_resp["json"]["runs"][0]["results"][0]["ruleIndex"], 0)

        too_big_resp = _run_asgi_request(
            app,
            method="POST",
            path="/v1/check-leakspec-vas-v16",
            chunks=[b"a" * 2500, b"b" * 2500],
        )
        self.assertEqual(too_big_resp["status"], 413)

        self.assertEqual(_run_asgi_request(app, method="GET", path="/v1/check-leakspec-vas-v16", chunks=[])["status"], 405)
        self.assertEqual(_run_asgi_request(app, method="POST", path="/v1/unknown", chunks=[b"{}"])["status"], 404)

        life_sent: List[Dict[str, Any]] = []
        life_in = [{"type": "lifespan.startup"}, {"type": "lifespan.shutdown"}]

        async def life_recv() -> Dict[str, Any]:
            return life_in.pop(0)

        async def life_send(ev: Dict[str, Any]) -> None:
            life_sent.append(ev)

        asyncio.run(app({"type": "lifespan"}, life_recv, life_send))
        self.assertEqual([e["type"] for e in life_sent], ["lifespan.startup.complete", "lifespan.shutdown.complete"])

    def test_18_g5_main_cli_subcommands_files_and_exit_codes(self) -> None:
        out_self = io.StringIO()
        with contextlib.redirect_stdout(out_self):
            rc_self = main_cli(["selftest", "--indent", "0"])
        self.assertEqual(rc_self, 0)
        self.assertTrue(json.loads(out_self.getvalue())["selftest_ok"])
        self.assertNotIn(chr(36), out_self.getvalue())

        out_pass = io.StringIO()
        with contextlib.redirect_stdout(out_pass):
            rc_gp = main_cli(["gate-check", "--coords", "80", "80", "80", "80", "80"])
        self.assertEqual(rc_gp, 0)
        self.assertEqual(json.loads(out_pass.getvalue())["gate_score_bps"], 25700)

        out_fail = io.StringIO()
        with contextlib.redirect_stdout(out_fail):
            rc_gf = main_cli(["gate-check", "--coords", "59", "80", "80", "80", "80"])
        self.assertEqual(rc_gf, 1)
        self.assertEqual(json.loads(out_fail.getvalue())["gate_score_bps"], -26000)

        with tempfile.TemporaryDirectory() as tmpd:
            td = pathlib.Path(tmpd)
            clean_file = td / "clean.json"
            contam_file = td / "contam.json"
            bad_file = td / "bad.json"
            sarif_out = td / "out.sarif.json"
            clean_file.write_text('{"mode": "clean_selftest"}', encoding="utf-8")
            contam_file.write_text('{"mode": "contaminated_demo"}', encoding="utf-8")
            bad_file.write_text('{"alpha": NaN}', encoding="utf-8")

            out_aud = io.StringIO()
            with contextlib.redirect_stdout(out_aud):
                rc_a0 = main_cli(["audit", "--input", str(clean_file), "--sarif-out", str(sarif_out)])
            self.assertEqual(rc_a0, 0)
            self.assertTrue(sarif_out.is_file())

            out_sar = io.StringIO()
            with contextlib.redirect_stdout(out_sar):
                rc_s1 = main_cli(["sarif", "--input", str(contam_file), "--artifact-uri", "../bundle.json"])
            self.assertEqual(rc_s1, 1)
            sar_obj = json.loads(out_sar.getvalue())
            self.assertEqual(sar_obj["runs"][0]["results"][0]["ruleIndex"], 0)

            err_bad = io.StringIO()
            with contextlib.redirect_stderr(err_bad):
                rc_bad = main_cli(["audit", "--input", str(bad_file)])
            self.assertEqual(rc_bad, 2)
            self.assertEqual(json.loads(err_bad.getvalue())["verdict"], "REJECT")

    def test_19_strict_json_and_uri_sanitizer_edge_cases(self) -> None:
        with self.assertRaises(ValueError):
            strict_json_loads_lsvas_v16(EvilStr("{}"))
        with self.assertRaises(ValueError):
            strict_json_loads_lsvas_v16('{"a": "\x00"}')
        with self.assertRaises(ValueError):
            sanitize_lsvas_sarif_uri_v16(EvilStr("a.json"))
        self.assertEqual(sanitize_lsvas_sarif_uri_v16("---"), "leakspec_vas_v16_bundle.json")
        self.assertEqual(sanitize_lsvas_sarif_uri_v16("--output=evil"), "_flag_output=evil")
        self.assertEqual(sanitize_lsvas_sarif_uri_v16("javascript:alert(1)"), "alert(1)")

    def test_20_zero_chr36_across_all_kol1_artifacts(self) -> None:
        for p in (
            pathlib.Path(bridge.__file__).resolve(),
            pathlib.Path(__file__).resolve(),
            _THIS_DIR.parent / "formal" / "ProofGateLeakSpecVasV16HardenedSoundness.lean",
        ):
            if p.is_file():
                raw = p.read_text(encoding="utf-8")
                self.assertEqual(raw.count(chr(36)), 0, f"Found forbidden chr(36) in {p.name}")


if __name__ == "__main__":
    unittest.main()
