#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Unit, CLI, Action, ASGI 3.0, and 10,000-trial PBT suite for ProofDist-Cache-CI v2.1.0."""
from __future__ import annotations

import asyncio
import contextlib
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest import mock

from proofgate.action_runner import ALLOWED_ACTION_MODES, SARIF_OUT_MODES, run_from_env
from proofgate.cli import main as cli_main
from proofgate.proofdist_v20_hardened_cache_ci_gate import (
    FORMAL_SOUNDNESS_LEAN_PDIST_V20_PATH,
    HardenedProofCacheV3,
    LibraryNode,
    PositiveMicroQuotaPoolV2,
    ProofArtifact,
    ProofSpaceAnalyzerV2,
    audit_konu4_pdist_creativedc_ast_portfolio,
    audit_proofdist_v20_ci_bundle,
    build_infinitude_primes_benchmark_v20,
    build_proofdist_v21_adversarial_demo_bundle,
    export_proofdist_v20_ci_sarif_v210,
    handle_proofdist_v21_http_request,
    normalize_pdist_v20_sarif_uri,
    orbit_tail_shift_distance_v2,
    proofdist_v21_asgi_app,
    proofgate_pdist_v20_hardened_singleton_gate_bps,
    proofgate_pdist_v21_schur_vendi_6ring_gate_bps,
    run_proofdist_v21_comparative_defect_audit,
    strict_json_loads_pdist_v20,
    verify_pure_ast_gate_hygiene_v20,
    verify_shift_similarity_non_psd_counterexample,
)


class TestProofDistV21HardenedSchurVendiGate(unittest.TestCase):
    def test_01_d1_and_e4_empty_quotient_unverified_cycle_and_goal_circular_closed(self) -> None:
        analyzer, proofs = build_infinitude_primes_benchmark_v20()
        ghost = ProofArtifact("P_GHOST", "spoof", ("UnverifiedSpoofLemma",), (), ())
        self.assertIsNotNone(analyzer.shortest_relative_circularity(ghost))
        self.assertEqual(analyzer.quotient_dep_jaccard(proofs["E"], ghost), 0.0)
        # E4: Goal-circular citation proofs M and Eu must fail closed to 0.0 novelty
        self.assertEqual(analyzer.quotient_dep_jaccard(proofs["M"], proofs["F"]), 0.0)
        self.assertEqual(analyzer.quotient_dep_jaccard(proofs["Eu"], proofs["G"]), 0.0)
        sel = analyzer.select_distinct_proofs_at_k([proofs["E"], ghost, proofs["M"], proofs["G"]], k=2)
        self.assertEqual(sel, ["E", "G"])

        cyc_analyzer = ProofSpaceAnalyzerV2({
            "CycA": LibraryNode("CycA", ("CycB",)),
            "CycB": LibraryNode("CycB", ("CycA",)),
        })
        cyc_proof = ProofArtifact("P_CYC", "cyclic", ("CycA",))
        circ = cyc_analyzer.shortest_relative_circularity(cyc_proof)
        self.assertIsNotNone(circ)
        assert circ is not None
        self.assertTrue(circ[0].startswith("DEPENDENCY_CYCLE:"))

    def test_02_d2_orbit_truncation_penalty_and_disguised_clone_filter(self) -> None:
        d_trunc = orbit_tail_shift_distance_v2((2, 3, 5), (2, 3, 5, 99991, 99993, 99997, 99999, 100003))
        self.assertGreater(d_trunc, 0.5)
        analyzer, proofs = build_infinitude_primes_benchmark_v20()
        p_e = proofs["E"]
        # Genuine Furstenberg F shares Euclid witness with Omega(E, F) = 0.625 <= 0.65 (Nikolaou 2026)
        self.assertAlmostEqual(analyzer.disguised_proof_wedge(p_e, proofs["F"]), 0.625, places=6)
        p_disguised = ProofArtifact(
            "P_disjoint_disguised_euclid_orbit",
            "disguised",
            ("topology_ax", "complement_duality", "comp_contra"),
            (),
            p_e.orbit_signature,
        )
        self.assertGreater(analyzer.disguised_proof_wedge(p_e, p_disguised), 0.85)
        sel = analyzer.select_distinct_proofs_at_k([p_e, p_disguised, proofs["G"]], k=2, min_dist=0.15, max_wedge=0.65)
        self.assertEqual(sel, ["E", "G"])

    def test_03_e2_shift_similarity_non_psd_witness_and_hub_trap_resolution(self) -> None:
        non_psd = verify_shift_similarity_non_psd_counterexample()
        self.assertEqual(non_psd["quad_form_5x"], -6)
        self.assertAlmostEqual(non_psd["rayleigh_quotient"], -0.12, places=6)
        self.assertLess(non_psd["min_eig"], -0.15)
        self.assertFalse(non_psd["is_psd"])

        hub_lib = {n: LibraryNode(n, ()) for n in ("A", "B")}
        hub_an = ProofSpaceAnalyzerV2(hub_lib)
        hub_cands = [
            ProofArtifact("P_hub", "hub", ("A", "B"), (), (2, 3, 5, 7)),
            ProofArtifact("P_A", "left", ("A",), (), (3, 5, 17, 257)),
            ProofArtifact("P_B", "right", ("B",), (), (11, 13, 19, 23)),
        ]
        self.assertEqual(
            hub_an.select_distinct_proofs_at_k(hub_cands, k=2, min_dist=0.60, max_wedge=0.65),
            ["P_A", "P_B"],
        )

    def test_04_schur_psd_vendi_vas2_and_gapscore_on_benchmark(self) -> None:
        analyzer, proofs = build_infinitude_primes_benchmark_v20()
        prof = analyzer.compute_schur_vendi_profile([proofs["E"], proofs["G"], proofs["F"]])
        self.assertTrue(prof["is_psd"])
        self.assertGreater(prof["min_eig"], 0.50)
        self.assertGreater(prof["vs1"], 2.65)
        self.assertGreater(prof["vs2"], 2.40)
        self.assertGreater(prof["min_vas2"], 0.50)
        self.assertGreater(prof["mean_gap_score"], 0.60)

    def test_05_konu4_8_operator_creativedc_ast_portfolio(self) -> None:
        port = audit_konu4_pdist_creativedc_ast_portfolio()
        self.assertEqual(port["operator_count"], 8)
        self.assertEqual(port["compiled_and_callable"], 8)
        self.assertTrue(port["is_psd"])
        self.assertGreater(port["vs1"], 7.5)
        self.assertGreater(port["qvs2"], 7.5)
        self.assertEqual(port["closed_ebh_selected_k"], 8)
        self.assertTrue(port["vendi_target_met"])

    def test_06_d3_and_e3_hmac_entropy_microsecond_mac_and_atomic_eviction(self) -> None:
        with self.assertRaises(ValueError):
            HardenedProofCacheV3(b"", max_bytes=1024)
        with self.assertRaises(ValueError):
            HardenedProofCacheV3(b"short_key_15byt", max_bytes=1024)

        key = b"secret_key_32_bytes_0123456789ab"
        cache = HardenedProofCacheV3(key, max_bytes=840)
        env_p1 = cache.make_envelope("e3_prot1", "lean-4.36.0", (), "VERIFIED", {"x": "A" * 60}, 10.0)
        env_p2 = cache.make_envelope("e3_prot2", "lean-4.36.0", (), "VERIFIED", {"x": "B" * 60}, 10.0)
        env_vic = cache.make_envelope("e3_victim", "lean-4.36.0", (), "VERIFIED", {"x": "C" * 40}, 1.0)
        self.assertTrue(cache.admit_wire_dict(env_p1.to_wire_dict()))
        self.assertTrue(cache.admit_wire_dict(env_p2.to_wire_dict()))
        self.assertTrue(cache.admit_wire_dict(env_vic.to_wire_dict()))
        self.assertEqual(len(cache), 3)
        self.assertEqual(cache.evictions, 0)

        # Sub-microsecond wiggle rejected
        wire_wiggle = env_p1.to_wire_dict()
        wire_wiggle.pop("compute_us", None)
        wire_wiggle["compute_ms"] = 10.00004
        self.assertFalse(cache.admit_wire_dict(wire_wiggle))

        # Dangling REFUTED rejected
        env_ref_dangling = cache.make_envelope(
            "h_ref_dangling", "lean-4.36.0", ("nonexistent_ancestor",), "REFUTED", {"r": 1}, 1.0
        )
        self.assertFalse(cache.admit_wire_dict(env_ref_dangling.to_wire_dict()))

        # E3: Oversized child with protected ancestors fails WITHOUT evicting env_vic
        import hashlib
        blob = "".join(hashlib.sha512(f"e3_blk_{j}".encode("utf-8")).hexdigest() for j in range(6))
        env_big = cache.make_envelope(
            "e3_oversized_child", "lean-4.36.0", (env_p1.node_key, env_p2.node_key), "VERIFIED", {"blob": blob}, 5.0
        )
        self.assertFalse(cache.admit_wire_dict(env_big.to_wire_dict()))
        self.assertEqual(len(cache), 3)
        self.assertEqual(cache.evictions, 0)

    def test_07_d4_reserve_bounds_and_quota_pool(self) -> None:
        with self.assertRaises(ValueError):
            PositiveMicroQuotaPoolV2("bad", limit_micro=1000, reserve_bps=-10000)
        with self.assertRaises(ValueError):
            PositiveMicroQuotaPoolV2("bad", limit_micro=1000, reserve_bps=10000)
        with self.assertRaises(ValueError):
            PositiveMicroQuotaPoolV2("bad_bool", limit_micro=True, reserve_bps=500)  # type: ignore[arg-type]
        pool = PositiveMicroQuotaPoolV2("ok", limit_micro=1000, reserve_bps=500)
        self.assertEqual(pool.safe_cap_micro(), 950)
        self.assertFalse(pool.try_charge(951))
        self.assertFalse(pool.try_charge(True))
        self.assertTrue(pool.try_charge(950))

    def test_08_d5_and_e5_sarif_uri_nfkc_windows_device_and_strict_json(self) -> None:
        for bad_uri in (
            "javascript:alert(1)",
            "data:text/html,hi",
            "https://evil.example/a.json",
            "../../etc/passwd",
            "%252e%252e/etc/passwd",
            "\uff0e\uff0e/etc/passwd",
            "CON/audit.json",
            "nul.sarif.json",
            "dir/lpt1.json",
            "foo\nbar.json",
            "a%00b.json",
            "bad" + chr(36) + ".json",
        ):
            canon, err = normalize_pdist_v20_sarif_uri(bad_uri)
            self.assertIsNone(canon, bad_uri)
            self.assertIsNotNone(err, bad_uri)
        with self.assertRaises(ValueError):
            strict_json_loads_pdist_v20('{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            strict_json_loads_pdist_v20('{"a": NaN}')

    def test_09_e1_zero_bool_k_nan_and_negative_min_dist_rejected(self) -> None:
        for bad_cfg in (
            {"k": False},
            {"k": 0},
            {"k": -2},
            {"min_distinct": 0},
            {"min_distinct": True},
            {"min_dist": 0.0},
            {"min_dist": -0.5},
            {"min_dist": float("nan")},
            {"max_wedge": float("inf")},
            {"min_vendi_vs2": 0.0},
        ):
            res = audit_proofdist_v20_ci_bundle(bad_cfg)
            self.assertEqual(res["verdict"], "REJECT", f"Expected REJECT for {bad_cfg}")
            self.assertIn("REJECT_INVALID_DISTINCT_CONFIG", res["violations"])

    def test_10_d6_and_e6_pure_ast_5ring_and_6ring_10k_pbt(self) -> None:
        hyg = verify_pure_ast_gate_hygiene_v20()
        self.assertTrue(hyg["co_names_empty"])
        self.assertTrue(hyg["v21_co_names_empty"])
        self.assertTrue(hyg["hostile_all_rejected"])
        self.assertEqual(hyg["dunders_invoked"], 0)
        self.assertEqual(hyg["separation_gap_bps"], 30900)
        self.assertEqual(hyg["v21_separation_gap_bps"], 32800)

        rng = random.Random(202611292120)
        for _ in range(10000):
            v5 = [rng.randint(60, 99) for _ in range(5)]
            b5 = proofgate_pdist_v20_hardened_singleton_gate_bps(*v5)
            s5 = proofgate_pdist_v20_hardened_singleton_gate_bps(v5[0] + 1, v5[1], v5[2], v5[3], v5[4])
            h5 = (
                proofgate_pdist_v20_hardened_singleton_gate_bps(v5[0] + 1, v5[1] + 1, v5[2], v5[3], v5[4])
                - s5
                - proofgate_pdist_v20_hardened_singleton_gate_bps(v5[0], v5[1] + 1, v5[2], v5[3], v5[4])
                + b5
            )
            self.assertGreaterEqual(b5, 4900)
            self.assertLessEqual(b5, 52180)
            self.assertGreaterEqual(s5 - b5, 165)
            self.assertEqual(h5, 2)

            v6 = [rng.randint(60, 99) for _ in range(6)]
            b6 = proofgate_pdist_v21_schur_vendi_6ring_gate_bps(*v6)
            h6 = (
                proofgate_pdist_v21_schur_vendi_6ring_gate_bps(v6[0], v6[1], v6[2], v6[3], v6[4] + 1, v6[5] + 1)
                - proofgate_pdist_v21_schur_vendi_6ring_gate_bps(v6[0], v6[1], v6[2], v6[3], v6[4] + 1, v6[5])
                - proofgate_pdist_v21_schur_vendi_6ring_gate_bps(v6[0], v6[1], v6[2], v6[3], v6[4], v6[5] + 1)
                + b6
            )
            self.assertGreaterEqual(b6, 5800)
            self.assertLessEqual(b6, 63480)
            self.assertEqual(h6, 2)

    def test_11_comparative_audit_and_sarif_export_hygiene(self) -> None:
        comp = run_proofdist_v21_comparative_defect_audit(pbt_trials=500)
        self.assertEqual(comp["verdict"], "ACCEPT")
        self.assertTrue(comp["passed"])

        adv = audit_proofdist_v20_ci_bundle(build_proofdist_v21_adversarial_demo_bundle())
        self.assertEqual(adv["verdict"], "REJECT")
        sarif = export_proofdist_v20_ci_sarif_v210(adv)
        raw = json.dumps(sarif)
        self.assertNotIn(chr(36), raw)
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 4)

    def test_12_cli_check_proofdist_and_github_action_modes(self) -> None:
        self.assertIn("check-proofdist", ALLOWED_ACTION_MODES)
        self.assertIn("check-proofdist", SARIF_OUT_MODES)

        buf_ok = io.StringIO()
        with contextlib.redirect_stdout(buf_ok):
            rc_ok = cli_main(["check-proofdist", "--self-test", "--format", "json"])
        self.assertEqual(rc_ok, 0)
        obj_ok = json.loads(buf_ok.getvalue())
        self.assertEqual(obj_ok["verdict"], "ACCEPT")
        self.assertNotIn(chr(36), buf_ok.getvalue())

        buf_adv = io.StringIO()
        with tempfile.TemporaryDirectory() as tmpd:
            sarif_p = pathlib.Path(tmpd) / "pdist_adv.sarif.json"
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main([
                    "check-proofdist", "--adversarial-demo", "--sarif-out", str(sarif_p), "--format", "json"
                ])
            self.assertEqual(rc_adv, 1)
            self.assertTrue(sarif_p.is_file())
            sarif_obj = json.loads(sarif_p.read_text(encoding="utf-8"))
            self.assertEqual(sarif_obj["runs"][0]["properties"]["verdict"], "REJECT")

        buf_act = io.StringIO()
        with mock.patch.dict(os.environ, {"INPUT_MODE": "check-proofdist", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json"}, clear=False):
            with contextlib.redirect_stdout(buf_act):
                rc_act = run_from_env()
        self.assertEqual(rc_act, 0)
        self.assertEqual(json.loads(buf_act.getvalue())["verdict"], "ACCEPT")

    def test_13_asgi_http_router_healthz_audit_and_error_codes(self) -> None:
        st_h, body_h = handle_proofdist_v21_http_request("GET", "/healthz")
        self.assertEqual(st_h, 200)
        self.assertEqual(body_h["status"], "ok")

        st_404, _ = handle_proofdist_v21_http_request("POST", "/unknown")
        self.assertEqual(st_404, 404)
        st_405, _ = handle_proofdist_v21_http_request("GET", "/v2/audit/proofdist-v21")
        self.assertEqual(st_405, 405)
        st_413, _ = handle_proofdist_v21_http_request("POST", "/v2/audit/proofdist-v21", b"x" * 70000)
        self.assertEqual(st_413, 413)
        st_422, _ = handle_proofdist_v21_http_request("POST", "/v2/audit/proofdist-v21", b'{"a": 1, "a": 2}')
        self.assertEqual(st_422, 422)

        sent: list[dict[str, object]] = []

        async def _run_asgi() -> None:
            msgs = [{"type": "http.request", "body": b'{"include_sarif": true}', "more_body": False}]

            async def _recv() -> dict[str, object]:
                return msgs.pop(0)

            async def _send(m: dict[str, object]) -> None:
                sent.append(m)

            await proofdist_v21_asgi_app({"type": "http", "method": "POST", "path": "/v2/audit/proofdist-v21"}, _recv, _send)

        asyncio.run(_run_asgi())
        self.assertEqual(sent[0]["status"], 200)
        resp_obj = json.loads(bytes(sent[1]["body"]).decode("utf-8"))  # type: ignore[arg-type]
        self.assertEqual(resp_obj["verdict"], "ACCEPT")
        self.assertIn("sarif_v210", resp_obj)

    def test_14_formal_lean_file_exists_and_has_26_print_axioms(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        lean_path = repo_root / FORMAL_SOUNDNESS_LEAN_PDIST_V20_PATH
        self.assertTrue(lean_path.is_file())
        txt = lean_path.read_text(encoding="utf-8")
        self.assertEqual(txt.encode("utf-8").count(36), 0)
        self.assertEqual(txt.count("#print axioms "), 26)


if __name__ == "__main__":
    unittest.main()
