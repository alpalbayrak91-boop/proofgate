"""Comprehensive test suite for ProofGate Gate 8.4: Hardened BRIAR RTS Smoother,
Bipolar Vendi/VAS_2, Depictive AST Taint Auditor, Lineage Residual-IaI Showcase,
and Cloud Run /v2/audit/briar-rts SARIF v2.1.0 Router.

Package: KOTA-K4-keremp309-202611290450 | Work Item: IS-K4-G84-BRIAR-DEPICTIVE-CLOUDRUN-V84-20261129
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

try:
    from vitrin import proofgate_g84_briar_depictive_iai_cloudrun_router as g84
except ImportError:
    from proofgate import g84_briar_depictive_iai_cloudrun_router as g84  # type: ignore[no-redef]


def test_g80_d1_to_d5_differential_closures() -> None:
    try:
        from vitrin import proofgate_g80_briar_rts_vendi_ast_gate as g80
    except ImportError:
        g80 = None

    if g80 is not None:
        n_nan_v80 = [g80.ReasoningNode("r", None, float("nan"), 4, 50, (float("nan"), 1.0))]
        r_nan_v80 = g80.rts_tree_belief_smooth(n_nan_v80)
        _, vs2_nan_v80, _ = g80.compute_zero_guarded_vendi_scores([(float("nan"), 1.0), (1.0, 0.0)])
        sarif_nan_v80 = g80.build_sarif_report(r_nan_v80, vs2_nan_v80)
        assert math.isnan(r_nan_v80.posterior_mean["r"])
        assert len(sarif_nan_v80["runs"][0]["results"]) == 0

        n_rum_v80 = [
            g80.ReasoningNode("r", None, 0.99, 10, 40, (1.0, 0.0)),
            g80.ReasoningNode("c1", "r", 0.99, 10, 25000, (1.0, 0.0)),
            g80.ReasoningNode("c2", "c1", 0.99, 10, 25000, (1.0, 0.0)),
        ]
        r_rum_v80 = g80.rts_tree_belief_smooth(n_rum_v80)
        assert r_rum_v80.suffix_advantages["c1"] == 0.0
        assert r_rum_v80.suffix_advantages["c2"] == 0.0

        _, vs2_anti_v80, _ = g80.compute_zero_guarded_vendi_scores([(1.0, 0.0), (-1.0, 0.0)])
        assert abs(vs2_anti_v80 - 1.0) < 1e-12

    with pytest.raises(ValueError, match="finite"):
        g84.rts_tree_belief_smooth_v84(
            [g84.ReasoningNodeV84("r", None, float("nan"), 4, 50, (1.0, 0.0))]
        )
    with pytest.raises(ValueError, match="finite"):
        g84.compute_bipolar_vendi_and_vas2([(float("inf"), 0.0), (1.0, 0.0)])

    n_unobs = [
        g84.ReasoningNodeV84("r", None, 0.5, 4, 40, (1.0, 0.0)),
        g84.ReasoningNodeV84("mid_unobs", "r", 0.0, 0, 40, (0.0, 1.0)),
        g84.ReasoningNodeV84("leaf_hi", "mid_unobs", 0.95, 1, 40, (1.0, 1.0)),
    ]
    res_unobs = g84.rts_tree_belief_smooth_v84(n_unobs, edge_scale=0.25, min_edge_var=1e-4)
    assert abs(res_unobs.edge_variances["leaf_hi"] - 0.0625) < 1e-12

    rep_rum = g84.audit_briar_depictive_tree_v84(g84._build_preset_nodes("unary_rumination_trap"))
    assert rep_rum["verdict"] == "REJECT"
    assert rep_rum["rumination_nodes"] == ["rum_1", "rum_2"]
    assert any(f["rule_id"] == "PG-BRIAR-004" and f["level"] == "error" for f in rep_rum["findings"])

    v_anti = g84.compute_bipolar_vendi_and_vas2([(1.0, 0.0, 0.0), (-1.0, 0.0, 0.0)])
    assert abs(v_anti["qvs_2"] - 2.0) < 1e-12
    assert abs(v_anti["vs_1"] - 2.0) < 1e-12
    assert all(abs(x - 1.0) < 1e-12 for x in v_anti["vas_2"])

    with pytest.raises(ValueError, match="exact int"):
        g84.rts_tree_belief_smooth_v84(
            [g84.ReasoningNodeV84("r", None, 0.5, True, 40, (1.0, 0.0))]  # type: ignore[arg-type]
        )


def test_rts_vs_dense_gmrf_parity_with_unobserved_nodes() -> None:
    bench = g84.run_g84_full_self_benchmark(n_nodes=120)
    assert bench["rts_vs_gmrf_max_abs_err"] < 1e-11
    assert bench["pre_absorption_invariance_max_err"] == 0.0
    assert bench["post_absorption_zero_sum_max_err"] < 1e-13
    assert abs(bench["bipolar_ortho6_zero_guarded_qvs2"] - 6.0) < 1e-9
    assert abs(bench["bipolar_antipodal2_qvs2"] - 2.0) < 1e-9


def test_depictive_vs_propositional_and_residual_iai_8op_showcase() -> None:
    showcase = g84.run_residual_iai_8op_showcase()
    assert showcase["operator_count"] == 8
    assert showcase["all_depictive_passed"] is True
    assert showcase["spoofs_rejected_count"] == 2
    assert showcase["joint_schur_qvs2"] >= 4.5
    assert showcase["joint_schur_vs1"] >= 5.0
    assert showcase["max_50_to_51km_step_usd"] <= 1.2

    ops = g84.build_residual_iai_8op_candidates()
    aud0 = g84.audit_depictive_vs_propositional_ast(ops[0][2])
    vocab0 = sorted(aud0.wl2_features)
    clone_vecs = [
        [float(aud0.wl2_features.get(k, 0)) for k in vocab0],
        [float(aud0.wl2_features.get(k, 0)) for k in vocab0],
    ]
    clone_vendi = g84.compute_bipolar_vendi_and_vas2(clone_vecs)
    assert abs(clone_vendi["qvs_2"] - 1.0) < 1e-12
    assert all(v <= 1e-12 for v in clone_vendi["vas_2"])


def test_pure_ast_6ring_gate_hostile_and_pbt() -> None:
    inv = g84.verify_g84_pure_ast_gate_invariants()
    assert inv["co_names"] == ()
    assert inv["ast_calls"] == 0
    assert inv["ast_attrs"] == 0
    assert inv["ast_loops"] == 0
    assert inv["ast_is_ops"] == 852
    assert inv["valid_min_bps"] == 6400
    assert inv["lock80_bps"] == 32560
    assert inv["live_witness_bps"] == 66304
    assert inv["valid_max_bps"] == 68320
    assert inv["sub60_veto_bps"] == -28500
    assert inv["type_spoof_bps"] == -34000

    class HostileInt(int):
        def __eq__(self, other: object) -> bool:  # pragma: no cover
            raise RuntimeError("hostile __eq__ invoked")

        def __index__(self) -> int:  # pragma: no cover
            raise RuntimeError("hostile __index__ invoked")

    gate = g84.certify_briar_g84_cloudrun_pure_ast_gate_bps
    for bad in [True, False, 80.0, float("nan"), None, "80", HostileInt(80), -1, 101, 257]:
        for pos in range(6):
            args = [80] * 6
            args[pos] = bad  # type: ignore[call-overload]
            assert gate(*args) == -34000

    rng = random.Random(20261129)
    for _ in range(1500):
        pts = [rng.randint(60, 98) for _ in range(6)]
        base = gate(*pts)
        assert 6400 <= base <= 68320
        p0 = pts[:]
        p0[0] += 1
        p1 = pts[:]
        p1[1] += 1
        p01 = pts[:]
        p01[0] += 1
        p01[1] += 1
        assert gate(*p0) - base >= 178
        assert gate(*p01) - gate(*p0) - gate(*p1) + base == 2


def test_cloudrun_http_router_and_sarif_v210_hygiene() -> None:
    st_h, hdr_h, body_h = g84.handle_briar_g84_cloudrun_http(
        "GET", "/v2/audit/briar-rts/health", {}, b""
    )
    assert st_h == 200
    assert "default-src 'none'" in hdr_h["Content-Security-Policy"]
    assert body_h.count(36) == 0

    st_r, _, body_r = g84.handle_briar_g84_cloudrun_http(
        "GET", "/v2/audit/briar-rts/rules", {}, b""
    )
    assert st_r == 200
    assert json.loads(body_r.decode("utf-8"))["rule_count"] == 6

    st_ok, _, body_ok = g84.handle_briar_g84_cloudrun_http(
        "POST",
        "/v2/audit/briar-rts",
        {"Content-Type": "application/json"},
        b'{"preset":"diverse_depictive_6branch"}',
    )
    assert st_ok == 200
    doc_ok = json.loads(body_ok.decode("utf-8"))
    assert doc_ok["verdict"] == "ACCEPT"
    assert doc_ok["vendi"]["qvs_2"] == 6.0
    assert doc_ok["vendi"]["excluded_zero_count"] == 1

    st_sr, hdr_sr, body_sr = g84.handle_briar_g84_cloudrun_http(
        "POST",
        "/v2/audit/briar-rts/sarif?format=sarif",
        {"Content-Type": "application/json"},
        b'{"preset":"rashomon_propositional_trap","fail_on_findings":true}',
    )
    assert st_sr == 422
    assert "application/sarif+json" in hdr_sr["Content-Type"]
    sarif_doc = json.loads(body_sr.decode("utf-8"))
    assert sarif_doc["version"] == "2.1.0"
    rule_ids = [r["ruleId"] for r in sarif_doc["runs"][0]["results"]]
    assert "PG-BRIAR-005" in rule_ids

    st_dup, _, body_dup = g84.handle_briar_g84_cloudrun_http(
        "POST",
        "/v2/audit/briar-rts",
        {"Content-Type": "application/json"},
        b'{"preset":"unary_rumination_trap","preset":"diverse_depictive_6branch"}',
    )
    assert st_dup == 422
    assert body_dup.count(36) == 0

    mod_bytes = Path(g84.__file__).read_bytes()
    assert mod_bytes.count(36) == 0
