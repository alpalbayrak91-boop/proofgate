# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""End-to-end Cloud Run HTTP + Fail-Closed 422 + Action Runner tests for IS-AFSPORK-E311B3."""
from __future__ import annotations

import json
import math
import pathlib
import threading
from typing import Any, Dict, Optional, Tuple
import urllib.error
import urllib.request

import pytest

from proofgate import action_runner
from proofgate import cli
from proofgate.live_v2_tvg_server import create_v2_tvg_http_server, handle_v2_tvg_cloudrun_http
from proofgate.tvg_v33_wl_eqnorm_qvs_gate import (
    assert_kural3_zero_chr36,
    audit_heat_vendi_v33_standalone,
    audit_tvg_v33_bundle,
    konu4_tvg_v33_cloudrun_sync_gate_bps,
    sanitize_tvg_v33_sarif_uri,
    verify_psd_similarity_matrix_or_422,
    verify_zero_dunder_cloudrun_sync_gate_v331,
)


def _http_call(
    base_url: str,
    path: str,
    payload: Optional[Dict[str, Any]] = None,
    raw_body: Optional[bytes] = None,
    content_type: str = "application/json",
    method: Optional[str] = None,
) -> Tuple[int, Dict[str, str], Dict[str, Any]]:
    url = f"{base_url}{path}"
    if raw_body is not None:
        use_method = method or "POST"
        req = urllib.request.Request(url, data=raw_body, headers={"Content-Type": content_type}, method=use_method)
    elif payload is not None:
        use_method = method or "POST"
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": content_type},
            method=use_method,
        )
    else:
        use_method = method or "GET"
        req = urllib.request.Request(url, method=use_method)
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            raw = resp.read()
            assert raw.count(36) == 0
            hdrs = {k.lower(): v for k, v in resp.headers.items()}
            return resp.status, hdrs, json.loads(raw.decode("utf-8"))
    except urllib.error.HTTPError as err:
        raw = err.read()
        assert raw.count(36) == 0
        hdrs = {k.lower(): v for k, v in err.headers.items()}
        return err.code, hdrs, json.loads(raw.decode("utf-8"))


@pytest.fixture(scope="module")
def live_v2_base_url() -> Any:
    srv = create_v2_tvg_http_server(host="127.0.0.1", port=0)
    port = srv.server_address[1]
    thread = threading.Thread(target=srv.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{port}"
    finally:
        srv.shutdown()
        srv.server_close()
        thread.join(timeout=5)


def test_v2_health_endpoints_and_strict_csp_headers(live_v2_base_url: str) -> None:
    for hp in ("/health", "/healthz", "/v2/tvg-audit/health", "/v2/heat-vendi-audit/health"):
        st, hdrs, body = _http_call(live_v2_base_url, hp)
        assert st == 200
        assert body["status"] == "ok"
        assert body["tvg_version"] == "3.3.1"
        assert body["kural3_chr36_bytes"] == 0
        assert "default-src 'none'" in hdrs["content-security-policy"]
        assert hdrs["x-content-type-options"] == "nosniff"


def test_v2_tvg_audit_200_corpus_and_trt_775e62b6_manifest(live_v2_base_url: str) -> None:
    st, _, body = _http_call(live_v2_base_url, "/v2/tvg-audit", {})
    assert st == 200
    assert body["verdict"] == "ACCEPT"
    assert body["pool_size"] == 18
    assert body["vs_1"] >= 5.0
    assert len(body["sybil_flagged"]) == 6
    manifest = body["trt_775e62b6_eqnorm_registry_manifest"]
    assert manifest["discussion_ref"] == "TRT-775E62B6"
    assert manifest["total_candidates"] == 18
    assert manifest["unique_tier1_raw_unparse_count"] == 18
    assert manifest["unique_tier2_eqnorm_count"] == 12
    assert len(manifest["eqnorm_pool_merkle_sha256"]) == 64


def test_v2_tvg_audit_422_on_non_psd_skew_nan_bool_and_non_unit_diag(live_v2_base_url: str) -> None:
    hollow = [[1.0, 0.9, 0.9], [0.9, 1.0, 0.0], [0.9, 0.0, 1.0]]
    st_h, _, b_h = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        {"similarity_matrix": hollow, "names": ["a", "b", "c"], "demands": [0.9, 0.9, 0.9]},
    )
    assert st_h == 422 and b_h["primary_code"] == "REJECT_NON_PSD_422"
    assert b_h["psd_audit"]["reason"] == "NEGATIVE_EIGENVALUE"

    skew = [[1.0, 0.6], [-0.6, 1.0]]
    st_sk, _, b_sk = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        {"similarity_matrix": skew, "names": ["a", "b"], "demands": [0.9, 0.9]},
    )
    assert st_sk == 422 and b_sk["psd_audit"]["reason"] == "ASYMMETRIC_OR_SKEW_MATRIX"

    skew_oob = verify_psd_similarity_matrix_or_422([[1.0, 2.5], [-2.5, 1.0]])
    assert skew_oob["http_status"] == 422 and skew_oob["psd_valid"] is False

    nan_direct = verify_psd_similarity_matrix_or_422([[math.nan, 0.0], [0.0, 1.0]])
    assert nan_direct["http_status"] == 422 and nan_direct["reason"] == "NON_FINITE_NAN_OR_INF_CELL"

    st_bl, _, b_bl = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        {"similarity_matrix": [[True, False], [False, True]], "names": ["a", "b"], "demands": [0.9, 0.9]},
    )
    assert st_bl == 422 and b_bl["psd_audit"]["reason"] == "NON_NUMERIC_OR_BOOL_CELL"

    st_dg, _, b_dg = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        {"similarity_matrix": [[0.5, 0.0], [0.0, 1.0]], "names": ["a", "b"], "demands": [0.9, 0.9]},
    )
    assert st_dg == 422 and b_dg["psd_audit"]["reason"] == "NON_UNIT_DIAGONAL"


def test_v2_tvg_audit_422_on_syntax_error_and_sarif_traversal_uri(live_v2_base_url: str) -> None:
    st_syn, _, b_syn = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        {"candidates": [{"name": "broken_fn", "source": "def broken(:"}]},
    )
    assert st_syn == 422
    assert b_syn["primary_code"] == "REJECT_INVALID_AST_SYNTAX"

    for bad_uri in ("../../etc/passwd", "/etc/shadow", "https://example.com/a.py", "-flag.py"):
        clean_u, err_u = sanitize_tvg_v33_sarif_uri(bad_uri)
        assert clean_u is None and err_u is not None
        st_u, _, b_u = _http_call(live_v2_base_url, "/v2/tvg-audit", {"artifact_uri": bad_uri})
        assert st_u == 422 and b_u["primary_code"] == "REJECT_INVALID_SARIF_URI"


def test_v2_tvg_audit_sarif_content_type_200_and_422(live_v2_base_url: str) -> None:
    st_ok, hdr_ok, s_ok = _http_call(live_v2_base_url, "/v2/tvg-audit/sarif", {})
    assert st_ok == 200
    assert "application/sarif+json" in hdr_ok["content-type"]
    assert s_ok["version"] == "2.1.0"

    st_422, hdr_422, s_422 = _http_call(live_v2_base_url, "/v2/tvg-audit?format=sarif", {"non_psd_demo": True})
    assert st_422 == 422
    assert "application/sarif+json" in hdr_422["content-type"]
    assert s_422["runs"][0]["results"][0]["ruleId"] == "PG-TVG33-NON-PSD-422"


def test_v2_heat_vendi_audit_200_and_422_guards(live_v2_base_url: str) -> None:
    st_ok, _, b_ok = _http_call(live_v2_base_url, "/v2/heat-vendi-audit", {"pbt_trials": 200})
    assert st_ok == 200
    assert b_ok["verdict"] == "ACCEPT"
    assert b_ok["live_gate_score_bps"] == 36260
    assert b_ok["cloudrun_sync_gate_score_bps"] == 36692

    st_sp, _, b_sp = _http_call(
        live_v2_base_url,
        "/v2/heat-vendi-audit",
        {"spectrum": [0.0, 0.4, 1.1, 1.8], "t": 0.75},
    )
    assert st_sp == 200 and b_sp["primary_code"] == "HEAT_VENDI_SPECTRUM_OK"

    st_neg, _, b_neg = _http_call(
        live_v2_base_url,
        "/v2/heat-vendi-audit",
        {"spectrum": [-0.5, 0.0, 1.0], "t": 1.0},
    )
    assert st_neg == 422 and b_neg["primary_code"] == "REJECT_INVALID_HEAT_SPECTRUM_422"

    st_t0, _, b_t0 = _http_call(
        live_v2_base_url,
        "/v2/heat-vendi-audit",
        {"spectrum": [0.0, 1.0, 2.0], "t": -1.0},
    )
    assert st_t0 == 422 and b_t0["primary_code"] == "REJECT_INVALID_HEAT_SPECTRUM_422"


def test_http_protocol_framing_400_404_405_413_415(live_v2_base_url: str) -> None:
    st_405, _, _ = _http_call(live_v2_base_url, "/v2/tvg-audit", method="GET")
    assert st_405 == 405

    st_415, _, _ = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        raw_body=b"{}",
        content_type="text/plain",
    )
    assert st_415 == 415

    st_nan, _, b_nan = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        raw_body=b'{"min_vendi_vs1": NaN}',
    )
    assert st_nan == 400 and b_nan["primary_code"] == "BAD_JSON_OR_UTF8_400"

    st_dup, _, b_dup = _http_call(
        live_v2_base_url,
        "/v2/tvg-audit",
        raw_body=b'{"select_top_k": 4, "select_top_k": 5}',
    )
    assert st_dup == 400 and b_dup["primary_code"] == "BAD_JSON_OR_UTF8_400"

    st_413, _, _ = handle_v2_tvg_cloudrun_http(
        "POST",
        "/v2/tvg-audit",
        {"Content-Type": "application/json"},
        b"a" * 262_145,
    )
    assert st_413 == 413

    st_404, _, _ = _http_call(live_v2_base_url, "/v2/unknown-route")
    assert st_404 == 404


def test_cloudrun_sync_5ring_supermodular_gate_and_action_runner(monkeypatch: pytest.MonkeyPatch) -> None:
    rep = verify_zero_dunder_cloudrun_sync_gate_v331(pbt_trials=400)
    assert rep["co_names_empty"] is True
    assert rep["min_accept_bps"] == 5600
    assert rep["lock80_bps"] == 18920
    assert rep["canonical_witness_bps"] == 36692
    assert rep["separation_gap_bps"] == 31600
    assert konu4_tvg_v33_cloudrun_sync_gate_bps(True, 1, 80, 80, 80) == -30000

    monkeypatch.setenv("INPUT_MODE", "tvg-audit")
    monkeypatch.setenv("INPUT_TARGET", "--self-test")
    monkeypatch.setenv("INPUT_FORMAT", "json")
    assert action_runner.run_from_env() == 0

    monkeypatch.setenv("INPUT_MODE", "heat-vendi-audit")
    assert action_runner.run_from_env() == 0


def test_formal_lean_file_passes_strict_proofgate_check_lean() -> None:
    repo_root = pathlib.Path(__file__).resolve().parents[1]
    lean_path = repo_root / "formal" / "ProofGateLiveV2TvgV33CloudRunSoundness.lean"
    raw = lean_path.read_text(encoding="utf-8")
    assert_kural3_zero_chr36(raw)
    assert cli.main(["check-lean", "--strict", str(lean_path)]) == 0
