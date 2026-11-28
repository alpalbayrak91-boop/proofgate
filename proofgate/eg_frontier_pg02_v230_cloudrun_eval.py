"""ProofGate v2.3.1 Cloud Run Live Endpoint & Unified 350-Theorem PG-02 Evaluator."""
from __future__ import annotations

import json
from typing import Any, Dict, List, Mapping, Tuple
from urllib.parse import parse_qs, urlparse

try:
    from .eg_frontier_pg02_v230_ops import (
        CLOSED_DEADEND_V231,
        COST_USD,
        HARD200_CLEAN_20_SLICES,
        MAX_HTTP_BODY_BYTES_V230,
        MODULE_VERSION,
        PureAffineLoopBoundSpliceCanonicalizerV231,
        STANDARD_LEAN4_AXIOMS,
        STRICT_HTTP_HEADERS_V230,
        SubtractionLoopBoundCanonicalizer,
        TropicalDiffEdge,
        anonymize_lean_declaration_name,
        assert_kural3_zero_chr36,
        audit_git_typed_digests_trt0978bece,
        audit_pg02_hygiene_standalone,
        canonical_json_bytes_v230,
        canonicalize_subtraction_loop_bounds,
        check_abductive_non_vacuity_odessy,
        compute_git_blob_sha1,
        compute_rfc6962_merkle_root_hex,
        compute_vas_q_spectral_perturbation_stdlib,
        evaluate_konu4_creativedc_iai_pg02_portfolio,
        konu4_eg_frontier_u1u6_pg02_singleton_gate_bps,
        normalize_eg_sarif_uri,
        strict_json_loads_eg,
    )
    from .eg_frontier_pg02_v230_classifier import classify_pg02_pair_identifier_blind
    from .eg_frontier_pg02_v230_corpus350 import (
        VerdictCacheOdessy,
        _GLOBAL_VERDICT_CACHE,
        _default_benchmark_paths,
        _embed_theorem_for_vas,
        evaluate_unified_pg02_350_corpus,
        export_pg02_v230_sarif,
        load_and_reconcile_unified_350_corpus,
        verify_pg02_filo_v23_manifest,
    )
except ImportError:
    from eg_frontier_pg02_v230_ops import (  # type: ignore[no-redef]
        CLOSED_DEADEND_V231,
        COST_USD,
        HARD200_CLEAN_20_SLICES,
        MAX_HTTP_BODY_BYTES_V230,
        MODULE_VERSION,
        PureAffineLoopBoundSpliceCanonicalizerV231,
        STANDARD_LEAN4_AXIOMS,
        STRICT_HTTP_HEADERS_V230,
        SubtractionLoopBoundCanonicalizer,
        TropicalDiffEdge,
        anonymize_lean_declaration_name,
        assert_kural3_zero_chr36,
        audit_git_typed_digests_trt0978bece,
        audit_pg02_hygiene_standalone,
        canonical_json_bytes_v230,
        canonicalize_subtraction_loop_bounds,
        check_abductive_non_vacuity_odessy,
        compute_git_blob_sha1,
        compute_rfc6962_merkle_root_hex,
        compute_vas_q_spectral_perturbation_stdlib,
        evaluate_konu4_creativedc_iai_pg02_portfolio,
        konu4_eg_frontier_u1u6_pg02_singleton_gate_bps,
        normalize_eg_sarif_uri,
        strict_json_loads_eg,
    )
    from eg_frontier_pg02_v230_classifier import classify_pg02_pair_identifier_blind  # type: ignore[no-redef]
    from eg_frontier_pg02_v230_corpus350 import (  # type: ignore[no-redef]
        VerdictCacheOdessy,
        _GLOBAL_VERDICT_CACHE,
        _default_benchmark_paths,
        _embed_theorem_for_vas,
        evaluate_unified_pg02_350_corpus,
        export_pg02_v230_sarif,
        load_and_reconcile_unified_350_corpus,
        verify_pg02_filo_v23_manifest,
    )


def audit_single_or_pool_pg02_request(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    if "submission_text" in req_obj:
        git_rep = audit_git_typed_digests_trt0978bece(
            str(req_obj.get("submission_text") or ""),
            known_local_commits=tuple(str(x) for x in (req_obj.get("known_local_commits") or ())),
        )
        return {
            "schema": "proofgate.eg_frontier_pg02.git_digest.v2_3_1",
            "verdict": git_rep["verdict"],
            "primary_code": git_rep["primary_code"],
            "cost_usd": COST_USD,
            "kural3_zero_chr36": True,
            "git_digest_audit": git_rep,
            "gate_score_bps": 51000 if git_rep["verdict"] == "ACCEPT" else -26000,
            "violations": [] if git_rep["verdict"] == "ACCEPT" else [git_rep["primary_code"]],
        }
    if isinstance(req_obj.get("items"), list) and req_obj["items"]:
        items = req_obj["items"]
        min_vs2 = float(req_obj.get("min_vs2", 3.0))
        verdicts: List[Dict[str, Any]] = []
        vecs: List[List[float]] = []
        quals: List[float] = []
        violations: List[str] = []
        merkle_leaves: List[bytes] = []
        for idx, it in enumerate(items, start=1):
            if not isinstance(it, Mapping):
                violations.append("PG02_INVALID_ITEM_OBJECT")
                continue
            inf_s = str(it.get("informal_statement") or "")
            lean_s = str(it.get("lean_statement") or "")
            ax_s = tuple(str(a) for a in (it.get("printed_axioms") or ()))
            c_res = _GLOBAL_VERDICT_CACHE.evaluate_cached(inf_s, lean_s, printed_axioms=ax_s)
            cid = str(it.get("example_id") or f"item_{idx}")
            verdicts.append({"example_id": cid, **c_res})
            vecs.append(_embed_theorem_for_vas(it))
            quals.append(1.0 if c_res["verdict"] == "ACCEPT" else 0.25)
            if c_res["verdict"] != "ACCEPT":
                violations.extend(c_res["reasons"])
            merkle_leaves.append(
                canonical_json_bytes_v230(
                    {"example_id": cid, "verdict": c_res["verdict"], "sha": c_res["anonymized_sha256"]}
                )
            )
        vas_rep = (
            compute_vas_q_spectral_perturbation_stdlib(vecs, qualities=quals)
            if vecs
            else {"vs_2": 0.0, "vs_q": 0.0, "qvs": 0.0}
        )
        if len(vecs) >= 4 and float(vas_rep.get("vs_2", 0.0)) < min_vs2:
            violations.append("REJECT_PG02_PORTFOLIO_VS2_BELOW_FLOOR")
        uniq_v = sorted(set(violations))
        ok = len(uniq_v) == 0
        s_ring = 100 if ok else 55
        gate_bps = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(s_ring, s_ring, s_ring, s_ring, s_ring)
        return {
            "schema": "proofgate.eg_frontier_pg02.pool.v2_3_1",
            "verdict": "ACCEPT" if ok else "REJECT",
            "primary_code": "PG02_POOL_ACCEPT" if ok else uniq_v[0],
            "cost_usd": COST_USD,
            "kural3_zero_chr36": True,
            "item_count": len(verdicts),
            "vendi_and_vas_q": vas_rep,
            "gate_score_bps": gate_bps,
            "rfc6962_merkle_root_sha256": compute_rfc6962_merkle_root_hex(merkle_leaves),
            "items": verdicts,
            "violations": uniq_v,
        }
    inf_s = str(req_obj.get("informal_statement") or "")
    lean_s = str(req_obj.get("lean_statement") or req_obj.get("lean_source") or "")
    if not lean_s.strip():
        raise ValueError("Expected 'lean_statement', 'lean_source', 'items', or 'submission_text'")
    ax_s = tuple(str(a) for a in (req_obj.get("printed_axioms") or ()))
    c_res = _GLOBAL_VERDICT_CACHE.evaluate_cached(inf_s, lean_s, printed_axioms=ax_s)
    py_loop_src = str(req_obj.get("python_loop_source") or "")
    loop_rep = canonicalize_subtraction_loop_bounds(py_loop_src) if py_loop_src.strip() else None
    ok = c_res["verdict"] == "ACCEPT"
    gate_bps = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(100, 100, 100, 100, 100) if ok else -26000
    leaf = canonical_json_bytes_v230({"verdict": c_res["verdict"], "sha": c_res["anonymized_sha256"]})
    out: Dict[str, Any] = {
        "schema": "proofgate.eg_frontier_pg02.single.v2_3_1",
        "verdict": c_res["verdict"],
        "predicted_label": c_res["predicted_label"],
        "primary_code": "PG02_FAITHFUL_ACCEPT" if ok else c_res["reasons"][0],
        "cost_usd": COST_USD,
        "kural3_zero_chr36": True,
        "hygiene_ok": c_res["hygiene_ok"],
        "cache_hit": c_res["cache_hit"],
        "anonymized_sha256": c_res["anonymized_sha256"],
        "gate_score_bps": gate_bps,
        "rfc6962_merkle_root_sha256": compute_rfc6962_merkle_root_hex([leaf]),
        "violations": c_res["reasons"],
    }
    if loop_rep is not None:
        out["op123_loop_canonicalization"] = loop_rep
    return out


def handle_eg_frontier_pg02_v230_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_V230, "Content-Type": "application/json; charset=utf-8"}
    if path == "/v2/eg-frontier-pg02/health":
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes_v230({"error": "METHOD_NOT_ALLOWED"})
        mf_check = verify_pg02_filo_v23_manifest()
        return 200, jhdr, canonical_json_bytes_v230(
            {
                "status": "ok",
                "gate": "check-eg-frontier-pg02",
                "version": MODULE_VERSION,
                "closed_deadend": CLOSED_DEADEND_V231,
                "manifest_verified": mf_check["ok"],
                "routes": [
                    "/v2/eg-frontier-pg02",
                    "/v2/eg-frontier-pg02/sarif",
                    "/v2/eg-frontier-pg02/health",
                    "/v2/eg-frontier-pg02/batch350",
                ],
                "cost_usd": COST_USD,
                "kural3_zero_chr36": True,
            }
        )
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes_v230({"error": "METHOD_NOT_ALLOWED"})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes_v230({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V230:
        return 413, jhdr, canonical_json_bytes_v230({"error": "CONTENT_TOO_LARGE"})
    raw_txt = body_bytes.decode("utf-8", errors="strict") if body_bytes else "{}"
    try:
        req_obj = strict_json_loads_eg(raw_txt) if raw_txt.strip() else {}
    except (UnicodeDecodeError, ValueError) as exc:
        return 400, jhdr, canonical_json_bytes_v230({"verdict": "REJECT", "error": f"BAD_JSON_OR_KURAL3:{exc}"})
    if not isinstance(req_obj, Mapping):
        return 400, jhdr, canonical_json_bytes_v230({"error": "EXPECTED_JSON_OBJECT"})
    artifact_uri = str(req_obj.get("artifact_uri") or "pg02_v231_submission.lean")
    safe_uri = normalize_eg_sarif_uri(artifact_uri)
    if safe_uri.startswith("quarantined_"):
        return 422, jhdr, canonical_json_bytes_v230({"verdict": "REJECT", "error": safe_uri})
    try:
        if path == "/v2/eg-frontier-pg02/batch350":
            custom_items = req_obj.get("records") if isinstance(req_obj.get("records"), list) else None
            strict_mf = bool(req_obj.get("strict_manifest_verify", custom_items is None))
            rep = evaluate_unified_pg02_350_corpus(
                records_override=custom_items,
                strict_manifest_verify=strict_mf and (custom_items is None),
            )
        else:
            rep = audit_single_or_pool_pg02_request(req_obj)
    except (ValueError, FileNotFoundError) as exc:
        return 400, jhdr, canonical_json_bytes_v230({"verdict": "REJECT", "error": str(exc)})
    status_code = 200 if rep.get("verdict") == "ACCEPT" else 422
    fmt = query.get("format", [None])[0] or req_obj.get("format") or ("sarif" if path.endswith("/sarif") else "json")
    if str(fmt).strip().lower() == "sarif":
        sarif_doc = export_pg02_v230_sarif(rep, artifact_uri=safe_uri)
        return (
            status_code,
            {**STRICT_HTTP_HEADERS_V230, "Content-Type": "application/sarif+json; charset=utf-8"},
            canonical_json_bytes_v230(sarif_doc),
        )
    return status_code, jhdr, canonical_json_bytes_v230(rep)


def build_eg_frontier_pg02_v230_fastapi_router() -> Any:
    from fastapi import APIRouter, Request, Response  # type: ignore[import-not-found]

    router = APIRouter(prefix="/v2/eg-frontier-pg02", tags=["ProofGate-v2.3.1-PG02"])

    @router.get("/health")
    async def _health() -> Response:
        st, hdrs, body = handle_eg_frontier_pg02_v230_http("GET", "/v2/eg-frontier-pg02/health", {}, b"")
        return Response(content=body, status_code=st, headers=hdrs)

    @router.post("")
    async def _eval_root(request: Request) -> Response:
        raw = await request.body()
        st, hdrs, body = handle_eg_frontier_pg02_v230_http("POST", str(request.url), dict(request.headers), raw)
        return Response(content=body, status_code=st, headers=hdrs)

    @router.post("/sarif")
    async def _eval_sarif(request: Request) -> Response:
        raw = await request.body()
        st, hdrs, body = handle_eg_frontier_pg02_v230_http("POST", "/v2/eg-frontier-pg02/sarif", dict(request.headers), raw)
        return Response(content=body, status_code=st, headers=hdrs)

    @router.post("/batch350")
    async def _eval_batch350(request: Request) -> Response:
        raw = await request.body()
        st, hdrs, body = handle_eg_frontier_pg02_v230_http(
            "POST", "/v2/eg-frontier-pg02/batch350", dict(request.headers), raw
        )
        return Response(content=body, status_code=st, headers=hdrs)

    return router
