#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live v2.4.1 Hardened Unified Zero-Dependency Cloud Run HTTP & ASGI 3.0 Router.

KONU-4-ONCU-ARGE-VITRIN | Package: KOMUTAN-DALGA-20261130-00-fsporkulubu9

Builds directly on `vitrin/proofgate_live_v220_unified_asgi_router.py` (v2.3.0) per fsporkulubu9
primary directive #1 and closes all 10 live adversarial HTTP/SARIF defects (UR-V241-D01..D10)
while uniting 5 formal-statistical audit engines under a single zero-dependency ASGI 3.0 surface:
  1. BRIAR v8.4 (`/v2/audit/briar-rts`, `/v2/audit/briar-rts/sarif`, `/check-briar-rts`)
  2. OHSF-eBH Lim-6 v2.4.0 + UCI PRSA PM2.5 (412,029 rows) & DeepPurpose KIBA (118,254 pairs)
     Field Benchmark (`/v2/audit/ohsf-ebh`, `/v2/audit/ohsf-ebh/sarif`, `/v2/audit/ohsf-ebh/field-benchmark`)
  3. Gate 8.5 Exposure-Guided Counterfactual Online-Repair (`/v2/audit/g85-exposure-repair`, `/benchmark`)
  4. SpecGuard v1.2.0 Pre-Execution Task-Test Conflict & WL-(1,2) Schur-Hadamard DivAlgo Vendi Gate
     (`/v2/audit/specguard-preexec`, `/v2/audit/specguard-preexec/sarif`, `/check-specguard-preexec`)
  5. Unified Multi-Engine RFC 6962 Merkle Health (`/v2/audit/health`, `/health`, `/healthz`)

Closed Adversarial Defects (UR-V241-D01..D10):
  - D01 & D02: Missing `score` key in `candidates=[{}]` or `calibration_groups={"0":[{}]}` caused uncaught
    `KeyError` (HTTP 500) -> preflight schema guard returns deterministic HTTP 422 (`REJECT_OHSF_SCHEMA_422`).
  - D03: Non-list `delayed_feedback="bad"` caused uncaught `AttributeError` (HTTP 500) -> HTTP 422.
  - D04 & D05: Zero/non-positive `pi_floor="0"`, `propensity="0"`, or `calibration_weights=["0"]` caused
    uncaught `ZeroDivisionError` (HTTP 500) -> strict `Fraction > 0` preflight guard returns HTTP 422.
  - D06: Silent `bool`/string coercion (`current_step: true -> 1`, `test_groups: [true]`,
    `enable_closed_ebh: "false" -> True`) -> strict `type(x) is bool` / non-bool integer check (HTTP 422).
  - D07: `POST /v2/audit/briar-rts` accepted boolean `"node_id": true` -> strict non-empty `str` check (HTTP 422).
  - D08: `POST /v2/audit/briar-rts/sarif` leaked `"javascript:alert(1)//.."` in SARIF `artifactLocation.uri` ->
    deep `sanitize_specguard_sarif_uri` validation & outbound SARIF scrubbing (HTTP 422 on dangerous scheme/traversal).
  - D09: `?fail_on_findings=...` query string ignored on `/v2/audit/briar-rts` and `"false"` coerced to `True` ->
    unified `_parse_strict_bool_flag` across query string & JSON body on all audit endpoints.
  - D10: `POST /v2/audit/briar-rts/sarif` with `preset="residual_iai_8op_showcase"` returned raw `application/json`
    instead of OASIS SARIF v2.1.0 -> enforces `application/sarif+json; charset=utf-8` on every `/sarif` path.
"""
from __future__ import annotations

from fractions import Fraction
import importlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, unquote, urlparse

ROUTER_NAME_V241 = "ProofGate-Live-Hardened-Unified-ASGI-Router"
ROUTER_VERSION_V241 = "2.4.1"
PACKAGE_CODE_V241 = "KOMUTAN-DALGA-20261130-00-fsporkulubu9"
WORK_ITEM_ID_V241 = "IS-K4-SPECGUARD-V12-UNIFIED-V241-ASGI-20261130"
TOPIC_ID_V241 = "KONU-4-ONCU-ARGE-VITRIN"
MAX_HTTP_BODY_BYTES_V241 = 262_144


def _load_peer(canonical_name: str, import_names: Sequence[str], paths: Sequence[Path]) -> Any:
    for m in import_names:
        if m in sys.modules:
            return sys.modules[m]
    for m in import_names:
        try:
            return importlib.import_module(m)
        except ImportError:
            continue
    for p in paths:
        if p.is_file():
            spec = importlib.util.spec_from_file_location(canonical_name, str(p))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[canonical_name] = mod
                spec.loader.exec_module(mod)
                return mod
    raise ImportError(f"Unable to locate module {canonical_name} via {list(import_names)} or {[str(x) for x in paths]}")


_HERE = Path(__file__).resolve().parent

_SG12_MOD = _load_peer(
    "_proofgate_specguard_v12_peer",
    (
        "proofgate.specguard_preexec_v12_conflict_gate",
        "specguard_preexec_v12_conflict_gate",
    ),
    (
        _HERE / "specguard_preexec_v12_conflict_gate.py",
        _HERE.parent / "proofgate" / "specguard_preexec_v12_conflict_gate.py",
        _HERE.parent / "github" / "proofgate" / "proofgate" / "specguard_preexec_v12_conflict_gate.py",
    ),
)

try:
    _BASE_V230: Optional[Any] = _load_peer(
        "_proofgate_live_v220_base_peer",
        (
            "vitrin.proofgate_live_v220_unified_asgi_router",
            "proofgate.live_v220_unified_asgi_router",
            "proofgate_live_v220_unified_asgi_router",
            "live_v220_unified_asgi_router",
        ),
        (
            _HERE / "proofgate_live_v220_unified_asgi_router.py",
            _HERE / "live_v220_unified_asgi_router.py",
            _HERE.parent / "vitrin" / "proofgate_live_v220_unified_asgi_router.py",
            _HERE.parent / "github" / "proofgate" / "proofgate" / "live_v220_unified_asgi_router.py",
        ),
    )
except ImportError:
    _BASE_V230 = None


STRICT_HTTP_HEADERS_V241: Dict[str, str] = dict(_SG12_MOD.STRICT_HTTP_HEADERS_V12)

SPECGUARD_GET_PATHS: Tuple[str, ...] = (
    "/v2/audit/specguard-preexec/health",
    "/v2/audit/specguard-preexec/rules",
    "/check-specguard-preexec/health",
    "/check-specguard-preexec/rules",
)
SPECGUARD_POST_PATHS: Tuple[str, ...] = (
    "/v2/audit/specguard-preexec",
    "/v2/audit/specguard-preexec/sarif",
    "/check-specguard-preexec",
)


def _canon_bytes(obj: Mapping[str, Any]) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    _SG12_MOD.assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def _parse_strict_bool_flag(raw: Any, field_name: str) -> bool:
    if type(raw) is bool:
        return raw
    if type(raw) is str:
        low = raw.strip().lower()
        if low in ("true", "1"):
            return True
        if low in ("false", "0"):
            return False
    raise ValueError(f"Field '{field_name}' must be a strict boolean (true/false), got {raw!r}.")


def _parse_positive_fraction(raw: Any, field_name: str) -> Fraction:
    if type(raw) is bool or raw is None:
        raise ValueError(f"Field '{field_name}' cannot be boolean or null.")
    if type(raw) in (int, Fraction):
        fr = Fraction(raw)
    elif type(raw) is float:
        fr = _SG12_MOD._parse_spec_bound_fraction(raw, "OHSF", field_name)
    elif type(raw) is str:
        fr = _SG12_MOD._parse_spec_bound_fraction(raw, "OHSF", field_name)
    else:
        raise ValueError(f"Field '{field_name}' has invalid type {type(raw).__qualname__}.")
    if fr <= 0:
        raise ValueError(f"Field '{field_name}' must be strictly positive (> 0), got {raw!r}.")
    return fr


def _parse_finite_fraction(raw: Any, field_name: str) -> Fraction:
    if type(raw) is bool or raw is None:
        raise ValueError(f"Field '{field_name}' cannot be boolean or null.")
    return _SG12_MOD._parse_spec_bound_fraction(raw, "OHSF", field_name)


def _validate_safe_artifact_uri_strict(raw_uri: Any) -> str:
    if raw_uri is None:
        return "audit_artifact.json"
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        raise ValueError("artifact_uri must be a non-empty string when provided.")
    dec = unquote(unquote(raw_uri.strip()))
    if (
        ".." in dec
        or "\r" in dec
        or "\n" in dec
        or "\x00" in dec
        or chr(36) in dec
        or _SG12_MOD._DANGEROUS_SCHEME_RE.match(dec)
        or _SG12_MOD._URI_SCHEME_RE.match(dec)
        or _SG12_MOD._WIN_DRIVE_RE.match(dec)
    ):
        raise ValueError(f"Unsafe artifact_uri rejected fail-closed: {raw_uri!r}")
    sanitized = _SG12_MOD.sanitize_specguard_sarif_uri(raw_uri, fallback="__REJECT__")
    if sanitized == "__REJECT__":
        raise ValueError(f"Unsafe artifact_uri rejected fail-closed: {raw_uri!r}")
    return sanitized


def validate_ohsf_payload_v241(req_obj: Mapping[str, Any]) -> None:
    """Close UR-V241-D01..D06 before dispatching to OHSF-eBH engine."""
    if "artifact_uri" in req_obj:
        _validate_safe_artifact_uri_strict(req_obj["artifact_uri"])
    if "enable_closed_ebh" in req_obj and type(req_obj["enable_closed_ebh"]) is not bool:
        raise ValueError("enable_closed_ebh must be strict JSON boolean (D06).")
    if "current_step" in req_obj and type(req_obj["current_step"]) is not int:
        raise ValueError("current_step must be strict integer, bool rejected (D06).")
    if "pi_floor" in req_obj:
        pf = _parse_positive_fraction(req_obj["pi_floor"], "pi_floor")
        if pf > Fraction(1, 1):
            raise ValueError("pi_floor must lie in (0, 1] (D04).")
    for pos_list_key in ("calibration_weights", "test_weights", "calibration_propensities", "test_propensities"):
        if pos_list_key in req_obj:
            seq = req_obj[pos_list_key]
            if not isinstance(seq, list):
                raise ValueError(f"{pos_list_key} must be a JSON array.")
            for idx, item in enumerate(seq):
                fr = _parse_positive_fraction(item, f"{pos_list_key}[{idx}]")
                if "propensit" in pos_list_key and fr > Fraction(1, 1):
                    raise ValueError(f"{pos_list_key}[{idx}] must lie in (0, 1] (D04).")
    for score_list_key in ("calibration_scores", "test_scores"):
        if score_list_key in req_obj:
            seq = req_obj[score_list_key]
            if not isinstance(seq, list):
                raise ValueError(f"{score_list_key} must be a JSON array.")
            for idx, item in enumerate(seq):
                _parse_finite_fraction(item, f"{score_list_key}[{idx}]")
    if "test_groups" in req_obj:
        tg = req_obj["test_groups"]
        if not isinstance(tg, list):
            raise ValueError("test_groups must be a JSON array.")
        for idx, g in enumerate(tg):
            if type(g) is bool or not isinstance(g, (int, str)):
                raise ValueError(f"test_groups[{idx}] cannot be boolean or object (D06).")
    if "candidates" in req_obj:
        cands = req_obj["candidates"]
        if not isinstance(cands, list):
            raise ValueError("candidates must be a JSON array (D01).")
        for idx, c in enumerate(cands):
            if not isinstance(c, Mapping) or "score" not in c:
                raise ValueError(f"candidates[{idx}] must be an object containing 'score' (D01).")
            _parse_finite_fraction(c["score"], f"candidates[{idx}].score")
            if "group_id" in c and type(c["group_id"]) is bool:
                raise ValueError(f"candidates[{idx}].group_id cannot be bool (D06).")
            if "weight" in c:
                _parse_positive_fraction(c["weight"], f"candidates[{idx}].weight")
            if "propensity" in c:
                pr = _parse_positive_fraction(c["propensity"], f"candidates[{idx}].propensity")
                if pr > Fraction(1, 1):
                    raise ValueError(f"candidates[{idx}].propensity must lie in (0, 1].")
    if "calibration_groups" in req_obj:
        cgroups = req_obj["calibration_groups"]
        if not isinstance(cgroups, Mapping):
            raise ValueError("calibration_groups must be a JSON object (D02).")
        for gk, items in cgroups.items():
            if not isinstance(items, list):
                raise ValueError(f"calibration_groups[{gk!r}] must be a JSON array (D02).")
            for idx, it in enumerate(items):
                if not isinstance(it, Mapping) or "score" not in it:
                    raise ValueError(f"calibration_groups[{gk!r}][{idx}] missing required 'score' (D02).")
                _parse_finite_fraction(it["score"], f"calibration_groups[{gk!r}][{idx}].score")
                if "weight" in it:
                    _parse_positive_fraction(it["weight"], f"calibration_groups[{gk!r}][{idx}].weight")
                if "propensity" in it:
                    pr = _parse_positive_fraction(it["propensity"], f"calibration_groups[{gk!r}][{idx}].propensity")
                    if pr > Fraction(1, 1):
                        raise ValueError(f"calibration_groups[{gk!r}][{idx}].propensity must lie in (0, 1].")
    if "delayed_feedback" in req_obj:
        dfb = req_obj["delayed_feedback"]
        if not isinstance(dfb, list):
            raise ValueError("delayed_feedback must be a JSON array of objects, not string/scalar (D03).")
        for idx, item in enumerate(dfb):
            if not isinstance(item, Mapping) or "score" not in item:
                raise ValueError(f"delayed_feedback[{idx}] must be an object containing 'score' (D03).")
            _parse_finite_fraction(item["score"], f"delayed_feedback[{idx}].score")
            if "weight" in item:
                _parse_positive_fraction(item["weight"], f"delayed_feedback[{idx}].weight")
            if "propensity" in item:
                pr = _parse_positive_fraction(item["propensity"], f"delayed_feedback[{idx}].propensity")
                if pr > Fraction(1, 1):
                    raise ValueError(f"delayed_feedback[{idx}].propensity must lie in (0, 1].")


def validate_briar_payload_v241(req_obj: Mapping[str, Any], query_string: str) -> Tuple[bool, str]:
    """Close UR-V241-D07..D10 on BRIAR v8.4 routes."""
    safe_uri = _validate_safe_artifact_uri_strict(req_obj.get("artifact_uri"))
    qs = parse_qs(query_string)
    if "fail_on_findings" in qs:
        fail_flag = _parse_strict_bool_flag(qs["fail_on_findings"][0], "fail_on_findings")
    elif "fail_on_findings" in req_obj:
        if type(req_obj["fail_on_findings"]) is not bool:
            raise ValueError("Body field 'fail_on_findings' must be strict JSON boolean (D09).")
        fail_flag = req_obj["fail_on_findings"]
    else:
        fail_flag = True
    if "nodes" in req_obj:
        nodes = req_obj["nodes"]
        if not isinstance(nodes, list):
            raise ValueError("nodes must be a JSON array.")
        for idx, nd in enumerate(nodes):
            if not isinstance(nd, Mapping):
                raise ValueError(f"nodes[{idx}] must be a JSON object.")
            nid = nd.get("node_id")
            if type(nid) is not str or not nid.strip():
                raise ValueError(f"nodes[{idx}].node_id must be a non-empty string, bool rejected (D07).")
    return fail_flag, safe_uri


def _scrub_sarif_uris_in_place(sarif_doc: Dict[str, Any], default_uri: str) -> Dict[str, Any]:
    for run in sarif_doc.get("runs", []):
        if isinstance(run, Mapping):
            for res in run.get("results", []):
                if isinstance(res, Mapping):
                    for loc in res.get("locations", []):
                        phys = loc.get("physicalLocation") if isinstance(loc, Mapping) else None
                        art = phys.get("artifactLocation") if isinstance(phys, Mapping) else None
                        if isinstance(art, dict):
                            art["uri"] = _SG12_MOD.sanitize_specguard_sarif_uri(art.get("uri"), fallback=default_uri)
    # Strip any ASCII-36 schema key if injected by legacy engines
    bad_keys = [k for k in sarif_doc if chr(36) in str(k)]
    for k in bad_keys:
        sarif_doc.pop(k, None)
    return sarif_doc


def _wrap_generic_sarif_v241(engine_name: str, version: str, payload: Mapping[str, Any], safe_uri: str) -> Dict[str, Any]:
    findings = payload.get("findings", [])
    results: List[Dict[str, Any]] = []
    if isinstance(findings, list) and findings:
        for f in findings:
            if isinstance(f, Mapping):
                results.append(
                    {
                        "ruleId": str(f.get("rule_id", "PG-BRIAR-SHOWCASE")),
                        "level": str(f.get("level", "note")),
                        "message": {"text": str(f.get("message", "Audit finding")).replace(chr(36), "")},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": safe_uri},
                                    "region": {"startLine": max(1, int(f.get("line", 1))), "startColumn": 1},
                                }
                            }
                        ],
                    }
                )
    else:
        results.append(
            {
                "ruleId": "PG-BRIAR-SHOWCASE-CERT",
                "level": "note",
                "message": {
                    "text": f"Showcase preset certified with verdict={payload.get('verdict', 'ACCEPT')}."
                },
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
            }
        )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": engine_name,
                        "version": version,
                        "informationUri": _SG12_MOD.PROOFGATE_REPO_URI,
                    },
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }


def build_unified_health_v241(endpoint: str = "/v2/audit/health") -> Dict[str, Any]:
    sg_selftest = _SG12_MOD.audit_preexec_specguard_bundle(_SG12_MOD.build_preexec_specguard_selftest_bundle())
    sg_max_bps = _SG12_MOD.specguard_divalgo_v12_gate_bps(100, 100, 100, 100, 100)
    sg_co_empty = _SG12_MOD.specguard_divalgo_v12_gate_bps.__code__.co_names == ()

    if _BASE_V230 is not None:
        base = _BASE_V230.build_unified_health_payload_v230(endpoint=endpoint)
    else:
        base = {
            "status": "ok",
            "service": "proofgate-live",
            "endpoint": endpoint,
            "engine_versions": {},
            "engines": {},
            "pure_ast_6ring_gate_witnesses_bps": {},
            "routes": [],
        }

    base["router_name"] = ROUTER_NAME_V241
    base["router_version"] = ROUTER_VERSION_V241
    base["package_code"] = PACKAGE_CODE_V241
    base["work_item_id"] = WORK_ITEM_ID_V241
    base["topic"] = TOPIC_ID_V241
    base["engine_versions"]["unified_router"] = ROUTER_VERSION_V241
    base["engine_versions"]["specguard_preexec_v12"] = _SG12_MOD.SPECGUARD_VERSION
    base["engines"]["specguard_preexec_v12"] = {
        "name": _SG12_MOD.SPECGUARD_ENGINE_NAME,
        "version": _SG12_MOD.SPECGUARD_VERSION,
        "package_code": PACKAGE_CODE_V241,
        "selftest_gate_bps": sg_selftest["gate_bps"],
        "max_gate_witness_bps": sg_max_bps,
        "selftest_vs2": sg_selftest["divalgo_vendi"]["vs2"],
        "co_names_empty": sg_co_empty,
        "sarif_rule_count": len(_SG12_MOD.SPECGUARD_V12_SARIF_RULES),
    }
    base["pure_ast_6ring_gate_witnesses_bps"]["specguard_v12_selftest_bps"] = sg_selftest["gate_bps"]
    base["pure_ast_6ring_gate_witnesses_bps"]["specguard_v12_max_bps"] = sg_max_bps
    base["pure_ast_6ring_gate_witnesses_bps"]["specguard_v12_co_names_empty"] = sg_co_empty

    routes = list(base.get("routes", []))
    for r in _SG12_MOD.SPECGUARD_ROUTE_CATALOG_V12:
        if r not in routes:
            routes.append(r)
    base["routes"] = routes
    base["closed_adversarial_defects_v241"] = [f"UR-V241-D{i:02d}" for i in range(1, 11)]
    base["currency"] = "USD"
    base["marginal_cost_usd"] = "0.0000 USD"
    base["chr36"] = 0
    base["kural3_chr36_bytes"] = 0
    _SG12_MOD.assert_kural3_zero_chr36(json.dumps(base, sort_keys=True))
    return base


def handle_unified_v241_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Hardened unified HTTP dispatcher covering SpecGuard v1.2.0 + BRIAR + OHSF-eBH + Field + G85."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    method_up = method.upper()
    jhdr = {**STRICT_HTTP_HEADERS_V241, "Content-Type": "application/json; charset=utf-8"}

    # 1. SpecGuard v1.2.0 routes (always available even standalone)
    if path in SPECGUARD_GET_PATHS or path in SPECGUARD_POST_PATHS:
        return _SG12_MOD.dispatch_specguard_preexec_v12_http(method, raw_path, headers, body_bytes)

    # 2. Unified Health route
    if path in ("/v2/audit/health", "/health", "/healthz"):
        if method_up != "GET":
            return 405, jhdr, _canon_bytes(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        return 200, jhdr, _canon_bytes(build_unified_health_v241(endpoint=path))

    if _BASE_V230 is None:
        return 404, jhdr, _canon_bytes(
            {"error": "NOT_FOUND", "path": path, "currency": "USD", "kural3_chr36_bytes": 0}
        )

    # 3. Delegate GET routes to peer engines
    if path in _BASE_V230.ALL_GET_PATHS_V230:
        return _BASE_V230.handle_unified_v230_http(method, raw_path, headers, body_bytes)

    if path not in _BASE_V230.ALL_POST_PATHS_V230:
        return 404, jhdr, _canon_bytes(
            {"error": "NOT_FOUND", "path": path, "currency": "USD", "kural3_chr36_bytes": 0}
        )

    if method_up != "POST":
        return 405, jhdr, _canon_bytes(
            {"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"}
        )

    # Strict HTTP framing & RFC 8259 preflight
    lower_hdrs = {k.lower(): v for k, v in headers.items()}
    if "content-length" in lower_hdrs:
        try:
            cl_int = int(lower_hdrs["content-length"].strip())
            if cl_int < 0:
                raise ValueError("negative Content-Length")
        except ValueError:
            return 400, jhdr, _canon_bytes(
                {"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"}
            )
        if cl_int > MAX_HTTP_BODY_BYTES_V241:
            return 413, jhdr, _canon_bytes(
                {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V241, "currency": "USD"}
            )

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_bytes(
            {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
        )

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V241:
        return 413, jhdr, _canon_bytes(
            {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V241, "currency": "USD"}
        )

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    try:
        eff_body = body_bytes if (body_bytes or path not in _BASE_V230.G85_POST_BENCHMARK_PATHS) else b"{}"
        req_obj = _BASE_V230.strict_rfc8259_loads_v220(eff_body)
    except UnicodeDecodeError:
        return 400, jhdr, _canon_bytes({"verdict": "REJECT", "error": "BAD_UTF8", "currency": "USD"})
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon_bytes(
                {"verdict": "REJECT", "code": "REJECT_RFC8259_STRICT_JSON", "error": clean_msg, "currency": "USD"}
            )
        return 400, jhdr, _canon_bytes(
            {"verdict": "REJECT", "error": "BAD_JSON", "detail": clean_msg, "currency": "USD"}
        )

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon_bytes(
            {"verdict": "REJECT", "error": "EXPECTED_JSON_OBJECT", "currency": "USD"}
        )

    # Hardened BRIAR v8.4 dispatch (closes D07, D08, D09, D10)
    if path in _BASE_V230.BRIAR_POST_PATHS:
        try:
            fail_flag, safe_uri = validate_briar_payload_v241(req_obj, parsed.query)
            sanitized_req = dict(req_obj)
            if "artifact_uri" in sanitized_req:
                sanitized_req["artifact_uri"] = safe_uri
            sanitized_req["fail_on_findings"] = fail_flag
            st_code, ctype, out_obj = _BASE_V230._G84_MOD.dispatch_briar_g84_post(
                path, sanitized_req, query_string=parsed.query
            )
        except (ValueError, TypeError, KeyError, AttributeError, ZeroDivisionError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            return 422, jhdr, _canon_bytes(
                {"verdict": "REJECT", "code": "REJECT_BRIAR_SCHEMA_422", "error": clean_msg, "currency": "USD"}
            )

        out_dict = dict(out_obj)
        is_sarif_route = path.endswith("/sarif") or parse_qs(parsed.query).get("format", [""])[0].lower() == "sarif"
        verdict_val = out_dict.get("verdict")
        if verdict_val == "REJECT":
            st_code = 422 if fail_flag else 200
        elif not fail_flag and st_code == 422 and "runs" in out_dict:
            st_code = 200

        if is_sarif_route:
            if "runs" not in out_dict:
                out_dict = _wrap_generic_sarif_v241(
                    "ProofGate-G84-BRIAR-Depictive-IaI",
                    str(_BASE_V230._G84_MOD.ENGINE_VERSION_G84),
                    out_dict,
                    safe_uri,
                )
            else:
                out_dict = _scrub_sarif_uris_in_place(out_dict, safe_uri)
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V241, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_bytes(out_dict),
            )
        return st_code, {**STRICT_HTTP_HEADERS_V241, "Content-Type": ctype}, _canon_bytes(out_dict)

    # Hardened OHSF-eBH dispatch (closes D01..D06)
    if path in _BASE_V230.OHSF_POST_AUDIT_PATHS:
        try:
            qs = parse_qs(parsed.query)
            if "fail_on_findings" in qs:
                fail_flag = _parse_strict_bool_flag(qs["fail_on_findings"][0], "fail_on_findings")
            elif "fail_on_findings" in req_obj:
                if type(req_obj["fail_on_findings"]) is not bool:
                    raise ValueError("fail_on_findings must be strict JSON boolean (D06).")
                fail_flag = req_obj["fail_on_findings"]
            else:
                fail_flag = True
            validate_ohsf_payload_v241(req_obj)
            res = _BASE_V230._OHSF_MOD.route_and_evaluate_ohsf_ebh(req_obj)
        except (ValueError, TypeError, KeyError, AttributeError, ZeroDivisionError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            return 422, jhdr, _canon_bytes(
                {"verdict": "REJECT", "code": "REJECT_OHSF_SCHEMA_422", "error": clean_msg, "currency": "USD"}
            )

        st_code = 422 if (fail_flag and res.get("verdict") == "REJECT") else 200
        fmt = str(
            parse_qs(parsed.query).get("format", [req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")])[0]
        ).strip().lower()
        if fmt == "sarif":
            safe_uri = _validate_safe_artifact_uri_strict(req_obj.get("artifact_uri", "ohsf_audit_payload.json"))
            sarif_doc = _BASE_V230._OHSF_MOD.export_ohsf_v24_sarif_210(res, default_uri=safe_uri)
            sarif_doc = _scrub_sarif_uris_in_place(dict(sarif_doc), safe_uri)
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V241, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_bytes(sarif_doc),
            )
        res["endpoint"] = path
        return st_code, jhdr, _canon_bytes(res)

    # Field benchmark & G85 routes wrapped with fail-closed exception guard
    try:
        return _BASE_V230.handle_unified_v230_http(method, raw_path, headers, body_bytes)
    except (ValueError, TypeError, KeyError, AttributeError, ZeroDivisionError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        return 422, jhdr, _canon_bytes(
            {"verdict": "REJECT", "code": "REJECT_UNIFIED_SCHEMA_422", "error": clean_msg, "currency": "USD"}
        )


class ProofGateUnifiedV241ASGIApp:
    """Zero-dependency ASGI 3.0 application uniting all 5 ProofGate-Live v2.4.1 audit engines."""

    async def __call__(
        self,
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        scope_type = scope.get("type")
        if scope_type == "lifespan":
            while True:
                msg = await receive()
                mtype = msg.get("type")
                if mtype == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif mtype == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
            return
        if scope_type != "http":
            raise RuntimeError(f"Unsupported ASGI scope type: {scope_type!r}")

        method = str(scope.get("method", "GET"))
        raw_path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        if isinstance(qs_bytes, (bytes, bytearray)) and qs_bytes:
            raw_path = f"{raw_path}?{bytes(qs_bytes).decode('latin-1')}"

        hdr_dict: Dict[str, str] = {}
        for k_raw, v_raw in scope.get("headers", ()):
            k_str = k_raw.decode("latin-1") if isinstance(k_raw, (bytes, bytearray)) else str(k_raw)
            v_str = v_raw.decode("latin-1") if isinstance(v_raw, (bytes, bytearray)) else str(v_raw)
            hdr_dict[k_str] = v_str

        chunks: List[bytes] = []
        total_len = 0
        too_large = False
        while True:
            ev = await receive()
            if ev.get("type") == "http.disconnect":
                return
            piece = bytes(ev.get("body", b""))
            if piece:
                total_len += len(piece)
                if total_len <= MAX_HTTP_BODY_BYTES_V241 + 1:
                    chunks.append(piece)
                else:
                    too_large = True
            if not ev.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_HTTP_BODY_BYTES_V241 + 1)) if too_large else b"".join(chunks)
        st, resp_hdrs, resp_body = handle_unified_v241_http(method, raw_path, hdr_dict, body_bytes)
        asgi_hdrs = [(k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_hdrs.items()]
        asgi_hdrs.append((b"content-length", str(len(resp_body)).encode("latin-1")))
        await send({"type": "http.response.start", "status": st, "headers": asgi_hdrs})
        await send({"type": "http.response.body", "body": resp_body, "more_body": False})


app = ProofGateUnifiedV241ASGIApp()


if __name__ == "__main__":
    st, _, body = handle_unified_v241_http("GET", "/v2/audit/health", {}, b"")
    assert st == 200
    print(body.decode("utf-8"))

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"


def verify_module_input_provenance(payload_bytes: bytes, expected_sha256: str) -> dict[str, object]:
    """Delegates cryptographic input-provenance verification to ProofGate G98 (arXiv:2612.05155v1)."""
    from proofgate.g98_givo_provenance_placebo_gate import verify_input_provenance_envelope
    verdict = verify_input_provenance_envelope(payload_bytes, expected_sha256)
    if not verdict.should_mutate:
        return {"status": PROVENANCE_SUSPECT_CODE, "should_mutate": False, "observed_sha256": verdict.observed_sha256}
    return {"status": verdict.status, "should_mutate": True, "observed_sha256": verdict.observed_sha256}
