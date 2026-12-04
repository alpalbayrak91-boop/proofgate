#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Cloud Run HTTP Router for ProofGate v2.7.2 Portfolio Repo-CI & SpecGuard v1.3.

Package: SAAT-fsporkulubu9-202611300735 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item: IS-K4-PROOFGATE-V272-COMPOSITE-PORTFOLIO-CI-CLOUDRUN-20261130
KURAL-3 compliant: zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import json
import pathlib
import tempfile
from typing import Any, Dict, List, Mapping, Optional, Tuple
from urllib.parse import urlparse

from proofgate.portfolio_repo_ci_gate import (
    PORTFOLIO_CI_VERSION,
    PORTFOLIO_OPERATOR_ID,
    PORTFOLIO_SARIF_RULES,
    audit_portfolio_repository_ci,
    export_portfolio_ci_sarif_v210,
)

PORTFOLIO_CI_GET_PATHS_V272: Tuple[str, ...] = (
    "/v2/audit/repo-ci/health",
    "/v2/audit/repo-ci/rules",
    "/v1/audit/repo-ci/health",
    "/v1/audit/repo-ci/rules",
    "/v2/audit/specguard-v13/health",
)

PORTFOLIO_CI_POST_PATHS_V272: Tuple[str, ...] = (
    "/v2/audit/repo-ci",
    "/v2/audit/repo-ci/sarif",
    "/v1/audit/repo-ci",
    "/v1/audit/repo-ci/sarif",
    "/v2/audit/specguard-v13",
    "/v2/audit/specguard-v13/sarif",
)

MAX_BUNDLE_BYTES_V272 = 262_144
MAX_FILES_PER_BUNDLE_V272 = 64


def _json_resp(status: int, obj: Mapping[str, Any], content_type: str = "application/json; charset=utf-8") -> Tuple[int, str, bytes]:
    txt = json.dumps(obj, ensure_ascii=False, sort_keys=True).replace(chr(36), "USD_")
    return status, content_type, txt.encode("utf-8")


def _parse_strict_body(body_bytes: bytes) -> Tuple[Optional[Dict[str, Any]], Optional[Tuple[int, str, bytes]]]:
    if len(body_bytes) > MAX_BUNDLE_BYTES_V272:
        return None, _json_resp(413, {"verdict": "REJECT", "primary_code": "REJECT_PAYLOAD_TOO_LARGE"})
    if body_bytes.count(36) != 0:
        return None, _json_resp(400, {"verdict": "REJECT", "primary_code": "REJECT_KURAL3_CHR36"})
    try:
        raw_txt = body_bytes.decode("utf-8")
    except UnicodeDecodeError:
        return None, _json_resp(400, {"verdict": "REJECT", "primary_code": "REJECT_INVALID_UTF8"})

    dup_keys: List[str] = []
    bad_consts: List[str] = []

    def _pairs_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                dup_keys.append(str(k))
            out[k] = v
        return out

    def _const_hook(tok: str) -> Any:
        bad_consts.append(str(tok))
        return None

    try:
        parsed = json.loads(raw_txt, object_pairs_hook=_pairs_hook, parse_constant=_const_hook)
    except json.JSONDecodeError as exc:
        return None, _json_resp(
            400, {"verdict": "REJECT", "primary_code": "REJECT_MALFORMED_JSON", "detail": str(exc.msg)}
        )

    if dup_keys:
        return None, _json_resp(
            400, {"verdict": "REJECT", "primary_code": "REJECT_DUPLICATE_JSON_KEYS", "keys": dup_keys[:5]}
        )
    if bad_consts:
        return None, _json_resp(
            400, {"verdict": "REJECT", "primary_code": "REJECT_NONFINITE_JSON_LITERAL", "literals": bad_consts[:5]}
        )
    if not isinstance(parsed, dict):
        return None, _json_resp(422, {"verdict": "REJECT", "primary_code": "REJECT_SCHEMA_ROOT_OBJECT"})
    return parsed, None


def _safe_rel_path(rel_raw: Any) -> Optional[pathlib.PurePosixPath]:
    if not isinstance(rel_raw, str) or not rel_raw.strip():
        return None
    if "\x00" in rel_raw or rel_raw.startswith("/") or rel_raw.startswith("-"):
        return None
    norm = pathlib.PurePosixPath(rel_raw.replace("\\", "/"))
    if not norm.parts or any(p in ("", ".", "..", ".git") for p in norm.parts):
        return None
    return norm


def dispatch_v272_portfolio_get(raw_path: str) -> Optional[Tuple[int, str, bytes]]:
    norm = urlparse(raw_path).path.rstrip("/") or "/"
    if norm not in PORTFOLIO_CI_GET_PATHS_V272 and norm not in PORTFOLIO_CI_POST_PATHS_V272:
        return None
    if norm in PORTFOLIO_CI_POST_PATHS_V272:
        return _json_resp(405, {"verdict": "REJECT", "primary_code": "METHOD_NOT_ALLOWED"})
    if raw_path.encode("utf-8", errors="ignore").count(36) != 0:
        return _json_resp(400, {"verdict": "REJECT", "primary_code": "REJECT_KURAL3_CHR36_URI"})
    if norm.endswith("/rules"):
        rules = [
            {"id": rid, "level": meta[1], "short": meta[0], "description": meta[2]}
            for rid, meta in sorted(PORTFOLIO_SARIF_RULES.items())
        ]
        return _json_resp(
            200,
            {
                "service": "proofgate-live-portfolio-ci",
                "version": PORTFOLIO_CI_VERSION,
                "operator_id": PORTFOLIO_OPERATOR_ID,
                "rule_count": len(rules),
                "rules": rules,
                "currency": "USD",
            },
        )
    if norm == "/v2/audit/specguard-v13/health":
        return _json_resp(
            200,
            {
                "status": "ok",
                "engine": "specguard-preexec-v1.3",
                "version": "1.3.1",
                "closed_defects": ["SG-V13-D1", "SG-V13-D2", "SG-V13-D3", "SG-V13-D4", "SG-V13-D5", "SG-V13-D6", "SG-V13-D7"],
                "currency": "USD",
            },
        )
    return _json_resp(
        200,
        {
            "status": "ok",
            "service": "proofgate-live-portfolio-ci",
            "version": PORTFOLIO_CI_VERSION,
            "operator_id": PORTFOLIO_OPERATOR_ID,
            "composite_action_ready": True,
            "specguard_v13_synced": True,
            "routes": list(PORTFOLIO_CI_GET_PATHS_V272 + PORTFOLIO_CI_POST_PATHS_V272),
            "currency": "USD",
        },
    )


def dispatch_v272_portfolio_post(raw_path: str, body_bytes: bytes) -> Optional[Tuple[int, str, bytes]]:
    norm = urlparse(raw_path).path.rstrip("/") or "/"
    if norm not in PORTFOLIO_CI_POST_PATHS_V272 and norm not in PORTFOLIO_CI_GET_PATHS_V272:
        return None
    if norm in PORTFOLIO_CI_GET_PATHS_V272:
        return _json_resp(405, {"verdict": "REJECT", "primary_code": "METHOD_NOT_ALLOWED"})
    if raw_path.encode("utf-8", errors="ignore").count(36) != 0:
        return _json_resp(400, {"verdict": "REJECT", "primary_code": "REJECT_KURAL3_CHR36_URI"})

    payload, err = _parse_strict_body(body_bytes)
    if err is not None:
        return err
    assert payload is not None

    if norm in ("/v2/audit/specguard-v13", "/v2/audit/specguard-v13/sarif"):
        from proofgate.specguard_preexec_conflict_gate import (
            audit_preexec_specguard_bundle,
            export_preexec_specguard_sarif_v210,
        )

        min_vs2 = payload.get("min_vs2", 2.50)
        if isinstance(min_vs2, bool) or not isinstance(min_vs2, (int, float)) or float(min_vs2) <= 0.0:
            return _json_resp(
                422,
                {"verdict": "REJECT", "primary_code": "REJECT_SPECGUARD_V13_MIN_VS2_422"},
            )
        uri_sg = str(payload.get("artifact_uri") or "specguard_v13_bundle.py")
        res = audit_preexec_specguard_bundle(payload, default_uri=uri_sg, min_vs2=float(min_vs2))
        if norm.endswith("/sarif"):
            sarif_sg = export_preexec_specguard_sarif_v210(res, artifact_uri=uri_sg, include_schema_uri=False)
            return _json_resp(200, sarif_sg, content_type="application/sarif+json; charset=utf-8")
        st_code = 200 if res.get("verdict") == "ACCEPT" else 422
        return _json_resp(st_code, res)

    files_list = payload.get("files")
    if not isinstance(files_list, list) or len(files_list) == 0:
        return _json_resp(
            422,
            {"verdict": "REJECT", "primary_code": "REJECT_REPO_CI_FILES_REQUIRED_422"},
        )
    if len(files_list) > MAX_FILES_PER_BUNDLE_V272:
        return _json_resp(
            422,
            {"verdict": "REJECT", "primary_code": "REJECT_REPO_CI_TOO_MANY_FILES_422"},
        )

    enforce_repo_c36 = payload.get("enforce_repo_zero_chr36", False)
    if not isinstance(enforce_repo_c36, bool):
        return _json_resp(422, {"verdict": "REJECT", "primary_code": "REJECT_BOOL_FIELD_422"})

    with tempfile.TemporaryDirectory(prefix="pg_cloudrun_v272_") as td:
        root = pathlib.Path(td)
        for entry in files_list:
            if not isinstance(entry, dict):
                return _json_resp(422, {"verdict": "REJECT", "primary_code": "REJECT_FILE_ENTRY_422"})
            safe_p = _safe_rel_path(entry.get("path"))
            content = entry.get("content")
            if safe_p is None or not isinstance(content, str):
                return _json_resp(422, {"verdict": "REJECT", "primary_code": "REJECT_UNSAFE_FILE_PATH_422"})
            dest = root.joinpath(*safe_p.parts)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")

        rep = audit_portfolio_repository_ci(
            root,
            verify_lean_kernel=False,
            enforce_workflow_zero_chr36=True,
            enforce_repo_zero_chr36=enforce_repo_c36,
        )
        if norm.endswith("/sarif"):
            sarif_doc = export_portfolio_ci_sarif_v210(rep)
            return _json_resp(200, sarif_doc, content_type="application/sarif+json; charset=utf-8")
        return _json_resp(200, rep)
