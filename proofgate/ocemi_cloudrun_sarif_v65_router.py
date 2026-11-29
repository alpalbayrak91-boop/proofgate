#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live Cloud Run OASIS SARIF v2.1.0 & GitHub Code Scanning Router (OC-EMI v6.5.0).

Package   : FLEX-202611281527-E581B5 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item : IS-K4-OCEMI-V65-CLOUDRUN-SARIF-CATALOG-20261128
Foundation: V15-TUR-20261128152724-DA9A0A (IS-AFSPORK-28EF82 OC-EMI v5.9.3 Octagon Barrier)
Compliance: Pure Python 3.11+ stdlib, 0 external packages, 0 ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import random
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

try:
    from .ocemi_v63_pep654_killssa_sarif_gate import (
        CREATIVEDC_ARXIV_URI,
        EMI_PLDI14_URI,
        OASIS_SARIF_210_SCHEMA_URI,
        OASIS_SARIF_210_URI,
        PEP_654_SPEC_URI,
        PROOFGATE_REPO_URI,
        QVS_ARXIV_URI,
        VAS_ARXIV_URI,
        VENDI_ARXIV_URI,
        OcEmiV63Finding,
        _collect_captured_closure_cells,
        _collect_local_shared_names,
        _first_local_suspension,
        _has_executable_local_ast_barrier,
        _iter_local_ast,
        _local_reads,
        _local_writes,
        assert_kural3_zero_chr36_v63,
        build_golden_32_benchmark_v63,
        canonicalize_tier31_kill_safe_ssa,
        netstring_frame_v63,
        sanitize_sarif_uri_v63,
    )
    from .ocemi_v64_arity_cqvs_charlex_gate import (
        COND_VENDI_ARXIV_URI,
        COUSINS_VENDI_ARXIV_URI,
        audit_lean_g73_v64,
        audit_ocemi_v64_source,
        canonicalize_tier32_arity_partial_safe_ssa,
        run_creativedc_iai_10op_cqvs_showcase,
        run_differential_tier32_pbt,
    )
    from .ocemi_v65_sarif_catalog import (
        CLOSED_DEADEND_V65,
        ENGINE_VERSION_V65,
        FOUNDATION_EPISODE_V593,
        FOUNDATION_WORK_ITEM_V593,
        GITHUB_CODE_SCANNING_SARIF_URI,
        OCEMI_CLOUDRUN_ALL_PATHS,
        OCEMI_CLOUDRUN_GET_HEALTH_PATHS,
        OCEMI_CLOUDRUN_GET_RULES_PATHS,
        OCEMI_CLOUDRUN_POST_PATHS,
        OCEMI_CLOUDRUN_ROUTE_SPEC,
        OCEMI_V65_SARIF_RULES,
        PACKAGE_CODE_V65,
        PEP_567_SPEC_URI,
        RULE_ID_TO_DESCRIPTOR_V65,
        RULE_ID_TO_INDEX_V65,
        V593_FORMAL_LEAN_PATH,
        V65_FORMAL_LEAN_PATH,
        VIOLATION_TO_RULE_V65,
        WORK_ITEM_ID_V65,
        OcEmiV65Finding,
        compute_utf16_sarif_region_from_codepoint_col,
        compute_utf16_sarif_region_from_utf8_span,
        konu4_v65_ocemi_cloudrun_sarif_gate_bps,
        reject_duplicate_json_keys_v65,
        split_lines_keepends_lf_crlf,
        strict_rfc8259_json_loads_v65,
        utf16_units_len,
        verify_pure_ast_6ring_gate_v65,
    )
except ImportError:
    from ocemi_v63_pep654_killssa_sarif_gate import (
        CREATIVEDC_ARXIV_URI,
        EMI_PLDI14_URI,
        OASIS_SARIF_210_SCHEMA_URI,
        OASIS_SARIF_210_URI,
        PEP_654_SPEC_URI,
        PROOFGATE_REPO_URI,
        QVS_ARXIV_URI,
        VAS_ARXIV_URI,
        VENDI_ARXIV_URI,
        OcEmiV63Finding,
        _collect_captured_closure_cells,
        _collect_local_shared_names,
        _first_local_suspension,
        _has_executable_local_ast_barrier,
        _iter_local_ast,
        _local_reads,
        _local_writes,
        assert_kural3_zero_chr36_v63,
        build_golden_32_benchmark_v63,
        canonicalize_tier31_kill_safe_ssa,
        netstring_frame_v63,
        sanitize_sarif_uri_v63,
    )
    from ocemi_v64_arity_cqvs_charlex_gate import (
        COND_VENDI_ARXIV_URI,
        COUSINS_VENDI_ARXIV_URI,
        audit_lean_g73_v64,
        audit_ocemi_v64_source,
        canonicalize_tier32_arity_partial_safe_ssa,
        run_creativedc_iai_10op_cqvs_showcase,
        run_differential_tier32_pbt,
    )
    from ocemi_v65_sarif_catalog import (
        CLOSED_DEADEND_V65,
        ENGINE_VERSION_V65,
        FOUNDATION_EPISODE_V593,
        FOUNDATION_WORK_ITEM_V593,
        GITHUB_CODE_SCANNING_SARIF_URI,
        OCEMI_CLOUDRUN_ALL_PATHS,
        OCEMI_CLOUDRUN_GET_HEALTH_PATHS,
        OCEMI_CLOUDRUN_GET_RULES_PATHS,
        OCEMI_CLOUDRUN_POST_PATHS,
        OCEMI_CLOUDRUN_ROUTE_SPEC,
        OCEMI_V65_SARIF_RULES,
        PACKAGE_CODE_V65,
        PEP_567_SPEC_URI,
        RULE_ID_TO_DESCRIPTOR_V65,
        RULE_ID_TO_INDEX_V65,
        V593_FORMAL_LEAN_PATH,
        V65_FORMAL_LEAN_PATH,
        VIOLATION_TO_RULE_V65,
        WORK_ITEM_ID_V65,
        OcEmiV65Finding,
        compute_utf16_sarif_region_from_codepoint_col,
        compute_utf16_sarif_region_from_utf8_span,
        konu4_v65_ocemi_cloudrun_sarif_gate_bps,
        reject_duplicate_json_keys_v65,
        split_lines_keepends_lf_crlf,
        strict_rfc8259_json_loads_v65,
        utf16_units_len,
        verify_pure_ast_6ring_gate_v65,
    )

MAX_HTTP_BODY_BYTES_V65 = 262_144

STRICT_HTTP_HEADERS_V65: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

_SARIF_LEVEL_TO_RANK: Dict[str, int] = {"none": 0, "note": 1, "warning": 2, "error": 3}
_RANK_TO_SARIF_LEVEL: Dict[int, str] = {v: k for k, v in _SARIF_LEVEL_TO_RANK.items()}


def _index_ast_spans_by_line_col_utf8(tree: ast.AST) -> Dict[Tuple[int, int], Tuple[int, int]]:
    span_map: Dict[Tuple[int, int], Tuple[int, int]] = {}
    for nd in ast.walk(tree):
        ln = getattr(nd, "lineno", None)
        col = getattr(nd, "col_offset", None)
        if ln is not None and col is not None:
            eln = getattr(nd, "end_lineno", ln) or ln
            ecol = getattr(nd, "end_col_offset", col)
            if ecol is None:
                ecol = col
            key = (int(ln), int(col))
            prev = span_map.get(key)
            if prev is None or (int(eln), int(ecol)) > prev:
                span_map[key] = (int(eln), int(ecol))
    return span_map


def _upgrade_py_v63_finding_to_v65(
    f: OcEmiV63Finding,
    source: str,
    span_map: Mapping[Tuple[int, int], Tuple[int, int]],
) -> OcEmiV65Finding:
    col_utf8 = max(0, int(f.column) - 1)
    end_span = span_map.get((int(f.line), col_utf8))
    reg = compute_utf16_sarif_region_from_utf8_span(
        source,
        line_1based=int(f.line),
        col_0based_utf8=col_utf8,
        end_line_1based=end_span[0] if end_span else int(f.line),
        end_col_0based_utf8=end_span[1] if end_span else None,
    )
    rid = VIOLATION_TO_RULE_V65.get(f.violation_code, f.rule_id)
    return OcEmiV65Finding(
        rule_id=rid,
        violation_code=f.violation_code,
        level=f.level,
        message=f.message,
        artifact_uri=f.artifact_uri,
        line=reg["startLine"],
        column=reg["startColumn"],
        end_line=reg["endLine"],
        end_column=reg["endColumn"],
        char_offset_utf16=reg["charOffset"],
        char_length_utf16=reg["charLength"],
        col_offset_utf8=col_utf8,
        symbol=f.symbol,
        evidence=f.evidence,
        snippet=reg["snippet"],
    )


def audit_ocemi_v65_python_source(
    source: str,
    artifact_uri: str = "candidate.py",
) -> List[OcEmiV65Finding]:
    """Audit Python 3.11+ source for PG-OCEMI-FS01..FS04 with UTF-16 regions and CR-D6a/b/c closures."""
    assert_kural3_zero_chr36_v63(source)
    clean_uri = sanitize_sarif_uri_v63(artifact_uri, fallback="candidate.py")
    tree = ast.parse(source)
    span_map = _index_ast_spans_by_line_col_utf8(tree)

    base_v64 = audit_ocemi_v64_source(source, artifact_uri=clean_uri)
    findings: List[OcEmiV65Finding] = [
        _upgrade_py_v63_finding_to_v65(f, source, span_map) for f in base_v64
    ]
    seen_rule_fn: Set[Tuple[str, str]] = {(f.rule_id, f.symbol) for f in findings}
    seen_exact: Set[Tuple[str, str, int, str]] = {
        (f.rule_id, f.violation_code, f.line, f.symbol) for f in findings
    }

    def _emit_node_finding(
        node: ast.AST,
        rule_id: str,
        violation_code: str,
        message: str,
        fn_name: str,
        evidence: str,
    ) -> None:
        ln = int(getattr(node, "lineno", 1))
        col_u8 = int(getattr(node, "col_offset", 0))
        eln = int(getattr(node, "end_lineno", ln) or ln)
        ecol_u8 = getattr(node, "end_col_offset", None)
        reg = compute_utf16_sarif_region_from_utf8_span(
            source,
            line_1based=ln,
            col_0based_utf8=col_u8,
            end_line_1based=eln,
            end_col_0based_utf8=int(ecol_u8) if ecol_u8 is not None else None,
        )
        key = (rule_id, violation_code, reg["startLine"], fn_name)
        if key not in seen_exact:
            seen_exact.add(key)
            seen_rule_fn.add((rule_id, fn_name))
            findings.append(
                OcEmiV65Finding(
                    rule_id=rule_id,
                    violation_code=violation_code,
                    level="error",
                    message=message,
                    artifact_uri=clean_uri,
                    line=reg["startLine"],
                    column=reg["startColumn"],
                    end_line=reg["endLine"],
                    end_column=reg["endColumn"],
                    char_offset_utf16=reg["charOffset"],
                    char_length_utf16=reg["charLength"],
                    col_offset_utf8=col_u8,
                    symbol=fn_name,
                    evidence=evidence,
                    snippet=reg["snippet"],
                )
            )

    def _collect_local_bound_names(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> Set[str]:
        all_args = (
            list(fn_node.args.posonlyargs)
            + list(fn_node.args.args)
            + list(fn_node.args.kwonlyargs)
        )
        if fn_node.args.vararg is not None:
            all_args.append(fn_node.args.vararg)
        if fn_node.args.kwarg is not None:
            all_args.append(fn_node.args.kwarg)
        out = {a.arg for a in all_args}
        for sub in _iter_local_ast(fn_node):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                out.add(sub.id)
        return out

    def _visit_scope(scope_node: ast.AST, enclosing_bound: Set[str]) -> None:
        for ch in ast.iter_child_nodes(scope_node):
            if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef)):
                _audit_fn_d6(ch, enclosing_bound)
                _visit_scope(ch, _collect_local_bound_names(ch) | enclosing_bound)
            else:
                _visit_scope(ch, enclosing_bound)

    def _audit_fn_d6(
        fn: ast.FunctionDef | ast.AsyncFunctionDef,
        enclosing_bound: Set[str],
    ) -> None:
        fn_name = fn.name
        nonlocals, globals_ = _collect_local_shared_names(fn)
        captured = _collect_captured_closure_cells(fn, enclosing_bound)
        shared = nonlocals | globals_ | captured
        has_barrier = _has_executable_local_ast_barrier(fn.body)

        if shared and not has_barrier and ("PG-OCEMI-FS01", fn_name) not in seen_rule_fn:
            for sub in _iter_local_ast(fn):
                if isinstance(sub, (ast.For, ast.AsyncFor, ast.While)):
                    if _has_executable_local_ast_barrier(sub.body):
                        continue
                    loop_yield = _first_local_suspension(sub, (ast.Yield, ast.YieldFrom))
                    if loop_yield is not None:
                        loop_shared = (_local_reads(sub) | _local_writes(sub)) & shared
                        if loop_shared:
                            _emit_node_finding(
                                loop_yield,
                                "PG-OCEMI-FS01",
                                "REJECT_OCEMI_FS01_LOOP_BACKEDGE_YIELD",
                                (
                                    f"Function '{fn_name}' suspends via {type(loop_yield).__name__} inside "
                                    f"{type(sub).__name__} loop reading/writing shared state {sorted(loop_shared)} "
                                    f"across loop back-edge without an executable AST barrier."
                                ),
                                fn_name,
                                f"loop_backedge_shared={sorted(loop_shared)}",
                            )
                            break

        if shared and not has_barrier and ("PG-OCEMI-FS02", fn_name) not in seen_rule_fn:
            for sub in _iter_local_ast(fn):
                if isinstance(sub, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                    has_async_gen = any(getattr(g, "is_async", 0) == 1 for g in sub.generators)
                    has_comp_await = _first_local_suspension(sub, (ast.Await,)) is not None
                    if has_async_gen or has_comp_await:
                        comp_shared = (
                            {
                                nd.id
                                for nd in ast.walk(sub)
                                if isinstance(nd, ast.Name) and isinstance(nd.ctx, (ast.Load, ast.Store))
                            }
                            & shared
                        ) or ((_local_reads(fn) | _local_writes(fn)) & shared)
                        if comp_shared:
                            _emit_node_finding(
                                sub,
                                "PG-OCEMI-FS02",
                                "REJECT_OCEMI_FS02_ASYNC_COMPREHENSION",
                                (
                                    f"Function '{fn_name}' executes async {type(sub).__name__} across "
                                    f"shared state {sorted(comp_shared)} without an executable AST barrier."
                                ),
                                fn_name,
                                f"async_comprehension_shared={sorted(comp_shared)}",
                            )
                            break

        for sub in _iter_local_ast(fn):
            if isinstance(sub, ast.AugAssign):
                susp_rhs = _first_local_suspension(sub.value, (ast.Yield, ast.YieldFrom, ast.Await))
                if susp_rhs is None:
                    continue
                tgt_shared_name: Optional[str] = None
                if isinstance(sub.target, ast.Name) and sub.target.id in shared:
                    tgt_shared_name = sub.target.id
                elif isinstance(sub.target, (ast.Attribute, ast.Subscript)):
                    tgt_shared_name = ast.unparse(sub.target)
                if tgt_shared_name is not None:
                    _emit_node_finding(
                        sub,
                        "PG-OCEMI-FS03",
                        "REJECT_OCEMI_FS03_AUGASSIGN_SUSPENSION",
                        (
                            f"Function '{fn_name}' performs compound AugAssign on '{tgt_shared_name}' across "
                            f"{type(susp_rhs).__name__}; pre-suspension stack load overwrites concurrent updates "
                            f"even if followed by a barrier (thm08/thm09)."
                        ),
                        fn_name,
                        f"augassign_suspension={tgt_shared_name}:{type(susp_rhs).__name__}",
                    )

    _visit_scope(tree, set())
    return findings


def audit_lean_g73_v65(lean_source: str, artifact_uri: str = "Proof.lean") -> List[OcEmiV65Finding]:
    raw_findings = audit_lean_g73_v64(lean_source, artifact_uri=artifact_uri)
    out: List[OcEmiV65Finding] = []
    lines = split_lines_keepends_lf_crlf(lean_source)
    for f in raw_findings:
        tok_len = len(f.symbol) if f.symbol else 0
        reg = compute_utf16_sarif_region_from_codepoint_col(
            lean_source,
            line_1based=int(f.line),
            col_1based_cp=int(f.column),
            token_len_cp=tok_len,
        )
        rid = VIOLATION_TO_RULE_V65.get(f.violation_code, f.rule_id)
        col_utf8 = 0
        if 1 <= reg["startLine"] <= len(lines):
            ln_str = lines[reg["startLine"] - 1].rstrip("\r\n")
            cp_idx = max(0, min(int(f.column) - 1, len(ln_str)))
            col_utf8 = len(ln_str[:cp_idx].encode("utf-8"))
        out.append(
            OcEmiV65Finding(
                rule_id=rid,
                violation_code=f.violation_code,
                level=f.level,
                message=f.message,
                artifact_uri=f.artifact_uri,
                line=reg["startLine"],
                column=reg["startColumn"],
                end_line=reg["endLine"],
                end_column=reg["endColumn"],
                char_offset_utf16=reg["charOffset"],
                char_length_utf16=reg["charLength"],
                col_offset_utf8=col_utf8,
                symbol=f.symbol,
                evidence=f.evidence,
                snippet=reg["snippet"],
            )
        )
    return out


def _monotone_sarif_level(rule_id: str, requested_level: str) -> str:
    desc = RULE_ID_TO_DESCRIPTOR_V65.get(rule_id)
    floor_lvl = desc["defaultConfiguration"]["level"] if desc else "error"
    floor_rank = _SARIF_LEVEL_TO_RANK.get(floor_lvl, 3)
    req_rank = _SARIF_LEVEL_TO_RANK.get(requested_level, floor_rank)
    return _RANK_TO_SARIF_LEVEL[max(floor_rank, req_rank)]


def export_ocemi_v65_sarif_210(
    findings: Sequence[OcEmiV65Finding],
    *,
    default_uri: str = "candidate.py",
) -> Dict[str, Any]:
    clean_default = sanitize_sarif_uri_v63(default_uri, fallback="candidate.py")
    results: List[Dict[str, Any]] = []
    for f in findings:
        assert_kural3_zero_chr36_v63(f.message)
        assert_kural3_zero_chr36_v63(f.snippet)
        uri = sanitize_sarif_uri_v63(f.artifact_uri, fallback=clean_default)
        rid = VIOLATION_TO_RULE_V65.get(f.violation_code, f.rule_id)
        r_idx = RULE_ID_TO_INDEX_V65.get(rid, 0)
        eff_level = _monotone_sarif_level(rid, f.level)
        sline = max(1, int(f.line))
        scol = max(1, int(f.column))
        eline = max(sline, int(f.end_line))
        ecol = max(scol, int(f.end_column)) if eline == sline else max(1, int(f.end_column))
        c_off = max(0, int(f.char_offset_utf16))
        c_len = max(0, int(f.char_length_utf16))

        framed = netstring_frame_v63(
            [rid, f.violation_code, uri, str(sline), str(scol), f.symbol, f.evidence]
        )
        fp = hashlib.sha256(framed).hexdigest()
        line_hash_basis = f"{rid}|{uri}|{sline}|{f.snippet.strip()}".encode("utf-8")
        line_fp = hashlib.sha256(line_hash_basis).hexdigest()[:32] + ":1"

        region: Dict[str, Any] = {
            "startLine": sline,
            "startColumn": scol,
            "endLine": eline,
            "endColumn": ecol,
            "charOffset": c_off,
            "charLength": c_len,
        }
        if f.snippet:
            region["snippet"] = {"text": f.snippet}

        desc = RULE_ID_TO_DESCRIPTOR_V65.get(rid, OCEMI_V65_SARIF_RULES[0])
        desc_props = desc.get("properties", {})
        results.append(
            {
                "ruleId": rid,
                "ruleIndex": r_idx,
                "level": eff_level,
                "message": {"text": f"{f.violation_code}: {f.message}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": uri, "uriBaseId": "%SRCROOT%"},
                            "region": region,
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": line_fp,
                    "proofgateSha256": fp,
                },
                "properties": {
                    "violation_code": f.violation_code,
                    "symbol": f.symbol,
                    "evidence": f.evidence,
                    "col_offset_utf8": int(f.col_offset_utf8),
                    "cwe": list(desc_props.get("cwe", [])),
                    "v593_theorems": list(desc_props.get("v593_theorems", [])),
                    "v65_theorems": list(desc_props.get("v65_theorems", [])),
                },
            }
        )

    receipt_basis = json.dumps(
        {
            "engine_version": ENGINE_VERSION_V65,
            "package_code": PACKAGE_CODE_V65,
            "results_count": len(results),
            "fingerprints": [r["partialFingerprints"]["proofgateSha256"] for r in results],
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    receipt_sha = hashlib.sha256(b"\x00" + receipt_basis.encode("utf-8")).hexdigest()
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSpecUri": OASIS_SARIF_210_URI,
            "oasisSarifSchemaUri": OASIS_SARIF_210_SCHEMA_URI,
            "githubCodeScanningSpecUri": GITHUB_CODE_SCANNING_SARIF_URI,
            "pep654SpecUri": PEP_654_SPEC_URI,
            "pep567SpecUri": PEP_567_SPEC_URI,
            "emiPldi14Uri": EMI_PLDI14_URI,
            "vendiSpecUri": VENDI_ARXIV_URI,
            "cousinsVendiUri": COUSINS_VENDI_ARXIV_URI,
            "qvsSpecUri": QVS_ARXIV_URI,
            "condVendiUri": COND_VENDI_ARXIV_URI,
            "creativeDcUri": CREATIVEDC_ARXIV_URI,
            "vasSpecUri": VAS_ARXIV_URI,
            "engineVersion": ENGINE_VERSION_V65,
            "packageCode": PACKAGE_CODE_V65,
            "workItemId": WORK_ITEM_ID_V65,
            "foundationEpisode": FOUNDATION_EPISODE_V593,
            "foundationWorkItem": FOUNDATION_WORK_ITEM_V593,
            "closedDeadend": CLOSED_DEADEND_V65,
            "currency": "USD",
            "kural3ZeroChr36": True,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-OCEMI-v6.5.0",
                        "version": ENGINE_VERSION_V65,
                        "semanticVersion": ENGINE_VERSION_V65,
                        "informationUri": PROOFGATE_REPO_URI,
                        "rules": list(OCEMI_V65_SARIF_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "properties": {
                    "receipt_sha256": receipt_sha,
                    "catalog_rule_count": len(OCEMI_V65_SARIF_RULES),
                    "violation_code_count": len(VIOLATION_TO_RULE_V65),
                },
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36_v63(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def build_ocemi_v65_catalog_manifest() -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": "ProofGate-OCEMI-v6.5.0",
        "engine_version": ENGINE_VERSION_V65,
        "package_code": PACKAGE_CODE_V65,
        "work_item_id": WORK_ITEM_ID_V65,
        "foundation_episode": FOUNDATION_EPISODE_V593,
        "foundation_work_item": FOUNDATION_WORK_ITEM_V593,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "catalog_rule_count": len(OCEMI_V65_SARIF_RULES),
        "violation_code_count": len(VIOLATION_TO_RULE_V65),
        "rule_ids": [r["id"] for r in OCEMI_V65_SARIF_RULES],
        "violation_to_rule": dict(VIOLATION_TO_RULE_V65),
        "rules": list(OCEMI_V65_SARIF_RULES),
        "routes": list(OCEMI_CLOUDRUN_ROUTE_SPEC),
        "v593_formal_file": V593_FORMAL_LEAN_PATH,
        "v65_formal_file": V65_FORMAL_LEAN_PATH,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36_v63(json.dumps(out, sort_keys=True))
    return out


def build_ocemi_v65_health_payload(endpoint_path: str = "/v2/ocemi-v65/health") -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "endpoint": endpoint_path,
        "engine": "ProofGate-OCEMI-v6.5.0",
        "engine_version": ENGINE_VERSION_V65,
        "package_code": PACKAGE_CODE_V65,
        "work_item_id": WORK_ITEM_ID_V65,
        "foundation_episode": FOUNDATION_EPISODE_V593,
        "closed_deadend": CLOSED_DEADEND_V65,
        "routes": list(OCEMI_CLOUDRUN_ROUTE_SPEC),
        "rules": [r["id"] for r in OCEMI_V65_SARIF_RULES],
        "catalog_rule_count": len(OCEMI_V65_SARIF_RULES),
        "violation_code_count": len(VIOLATION_TO_RULE_V65),
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "aws_oss_program": "AWS-OSS-NOV30-2026",
        "aws_lock80_cap_usd": "800.00 USD",
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36_v63(json.dumps(out, sort_keys=True))
    return out


def _parse_bool_flag_v65(val: Any, default: bool = False) -> bool:
    if isinstance(val, bool):
        return val
    if val is None:
        return default
    s = str(val).strip().lower()
    if s in ("1", "true", "yes"):
        return True
    if s in ("0", "false", "no", ""):
        return False
    raise ValueError(f"Invalid boolean option: {val!r}")


def handle_ocemi_v65_http_audit(
    payload: Mapping[str, Any],
    *,
    default_emit_tier_notes: bool = True,
) -> Tuple[int, Dict[str, Any]]:
    if not isinstance(payload, Mapping):
        return 400, {
            "error": "Payload must be a JSON object",
            "code": "INVALID_JSON_OBJECT",
            "verdict": "REJECT",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    py_sources = payload.get("python_sources")
    lean_sources = payload.get("lean_sources")
    single_src = payload.get("source")
    tier31_src = payload.get("tier31_source")
    tier32_src = payload.get("tier32_source")

    if (
        py_sources is None
        and lean_sources is None
        and single_src is None
        and tier31_src is None
        and tier32_src is None
    ):
        return 422, {
            "error": "Provide source, python_sources, lean_sources, tier31_source, or tier32_source",
            "code": "MISSING_OCEMI_INPUT",
            "verdict": "REJECT",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    findings: List[OcEmiV65Finding] = []
    tier31_report: Optional[Dict[str, Any]] = None
    tier32_report: Optional[Dict[str, Any]] = None
    try:
        emit_tier_notes = _parse_bool_flag_v65(
            payload.get("emit_tier_notes"), default=default_emit_tier_notes
        )
        fail_on_notes = _parse_bool_flag_v65(payload.get("fail_on_notes"), default=False)
        fail_on_findings = _parse_bool_flag_v65(payload.get("fail_on_findings"), default=False)

        default_uri = sanitize_sarif_uri_v63(payload.get("artifact_uri", "candidate.py"))
        if single_src is not None:
            if not isinstance(single_src, str) or not single_src.strip():
                raise ValueError("source must be a non-empty Python string")
            findings.extend(audit_ocemi_v65_python_source(single_src, artifact_uri=default_uri))

        if py_sources is not None:
            if not isinstance(py_sources, list) or not py_sources:
                raise ValueError("python_sources must be a non-empty list")
            for idx, item in enumerate(py_sources):
                if isinstance(item, Mapping) and isinstance(item.get("source"), str):
                    uri = sanitize_sarif_uri_v63(item.get("artifact_uri", f"mod_{idx}.py"))
                    findings.extend(audit_ocemi_v65_python_source(str(item["source"]), artifact_uri=uri))
                elif isinstance(item, str):
                    findings.extend(audit_ocemi_v65_python_source(item, artifact_uri=f"mod_{idx}.py"))
                else:
                    raise ValueError(f"Invalid python_sources entry at index {idx}")

        if lean_sources is not None:
            if not isinstance(lean_sources, list) or not lean_sources:
                raise ValueError("lean_sources must be a non-empty list")
            for idx, item in enumerate(lean_sources):
                if isinstance(item, Mapping) and isinstance(item.get("source"), str):
                    uri = sanitize_sarif_uri_v63(
                        item.get("artifact_uri", f"Proof_{idx}.lean"), fallback="Proof.lean"
                    )
                    findings.extend(audit_lean_g73_v65(str(item["source"]), artifact_uri=uri))
                elif isinstance(item, str):
                    findings.extend(audit_lean_g73_v65(item, artifact_uri=f"Proof_{idx}.lean"))
                else:
                    raise ValueError(f"Invalid lean_sources entry at index {idx}")

        if tier31_src is not None:
            if not isinstance(tier31_src, str) or not tier31_src.strip():
                raise ValueError("tier31_source must be a non-empty Python string")
            tier31_report = canonicalize_tier31_kill_safe_ssa(tier31_src)
            if tier32_src is None:
                tier32_report = canonicalize_tier32_arity_partial_safe_ssa(tier31_src)
            if emit_tier_notes and tier31_report["blocked_kill_inlines"]:
                t31_uri = sanitize_sarif_uri_v63(payload.get("tier31_artifact_uri", default_uri))
                reg31 = compute_utf16_sarif_region_from_utf8_span(tier31_src, 1, 0, 1, None)
                for hz in tier31_report["blocked_kill_inlines"]:
                    findings.append(
                        OcEmiV65Finding(
                            rule_id="PG-TIER31-001",
                            violation_code="REJECT_TIER31_KILLSET_HAZARD",
                            level="note",
                            message=f"Tier-3.1 SSA kill-set guard blocked unsound inline '{hz}'.",
                            artifact_uri=t31_uri,
                            line=reg31["startLine"],
                            column=reg31["startColumn"],
                            end_line=reg31["endLine"],
                            end_column=reg31["endColumn"],
                            char_offset_utf16=reg31["charOffset"],
                            char_length_utf16=reg31["charLength"],
                            col_offset_utf8=0,
                            symbol=str(hz).split(":", 1)[0],
                            evidence=f"tier31_blocked={hz}",
                            snippet=reg31["snippet"],
                        )
                    )

        if tier32_src is not None:
            if not isinstance(tier32_src, str) or not tier32_src.strip():
                raise ValueError("tier32_source must be a non-empty Python string")
            tier32_report = canonicalize_tier32_arity_partial_safe_ssa(tier32_src)
            if emit_tier_notes and tier32_report["blocked_hazards"]:
                t32_uri = sanitize_sarif_uri_v63(payload.get("tier32_artifact_uri", default_uri))
                reg32 = compute_utf16_sarif_region_from_utf8_span(tier32_src, 1, 0, 1, None)
                for hz in tier32_report["blocked_hazards"]:
                    findings.append(
                        OcEmiV65Finding(
                            rule_id="PG-TIER32-001",
                            violation_code="REJECT_TIER32_ARITY_PARTIAL_HAZARD",
                            level="note",
                            message=f"Tier-3.2 SSA arity/partial-arithmetic guard blocked hazard '{hz}'.",
                            artifact_uri=t32_uri,
                            line=reg32["startLine"],
                            column=reg32["startColumn"],
                            end_line=reg32["endLine"],
                            end_column=reg32["endColumn"],
                            char_offset_utf16=reg32["charOffset"],
                            char_length_utf16=reg32["charLength"],
                            col_offset_utf8=0,
                            symbol=str(hz).split(":", 1)[0],
                            evidence=f"tier32_blocked={hz}",
                            snippet=reg32["snippet"],
                        )
                    )
    except (ValueError, SyntaxError, TypeError) as exc:
        clean_err = str(exc).replace(chr(36), "USD ")
        return 422, {
            "error": clean_err,
            "code": "REJECT_OCEMI_422",
            "verdict": "REJECT",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    sarif_doc = export_ocemi_v65_sarif_210(findings, default_uri=default_uri)
    err_cnt = sum(1 for f in findings if f.level in ("error", "warning"))
    note_cnt = sum(1 for f in findings if f.level == "note")
    is_reject = (err_cnt > 0) or (fail_on_notes and note_cnt > 0)
    verdict = "REJECT" if is_reject else "ACCEPT"
    http_status = 422 if (fail_on_findings and is_reject) else 200
    gate_bps = konu4_v65_ocemi_cloudrun_sarif_gate_bps(
        100, 100, 100, 100, 100, 59 if is_reject else 99
    )
    primary_code = (
        "OCEMI_V65_ACCEPT"
        if not is_reject
        else next(
            (f.violation_code for f in findings if f.level in ("error", "warning")),
            findings[0].violation_code if findings else "REJECT_OCEMI_V65",
        )
    )
    resp: Dict[str, Any] = {
        "http_status": http_status,
        "engine_version": ENGINE_VERSION_V65,
        "package_code": PACKAGE_CODE_V65,
        "work_item_id": WORK_ITEM_ID_V65,
        "foundation_episode": FOUNDATION_EPISODE_V593,
        "verdict": verdict,
        "passed": not is_reject,
        "primary_code": primary_code,
        "violations": [f.violation_code for f in findings if f.level in ("error", "warning")],
        "all_codes": [f.violation_code for f in findings],
        "findings": [f.to_dict() for f in findings],
        "findings_count": len(findings),
        "error_findings_count": err_cnt,
        "note_findings_count": note_cnt,
        "gate_score_bps": gate_bps,
        "tier31_ssa": tier31_report,
        "tier32_ssa": tier32_report,
        "sarif_v210": sarif_doc,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36_v63(json.dumps(resp, sort_keys=True))
    return http_status, resp


def dispatch_ocemi_v65_get(path: str) -> Optional[Tuple[int, Dict[str, Any]]]:
    norm = path.rstrip("/") or "/"
    if norm in OCEMI_CLOUDRUN_GET_HEALTH_PATHS:
        return 200, build_ocemi_v65_health_payload(endpoint_path=norm)
    if norm in OCEMI_CLOUDRUN_GET_RULES_PATHS:
        return 200, build_ocemi_v65_catalog_manifest()
    return None


def dispatch_ocemi_v65_post(
    path: str,
    body: Mapping[str, Any],
    *,
    query_string: str = "",
) -> Optional[Tuple[int, str, Dict[str, Any]]]:
    norm = path.rstrip("/") or "/"
    if norm not in OCEMI_CLOUDRUN_POST_PATHS:
        return None
    q = parse_qs(query_string)
    merged: Dict[str, Any] = dict(body) if isinstance(body, Mapping) else {}
    if "fail_on_findings" in q and "fail_on_findings" not in merged:
        merged["fail_on_findings"] = q["fail_on_findings"][0]
    if "fail_on_notes" in q and "fail_on_notes" not in merged:
        merged["fail_on_notes"] = q["fail_on_notes"][0]
    if "emit_tier_notes" in q and "emit_tier_notes" not in merged:
        merged["emit_tier_notes"] = q["emit_tier_notes"][0]

    is_v65_route = norm.startswith("/v2/ocemi-v65")
    st_code, resp = handle_ocemi_v65_http_audit(
        merged,
        default_emit_tier_notes=is_v65_route,
    )
    fmt = (
        q.get("format", [None])[0]
        or (merged.get("format") if isinstance(merged.get("format"), str) else None)
        or ("sarif" if norm.endswith("/sarif") else "json")
    )
    want_sarif = str(fmt).strip().lower() == "sarif"
    if want_sarif and "sarif_v210" in resp:
        return st_code, "application/sarif+json; charset=utf-8", resp["sarif_v210"]
    resp["endpoint"] = norm
    return st_code, "application/json; charset=utf-8", resp


def handle_ocemi_v65_cloudrun_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    jhdr = {**STRICT_HTTP_HEADERS_V65, "Content-Type": "application/json; charset=utf-8"}

    def _canon_bytes(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        assert_kural3_zero_chr36_v63(txt)
        return txt.encode("utf-8")

    if path in ("/health", "/healthz"):
        if method.upper() != "GET":
            return 405, jhdr, _canon_bytes({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon_bytes(build_ocemi_v65_health_payload(endpoint_path=path))

    if path in OCEMI_CLOUDRUN_GET_HEALTH_PATHS or path in OCEMI_CLOUDRUN_GET_RULES_PATHS:
        if method.upper() != "GET":
            return 405, jhdr, _canon_bytes({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        res_get = dispatch_ocemi_v65_get(path)
        assert res_get is not None
        return res_get[0], jhdr, _canon_bytes(res_get[1])

    if path not in OCEMI_CLOUDRUN_POST_PATHS:
        return 404, jhdr, _canon_bytes({"error": "NOT_FOUND", "path": path, "currency": "USD"})

    if method.upper() != "POST":
        return 405, jhdr, _canon_bytes({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_bytes({"error": "UNSUPPORTED_MEDIA_TYPE", "currency": "USD"})

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V65:
        return 413, jhdr, _canon_bytes({"error": "CONTENT_TOO_LARGE", "currency": "USD"})

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                "currency": "USD",
            }
        )

    try:
        req_obj = strict_rfc8259_json_loads_v65(body_bytes)
    except UnicodeDecodeError:
        return 400, jhdr, _canon_bytes({"error": "BAD_UTF8", "verdict": "REJECT", "currency": "USD"})
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon_bytes(
                {"verdict": "REJECT", "code": "REJECT_RFC8259_STRICT_JSON", "error": clean_msg, "currency": "USD"}
            )
        return 400, jhdr, _canon_bytes({"error": "BAD_JSON", "detail": clean_msg, "verdict": "REJECT", "currency": "USD"})

    dispatched = dispatch_ocemi_v65_post(path, req_obj, query_string=parsed.query)
    assert dispatched is not None
    st_code, ctype, out_obj = dispatched
    out_hdr = {**STRICT_HTTP_HEADERS_V65, "Content-Type": ctype}
    return st_code, out_hdr, _canon_bytes(out_obj)


def build_golden_56_benchmark_v65() -> Tuple[Tuple[str, str, Optional[str], str], ...]:
    extra_16_v64: Tuple[Tuple[str, str, Optional[str], str], ...] = (
        ("TP21-D10a-ctxvar-token-overwrite", "py", "PG-OCEMI-FS04",
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def f(coro):\n    tok = req_ctx.set(1)\n    tok = req_ctx.set(2)\n    try:\n        await coro()\n    finally:\n        req_ctx.reset(tok)\n"),
        ("TP22-D10b-ctxvar-abrupt-finally-return", "py", "PG-OCEMI-FS04",
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def f(coro, v):\n    tok = req_ctx.set(v)\n    try:\n        await coro()\n    finally:\n        return 42\n        req_ctx.reset(tok)\n"),
        ("TP23-D11a-lean-char-quote-then-sorry", "lean", "PG-G73-001",
         "def dq : Char := '\"'\ntheorem incomplete_t (n : Nat) : n = n + 1 := by\n  sorry\n"),
        ("TP24-D11-lean-multiline-guillemet-dup", "lean", "PG-G73-002",
         "namespace NsX\ntheorem\n  \u00abdup_thm\u00bb (n : Nat) : n = n := rfl\ntheorem dup_thm (n : Nat) : n = n := rfl\nend NsX\n"),
        ("TP25-D14a-tuple-unpack-token-overwrite", "py", "PG-OCEMI-FS04",
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def f_unpack(coro):\n    tok = req_ctx.set(1)\n    tok, extra = req_ctx.set(2), 0\n    try:\n        await coro()\n    finally:\n        req_ctx.reset(tok)\n"),
        ("TP26-D14b-dotted-self-ctxvar-leak", "py", "PG-OCEMI-FS04",
         "async def m_leak(self, coro):\n    self.req_ctx.set(1)\n    await coro()\n"),
        ("TP27-D15a-lean-s-interp-sorry-inner", "lean", "PG-G73-001",
         "def sneak : String := s!\"val={(by sorry : Nat)}\"\n"),
        ("TP28-D15b-lean-rawstr-quote-then-sorry", "lean", "PG-G73-001",
         "def rawq : String := r#\"a \" b\"#\ntheorem bad_after_raw : 1 = 2 := by\n  sorry\n"),
        ("TP29-D15c-lean-simp-attr-dup-thm", "lean", "PG-G73-002",
         "namespace NsAttr\n@[simp] theorem dup (n : Nat) : n = n := rfl\ntheorem dup (n : Nat) : n = n := rfl\nend NsAttr\n"),
        ("TN13-D10-lifo-distinct-tokens-reset", "py", None,
         "from contextvars import ContextVar\nreq_ctx = ContextVar('req', default=0)\nasync def ok_lifo(coro):\n    t1 = req_ctx.set(1)\n    try:\n        t2 = req_ctx.set(2)\n        try:\n            await coro()\n        finally:\n            req_ctx.reset(t2)\n    finally:\n        req_ctx.reset(t1)\n"),
        ("TN14-D11b-lean-distinct-namespaces-same-short", "lean", None,
         "namespace NsA\ntheorem helper (n : Nat) : n + 0 = n := Nat.add_zero n\nend NsA\nnamespace NsB\ntheorem helper (n : Nat) : 0 + n = n := Nat.zero_add n\nend NsB\n"),
        ("TN15-D11-lean-char-quote-clean-proof", "lean", None,
         "def dq : Char := '\"'\ntheorem ok_after_dq (n : Nat) : n + 0 = n := Nat.add_zero n\n"),
        ("TN16-D11-lean-prime-identifier-not-char", "lean", None,
         "theorem ok_prime (x x' : Nat) (h : x = x') : x = x' := h\n"),
        ("TN17-D14b-dotted-self-ctxvar-scoped-reset", "py", None,
         "async def m_ok(self, coro, v):\n    tok = self.req_ctx.set(v)\n    try:\n        await coro()\n    finally:\n        self.req_ctx.reset(tok)\n"),
        ("TN18-D15a-lean-s-interp-benign-sorry-text", "lean", None,
         "def msg (n : Nat) : String := s!\"sorry text outside braces {n + 1}\"\ntheorem ok_msg : 2 + 2 = 4 := rfl\n"),
        ("TN19-D15b-lean-rawstr-sorry-inside-literal", "lean", None,
         "def raw_ok : String := r#\"sorry inside raw \" string\"#\ntheorem ok_raw : 3 + 3 = 6 := rfl\n"),
    )
    extra_8_v65: Tuple[Tuple[str, str, Optional[str], str], ...] = (
        ("TP30-D6a-for-loop-backedge-pre-yield-shared-read", "py", "PG-OCEMI-FS01",
         "def outer():\n    shared_x = 10\n    def gen():\n        nonlocal shared_x\n        for _ in range(3):\n            val = shared_x * 2\n            yield val\n    return gen\n"),
        ("TP31-D6a-while-loop-backedge-pre-yield-global-read", "py", "PG-OCEMI-FS01",
         "G_ACC = 1\ndef stream(n):\n    global G_ACC\n    i = 0\n    while i < n:\n        snap = G_ACC + i\n        yield snap\n        i += 1\n"),
        ("TP32-D6b-async-listcomp-shared-global", "py", "PG-OCEMI-FS02",
         "SHARED_BIAS = 4\nasync def collect_biased(astream):\n    global SHARED_BIAS\n    return [elem + SHARED_BIAS async for elem in astream]\n"),
        ("TP33-D6b-async-dictcomp-nonlocal-capture", "py", "PG-OCEMI-FS02",
         "def outer():\n    scale = 3\n    async def build_map(aiter):\n        nonlocal scale\n        return {k: k * scale async for k in aiter}\n    return build_map\n"),
        ("TP34-D6c-augassign-await-post-barrier-unrecoverable", "py", "PG-OCEMI-FS03",
         "SHARED_BAL = 100\nasync def credit(step_coro):\n    global SHARED_BAL\n    SHARED_BAL += await step_coro()\n    ocemi_barrier()\n    return SHARED_BAL\n"),
        ("TP35-D6c-augassign-yield-nonlocal-lost-update", "py", "PG-OCEMI-FS03",
         "def outer():\n    total = 10\n    def accum(seed):\n        nonlocal total\n        total += (yield seed)\n        forget_vars(('total',))\n        return total\n    return accum\n"),
        ("TN20-D6b-async-listcomp-pure-local", "py", None,
         "async def collect_local(astream):\n    scale = 2\n    return [elem * scale async for elem in astream]\n"),
        ("TN21-D6c-atomic-reload-after-await-barrier", "py", None,
         "SHARED_BAL = 100\nasync def credit_safe(step_coro):\n    global SHARED_BAL\n    delta = await step_coro()\n    ocemi_barrier()\n    SHARED_BAL = SHARED_BAL + delta\n    return SHARED_BAL\n"),
    )
    return build_golden_32_benchmark_v63() + extra_16_v64 + extra_8_v65


def evaluate_golden_56_benchmark_v65() -> Dict[str, Any]:
    cases = build_golden_56_benchmark_v65()
    tp = fp = fn = tn = 0
    for cid, kind, exp_rule, src in cases:
        res = (
            audit_ocemi_v65_python_source(src, artifact_uri=f"{cid}.py")
            if kind == "py"
            else audit_lean_g73_v65(src, artifact_uri=f"{cid}.lean")
        )
        rules = [r.rule_id for r in res]
        if exp_rule is not None:
            if exp_rule in rules:
                tp += 1
            else:
                fn += 1
        else:
            if not rules:
                tn += 1
            else:
                fp += 1
    prec = tp / float(tp + fp) if (tp + fp) > 0 else 0.0
    rec = tp / float(tp + fn) if (tp + fn) > 0 else 0.0
    f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0.0 else 0.0
    return {
        "total_cases": len(cases),
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "tn": tn,
        "precision": round(prec, 6),
        "recall": round(rec, 6),
        "f1": round(f1, 6),
    }


def run_sarif_utf16_and_cloudrun_pbt_v65(trials: int = 2500, seed: int = 20261128) -> Dict[str, Any]:
    rng = random.Random(seed)
    alphabet = ["a", "z", "\u00f6", "\u015f", "\u2200", "\u2264", "\U0001f680", "\U0001f9ea"]
    utf16_verified = 0
    for idx in range(trials):
        pad_len = rng.randint(1, 6)
        prefix_chars = "".join(rng.choice(alphabet) for _ in range(pad_len))
        if idx % 2 == 0:
            py_src = (
                "G_VAL = 1\n"
                "def gen():\n"
                "    global G_VAL\n"
                f"    tag = {prefix_chars!r}; yield G_VAL\n"
                "    return G_VAL + len(tag)\n"
            )
            f_list = audit_ocemi_v65_python_source(py_src, artifact_uri="src/utf16_py.py")
            assert len(f_list) == 1 and f_list[0].rule_id == "PG-OCEMI-FS01"
            line4 = py_src.splitlines()[3]
            yield_cp_idx = line4.index("yield G_VAL")
            expected_col_utf16 = utf16_units_len(line4[:yield_cp_idx]) + 1
            assert f_list[0].column == expected_col_utf16
            utf16_verified += 1
        else:
            lean_src = f"/- {prefix_chars} -/ theorem t_bad : 1 = 2 := by sorry\n"
            f_lean = audit_lean_g73_v65(lean_src, artifact_uri="formal/utf16_lean.lean")
            assert len(f_lean) == 1 and f_lean[0].rule_id == "PG-G73-001"
            sorry_cp_idx = lean_src.index("sorry")
            expected_lean_utf16 = utf16_units_len(lean_src[:sorry_cp_idx]) + 1
            assert f_lean[0].column == expected_lean_utf16
            utf16_verified += 1

    dup_payload = b'{"source": "G=1\\ndef g():\\n global G\\n if G>0:\\n  yield G\\n  return G\\n", "source": "def ok(): return 1\\n"}'
    st_dup, _, body_dup = handle_ocemi_v65_cloudrun_http(
        "POST",
        "/v2/ocemi-v65",
        {"Content-Type": "application/json"},
        dup_payload,
    )
    assert st_dup == 422 and body_dup.count(36) == 0

    for idx, rule in enumerate(OCEMI_V65_SARIF_RULES):
        lvl = rule["defaultConfiguration"]["level"]
        props = rule["properties"]
        assert props["precision"] == "very-high"
        if idx in (4, 7):
            assert lvl == "note" and "security-severity" not in props
        else:
            assert lvl == "error" and isinstance(props["security-severity"], str)
            sev = float(props["security-severity"])
            assert 0.1 <= sev <= 10.0

    return {
        "pbt_trials": trials,
        "utf16_regions_verified": utf16_verified,
        "duplicate_json_key_status": st_dup,
        "catalog_rules_verified": len(OCEMI_V65_SARIF_RULES),
        "violation_codes_mapped": len(VIOLATION_TO_RULE_V65),
    }


def run_full_ocemi_v65_self_test(pbt_trials: int = 2500) -> Dict[str, Any]:
    bench56 = evaluate_golden_56_benchmark_v65()
    sarif_pbt = run_sarif_utf16_and_cloudrun_pbt_v65(trials=pbt_trials)
    tier32 = run_differential_tier32_pbt(trials=max(500, pbt_trials // 2))
    cqvs12 = run_creativedc_iai_10op_cqvs_showcase()
    gate6 = verify_pure_ast_6ring_gate_v65(pbt_trials=pbt_trials)
    passed = (
        bench56["tp"] == 35
        and bench56["fp"] == 0
        and bench56["fn"] == 0
        and bench56["tn"] == 21
        and sarif_pbt["utf16_regions_verified"] == pbt_trials
        and sarif_pbt["duplicate_json_key_status"] == 422
        and tier32["semantic_hash_collisions"] == 0
        and cqvs12["creativedc_iai_pool_n12"]["cqvs_1"] >= 7.0
        and gate6["submodular_pockets"] == 0
    )
    out: Dict[str, Any] = {
        "engine_version": ENGINE_VERSION_V65,
        "package_code": PACKAGE_CODE_V65,
        "work_item_id": WORK_ITEM_ID_V65,
        "foundation_episode": FOUNDATION_EPISODE_V593,
        "closed_deadend": CLOSED_DEADEND_V65,
        "verdict": "ACCEPT" if passed else "REJECT",
        "passed": passed,
        "primary_code": "OCEMI_V65_SELFTEST_PASS" if passed else "OCEMI_V65_SELFTEST_FAIL",
        "violations": [] if passed else ["OCEMI_V65_SELFTEST_FAIL"],
        "golden_56_benchmark": bench56,
        "sarif_utf16_and_cloudrun_pbt": sarif_pbt,
        "tier32_arity_partial_ssa": tier32,
        "creativedc_iai_cqvs_12op": cqvs12,
        "pure_ast_6ring_gate": gate6,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v63(canon)
    out["merkle_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return out


class OcEmiV65CloudRunHTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        cl_raw = self.headers.get("Content-Length", "0")
        try:
            cl = max(0, int(cl_raw))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl, MAX_HTTP_BODY_BYTES_V65 + 1)) if cl > 0 else b""
        st, hdrs, payload = handle_ocemi_v65_cloudrun_http(
            method, self.path, dict(self.headers.items()), body
        )
        self.send_response(st)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def serve_ocemi_v65_cloudrun_http(host: str = "0.0.0.0", port: int = 8080) -> None:
    srv = ThreadingHTTPServer((host, port), OcEmiV65CloudRunHTTPHandler)
    srv.serve_forever()


if __name__ == "__main__":
    rep = run_full_ocemi_v65_self_test(pbt_trials=2500)
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v63(txt)
    print(txt)
