# SPDX-License-Identifier: MIT
"""ProofGate G90 v2.0.0 Hardened CLI & OASIS SARIF v2.1.0 Gate Adapter.

Bridges vitrin/proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py
(VERA-TN trust-boundary, RefactorPlatform AST chunking, COI-Reachability
deduplicated cleanup, Pure-AST zero-call 6-ring gate, Schur-PSD Vendi, and
canonical SARIF URI sanitizer) into the `proofgate check-g90-v2` CLI subcommand
and GitHub Action runner with strict OASIS SARIF v2.1.0 export.

Zero external runtime dependencies (Python stdlib only). Zero ASCII-36.
"""
from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Tuple

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent
_VITRIN_FILE = _REPO_ROOT / "vitrin" / "proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py"


def _load_g90_v2_module() -> Any:
    mod_name = "proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    try:
        from vitrin import proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate as mod
        return mod
    except ImportError:
        pass
    if _VITRIN_FILE.is_file():
        spec = importlib.util.spec_from_file_location(mod_name, _VITRIN_FILE)
        if spec is not None and spec.loader is not None:
            mod = importlib.util.module_from_spec(spec)
            sys.modules[mod_name] = mod
            spec.loader.exec_module(mod)
            return mod
    raise ImportError(f"Cannot locate G90 v2 core module at {_VITRIN_FILE}")


_G90_V2 = _load_g90_v2_module()

GATE_VERSION: str = str(_G90_V2.GATE_VERSION)
SCORE_MIN: int = int(_G90_V2.SCORE_MIN)
SCORE_LOCK80: int = int(_G90_V2.SCORE_LOCK80)
SCORE_MAX: int = int(_G90_V2.SCORE_MAX)
DEFAULT_G90_V2_ARTIFACT_URI = "vitrin/proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py"

G90_V2_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-G90-V2-VERATN",
        "name": "ProofGateG90V2VeraTnTrustBoundary",
        "shortDescription": {"text": "VERA-TN trust-boundary AST separation or deterministic tie-break violation."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2609.27386v1",
    },
    {
        "id": "PG-G90-V2-REFACTOR",
        "name": "ProofGateG90V2RefactorChunking",
        "shortDescription": {"text": "RefactorPlatform AST chunking fidelity or symbol propagation violation."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2609.04898v2",
    },
    {
        "id": "PG-G90-V2-COI",
        "name": "ProofGateG90V2CoiReachabilityCleanup",
        "shortDescription": {"text": "COI-Reachability numerator preservation, deduplication, or proof-flag violation."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://arxiv.org/abs/2610.17449v1",
    },
    {
        "id": "PG-G90-V2-PURE-AST",
        "name": "ProofGateG90V2PureAstZeroCall",
        "shortDescription": {"text": "Pure-AST zero-call 6-ring gate integrity or EvilInt defense violation."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
    {
        "id": "PG-G90-V2-VENDI",
        "name": "ProofGateG90V2SchurPsdVendi",
        "shortDescription": {"text": "Fail-closed Schur-Hadamard PSD Vendi diversity or matrix validity violation."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
    {
        "id": "PG-G90-V2-SARIF-URI",
        "name": "ProofGateG90V2SarifUriSanitizer",
        "shortDescription": {"text": "Unsafe or non-canonical SARIF v2.1.0 artifact relative URI rejected."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
    {
        "id": "PG-G90-V2-CERT-BLOCKED",
        "name": "ProofGateG90V2CertificationBlocked",
        "shortDescription": {"text": "ProofGate G90 v2.0.0 6-ring supermodular gate blocked certification."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
    {
        "id": "PG-G90-V2-INPUT-INVALID",
        "name": "ProofGateG90V2InvalidBundleInput",
        "shortDescription": {"text": "Malformed, missing, or policy-violating G90 v2 JSON bundle input."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
    },
)


def _clean_chr36(text: str) -> str:
    if chr(36) not in text:
        return text
    return text.replace(chr(36) + "schema", "sarif_schema_uri").replace(chr(36), "USD_")


def build_g90_v2_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean OpenTitan AES bundle certified by ProofGate G90 v2.0.0."""
    return {
        "veratn_source": (
            "def rank_paths(requests, candidates):\n"
            "    scored = [(r.priority * 10 - c.latency, -c.latency, c.id) for r in requests for c in candidates]\n"
            "    return sorted(scored, reverse=True)\n"
        ),
        "refactor_chunks": [
            "def compute_route_score(priority, latency):\n    return priority * 100 - latency\n",
            "class RouteSpec:\n    def label(self):\n        return 'ok'\n",
        ],
        "renamed_symbols": {"old_route_score": "compute_route_score"},
        "target_files": {
            "router.py": "def dispatch():\n    return compute_route_score(5, 2)\n",
            "caller.py": "x = compute_route_score(10, 1)\n",
        },
        "coi_target_expr": "aes_key_valid and not round_stall and knob_mode == 3",
        "hits_before": 241,
        "hits_after_cleanup": 241,
        "simulator_confirmed_added_hits": 20,
        "raw_denom": 271,
        "unreachable_proofs": [["bin_unreach_1", True], ["bin_unreach_2", True]],
        "ast_feature_vectors": [
            [1.0, 0.1, 0.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.1, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.1, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, 0.1, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.1],
            [0.1, 0.0, 0.0, 0.0, 0.0, 1.0],
        ],
        "coi_feature_vectors": [
            [1.0, 0.2, 0.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.2, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0, 0.2, 0.0],
            [0.2, 0.0, 0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.2],
            [0.0, 0.2, 0.0, 0.0, 0.0, 1.0],
        ],
        "sarif_artifact_uri": DEFAULT_G90_V2_ARTIFACT_URI,
        "tie_break_latencies": [[100, 4], [100, 7], [90, 2]],
    }


def build_g90_v2_adversarial_demo_bundle() -> Dict[str, Any]:
    """Adversarial bundle exercising G90-V1-D1..D6 exploits (must fail closed)."""
    return {
        "veratn_source": (
            "def hijack(allocator):\n"
            "    alias = allocator\n"
            "    alias.clear()\n"
            "    return alias\n"
        ),
        "refactor_chunks": ["# empty comment chunk\n", "def broken(:"],
        "renamed_symbols": {"old_route_score": "compute_route_score"},
        "target_files": {
            "router.py": "def old_route_score(a, b):\n    return a + b\n",
        },
        "coi_target_expr": "aes_key_valid and not round_stall",
        "hits_before": 241,
        "hits_after_cleanup": 240,
        "simulator_confirmed_added_hits": 10,
        "raw_denom": 271,
        "unreachable_proofs": [["dup_bin", True], ["dup_bin", True]],
        "ast_feature_vectors": [[0.0, 0.0], [1.0, 0.0]],
        "coi_feature_vectors": [[1.0, 0.0], [1.0, 0.0]],
        "sarif_artifact_uri": "../escape//evil.py",
        "tie_break_latencies": [[80, 5], [100, 2]],
    }


def _normalize_pairs(raw: Any, field_name: str) -> List[Tuple[Any, Any]]:
    if not isinstance(raw, list):
        raise ValueError(f"Field {field_name!r} must be a JSON array")
    out: List[Tuple[Any, Any]] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise ValueError(f"Field {field_name!r}[{idx}] must be a 2-element array")
        out.append((item[0], item[1]))
    return out


def audit_g90_v2_bundle(
    bundle: Mapping[str, Any],
    *,
    default_uri: str = DEFAULT_G90_V2_ARTIFACT_URI,
) -> Dict[str, Any]:
    """Audit a G90 v2.0.0 JSON bundle and return a deterministic CLI/SARIF result dict."""
    if not isinstance(bundle, Mapping):
        raise ValueError("G90 v2 bundle must be a JSON object")

    required_keys = (
        "veratn_source",
        "refactor_chunks",
        "renamed_symbols",
        "target_files",
        "coi_target_expr",
        "hits_before",
        "hits_after_cleanup",
        "simulator_confirmed_added_hits",
        "raw_denom",
        "unreachable_proofs",
        "ast_feature_vectors",
        "coi_feature_vectors",
    )
    missing = [k for k in required_keys if k not in bundle]
    if missing:
        raise ValueError(f"Missing required G90 v2 bundle field(s): {missing}")

    if not isinstance(bundle["renamed_symbols"], Mapping):
        raise ValueError("Field 'renamed_symbols' must be a JSON object")
    if not isinstance(bundle["target_files"], Mapping):
        raise ValueError("Field 'target_files' must be a JSON object")
    if not isinstance(bundle["refactor_chunks"], list):
        raise ValueError("Field 'refactor_chunks' must be a JSON array")
    if not isinstance(bundle["ast_feature_vectors"], list) or not isinstance(bundle["coi_feature_vectors"], list):
        raise ValueError("Fields 'ast_feature_vectors' and 'coi_feature_vectors' must be JSON arrays")

    unreachable_pairs = _normalize_pairs(bundle["unreachable_proofs"], "unreachable_proofs")
    if "tie_break_latencies" in bundle:
        tie_pairs = _normalize_pairs(bundle["tie_break_latencies"], "tie_break_latencies")
    else:
        tie_pairs = _normalize_pairs([[100, 4], [100, 7], [90, 2]], "tie_break_latencies")
    if "sarif_artifact_uri" in bundle:
        raw_uri_val = bundle["sarif_artifact_uri"]
        if not isinstance(raw_uri_val, str):
            raise ValueError("Field 'sarif_artifact_uri' must be a JSON string")
        artifact_uri = raw_uri_val
    else:
        artifact_uri = default_uri

    report = _G90_V2.evaluate_g90_v2_certification(
        veratn_source=bundle["veratn_source"],
        refactor_chunks=bundle["refactor_chunks"],
        renamed_symbols=bundle["renamed_symbols"],
        target_files=bundle["target_files"],
        coi_target_expr=bundle["coi_target_expr"],
        hits_before=bundle["hits_before"],
        hits_after_cleanup=bundle["hits_after_cleanup"],
        simulator_confirmed_added_hits=bundle["simulator_confirmed_added_hits"],
        raw_denom=bundle["raw_denom"],
        unreachable_proofs=unreachable_pairs,
        ast_feature_vectors=bundle["ast_feature_vectors"],
        coi_feature_vectors=bundle["coi_feature_vectors"],
        sarif_artifact_uri=artifact_uri,
        tie_break_latencies=tie_pairs,
    )

    findings: List[Dict[str, Any]] = []
    violations: List[str] = []

    for v in report.veratn.violations:
        code = "PG-G90-V2-VERATN"
        violations.append(f"{code}:{v}")
        findings.append({"rule_id": code, "code": code, "level": "error", "line": 1, "column": 1, "message": f"VERA-TN trust-boundary violation: {v}"})

    if report.refactor.truncated_chunks > 0 or report.refactor.empty_chunks > 0:
        code = "PG-G90-V2-REFACTOR"
        msg = (
            f"RefactorPlatform chunking violation: truncated={report.refactor.truncated_chunks}, "
            f"empty={report.refactor.empty_chunks}"
        )
        violations.append(f"{code}:chunk_fidelity")
        findings.append({"rule_id": code, "code": code, "level": "error", "line": 1, "column": 1, "message": msg})
    for orph in report.refactor.orphaned_references:
        code = "PG-G90-V2-REFACTOR"
        violations.append(f"{code}:{orph}")
        findings.append({"rule_id": code, "code": code, "level": "error", "line": 1, "column": 1, "message": f"RefactorPlatform symbol propagation violation: {orph}"})

    for v in report.coi.violations:
        code = "PG-G90-V2-COI"
        violations.append(f"{code}:{v}")
        findings.append({"rule_id": code, "code": code, "level": "error", "line": 1, "column": 1, "message": f"COI-Reachability cleanup violation: {v}"})

    if report.rings[3] < 60:
        code = "PG-G90-V2-PURE-AST"
        violations.append(code)
        findings.append({"rule_id": code, "code": code, "level": "error", "line": 1, "column": 1, "message": "Pure-AST zero-call ring check failed"})

    for v in report.vendi.violations:
        code = "PG-G90-V2-VENDI"
        violations.append(f"{code}:{v}")
        findings.append({"rule_id": code, "code": code, "level": "error", "line": 1, "column": 1, "message": f"Schur-PSD Vendi violation: {v}"})
    if not report.vendi.violations and (not report.vendi.psd_valid or report.vendi.vs2 < 2.50):
        code = "PG-G90-V2-VENDI"
        violations.append(f"{code}:psd_or_vs2_floor")
        findings.append({
            "rule_id": code,
            "code": code,
            "level": "error",
            "line": 1,
            "column": 1,
            "message": f"Schur-PSD Vendi floor violation: psd_valid={report.vendi.psd_valid}, vs2={report.vendi.vs2}",
        })

    if not report.sarif_uri_safe:
        code = "PG-G90-V2-SARIF-URI"
        violations.append(code)
        findings.append({
            "rule_id": code,
            "code": code,
            "level": "error",
            "line": 1,
            "column": 1,
            "message": "Unsafe or non-canonical SARIF v2.1.0 artifact URI blocked",
        })

    if not report.certified:
        code = "PG-G90-V2-CERT-BLOCKED"
        violations.append(code)
        findings.append({
            "rule_id": code,
            "code": code,
            "level": "error",
            "line": 1,
            "column": 1,
            "message": f"ProofGate G90 v2 blocked certification: score={report.gate_score_bps} bps",
        })

    verdict = "ACCEPT" if report.certified else "REJECT"
    primary_code = "G90_V2_CERTIFIED" if report.certified else (findings[0]["rule_id"] if findings else "PG-G90-V2-CERT-BLOCKED")
    safe_uri = artifact_uri if report.sarif_uri_safe else "invalid_uri_blocked"

    return {
        "gate_version": report.gate_version,
        "verdict": verdict,
        "passed": bool(report.certified),
        "certified": bool(report.certified),
        "primary_code": primary_code,
        "rings": list(report.rings),
        "gate_score_bps": int(report.gate_score_bps),
        "sarif_uri_safe": bool(report.sarif_uri_safe),
        "artifact_uri": safe_uri,
        "receipt_sha256": report.receipt_sha256,
        "violations": violations,
        "findings": findings,
        "veratn": {
            "score": report.veratn.score,
            "trust_boundary_intact": report.veratn.trust_boundary_intact,
            "tie_break_deterministic": report.veratn.tie_break_deterministic,
            "tracked_aliases": list(report.veratn.tracked_aliases),
            "violations": list(report.veratn.violations),
        },
        "refactor": {
            "score": report.refactor.score,
            "ast_chunk_fidelity_pct": report.refactor.ast_chunk_fidelity_pct,
            "symbol_propagation_pct": report.refactor.symbol_propagation_pct,
            "truncated_chunks": report.refactor.truncated_chunks,
            "empty_chunks": report.refactor.empty_chunks,
            "orphaned_references": list(report.refactor.orphaned_references),
        },
        "coi": {
            "score": report.coi.score,
            "numerator_preserved": report.coi.numerator_preserved,
            "raw_hits": report.coi.raw_hits,
            "raw_denom": report.coi.raw_denom,
            "proved_unreachable": report.coi.proved_unreachable,
            "duplicate_bins_rejected": report.coi.duplicate_bins_rejected,
            "effective_denom": report.coi.effective_denom,
            "raw_coverage_pct": report.coi.raw_coverage_pct,
            "effective_coverage_pct": report.coi.effective_coverage_pct,
            "mapped_knobs": list(report.coi.mapped_knobs),
            "violations": list(report.coi.violations),
        },
        "vendi": {
            "score": report.vendi.score,
            "vs1": report.vendi.vs1,
            "vs2": report.vendi.vs2,
            "min_eig": report.vendi.min_eig,
            "diag_max_err": report.vendi.diag_max_err,
            "psd_valid": report.vendi.psd_valid,
            "eigenvalues": list(report.vendi.eigenvalues),
            "violations": list(report.vendi.violations),
        },
        "currency": "USD",
        "chr36": 0,
    }


def run_g90_v2_benchmark_report() -> Dict[str, Any]:
    """Run the canonical OpenTitan AES + Entropy Source G90 v2.0.0 benchmark."""
    bench = _G90_V2.run_canonical_benchmark_v2()
    aes = bench["opentitan_aes"]
    ent = bench["entropy_source"]
    all_ok = bool(aes.get("certified") and ent.get("certified"))
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    if not aes.get("certified"):
        violations.append("PG-G90-V2-CERT-BLOCKED:opentitan_aes")
        findings.append({
            "rule_id": "PG-G90-V2-CERT-BLOCKED",
            "code": "PG-G90-V2-CERT-BLOCKED",
            "level": "error",
            "line": 1,
            "column": 1,
            "message": f"OpenTitan AES benchmark blocked: score={aes.get('gate_score_bps')} bps",
        })
    if not ent.get("certified"):
        violations.append("PG-G90-V2-CERT-BLOCKED:entropy_source")
        findings.append({
            "rule_id": "PG-G90-V2-CERT-BLOCKED",
            "code": "PG-G90-V2-CERT-BLOCKED",
            "level": "error",
            "line": 1,
            "column": 1,
            "message": f"Entropy Source benchmark blocked: score={ent.get('gate_score_bps')} bps",
        })
    return {
        "gate_version": str(bench.get("gate_version", GATE_VERSION)),
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "passed": all_ok,
        "certified": all_ok,
        "primary_code": "G90_V2_BENCHMARK_CERTIFIED" if all_ok else "PG-G90-V2-CERT-BLOCKED",
        "artifact_uri": DEFAULT_G90_V2_ARTIFACT_URI,
        "gate_score_bps": min(int(aes.get("gate_score_bps", 0)), int(ent.get("gate_score_bps", 0))),
        "receipt_sha256": str(aes.get("receipt_sha256", "")),
        "opentitan_aes": {
            **aes,
            "rings": list(aes.get("rings", ())),
        },
        "entropy_source": {
            **ent,
            "rings": list(ent.get("rings", ())),
        },
        "violations": violations,
        "findings": findings,
        "currency": "USD",
        "chr36": 0,
    }


def export_g90_v2_sarif_v210(
    result: Mapping[str, Any],
    *,
    artifact_uri: Optional[str] = None,
) -> Dict[str, Any]:
    """Export a strict OASIS SARIF v2.1.0 document (zero chr(36), sanitized relative URIs)."""
    raw_uri = artifact_uri if artifact_uri is not None else str(result.get("artifact_uri", DEFAULT_G90_V2_ARTIFACT_URI))
    safe_uri = raw_uri if _G90_V2.is_safe_sarif_uri_v2(raw_uri) else "invalid_uri_blocked"
    accepted = bool(result.get("verdict") == "ACCEPT")
    sarif_results: List[Dict[str, Any]] = []
    for finding in result.get("findings", ()):
        if not isinstance(finding, Mapping):
            continue
        rule_id = _clean_chr36(str(finding.get("rule_id") or finding.get("code") or "PG-G90-V2-CERT-BLOCKED"))
        msg = _clean_chr36(str(finding.get("message") or rule_id))
        level = str(finding.get("level", "error"))
        if level not in ("error", "warning", "note"):
            level = "error"
        line = int(finding.get("line", 1)) if type(finding.get("line", 1)) is int and int(finding.get("line", 1)) >= 1 else 1
        col = int(finding.get("column", 1)) if type(finding.get("column", 1)) is int and int(finding.get("column", 1)) >= 1 else 1
        sarif_results.append({
            "ruleId": rule_id,
            "level": level,
            "message": {"text": msg},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": safe_uri},
                        "region": {"startLine": line, "startColumn": col},
                    }
                }
            ],
        })

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G90-v2",
                        "version": str(result.get("gate_version", GATE_VERSION)),
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(G90_V2_SARIF_RULES),
                    }
                },
                "invocations": [
                    {
                        "executionSuccessful": accepted,
                        "exitCode": 0 if accepted else 1,
                        "properties": {
                            "verdict": str(result.get("verdict", "REJECT")),
                            "primary_code": _clean_chr36(str(result.get("primary_code", "PG-G90-V2-CERT-BLOCKED"))),
                            "gate_score_bps": int(result.get("gate_score_bps", 0)),
                            "receipt_sha256": str(result.get("receipt_sha256", "")),
                            "currency": "USD",
                            "chr36": 0,
                        },
                    }
                ],
                "results": sarif_results,
                "properties": {
                    "receipt_sha256": str(result.get("receipt_sha256", "")),
                    "gate_score_bps": int(result.get("gate_score_bps", 0)),
                    "rings": list(result.get("rings", ())),
                    "currency": "USD",
                    "chr36": 0,
                },
            }
        ],
    }
    raw_check = json.dumps(sarif_doc, ensure_ascii=False)
    if chr(36) in raw_check:
        raise ValueError("KURAL-3 violation: ASCII-36 byte detected in SARIF v2.1.0 output")
    return sarif_doc
