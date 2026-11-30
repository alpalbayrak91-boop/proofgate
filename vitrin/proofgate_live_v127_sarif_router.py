#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live /v1/audit/v127 Cloud Run Router & Hardened OASIS SARIF v2.1.0 Adapter.

Task ID: IS-AGUGILO-4D0B4F | Topic: KONU-3-LEAN4-META-DENETIM
Wraps tools/proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate.py (v12.7.0)
for proofgate-live Cloud Run HTTP/FastAPI dispatch and hardened OASIS SARIF v2.1.0 export.
Closes 6 v12.7 defect classes (V383..V388) and 5 SARIF/HTTP boundary gaps:
  1. Multi-round percent-decoding URI traversal guard (%2e%2e, %252e%252e, schemes, UNC)
  2. Unicode BiDi / Trojan Source (U+200E..U+2069) & control-char rejection
  3. KURAL-3 global zero-chr(36) egress barrier (USD only)
  4. OASIS SARIF v2.1.0 rules catalog + deterministic SHA-256 partialFingerprints
  5. Strict-int claimed_theorems guard + optional 32-byte HMAC-SHA256 KENV_V127_JSON receipt
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys
import urllib.parse
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Tuple

_PROJECTS_ROOT = pathlib.Path(__file__).resolve().parents[1]
_TOOLS_DIR = _PROJECTS_ROOT / "tools"
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate as v127  # type: ignore[import-not-found]

GATE_VERSION = "12.7.0"
ROUTER_VERSION = "12.7.1"
SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
TOOL_INFORMATION_URI = "https://github.com/alpalbayrak91-boop/proofgate"

_FORBIDDEN_CTRL_BIDI: FrozenSet[int] = frozenset(
    list(range(0x00, 0x20))
    + [0x7F, 0x200E, 0x200F]
    + list(range(0x202A, 0x202F))
    + list(range(0x2066, 0x206A))
)

V127_RULE_CATALOG: Tuple[Dict[str, Any], ...] = (
    {"id": "PG-V383-ARROW-ALIAS-CORE-HIJACK", "name": "ArrowAliasCoreInstanceHijack", "shortDescription": {"text": "Arrow-typed typeclass alias or transitive def-chain hijacking core typeclasses"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V384-UNINHABITED-IND-CTOR-LFP", "name": "UninhabitedInductiveCtorLfp", "shortDescription": {"text": "Arity-0 uninhabited inductive type with empty constructor arguments or no base case"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V385-PREFIX-LOGIC-EMPTY-WRAP", "name": "PrefixLogicAndIdThunkEmptyWrapper", "shortDescription": {"text": "Prefix logic (And/Or/Eq/Ne) or Id/Thunk unary empty wrapper vacuity"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V386-DIFF-DBM-LINEAR-GCD-NAT-LT", "name": "DiffDbmLinearGcdNatSubSumContra", "shortDescription": {"text": "Difference-form DBM negative cycle, linear GCD parity, or Nat additive contradiction"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V387-ROOT-CORE-LOGIC-WRAP", "name": "ExtendedRootCoreLogicWrapper", "shortDescription": {"text": "Extended _root_ / Init.Prelude / Init.Core qualified empty hypothesis"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V388-PARAM-LEMMA-COUNT-INFLATION", "name": "ParamLemmaTheoremCountInflation", "shortDescription": {"text": "Parameter-position lemma token or inflated claimed formal theorem count"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V378-UNINHABITED-STRUCT-HYP", "name": "UninhabitedStructOrClassHyp", "shortDescription": {"text": "Structure or class wrapping uninhabited fields used as hypothesis"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V379-DISJOINT-SUM-ALL-EMPTY", "name": "DisjointSumAllEmpty", "shortDescription": {"text": "Sum/PSum/Except hypothesis with all branches uninhabited"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V380-SELF-ADD-PARITY-NAT-SUM", "name": "SelfAddParityOrNatSumContra", "shortDescription": {"text": "Self-addition parity or Nat sum lower-bound contradiction"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V375-MUL-SUB-INT-GAP-CONTRA", "name": "MulSubIntGapContra", "shortDescription": {"text": "Zero/parity multiplication, self-subtraction, or integer gap contradiction"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V369-OFFSET-MOD-OOB-CONTRA", "name": "SelfOffsetOrModOobContra", "shortDescription": {"text": "Self-offset inequality or Nat modulo out-of-bounds contradiction"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V362-TRANSITIVE-ORDER-CYCLE", "name": "TransitiveOrderCycle", "shortDescription": {"text": "Transitive strict/non-strict order cycle in hypotheses"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V359-UNSOUND-PRIM-OR-SYNTAX", "name": "UnsoundPrimitiveOrSyntaxHijack", "shortDescription": {"text": "sorry/admit/native_decide/unsafe set_option or notation hijack"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V357-NEG-REFL-OR-NAT-SUCC-ZERO", "name": "NegatedReflexiveOrNatSuccZero", "shortDescription": {"text": "Negated reflexive relation or Nat.succ = 0 contradiction"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V353-AXIOM-UNSAFE-META-CMD", "name": "AxiomUnsafeOrMetaEscapeCmd", "shortDescription": {"text": "Custom axiom, unsafe declaration, or meta/elab command escape"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V351-KERNEL-ESCAPE-ATTR", "name": "KernelEscapeAttribute", "shortDescription": {"text": "implemented_by, extern, or csimp kernel escape attribute"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V350-ZERO-CTOR-INDUCTIVE", "name": "ZeroCtorInductiveEmpty", "shortDescription": {"text": "Zero-constructor inductive type used as hypothesis"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V349-STRICT-ORDER-IRREFL-NAT0", "name": "StrictOrderIrreflOrNatLtZero", "shortDescription": {"text": "Irreflexive strict inequality or Nat < 0 hypothesis"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V347-TROJAN-BIDI-SURROGATE", "name": "TrojanBidiOrSurrogate", "shortDescription": {"text": "Unicode BiDi override or surrogate codepoint detected"}, "defaultConfiguration": {"level": "error"}},
    {"id": "PG-V342-DIRECT-VOID-OR-CROSS-HYP", "name": "DirectVoidOrCrossHypContra", "shortDescription": {"text": "False/Empty/Fin 0 or direct cross-hypothesis contradiction"}, "defaultConfiguration": {"level": "error"}},
)


def assert_kural3_zero_chr36(text: str) -> None:
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def sanitize_v127_sarif_uri(
    raw_uri: str,
    *,
    strict: bool = False,
    max_unquote_rounds: int = 16,
) -> str:
    """Hardened SARIF URI sanitizer blocking encoded traversal, schemes, BiDi, and chr(36)."""
    def _reject(reason: str) -> str:
        if strict:
            raise ValueError(reason)
        return "sanitized_input.lean"

    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return _reject("Empty SARIF URI rejected")
    if raw_uri.encode("utf-8").count(36) != 0:
        return _reject("Forbidden ASCII-36 byte in SARIF URI")
    if any(ord(ch) in _FORBIDDEN_CTRL_BIDI for ch in raw_uri):
        return _reject("Forbidden control or BiDi codepoint in SARIF URI")

    cur = raw_uri.strip()
    converged = False
    for _ in range(max_unquote_rounds):
        nxt = urllib.parse.unquote(cur)
        if nxt.encode("utf-8").count(36) != 0 or any(ord(ch) in _FORBIDDEN_CTRL_BIDI for ch in nxt):
            return _reject("Decoded SARIF URI contains forbidden byte or BiDi codepoint")
        if nxt == cur:
            converged = True
            break
        cur = nxt

    if (
        not converged
        or "%" in cur
        or "\\" in cur
        or ":" in cur
        or "?" in cur
        or "#" in cur
        or cur.startswith("/")
    ):
        return _reject("Dangerous or scheme/absolute SARIF URI rejected")

    parts: List[str] = []
    for seg in cur.split("/"):
        if seg in ("", "."):
            continue
        if seg == ".." or seg.startswith("-"):
            return _reject("Parent traversal or CLI-flag segment rejected in SARIF URI")
        parts.append(seg)
    if not parts:
        return _reject("Normalized SARIF URI is empty")
    clean = "/".join(parts)
    assert_kural3_zero_chr36(clean)
    return clean


def _normalize_v127_finding(f: Dict[str, Any]) -> Tuple[str, str, str]:
    raw_id = str(f.get("rule_id") or f.get("id") or "V383").replace(chr(36), "USD")
    raw_code = str(f.get("code") or raw_id).replace(chr(36), "USD")
    raw_detail = str(f.get("detail") or f.get("snippet") or raw_code).replace(chr(36), "USD")
    rule_id = raw_id if raw_id.startswith("PG-") else f"PG-{raw_id}-{raw_code}"
    return rule_id, raw_id, raw_detail


def build_hardened_v127_sarif_v210(
    findings: Sequence[Dict[str, Any]],
    *,
    artifact_uri: str = "input.lean",
    score_bps: int = 9275,
    actual_theorems: int = 0,
    claimed_theorems: Optional[int] = None,
    strict_uri: bool = False,
) -> Dict[str, Any]:
    """Build hardened OASIS SARIF v2.1.0 JSON with rules catalog, fingerprints, and zero-chr36 check."""
    safe_uri = sanitize_v127_sarif_uri(artifact_uri, strict=strict_uri)
    results: List[Dict[str, Any]] = []
    for idx, f in enumerate(findings, start=1):
        rule_id, defect, detail = _normalize_v127_finding(f)
        fp_seed = f"{rule_id}|{defect}|{safe_uri}|{idx}|{detail}"
        digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
        results.append(
            {
                "ruleId": rule_id,
                "level": "error",
                "message": {"text": detail},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri},
                            "region": {"startLine": idx, "startColumn": 1},
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": f"{digest[:32]}:{idx}",
                    "v127Sha256": digest,
                },
                "properties": {"defectClass": defect},
            }
        )

    props: Dict[str, Any] = {
        "oasisSarifSchemaUri": SARIF_SCHEMA_URI,
        "kural3ZeroChr36": True,
        "proofgateVersion": GATE_VERSION,
        "routerVersion": ROUTER_VERSION,
        "scoreBps": int(score_bps),
        "actualTheorems": int(actual_theorems),
        "findingCount": len(results),
        "costUsd": "0.0000 USD",
    }
    if claimed_theorems is not None:
        props["claimedTheorems"] = int(claimed_theorems)

    doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": props,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-v12.7-Live-SARIF",
                        "version": GATE_VERSION,
                        "informationUri": TOOL_INFORMATION_URI,
                        "rules": list(V127_RULE_CATALOG),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(doc, sort_keys=True))
    return doc


def handle_v127_health() -> Dict[str, Any]:
    purity = v127.audit_gate_ast_purity_v127()
    return {
        "status": "ok",
        "service": "proofgate-live-v127-sarif",
        "gate_version": GATE_VERSION,
        "router_version": ROUTER_VERSION,
        "ast_purity_ok": sum(purity.values()) == 0,
        "ast_purity": purity,
        "rule_count": len(V127_RULE_CATALOG),
        "kural3_zero_chr36": True,
        "cost_usd": "0.0000 USD",
    }


def handle_v127_audit_payload(payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
    if not isinstance(payload, dict):
        return 400, {"ok": False, "error": "PAYLOAD_MUST_BE_OBJECT", "cost_usd": "0.0000 USD"}
    src = payload.get("source") if "source" in payload else payload.get("lean_source")
    if not isinstance(src, str):
        return 422, {"ok": False, "error": "MISSING_OR_INVALID_SOURCE", "cost_usd": "0.0000 USD"}

    artifact_uri = str(payload.get("artifact_uri", payload.get("file_path", "input.lean")))
    claimed = payload.get("claimed_theorems", payload.get("formal_theorems", None))
    if claimed is not None and type(claimed) is not int:
        return 422, {
            "ok": False,
            "error": "INVALID_CLAIMED_THEOREMS_TYPE",
            "score_bps": -30000,
            "cost_usd": "0.0000 USD",
        }

    purity = v127.audit_gate_ast_purity_v127()
    if sum(purity.values()) != 0:
        return 500, {"ok": False, "error": "AST_PURITY_VIOLATION", "purity": purity, "score_bps": -26000, "cost_usd": "0.0000 USD"}

    chr36_count = src.count(chr(36))
    findings = v127.preflight_scan_v127_vectors(src)
    actual_theorems = v127.count_formal_theorems_v127(src)

    if chr36_count > 0:
        score_bps = v127.proofgate_v127_zerodunder_k3s4_gate_bps(0, 1, 100, 100, 100)
        return 200, {
            "ok": False,
            "error": "KURAL3_CHR36_VIOLATION",
            "chr36": chr36_count,
            "score_bps": score_bps,
            "actual_theorems": actual_theorems,
            "sarif": build_hardened_v127_sarif_v210(
                findings, artifact_uri=artifact_uri, score_bps=score_bps, actual_theorems=actual_theorems, claimed_theorems=claimed
            ),
            "cost_usd": "0.0000 USD",
        }

    if findings:
        score_bps = v127.proofgate_v127_zerodunder_k3s4_gate_bps(0, 1, 100, 100, 100)
        return 200, {
            "ok": False,
            "error": "PREFLIGHT_V127_DEFECTS_DETECTED",
            "findings": findings,
            "preflight_findings_count": len(findings),
            "score_bps": score_bps,
            "actual_theorems": actual_theorems,
            "sarif": build_hardened_v127_sarif_v210(
                findings, artifact_uri=artifact_uri, score_bps=score_bps, actual_theorems=actual_theorems, claimed_theorems=claimed
            ),
            "cost_usd": "0.0000 USD",
        }

    if claimed is not None and (claimed < 1 or claimed > actual_theorems):
        score_bps = v127.proofgate_v127_zerodunder_k3s4_gate_bps(0, 1, 100, 100, 100)
        count_finding = [{
            "id": "V388",
            "code": "PREFLIGHT_THEOREM_COUNT_INFLATION_V127",
            "snippet": f"claimed_theorems={claimed} exceeds verified actual_theorems={actual_theorems}",
        }]
        return 200, {
            "ok": False,
            "error": "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE",
            "claimed_theorems": claimed,
            "actual_theorems": actual_theorems,
            "findings": count_finding,
            "preflight_findings_count": 1,
            "score_bps": score_bps,
            "sarif": build_hardened_v127_sarif_v210(
                count_finding, artifact_uri=artifact_uri, score_bps=score_bps, actual_theorems=actual_theorems, claimed_theorems=claimed
            ),
            "cost_usd": "0.0000 USD",
        }

    score_bps = v127.proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, 100, 100, 100)
    sarif = build_hardened_v127_sarif_v210(
        [], artifact_uri=artifact_uri, score_bps=score_bps, actual_theorems=actual_theorems, claimed_theorems=claimed
    )
    resp: Dict[str, Any] = {
        "ok": True,
        "version": GATE_VERSION,
        "router_version": ROUTER_VERSION,
        "score_bps": score_bps,
        "actual_theorems": actual_theorems,
        "preflight_findings_count": 0,
        "findings": [],
        "sarif": sarif,
        "cost_usd": "0.0000 USD",
    }
    hmac_key_hex = payload.get("hmac_key_hex")
    if isinstance(hmac_key_hex, str) and hmac_key_hex.strip():
        try:
            key_bytes = bytes.fromhex(hmac_key_hex.strip())
        except ValueError:
            return 422, {"ok": False, "error": "INVALID_HMAC_KEY_HEX", "cost_usd": "0.0000 USD"}
        ax_sha = str(payload.get("axioms_sha256") or hashlib.sha256(b"propext,Classical.choice,Quot.sound").hexdigest())
        sealed = v127.audit_and_seal_lean_source_v127(
            lean_src=src,
            secret_key=key_bytes,
            lean_version=str(payload.get("lean_version", "4.36.0")),
            axioms_sha256=ax_sha,
            formal_theorems=claimed if claimed is not None else max(1, actual_theorems),
        )
        if sealed.get("ok") and isinstance(sealed.get("receipt"), str):
            rec_line = sealed["receipt"]
            resp["receipt"] = rec_line
            rec_json = json.loads(rec_line[len(v127.EXPECTED_PREFIX):])
            resp["hmac_sha256"] = rec_json["receipt_hmac_sha256"]
        else:
            return 200, {
                "ok": False,
                "error": str(sealed.get("error", "SEAL_FAILED")),
                "score_bps": sealed.get("score_bps", -26000),
                "actual_theorems": actual_theorems,
                "sarif": sarif,
                "cost_usd": "0.0000 USD",
            }
    assert_kural3_zero_chr36(json.dumps(resp, sort_keys=True))
    return 200, resp


def dispatch_v127_get(path: str) -> Tuple[int, Dict[str, Any]]:
    clean = path.rstrip("/") or "/"
    if clean in ("/v1/audit/v127/health", "/health"):
        return 200, handle_v127_health()
    return 404, {"ok": False, "error": "NOT_FOUND", "path": clean, "cost_usd": "0.0000 USD"}


def dispatch_v127_post(path: str, payload: Dict[str, Any]) -> Tuple[int, Dict[str, Any]]:
    clean = path.rstrip("/") or "/"
    if clean == "/v1/audit/v127":
        return handle_v127_audit_payload(payload)
    if clean == "/v1/audit/v127/sarif":
        status, body = handle_v127_audit_payload(payload)
        if status != 200:
            return status, body
        return 200, body["sarif"]
    return 404, {"ok": False, "error": "NOT_FOUND", "path": clean, "cost_usd": "0.0000 USD"}


def build_v127_fastapi_router() -> Any:
    from fastapi import APIRouter, HTTPException  # type: ignore[import-not-found]

    router = APIRouter(prefix="/v1/audit/v127", tags=["proofgate-v127"])

    @router.get("/health")
    def _health() -> Dict[str, Any]:
        return handle_v127_health()

    @router.post("")
    def _audit(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, body = handle_v127_audit_payload(payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=body)
        return body

    @router.post("/sarif")
    def _sarif(payload: Dict[str, Any]) -> Dict[str, Any]:
        status, body = dispatch_v127_post("/v1/audit/v127/sarif", payload)
        if status != 200:
            raise HTTPException(status_code=status, detail=body)
        return body

    return router


def main_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate-live-v127-sarif")
    parser.add_argument("--lean-file", default=None)
    parser.add_argument("--sarif-only", action="store_true")
    args = parser.parse_args(argv)
    if args.lean_file:
        p = pathlib.Path(args.lean_file)
        src = p.read_text(encoding="utf-8")
        status, out = dispatch_v127_post(
            "/v1/audit/v127/sarif" if args.sarif_only else "/v1/audit/v127",
            {"source": src, "artifact_uri": p.name},
        )
    else:
        status, out = dispatch_v127_get("/v1/audit/v127/health")
    txt = json.dumps(out, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(txt)
    print(txt)
    return 0 if status == 200 else 1


if __name__ == "__main__":
    raise SystemExit(main_cli())
