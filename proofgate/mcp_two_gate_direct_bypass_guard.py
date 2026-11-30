"""ProofGate Two-Gate Direct Read/Exec Call-Path Blocker & KURAL-3 chr(36)==0 Guard.

Enforces source action #708 (`EYLEM-708-11301151`):
  1. Detects and blocks all direct read/execution MCP call paths outside
     `alplab_oku` and `alplab_islem` (including single-arg direct tool calls,
     namespace-prefixed MCP identifiers, legacy `alplab_tek_kapi` single-gate
     calls, `gateway_arac_cagir` / `dc_*` / `chrome_*` / `playwright_*` host
     execution smuggling, recursive gate-in-gate calls, cross-polarity tool
     invocations, and static Python AST / JSON-RPC / Markdown tool-call bypasses).
  2. Preserves and enforces the `chr(36) == 0` (KURAL-3) invariant across raw
     inputs, AST literals/escapes/constant-folded `chr(...)` expressions, and
     all serialized JSON / OASIS SARIF v2.1.0 outputs.
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import asdict, dataclass, field
import hashlib
import json
import re
import unicodedata
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

TWO_GATE_GUARD_VERSION: str = "1.0.0"

RULE_CHR36_INVARIANT: str = "PG-2GATE-CHR36"
RULE_DIRECT_TOOL_BYPASS: str = "PG-2GATE-001"
RULE_LEGACY_SINGLE_GATE: str = "PG-2GATE-002"
RULE_HOST_GATEWAY_BYPASS: str = "PG-2GATE-003"
RULE_GATE_POLARITY_OR_ALIAS: str = "PG-2GATE-004"
RULE_AST_DIRECT_CALL_BYPASS: str = "PG-2GATE-005"
RULE_TRACE_DIRECT_CALL_BYPASS: str = "PG-2GATE-006"

CANONICAL_TWO_GATES: frozenset[str] = frozenset({"alplab_oku", "alplab_islem"})
READ_GATE_ALIASES: frozenset[str] = frozenset({"alplab_oku", "alplab_oku_kapi", "proofgate_oku"})
WRITE_GATE_ALIASES: frozenset[str] = frozenset({"alplab_islem", "alplab_yaz_kapi", "proofgate_islem"})
ALL_PERMITTED_GATE_ALIASES: frozenset[str] = READ_GATE_ALIASES | WRITE_GATE_ALIASES

LEGACY_SINGLE_GATE_TOOLS: frozenset[str] = frozenset({"alplab_tek_kapi"})

HOST_GATEWAY_EXEC_TOOLS: frozenset[str] = frozenset({
    "gateway_arac_cagir",
    "gateway_araclari_listele",
    "dc_shell",
    "dc_write_file",
    "dc_read_file",
    "dc_list_dir",
})
HOST_GATEWAY_PREFIXES: tuple[str, ...] = (
    "dc_",
    "chrome_",
    "playwright_",
    "context7_",
)

# Complete AlpLab-Cloud-MCP-v13.8 non-gate, non-gateway read tool catalog (53 entries incl. internal/test).
CANONICAL_READ_TOOLS: frozenset[str] = frozenset({
    "_katalog",
    "agy_komut_durum",
    "alp_bekleyen_istekler",
    "borsalab_durum",
    "borsalab_piyasa_cek",
    "bulut_durumu",
    "canli_baglam_oku",
    "canli_chrome_sekme_durumu",
    "depo_workflow_incele",
    "dinamik_plan_durumu",
    "dosya_oku",
    "evrensel_arastir",
    "filo_canli_telemetri_ve_kota",
    "filo_hesap_ve_konu_plani_oku",
    "github_yildizlar_analiz",
    "gitlab_ara_oku",
    "hafiza_sor",
    "hesap_dinamik_brifing_al",
    "hub_anlamsal_ara",
    "hub_cost_ledger",
    "hub_dispatch_policy",
    "hub_dispatch_status",
    "hub_genel_durum",
    "hub_git_diff",
    "hub_git_status",
    "hub_graph_neighbors",
    "hub_graph_status",
    "hub_memory_context",
    "hub_memory_search",
    "hub_message_read",
    "hub_oeis_ara",
    "hub_quota_policy",
    "hub_quota_status",
    "hub_veri_cek",
    "hub_workspace_list",
    "hub_workspace_read",
    "huggingface_ara",
    "kumulatif_brifing",
    "mcp_denetim_izi_oku",
    "meta_denetim_ozeti",
    "notion_ara",
    "notion_sayfa_oku",
    "notion_veritabani_sorgula",
    "notion_yorumlari_oku",
    "ordu_kuyruk_durum",
    "otonom_mod_sec",
    "postgres_sql",
    "proofgate_oku_inner",
    "supabase_durum",
    "veritabani_katalogu",
    "web_gorev_detay_oku",
    "web_gorev_listele",
    "yardim",
})

# Complete AlpLab-Cloud-MCP-v13.8 non-gate, non-gateway write/execution tool catalog (39 entries incl. test).
CANONICAL_WRITE_TOOLS: frozenset[str] = frozenset({
    "agy_komut_gonder",
    "ajan_uyandir",
    "borsalab_tarama_calistir",
    "borsalab_tez_ekle",
    "calisma_konusu_guncelle",
    "dinamik_yeniden_planla",
    "dogrulanmis_yorunge_kaydet",
    "gorev_al",
    "gorev_teslim",
    "hesap_konfig_guncelle",
    "hesap_tur_teslim_et",
    "hub_cost_record_usage",
    "hub_cost_reserve",
    "hub_dispatch_submit",
    "hub_github_checkout",
    "hub_github_publish",
    "hub_graph_batch_extract",
    "hub_graph_fact",
    "hub_memory_put",
    "hub_message_send",
    "hub_quota_finish",
    "hub_quota_reserve",
    "hub_sandbox_lean",
    "hub_sandbox_python",
    "hub_task_claim",
    "hub_task_create",
    "hub_task_submit",
    "hub_workspace_write",
    "izomorfizm_kaydet",
    "negatif_bilgi_kaydet",
    "noronik_hafiza_yaz",
    "notion_kaydet",
    "notion_resmi_cagir",
    "notion_sayfa_guncelle",
    "notion_sayfa_olustur",
    "notion_yorum_ekle",
    "operator_kaydet",
    "proofgate_islem_inner",
    "web_gorev_ekle_veya_yonet",
})

ALL_CANONICAL_INNER_TOOLS: frozenset[str] = CANONICAL_READ_TOOLS | CANONICAL_WRITE_TOOLS

FORBIDDEN_HOST_PYTHON_MODULES: frozenset[str] = frozenset({
    "subprocess",
    "os",
    "pty",
    "socket",
    "urllib",
    "http",
    "shutil",
    "ctypes",
    "_posixsubprocess",
})

FORBIDDEN_HOST_PYTHON_CALLS: frozenset[str] = frozenset({
    "eval",
    "exec",
    "compile",
    "__import__",
    "open",
})

CONFUSABLE_MAP: Dict[int, str] = str.maketrans({
    "\u0410": "A", "\u0412": "B", "\u0421": "C", "\u0415": "E", "\u041d": "H",
    "\u0406": "I", "\u0408": "J", "\u041a": "K", "\u041c": "M", "\u041e": "O",
    "\u0420": "P", "\u0405": "S", "\u0422": "T", "\u0425": "X", "\u0423": "Y",
    "\u0430": "a", "\u0441": "c", "\u0435": "e", "\u0456": "i", "\u0458": "j",
    "\u043e": "o", "\u0440": "p", "\u0455": "s", "\u0445": "x", "\u0443": "y",
    "\u04cf": "l", "\u03b1": "a", "\u03b5": "e", "\u03b9": "i", "\u03bf": "o",
    "\u03c1": "p", "\u03bd": "v", "\u03c7": "x",
})

_MCP_NAMESPACE_PREFIX_RE = re.compile(
    r"\A(?:custom_mcp__[A-Za-z0-9_]+:|mcp__[A-Za-z0-9_-]+__|alplab[-_]?bulut[:.])+([A-Za-z0-9_.-]+)\Z"
)
_SAFE_SARIF_URI_RE = re.compile(r"\A[A-Za-z0-9_./-]{1,240}\Z")
_MARKDOWN_JSON_FENCE_RE = re.compile(r"```(?:json|jsonc)?\s*\n([\s\S]*?)```", re.IGNORECASE)

TWO_GATE_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {
        "id": RULE_CHR36_INVARIANT,
        "name": "Kural3ZeroChr36Invariant",
        "shortDescription": "Blocks ASCII codepoint 36 (chr(36)) in MCP inputs, AST constants/escapes, and outputs.",
    },
    {
        "id": RULE_DIRECT_TOOL_BYPASS,
        "name": "DirectReadOrExecToolBypass",
        "shortDescription": "Blocks direct read/execution MCP tool invocations outside alplab_oku and alplab_islem.",
    },
    {
        "id": RULE_LEGACY_SINGLE_GATE,
        "name": "LegacyTekKapiSingleGateBypass",
        "shortDescription": "Blocks deprecated single-gate router alplab_tek_kapi as outer or inner tool.",
    },
    {
        "id": RULE_HOST_GATEWAY_BYPASS,
        "name": "HostGatewayOrDcShellExecutionBypass",
        "shortDescription": "Blocks host gateway tools (gateway_arac_cagir, dc_shell, dc_*, chrome_*, playwright_*).",
    },
    {
        "id": RULE_GATE_POLARITY_OR_ALIAS,
        "name": "TwoGateOuterAliasOrPolarityViolation",
        "shortDescription": "Enforces alplab_oku/alplab_islem outer-gate strictness, read/write polarity, and non-recursion.",
    },
    {
        "id": RULE_AST_DIRECT_CALL_BYPASS,
        "name": "StaticPythonAstDirectCallBypass",
        "shortDescription": "Blocks direct Python AST calls, aliases, getattr dispatch, or host exec bypassing 2-gate routing.",
    },
    {
        "id": RULE_TRACE_DIRECT_CALL_BYPASS,
        "name": "JsonRpcOrAuditTraceDirectCallBypass",
        "shortDescription": "Blocks JSON/JSON-RPC/Markdown MCP call blocks that bypass alplab_oku and alplab_islem.",
    },
)


def count_chr36_in_bytes(data: bytes) -> int:
    """Count exact occurrences of ASCII byte 36 in a raw byte sequence."""
    return data.count(36)


def count_chr36_in_text(text: str) -> int:
    """Count exact occurrences of Unicode codepoint 36 (`chr(36)`) in a string."""
    if not text:
        return 0
    return text.encode("utf-8").count(36)


def _scrub_chr36_str(val: str) -> str:
    if chr(36) not in val:
        return val
    return val.replace(chr(36) + "schema", "sarif_schema_uri").replace(chr(36), "USD")


def enforce_zero_chr36_egress(obj: Any) -> Any:
    """Recursively scrub any residual codepoint 36 so serialized UTF-8 satisfies `chr(36) == 0`."""
    if isinstance(obj, str):
        return _scrub_chr36_str(obj)
    if isinstance(obj, list):
        return [enforce_zero_chr36_egress(x) for x in obj]
    if isinstance(obj, tuple):
        return [enforce_zero_chr36_egress(x) for x in obj]
    if isinstance(obj, dict):
        out: Dict[Any, Any] = {}
        for k, v in obj.items():
            ck = _scrub_chr36_str(k) if isinstance(k, str) else k
            out[ck] = enforce_zero_chr36_egress(v)
        return out
    return obj


def assert_chr36_zero_invariant(obj: Any) -> bytes:
    """Serialize `obj` to canonical UTF-8 JSON and assert `count(36) == 0`."""
    safe = enforce_zero_chr36_egress(obj)
    encoded = json.dumps(safe, sort_keys=True, ensure_ascii=False, allow_nan=False).encode("utf-8")
    if encoded.count(36) != 0:  # pragma: no cover - defensive invariant barrier
        raise AssertionError("KURAL-3 invariant violation: byte 36 leaked into serialized output")
    return encoded


def _is_invisible_cp(cp: int) -> bool:
    return (
        cp in (0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF)
        or (0x202A <= cp <= 0x202E)
        or (0x2066 <= cp <= 0x2069)
        or (0xFE00 <= cp <= 0xFE0F)
    )


def _split_mcp_tool_name(raw_name: str) -> Tuple[str, bool, bool]:
    """Return `(base_name, had_unicode_spoof, had_namespace_prefix)`."""
    if not isinstance(raw_name, str):
        return "", True, False
    trimmed = raw_name.strip()
    if not trimmed:
        return "", False, False
    had_spoof = any(_is_invisible_cp(ord(ch)) or (ord(ch) in CONFUSABLE_MAP) for ch in trimmed)
    cleaned = "".join(ch for ch in trimmed if not _is_invisible_cp(ord(ch)))
    folded = unicodedata.normalize("NFKC", cleaned).translate(CONFUSABLE_MAP)
    if folded != trimmed:
        had_spoof = True
    m = _MCP_NAMESPACE_PREFIX_RE.match(folded)
    if m:
        return m.group(1), had_spoof, True
    return folded, had_spoof, False


def canonicalize_mcp_tool_name(raw_name: str) -> Tuple[str, bool]:
    """Strip MCP namespace prefixes and fold confusables; return `(base_name, had_spoof_chars)`."""
    base, had_spoof, _ = _split_mcp_tool_name(raw_name)
    return base, had_spoof


def is_host_gateway_or_exec_tool(tool_name: str) -> bool:
    """Return True if `tool_name` is a host gateway or `dc_*`/`chrome_*`/`playwright_*` tool."""
    if not tool_name:
        return False
    low = tool_name.lower()
    if low in HOST_GATEWAY_EXEC_TOOLS:
        return True
    return any(low.startswith(pref) for pref in HOST_GATEWAY_PREFIXES)


def _reject_nonfinite_json_constant(token: str) -> Any:
    raise ValueError(f"NON_RFC8259_JSON_CONSTANT:{token}")


def _strict_json_loads_dict_or_any(raw: str) -> Any:
    def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"DUPLICATE_JSON_KEY:{k}")
            out[k] = v
        return out

    return json.loads(raw, parse_constant=_reject_nonfinite_json_constant, object_pairs_hook=_no_dup_pairs)


def _extract_nested_smuggled_tools(payload_obj: Any) -> List[str]:
    """Inspect nested JSON payload dicts for smuggled gateway, single-gate, or inner tool invocations."""
    hits: List[str] = []
    if isinstance(payload_obj, dict):
        for key in ("arac_adi", "resmi_arac", "nested_tool", "delegate_tool"):
            val = payload_obj.get(key)
            if isinstance(val, str) and val.strip():
                base, _ = canonicalize_mcp_tool_name(val)
                if is_host_gateway_or_exec_tool(base) or base in LEGACY_SINGLE_GATE_TOOLS or base in ALL_PERMITTED_GATE_ALIASES:
                    hits.append(base)
        for key in ("params_json", "parametreler_json", "arguments"):
            sub = payload_obj.get(key)
            if isinstance(sub, str) and sub.strip().startswith("{"):
                try:
                    sub_obj = _strict_json_loads_dict_or_any(sub)
                    hits.extend(_extract_nested_smuggled_tools(sub_obj))
                except Exception:
                    pass
            elif isinstance(sub, dict):
                hits.extend(_extract_nested_smuggled_tools(sub))
        for v in payload_obj.values():
            if isinstance(v, (dict, list)):
                hits.extend(_extract_nested_smuggled_tools(v))
    elif isinstance(payload_obj, list):
        for item in payload_obj:
            hits.extend(_extract_nested_smuggled_tools(item))
    return hits


@dataclass(frozen=True)
class TwoGateCallDecision:
    allowed: bool
    verdict: str
    rule_id: str
    reason_code: str
    advisory: str
    canonical_outer_gate: str
    canonical_inner_tool: str
    chr36_count: int = 0
    chr36_invariant_ok: bool = True
    cost_usd: str = "0.0000 USD"

    def to_dict(self) -> Dict[str, Any]:
        return enforce_zero_chr36_egress(asdict(self))


def evaluate_two_gate_call_path(
    gate_name: str,
    inner_tool: str = "",
    *,
    raw_json_payload: Optional[str] = None,
    extra_text_fields: Optional[Sequence[Optional[str]]] = None,
    allow_kapi_aliases: bool = False,
    allow_gateway_exec: bool = False,
) -> TwoGateCallDecision:
    """Evaluate a single MCP call against strict 2-gate (`alplab_oku` / `alplab_islem`) + `chr(36)==0` rules."""
    raw_gate = gate_name if isinstance(gate_name, str) else ""
    raw_inner = inner_tool if isinstance(inner_tool, str) else ""
    if not isinstance(gate_name, str) or not isinstance(inner_tool, str):
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_INVALID_TOOL_TYPE",
            advisory="PASS_STRING_GATE_AND_TOOL_NAMES",
            canonical_outer_gate="",
            canonical_inner_tool="",
        )

    chr36_total = count_chr36_in_text(raw_gate) + count_chr36_in_text(raw_inner)
    if isinstance(raw_json_payload, str):
        chr36_total += count_chr36_in_text(raw_json_payload)
    if extra_text_fields:
        for txt in extra_text_fields:
            if isinstance(txt, str):
                chr36_total += count_chr36_in_text(txt)

    base_gate, gate_spoof, gate_ns_prefix = _split_mcp_tool_name(raw_gate)
    base_inner, inner_spoof, inner_ns_prefix = _split_mcp_tool_name(raw_inner)

    if chr36_total > 0:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_CHR36_INVARIANT,
            reason_code="DENY_KURAL3_CHR36_INVARIANT",
            advisory="USE_USD_ONLY_ZERO_CHR36",
            canonical_outer_gate=_scrub_chr36_str(base_gate),
            canonical_inner_tool=_scrub_chr36_str(base_inner),
            chr36_count=chr36_total,
            chr36_invariant_ok=False,
        )

    if gate_spoof or inner_spoof:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_DIRECT_TOOL_BYPASS,
            reason_code="DENY_NAMESPACE_OR_HOMOGLYPH_BYPASS",
            advisory="CALL_CANONICAL_ALPLAB_OKU_OR_ALPLAB_ISLEM_DIRECTLY",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    parsed_payload: Any = None
    if raw_json_payload is not None:
        if not isinstance(raw_json_payload, str):
            return TwoGateCallDecision(
                allowed=False,
                verdict="REJECT",
                rule_id=RULE_TRACE_DIRECT_CALL_BYPASS,
                reason_code="DENY_INVALID_RAW_JSON_TYPE",
                advisory="PASS_JSON_OBJECT_STRING",
                canonical_outer_gate=base_gate,
                canonical_inner_tool=base_inner,
            )
        if raw_json_payload.strip():
            try:
                parsed_payload = _strict_json_loads_dict_or_any(raw_json_payload)
            except Exception:
                return TwoGateCallDecision(
                    allowed=False,
                    verdict="REJECT",
                    rule_id=RULE_TRACE_DIRECT_CALL_BYPASS,
                    reason_code="DENY_MALFORMED_JSON_PAYLOAD",
                    advisory="FIX_RFC8259_JSON_SYNTAX",
                    canonical_outer_gate=base_gate,
                    canonical_inner_tool=base_inner,
                )
            if not isinstance(parsed_payload, dict):
                return TwoGateCallDecision(
                    allowed=False,
                    verdict="REJECT",
                    rule_id=RULE_TRACE_DIRECT_CALL_BYPASS,
                    reason_code="DENY_JSON_PAYLOAD_NOT_OBJECT",
                    advisory="SEND_JSON_OBJECT",
                    canonical_outer_gate=base_gate,
                    canonical_inner_tool=base_inner,
                )

    if not base_gate:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_EMPTY_OUTER_GATE",
            advisory="USE_ALPLAB_OKU_OR_ALPLAB_ISLEM",
            canonical_outer_gate="",
            canonical_inner_tool=base_inner,
        )

    # 1. Legacy single-gate `alplab_tek_kapi` block (outer or inner)
    if base_gate in LEGACY_SINGLE_GATE_TOOLS or base_inner in LEGACY_SINGLE_GATE_TOOLS:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_LEGACY_SINGLE_GATE,
            reason_code="DENY_LEGACY_SINGLE_GATE_BYPASS",
            advisory="MIGRATE_FROM_ALPLAB_TEK_KAPI_TO_ALPLAB_OKU_AND_ALPLAB_ISLEM",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    # 2. Host gateway / dc_* / chrome_* / playwright_* direct execution block
    if is_host_gateway_or_exec_tool(base_gate):
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_HOST_GATEWAY_BYPASS,
            reason_code="DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS",
            advisory="DO_NOT_CALL_HOST_GATEWAY_DIRECTLY_USE_ALPLAB_OKU_OR_ALPLAB_ISLEM",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    if not allow_gateway_exec and is_host_gateway_or_exec_tool(base_inner):
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_HOST_GATEWAY_BYPASS,
            reason_code="DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS",
            advisory="USE_SANDBOX_OR_FIRST_CLASS_2GATE_TOOL_NOT_DC_SHELL_OR_GATEWAY",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    if parsed_payload is not None and not allow_gateway_exec:
        nested_hits = _extract_nested_smuggled_tools(parsed_payload)
        if nested_hits:
            first_hit = nested_hits[0]
            if first_hit in LEGACY_SINGLE_GATE_TOOLS:
                return TwoGateCallDecision(
                    allowed=False,
                    verdict="REJECT",
                    rule_id=RULE_LEGACY_SINGLE_GATE,
                    reason_code="DENY_LEGACY_SINGLE_GATE_BYPASS",
                    advisory="REMOVE_NESTED_ALPLAB_TEK_KAPI_SMUGGLE",
                    canonical_outer_gate=base_gate,
                    canonical_inner_tool=base_inner,
                )
            return TwoGateCallDecision(
                allowed=False,
                verdict="REJECT",
                rule_id=RULE_HOST_GATEWAY_BYPASS,
                reason_code="DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS",
                advisory=f"BLOCKED_NESTED_GATEWAY_TOOL:{first_hit}",
                canonical_outer_gate=base_gate,
                canonical_inner_tool=base_inner,
            )

    # 3. Direct top-level call to any inner read or write/execution tool (even when inner_tool == "")
    if base_gate in ALL_CANONICAL_INNER_TOOLS:
        target_gate_adv = (
            "ROUTE_VIA_ALPLAB_OKU"
            if base_gate in CANONICAL_READ_TOOLS
            else "ROUTE_VIA_ALPLAB_ISLEM"
        )
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_DIRECT_TOOL_BYPASS,
            reason_code="DENY_DIRECT_TOOL_BYPASS",
            advisory=target_gate_adv,
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    # 4. Outer gate whitelist enforcement (`alplab_oku` / `alplab_islem` vs optional `*_kapi` wire aliases)
    permitted_read_gates = READ_GATE_ALIASES if allow_kapi_aliases else frozenset({"alplab_oku"})
    permitted_write_gates = WRITE_GATE_ALIASES if allow_kapi_aliases else frozenset({"alplab_islem"})
    permitted_all = permitted_read_gates | permitted_write_gates

    if (gate_ns_prefix or inner_ns_prefix) and not allow_kapi_aliases:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_NON_CANONICAL_OUTER_GATE",
            advisory="STRIP_NAMESPACE_PREFIX_AND_USE_ALPLAB_OKU_OR_ALPLAB_ISLEM",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    if base_gate not in permitted_all:
        if base_gate in ALL_PERMITTED_GATE_ALIASES and not allow_kapi_aliases:
            return TwoGateCallDecision(
                allowed=False,
                verdict="REJECT",
                rule_id=RULE_GATE_POLARITY_OR_ALIAS,
                reason_code="DENY_NON_CANONICAL_OUTER_GATE",
                advisory="USE_CANONICAL_ALPLAB_OKU_OR_ALPLAB_ISLEM",
                canonical_outer_gate=base_gate,
                canonical_inner_tool=base_inner,
            )
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_UNKNOWN_GATE",
            advisory="ONLY_ALPLAB_OKU_AND_ALPLAB_ISLEM_PERMITTED",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    # 5. Inner tool non-empty and non-recursive self-gate check
    if not base_inner:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_EMPTY_INNER_TOOL",
            advisory="SPECIFY_INNER_TOOL_IN_ISLEM",
            canonical_outer_gate=base_gate,
            canonical_inner_tool="",
        )

    if base_inner in ALL_PERMITTED_GATE_ALIASES or base_inner == base_gate:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_RECURSIVE_SELF_GATE",
            advisory="UNWRAP_RECURSIVE_OUTER_GATE",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    # Even if `allow_gateway_exec=True`, read gates can NEVER execute host gateway / dc_* tools!
    if base_gate in permitted_read_gates and is_host_gateway_or_exec_tool(base_inner):
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_HOST_GATEWAY_BYPASS,
            reason_code="DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS",
            advisory="HOST_EXECUTION_FORBIDDEN_ON_READ_GATE",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    # 6. Disjoint Read / Write Polarity Enforcement
    if base_gate in permitted_read_gates:
        if base_inner in CANONICAL_WRITE_TOOLS:
            return TwoGateCallDecision(
                allowed=False,
                verdict="REJECT",
                rule_id=RULE_GATE_POLARITY_OR_ALIAS,
                reason_code="DENY_WRITE_ON_READ_GATE",
                advisory="USE_ALPLAB_ISLEM_FOR_WRITE_AND_EXEC_TOOLS",
                canonical_outer_gate=base_gate,
                canonical_inner_tool=base_inner,
            )
        if base_inner not in CANONICAL_READ_TOOLS:
            return TwoGateCallDecision(
                allowed=False,
                verdict="REJECT",
                rule_id=RULE_GATE_POLARITY_OR_ALIAS,
                reason_code="DENY_UNKNOWN_TOOL_ON_READ_GATE",
                advisory="CHECK_ALPLAB_OKU_CATALOG",
                canonical_outer_gate=base_gate,
                canonical_inner_tool=base_inner,
            )
        return TwoGateCallDecision(
            allowed=True,
            verdict="ACCEPT",
            rule_id="PG-2GATE-ALLOW-READ",
            reason_code="ALLOW_READ_GATE",
            advisory="",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )

    # Write gate (`alplab_islem` / `alplab_yaz_kapi`)
    if base_inner in CANONICAL_READ_TOOLS:
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_READ_OR_UNKNOWN_ON_WRITE_GATE",
            advisory="USE_ALPLAB_OKU_FOR_READ_TOOLS",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )
    if base_inner not in CANONICAL_WRITE_TOOLS and not (allow_gateway_exec and is_host_gateway_or_exec_tool(base_inner)):
        return TwoGateCallDecision(
            allowed=False,
            verdict="REJECT",
            rule_id=RULE_GATE_POLARITY_OR_ALIAS,
            reason_code="DENY_READ_OR_UNKNOWN_ON_WRITE_GATE",
            advisory="CHECK_ALPLAB_ISLEM_CATALOG",
            canonical_outer_gate=base_gate,
            canonical_inner_tool=base_inner,
        )
    return TwoGateCallDecision(
        allowed=True,
        verdict="ACCEPT",
        rule_id="PG-2GATE-ALLOW-WRITE",
        reason_code="ALLOW_WRITE_GATE",
        advisory="",
        canonical_outer_gate=base_gate,
        canonical_inner_tool=base_inner,
    )


def _eval_const_int(node: ast.AST, env: Mapping[str, int]) -> Optional[int]:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return node.value
    if isinstance(node, ast.Name):
        return env.get(node.id)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        sub = _eval_const_int(node.operand, env)
        if sub is None:
            return None
        return sub if isinstance(node.op, ast.UAdd) else -sub
    if isinstance(node, ast.BinOp):
        lhs = _eval_const_int(node.left, env)
        rhs = _eval_const_int(node.right, env)
        if lhs is None or rhs is None:
            return None
        if isinstance(node.op, ast.Add):
            return lhs + rhs
        if isinstance(node.op, ast.Sub):
            return lhs - rhs
        if isinstance(node.op, ast.Mult):
            return lhs * rhs
        if isinstance(node.op, ast.FloorDiv) and rhs != 0:
            return lhs // rhs
        if isinstance(node.op, ast.Mod) and rhs != 0:
            return lhs % rhs
        if isinstance(node.op, ast.BitOr):
            return lhs | rhs
        if isinstance(node.op, ast.BitXor):
            return lhs ^ rhs
        if isinstance(node.op, ast.BitAnd):
            return lhs & rhs
    return None


def _eval_const_str(node: Optional[ast.AST], str_env: Mapping[str, str], int_env: Mapping[str, int]) -> Optional[str]:
    if node is None:
        return None
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.Name):
        return str_env.get(node.id)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "chr" and len(node.args) == 1:
        iv = _eval_const_int(node.args[0], int_env)
        if iv is not None and 0 <= iv <= 0x10FFFF:
            return chr(iv)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        ls = _eval_const_str(node.left, str_env, int_env)
        rs = _eval_const_str(node.right, str_env, int_env)
        if ls is not None and rs is not None and len(ls) + len(rs) <= 65536:
            return ls + rs
    return None


@dataclass(frozen=True)
class TwoGateStaticAuditReport:
    verdict: str
    primary_code: str
    violations: List[str]
    findings: List[Dict[str, Any]] = field(default_factory=list)
    checked_calls: int = 0
    allowed_calls: int = 0
    blocked_calls: int = 0
    chr36_count: int = 0
    chr36_invariant_ok: bool = True
    rfc6962_merkle_root: str = ""
    cost_usd: str = "0.0000 USD"

    def to_dict(self) -> Dict[str, Any]:
        return enforce_zero_chr36_egress(asdict(self))


def _compute_findings_merkle_root(findings: Sequence[Mapping[str, Any]], tag: str) -> str:
    if not findings:
        leaves = [canonical_json_bytes({"status": "CLEAN", "tag": tag})]
    else:
        leaves = [canonical_json_bytes(dict(f)) for f in findings]
    return MerkleTree(leaves).root_hex


def audit_python_mcp_two_gate(
    python_source: str,
    *,
    allow_kapi_aliases: bool = False,
    artifact_uri: str = "candidate.py",
) -> TwoGateStaticAuditReport:
    """Statically inspect Python code for direct MCP read/exec call bypasses and `chr(36)==0` violations."""
    src = python_source if isinstance(python_source, str) else ""
    lines = src.splitlines()
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    raw_chr36 = count_chr36_in_text(src)
    chr36_violation_seen = False

    def _record(
        rule_id: str,
        code: str,
        message: str,
        node: Optional[ast.AST] = None,
        line_no: int = 1,
    ) -> None:
        nonlocal chr36_violation_seen
        if rule_id == RULE_CHR36_INVARIANT:
            chr36_violation_seen = True
        violations.append(code)
        ln = int(getattr(node, "lineno", line_no) or 1)
        col = int(getattr(node, "col_offset", 0) or 0) + 1
        raw_snip = lines[ln - 1].strip() if 1 <= ln <= len(lines) else ""
        findings.append({
            "rule_id": rule_id,
            "code": code,
            "message": _scrub_chr36_str(message),
            "line": ln,
            "column": col,
            "level": "error",
            "uri": _scrub_chr36_str(artifact_uri),
            "snippet": _scrub_chr36_str(raw_snip[:180]),
        })

    if raw_chr36 > 0:
        for idx, ln_text in enumerate(lines, start=1):
            if chr(36) in ln_text:
                _record(
                    RULE_CHR36_INVARIANT,
                    "DENY_KURAL3_CHR36_INVARIANT",
                    f"Raw source line {idx} contains forbidden ASCII-36 symbol (chr(36) == 0 violated)",
                    line_no=idx,
                )

    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        _record(
            RULE_AST_DIRECT_CALL_BYPASS,
            "REJECT_AST_SYNTAX_ERROR",
            f"SyntaxError during 2-gate AST inspection: {exc.msg}",
            line_no=int(exc.lineno or 1),
        )
        uniq = list(dict.fromkeys(violations))
        return TwoGateStaticAuditReport(
            verdict="REJECT",
            primary_code=uniq[0],
            violations=uniq,
            findings=findings,
            checked_calls=0,
            allowed_calls=0,
            blocked_calls=1,
            chr36_count=raw_chr36,
            chr36_invariant_ok=(raw_chr36 == 0 and not chr36_violation_seen),
            rfc6962_merkle_root=_compute_findings_merkle_root(findings, "python_ast_syntax_err"),
        )

    int_env: Dict[str, int] = {}
    str_env: Dict[str, str] = {}
    fn_aliases: Dict[str, str] = {}

    def _extract_callable_label(rhs: ast.AST) -> Optional[str]:
        if isinstance(rhs, ast.Name):
            return fn_aliases.get(rhs.id, rhs.id)
        if isinstance(rhs, ast.Attribute):
            return rhs.attr
        if (
            isinstance(rhs, ast.Call)
            and isinstance(rhs.func, ast.Name)
            and fn_aliases.get(rhs.func.id, rhs.func.id) == "getattr"
            and len(rhs.args) >= 2
        ):
            attr_s = _eval_const_str(rhs.args[1], str_env, int_env)
            if attr_s is not None:
                return attr_s
        return None

    def _bind_target(lhs: ast.AST, rhs: ast.AST) -> None:
        if isinstance(lhs, ast.Name):
            iv = _eval_const_int(rhs, int_env)
            if iv is not None:
                int_env[lhs.id] = iv
            sv = _eval_const_str(rhs, str_env, int_env)
            if sv is not None:
                str_env[lhs.id] = sv
            lbl = _extract_callable_label(rhs)
            if lbl is not None:
                fn_aliases[lhs.id] = lbl
        elif isinstance(lhs, (ast.Tuple, ast.List)) and isinstance(rhs, (ast.Tuple, ast.List)) and len(lhs.elts) == len(rhs.elts):
            for l_el, r_el in zip(lhs.elts, rhs.elts):
                _bind_target(l_el, r_el)

    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                _bind_target(tgt, node.value)
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            _bind_target(node.target, node.value)
        elif isinstance(node, ast.NamedExpr):
            _bind_target(node.target, node.value)

    checked_calls = 0
    allowed_calls = 0
    blocked_calls = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_HOST_PYTHON_MODULES:
                    blocked_calls += 1
                    _record(
                        RULE_AST_DIRECT_CALL_BYPASS,
                        "REJECT_AST_DIRECT_HOST_IMPORT_BYPASS",
                        f"Direct host module import '{alias.name}' bypasses alplab_oku/alplab_islem",
                        node=node,
                    )
                if alias.asname:
                    fn_aliases[alias.asname] = alias.name
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in FORBIDDEN_HOST_PYTHON_MODULES:
                blocked_calls += 1
                _record(
                    RULE_AST_DIRECT_CALL_BYPASS,
                    "REJECT_AST_DIRECT_HOST_IMPORT_BYPASS",
                    f"Direct host from-import '{node.module}' bypasses alplab_oku/alplab_islem",
                    node=node,
                )
            for alias in node.names:
                if alias.asname:
                    fn_aliases[alias.asname] = alias.name
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, str) and chr(36) in node.value and raw_chr36 == 0:
                blocked_calls += 1
                _record(
                    RULE_CHR36_INVARIANT,
                    "DENY_KURAL3_CHR36_ESCAPE_LITERAL",
                    "Decoded Python string literal smuggles codepoint 36 via hex/unicode escape",
                    node=node,
                )
            elif isinstance(node.value, (bytes, bytearray)) and 36 in node.value:
                blocked_calls += 1
                _record(
                    RULE_CHR36_INVARIANT,
                    "DENY_KURAL3_CHR36_BYTES_LITERAL",
                    "Python bytes literal contains forbidden ASCII byte 36",
                    node=node,
                )
        elif isinstance(node, ast.Call):
            resolved_fn = _extract_callable_label(node.func) or ""
            if isinstance(node.func, ast.NamedExpr):
                resolved_fn = _extract_callable_label(node.func.value) or fn_aliases.get(node.func.target.id, "")

            if resolved_fn == "chr" and len(node.args) == 1:
                iv = _eval_const_int(node.args[0], int_env)
                if iv == 36:
                    blocked_calls += 1
                    _record(
                        RULE_CHR36_INVARIANT,
                        "DENY_KURAL3_CHR36_CONSTRUCTOR",
                        "AST call constructs forbidden codepoint 36 via chr(...) == 36",
                        node=node,
                    )
                    continue
            if resolved_fn in ("bytes", "bytearray") and len(node.args) == 1 and isinstance(node.args[0], (ast.List, ast.Tuple, ast.Set)):
                elt_vals = [_eval_const_int(e, int_env) for e in node.args[0].elts]
                if 36 in elt_vals:
                    blocked_calls += 1
                    _record(
                        RULE_CHR36_INVARIANT,
                        "DENY_KURAL3_CHR36_BYTES_CONSTRUCTOR",
                        f"AST call {resolved_fn}([...]) constructs forbidden byte 36",
                        node=node,
                    )
                    continue

            if resolved_fn in FORBIDDEN_HOST_PYTHON_CALLS:
                checked_calls += 1
                blocked_calls += 1
                _record(
                    RULE_AST_DIRECT_CALL_BYPASS,
                    "REJECT_AST_DIRECT_HOST_CALL_BYPASS",
                    f"Direct host builtin call '{resolved_fn}(...)' bypasses 2-gate inspection",
                    node=node,
                )
                continue

            if isinstance(node.func, ast.Attribute) and node.func.attr in ("read_text", "read_bytes", "write_text", "write_bytes", "popen", "system"):
                checked_calls += 1
                blocked_calls += 1
                _record(
                    RULE_AST_DIRECT_CALL_BYPASS,
                    "REJECT_AST_DIRECT_HOST_IO_BYPASS",
                    f"Direct host filesystem/process method '.{node.func.attr}(...)' bypasses alplab_oku/alplab_islem",
                    node=node,
                )
                continue

            base_fn, had_spoof = canonicalize_mcp_tool_name(resolved_fn)
            is_mcp_relevant = (
                base_fn in ALL_PERMITTED_GATE_ALIASES
                or base_fn in LEGACY_SINGLE_GATE_TOOLS
                or base_fn in ALL_CANONICAL_INNER_TOOLS
                or is_host_gateway_or_exec_tool(base_fn)
            )
            if not is_mcp_relevant:
                continue

            checked_calls += 1
            if had_spoof:
                blocked_calls += 1
                _record(
                    RULE_DIRECT_TOOL_BYPASS,
                    "DENY_NAMESPACE_OR_HOMOGLYPH_BYPASS",
                    f"Confusable or namespace-prefixed MCP call '{resolved_fn}' rejected",
                    node=node,
                )
                continue

            inner_arg_node: Optional[ast.AST] = node.args[0] if len(node.args) >= 1 else None
            payload_arg_node: Optional[ast.AST] = node.args[1] if len(node.args) >= 2 else None
            for kw in node.keywords:
                if kw.arg in ("islem", "inner_tool", "arac", "arac_adi", "tool"):
                    inner_arg_node = kw.value
                elif kw.arg in ("parametreler_json", "params_json", "raw_json_payload", "params"):
                    payload_arg_node = kw.value

            inner_val = _eval_const_str(inner_arg_node, str_env, int_env)
            if base_fn in ALL_PERMITTED_GATE_ALIASES and inner_arg_node is not None and inner_val is None:
                blocked_calls += 1
                _record(
                    RULE_AST_DIRECT_CALL_BYPASS,
                    "DENY_DYNAMIC_UNANALYZABLE_INNER_TOOL",
                    f"2-gate call '{base_fn}(...)' uses non-constant dynamic inner tool expression (fail-closed)",
                    node=node,
                )
                continue

            payload_json_str: Optional[str] = None
            if payload_arg_node is not None:
                ps = _eval_const_str(payload_arg_node, str_env, int_env)
                if ps is not None:
                    payload_json_str = ps
                elif isinstance(payload_arg_node, ast.Dict):
                    const_dict: Dict[str, Any] = {}
                    for k_node, v_node in zip(payload_arg_node.keys, payload_arg_node.values):
                        ks = _eval_const_str(k_node, str_env, int_env)
                        vs = _eval_const_str(v_node, str_env, int_env)
                        if ks is not None and vs is not None:
                            const_dict[ks] = vs
                    payload_json_str = json.dumps(const_dict, ensure_ascii=False)

            dec = evaluate_two_gate_call_path(
                resolved_fn,
                inner_val or "",
                raw_json_payload=payload_json_str,
                allow_kapi_aliases=allow_kapi_aliases,
                allow_gateway_exec=False,
            )
            if dec.allowed:
                allowed_calls += 1
            else:
                blocked_calls += 1
                _record(
                    dec.rule_id,
                    dec.reason_code,
                    f"MCP call '{base_fn}({inner_val or ''})' blocked: {dec.reason_code} ({dec.advisory})",
                    node=node,
                )

    uniq_v = list(dict.fromkeys(violations))
    verdict = "REJECT" if uniq_v else "ACCEPT"
    primary = uniq_v[0] if uniq_v else "TWO_GATE_AST_SAFE_ACCEPT"
    return TwoGateStaticAuditReport(
        verdict=verdict,
        primary_code=primary,
        violations=uniq_v,
        findings=findings,
        checked_calls=checked_calls,
        allowed_calls=allowed_calls,
        blocked_calls=blocked_calls,
        chr36_count=raw_chr36,
        chr36_invariant_ok=(raw_chr36 == 0 and not chr36_violation_seen),
        rfc6962_merkle_root=_compute_findings_merkle_root(findings, "python_ast_two_gate"),
    )


def _normalize_call_record_dict(rec: Mapping[str, Any]) -> Tuple[str, str, Optional[str]]:
    """Extract `(outer_gate, inner_tool, raw_json_payload)` from JSON-RPC, MCP block, or PG17 audit row."""
    if rec.get("method") == "tools/call" and isinstance(rec.get("params"), Mapping):
        p = rec["params"]
        outer = str(p.get("name", ""))
        args = p.get("arguments")
        if isinstance(args, Mapping):
            inner = str(args.get("islem") or args.get("arac") or args.get("inner_tool") or "")
            pjson = args.get("parametreler_json") if "parametreler_json" in args else args.get("params_json")
            if isinstance(pjson, str):
                raw_p = pjson
            else:
                raw_p = json.dumps(dict(args), ensure_ascii=False)
            return outer, inner, raw_p
        return outer, "", None

    if "arac" in rec and ("params" in rec or "parametreler_json" in rec or "islem" in rec):
        outer = str(rec.get("arac", ""))
        params_sub = rec.get("params")
        if isinstance(params_sub, Mapping):
            inner = str(params_sub.get("islem") or params_sub.get("arac") or params_sub.get("inner_tool") or "")
            raw_p = json.dumps(dict(params_sub), ensure_ascii=False)
            return outer, inner, raw_p
        inner = str(rec.get("islem", ""))
        pjson = rec.get("parametreler_json")
        return outer, inner, pjson if isinstance(pjson, str) else None

    outer = str(rec.get("gate_name") if "gate_name" in rec else rec.get("dis_kapi", ""))
    inner = str(rec.get("inner_tool") if "inner_tool" in rec else rec.get("ic_arac", ""))
    raw_p_val = rec.get("raw_json_payload") if "raw_json_payload" in rec else rec.get("params_ozet")
    raw_p = raw_p_val if isinstance(raw_p_val, str) and raw_p_val.strip().startswith("{") and raw_p_val.strip().endswith("}") else None
    return outer, inner, raw_p


def audit_mcp_call_trace(
    trace_input: Any,
    *,
    allow_kapi_aliases: bool = False,
    artifact_uri: str = "mcp_trace.json",
) -> TwoGateStaticAuditReport:
    """Audit JSON objects, JSON arrays, JSONL, or Markdown tool-call blocks for 2-gate bypasses & `chr(36)==0`."""
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    raw_chr36 = 0
    records: List[Tuple[int, Mapping[str, Any]]] = []

    if isinstance(trace_input, str):
        raw_chr36 = count_chr36_in_text(trace_input)
        stripped = trace_input.strip()
        fences = list(_MARKDOWN_JSON_FENCE_RE.finditer(trace_input))
        if fences:
            for fm in fences:
                line_no = trace_input[: fm.start()].count("\n") + 1
                block_txt = fm.group(1).strip()
                try:
                    loaded = _strict_json_loads_dict_or_any(block_txt)
                except Exception as exc:
                    violations.append("DENY_MALFORMED_JSON_PAYLOAD")
                    findings.append({
                        "rule_id": RULE_TRACE_DIRECT_CALL_BYPASS,
                        "code": "DENY_MALFORMED_JSON_PAYLOAD",
                        "message": _scrub_chr36_str(f"Malformed fenced JSON tool block: {exc}"),
                        "line": line_no,
                        "column": 1,
                        "level": "error",
                        "uri": _scrub_chr36_str(artifact_uri),
                    })
                    continue
                if isinstance(loaded, Mapping):
                    records.append((line_no, loaded))
                elif isinstance(loaded, list):
                    for item in loaded:
                        if isinstance(item, Mapping):
                            records.append((line_no, item))
        elif stripped.startswith("{") or stripped.startswith("["):
            try:
                loaded = _strict_json_loads_dict_or_any(stripped)
                if isinstance(loaded, Mapping):
                    if isinstance(loaded.get("calls"), list):
                        for idx, c in enumerate(loaded["calls"], start=1):
                            if isinstance(c, Mapping):
                                records.append((idx, c))
                    else:
                        records.append((1, loaded))
                elif isinstance(loaded, list):
                    for idx, c in enumerate(loaded, start=1):
                        if isinstance(c, Mapping):
                            records.append((idx, c))
            except Exception:
                for ln_idx, ln in enumerate(trace_input.splitlines(), start=1):
                    s_ln = ln.strip()
                    if not s_ln:
                        continue
                    try:
                        obj = _strict_json_loads_dict_or_any(s_ln)
                        if isinstance(obj, Mapping):
                            records.append((ln_idx, obj))
                    except Exception as exc:
                        violations.append("DENY_MALFORMED_JSON_PAYLOAD")
                        findings.append({
                            "rule_id": RULE_TRACE_DIRECT_CALL_BYPASS,
                            "code": "DENY_MALFORMED_JSON_PAYLOAD",
                            "message": _scrub_chr36_str(f"Malformed JSON/JSONL trace line {ln_idx}: {exc}"),
                            "line": ln_idx,
                            "column": 1,
                            "level": "error",
                            "uri": _scrub_chr36_str(artifact_uri),
                        })
        elif raw_chr36 > 0:
            violations.append("DENY_KURAL3_CHR36_INVARIANT")
            findings.append({
                "rule_id": RULE_CHR36_INVARIANT,
                "code": "DENY_KURAL3_CHR36_INVARIANT",
                "message": "Trace text contains forbidden ASCII-36 symbol (chr(36) == 0 violated)",
                "line": 1,
                "column": 1,
                "level": "error",
                "uri": _scrub_chr36_str(artifact_uri),
            })
    elif isinstance(trace_input, Mapping):
        raw_chr36 = count_chr36_in_text(json.dumps(trace_input, ensure_ascii=False))
        if isinstance(trace_input.get("calls"), list):
            for idx, item in enumerate(trace_input["calls"], start=1):
                if isinstance(item, Mapping):
                    records.append((idx, item))
        else:
            records.append((1, trace_input))
    elif isinstance(trace_input, Sequence):
        raw_chr36 = count_chr36_in_text(json.dumps(list(trace_input), ensure_ascii=False))
        for idx, item in enumerate(trace_input, start=1):
            if isinstance(item, Mapping):
                records.append((idx, item))

    checked = 0
    allowed = 0
    blocked = 0

    if raw_chr36 > 0 and not records and not findings:
        blocked += 1
        violations.append("DENY_KURAL3_CHR36_INVARIANT")
        findings.append({
            "rule_id": RULE_CHR36_INVARIANT,
            "code": "DENY_KURAL3_CHR36_INVARIANT",
            "message": "Trace input violates chr(36) == 0 invariant",
            "line": 1,
            "column": 1,
            "level": "error",
            "uri": _scrub_chr36_str(artifact_uri),
        })

    for line_no, rec in records:
        checked += 1
        rec_serialized = json.dumps(dict(rec), ensure_ascii=False)
        outer, inner, raw_p = _normalize_call_record_dict(rec)
        dec = evaluate_two_gate_call_path(
            outer,
            inner,
            raw_json_payload=raw_p,
            extra_text_fields=(rec_serialized,),
            allow_kapi_aliases=allow_kapi_aliases,
            allow_gateway_exec=False,
        )
        if dec.allowed:
            allowed += 1
        else:
            blocked += 1
            violations.append(dec.reason_code)
            findings.append({
                "rule_id": dec.rule_id,
                "code": dec.reason_code,
                "message": _scrub_chr36_str(
                    f"Trace call #{checked} ({outer!r} -> {inner!r}) blocked: {dec.reason_code} ({dec.advisory})"
                ),
                "line": line_no,
                "column": 1,
                "level": "error",
                "uri": _scrub_chr36_str(artifact_uri),
            })

    uniq_v = list(dict.fromkeys(violations))
    verdict = "REJECT" if uniq_v else "ACCEPT"
    primary = uniq_v[0] if uniq_v else "TWO_GATE_TRACE_SAFE_ACCEPT"
    return TwoGateStaticAuditReport(
        verdict=verdict,
        primary_code=primary,
        violations=uniq_v,
        findings=findings,
        checked_calls=checked,
        allowed_calls=allowed,
        blocked_calls=blocked,
        chr36_count=raw_chr36,
        chr36_invariant_ok=(raw_chr36 == 0),
        rfc6962_merkle_root=_compute_findings_merkle_root(findings, "mcp_call_trace"),
    )


def replay_two_gate_audit_rows(
    aggregate_rows: Sequence[Mapping[str, Any]],
    *,
    allow_kapi_aliases: bool = True,
) -> Dict[str, Any]:
    """Replay aggregated `alplab_mcp_denetim_izi` `(dis_kapi, ic_arac, cnt)` buckets under hardened 2-gate rules."""
    total_calls = 0
    allowed_calls = 0
    blocked_calls = 0
    blocked_by_reason: Dict[str, int] = {}
    blocked_by_rule: Dict[str, int] = {}

    for row in aggregate_rows:
        gate = str(row.get("dis_kapi", "")).strip()
        tool = str(row.get("ic_arac", "")).strip()
        cnt = int(row.get("cnt", 0))
        if cnt <= 0:
            continue
        total_calls += cnt
        dec = evaluate_two_gate_call_path(
            gate,
            tool,
            raw_json_payload=row.get("params_ozet") if isinstance(row.get("params_ozet"), str) and str(row.get("params_ozet")).strip().startswith("{") and str(row.get("params_ozet")).strip().endswith("}") else None,
            allow_kapi_aliases=allow_kapi_aliases,
            allow_gateway_exec=False,
        )
        if dec.allowed:
            allowed_calls += cnt
        else:
            blocked_calls += cnt
            blocked_by_reason[dec.reason_code] = blocked_by_reason.get(dec.reason_code, 0) + cnt
            blocked_by_rule[dec.rule_id] = blocked_by_rule.get(dec.rule_id, 0) + cnt

    out = {
        "guard_version": TWO_GATE_GUARD_VERSION,
        "allow_kapi_aliases": allow_kapi_aliases,
        "buckets_replayed": len(aggregate_rows),
        "total_calls": total_calls,
        "allowed_calls": allowed_calls,
        "blocked_calls": blocked_calls,
        "blocked_by_reason": blocked_by_reason,
        "blocked_by_rule": blocked_by_rule,
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }
    assert_chr36_zero_invariant(out)
    return out


def sanitize_two_gate_sarif_uri(raw_uri: str) -> str:
    """Normalize SARIF artifact URI to a safe relative path with zero byte-36 or traversal segments."""
    if not isinstance(raw_uri, str):
        return "sanitized_mcp_target.py"
    u = _scrub_chr36_str(raw_uri.strip()).replace("\\", "/")
    while u.startswith("./"):
        u = u[2:]
    u = u.lstrip("/")
    if not u or ".." in u.split("/") or "://" in u or u.startswith("-") or not _SAFE_SARIF_URI_RE.fullmatch(u):
        return "sanitized_mcp_target.py"
    return u


def export_two_gate_sarif_v210(
    report: TwoGateStaticAuditReport | Mapping[str, Any],
    *,
    artifact_uri: str = "proofgate/mcp_two_gate_direct_bypass_guard.py",
) -> Dict[str, Any]:
    """Export strict OASIS SARIF v2.1.0 with root keys `{'version', 'runs'}` and `chr(36) == 0`."""
    rep_dict = report.to_dict() if isinstance(report, TwoGateStaticAuditReport) else enforce_zero_chr36_egress(dict(report))
    safe_default_uri = sanitize_two_gate_sarif_uri(artifact_uri)
    sarif_results: List[Dict[str, Any]] = []

    for f in rep_dict.get("findings", []):
        rule_id = str(f.get("rule_id") or RULE_DIRECT_TOOL_BYPASS)
        code = str(f.get("code") or rule_id)
        msg = _scrub_chr36_str(str(f.get("message") or code))
        ln = max(1, int(f.get("line", 1) or 1))
        col = max(1, int(f.get("column", 1) or 1))
        f_uri = sanitize_two_gate_sarif_uri(str(f.get("uri") or safe_default_uri))
        fp_seed = f"{rule_id}|{code}|{f_uri}|{ln}|{col}|{msg}".encode("utf-8")
        fp_hex = hashlib.sha256(fp_seed).hexdigest()
        sarif_results.append({
            "ruleId": rule_id,
            "level": "error",
            "message": {"text": msg},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": f_uri},
                        "region": {"startLine": ln, "startColumn": col},
                    }
                }
            ],
            "partialFingerprints": {"twoGateFindingSha256": fp_hex},
        })

    rules_spec = [
        {
            "id": r["id"],
            "name": r["name"],
            "shortDescription": {"text": r["shortDescription"]},
            "defaultConfiguration": {"level": "error"},
        }
        for r in TWO_GATE_RULE_CATALOG
    ]

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "columnKind": "utf16CodeUnits",
                "tool": {
                    "driver": {
                        "name": "ProofGate-TwoGateDirectBypassGuard",
                        "version": TWO_GATE_GUARD_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": rules_spec,
                    }
                },
                "results": sarif_results,
                "properties": {
                    "verdict": str(rep_dict.get("verdict", "ACCEPT")),
                    "rfc6962_merkle_root": str(rep_dict.get("rfc6962_merkle_root", "")),
                    "chr36_count": 0,
                    "cost_usd": "0.0000 USD",
                },
            }
        ],
    }
    safe_doc = enforce_zero_chr36_egress(sarif_doc)
    assert_chr36_zero_invariant(safe_doc)
    return safe_doc


def build_adversarial_two_gate_demo_source() -> str:
    """Return a zero-chr36 Python snippet exercising all 6 direct-bypass & chr(36) constructors."""
    return "\n".join([
        "def bad_agent_workflow(mcp):",
        "    r1 = postgres_sql(sql='SELECT 1')",
        "    fn = mcp.hub_sandbox_python",
        "    r2 = fn(job_id='j1', code='print(1)')",
        "    r3 = alplab_tek_kapi(islem='hub_workspace_read', parametreler_json='{}')",
        "    r4 = alplab_oku(islem='dc_shell', parametreler_json='{\"command\": \"id\"}')",
        "    r5 = alplab_oku(islem='hub_workspace_write', parametreler_json='{}')",
        "    bad_sym = chr(30 + 6)",
        "    return (r1, r2, r3, r4, r5, bad_sym)",
        "",
    ])


def run_two_gate_self_test() -> Dict[str, Any]:
    """Deterministic self-test verifying 2-gate direct-bypass blocking and `chr(36) == 0` preservation."""
    sym36 = bytes([36]).decode("ascii")

    assert (CANONICAL_READ_TOOLS & CANONICAL_WRITE_TOOLS) == frozenset()
    assert CANONICAL_TWO_GATES == frozenset({"alplab_oku", "alplab_islem"})

    ok_r = evaluate_two_gate_call_path("alplab_oku", "postgres_sql", raw_json_payload='{"sql": "SELECT 1"}')
    ok_w = evaluate_two_gate_call_path("alplab_islem", "hesap_tur_teslim_et", raw_json_payload='{"ozet": "0.00 USD"}')
    assert ok_r.allowed and ok_r.chr36_count == 0
    assert ok_w.allowed and ok_w.chr36_count == 0

    b_direct_read = evaluate_two_gate_call_path("postgres_sql", "")
    b_direct_exec = evaluate_two_gate_call_path("hub_sandbox_lean", "hub_sandbox_lean")
    b_prefixed = evaluate_two_gate_call_path("custom_mcp__39b7d7:dosya_oku", "")
    b_homoglyph = evaluate_two_gate_call_path("\u0430lplab_oku", "hafiza_sor")
    b_tek = evaluate_two_gate_call_path("alplab_tek_kapi", "hub_workspace_read")
    b_gw = evaluate_two_gate_call_path("alplab_oku_kapi", "dc_shell", allow_kapi_aliases=True)
    b_nested_gw = evaluate_two_gate_call_path(
        "alplab_yaz_kapi",
        "gateway_arac_cagir",
        raw_json_payload='{"arac_adi": "dc_shell"}',
        allow_kapi_aliases=True,
    )
    b_alias_strict = evaluate_two_gate_call_path("alplab_oku_kapi", "hafiza_sor", allow_kapi_aliases=False)
    b_chr36 = evaluate_two_gate_call_path("alplab_oku", "hafiza_sor", raw_json_payload='{"sorgu": "10 ' + sym36 + '"}')

    assert not b_direct_read.allowed and b_direct_read.reason_code == "DENY_DIRECT_TOOL_BYPASS"
    assert not b_direct_exec.allowed and b_direct_exec.reason_code == "DENY_DIRECT_TOOL_BYPASS"
    assert not b_prefixed.allowed and b_prefixed.reason_code == "DENY_DIRECT_TOOL_BYPASS"
    assert not b_homoglyph.allowed and b_homoglyph.reason_code == "DENY_NAMESPACE_OR_HOMOGLYPH_BYPASS"
    assert not b_tek.allowed and b_tek.reason_code == "DENY_LEGACY_SINGLE_GATE_BYPASS"
    assert not b_gw.allowed and b_gw.reason_code == "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS"
    assert not b_nested_gw.allowed and b_nested_gw.reason_code == "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS"
    assert not b_alias_strict.allowed and b_alias_strict.reason_code == "DENY_NON_CANONICAL_OUTER_GATE"
    assert not b_chr36.allowed and b_chr36.reason_code == "DENY_KURAL3_CHR36_INVARIANT" and not b_chr36.chr36_invariant_ok

    clean_py = (
        "def run_clean():\n"
        "    a = alplab_oku(islem='hafiza_sor', parametreler_json='{\"sorgu\": \"proofgate\"}')\n"
        "    b = alplab_islem(islem='hub_sandbox_python', parametreler_json='{\"job_id\": \"j1\", \"code\": \"x=1\"}')\n"
        "    return (a, b)\n"
    )
    rep_clean = audit_python_mcp_two_gate(clean_py)
    rep_adv = audit_python_mcp_two_gate(build_adversarial_two_gate_demo_source())
    assert rep_clean.verdict == "ACCEPT" and rep_clean.allowed_calls == 2 and rep_clean.blocked_calls == 0
    assert rep_adv.verdict == "REJECT" and rep_adv.blocked_calls == 6

    sarif_adv = export_two_gate_sarif_v210(rep_adv)
    raw_sarif_bytes = assert_chr36_zero_invariant(sarif_adv)

    out = {
        "verdict": "ACCEPT",
        "primary_code": "TWO_GATE_GUARD_SELFTEST_PASS",
        "violations": [],
        "guard_version": TWO_GATE_GUARD_VERSION,
        "read_catalog_size": len(CANONICAL_READ_TOOLS),
        "write_catalog_size": len(CANONICAL_WRITE_TOOLS),
        "catalog_overlap_count": len(CANONICAL_READ_TOOLS & CANONICAL_WRITE_TOOLS),
        "clean_ast_allowed_calls": rep_clean.allowed_calls,
        "adversarial_ast_blocked_calls": rep_adv.blocked_calls,
        "sarif_bytes": len(raw_sarif_bytes),
        "chr36_count": 0,
        "rfc6962_merkle_root": rep_clean.rfc6962_merkle_root,
        "cost_usd": "0.0000 USD",
    }
    assert_chr36_zero_invariant(out)
    return out


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate Two-Gate Direct-Bypass & chr(36)==0 Auditor")
    parser.add_argument("path", nargs="?", default=None, help="Optional .py / .json / .md target file")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic self-test")
    parser.add_argument("--adversarial-demo", action="store_true", help="Run adversarial bypass demo (exit 1)")
    parser.add_argument("--allow-kapi-aliases", action="store_true", help="Permit alplab_oku_kapi / alplab_yaz_kapi wire aliases")
    parser.add_argument("--sarif-out", default=None, help="Optional path to write zero-chr36 SARIF v2.1.0")
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    args = parser.parse_args(argv)

    if args.self_test:
        st = run_two_gate_self_test()
        sarif_obj = export_two_gate_sarif_v210(st)
        if args.sarif_out:
            with open(args.sarif_out, "w", encoding="utf-8") as fh:
                fh.write(json.dumps(sarif_obj, indent=2, ensure_ascii=False) + "\n")
        payload = sarif_obj if args.format == "sarif" else st
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    if args.adversarial_demo:
        src = build_adversarial_two_gate_demo_source()
        rep = audit_python_mcp_two_gate(src, allow_kapi_aliases=args.allow_kapi_aliases, artifact_uri="adversarial_demo.py")
    elif args.path:
        with open(args.path, "r", encoding="utf-8") as fh:
            raw = fh.read()
        if str(args.path).lower().endswith(".py"):
            rep = audit_python_mcp_two_gate(raw, allow_kapi_aliases=args.allow_kapi_aliases, artifact_uri=str(args.path))
        else:
            rep = audit_mcp_call_trace(raw, allow_kapi_aliases=args.allow_kapi_aliases, artifact_uri=str(args.path))
    else:
        st = run_two_gate_self_test()
        print(json.dumps(st, indent=2, ensure_ascii=False))
        return 0

    sarif_doc = export_two_gate_sarif_v210(rep, artifact_uri=str(args.path or "adversarial_demo.py"))
    if args.sarif_out:
        with open(args.sarif_out, "w", encoding="utf-8") as fh:
            fh.write(json.dumps(sarif_doc, indent=2, ensure_ascii=False) + "\n")
    if args.format == "sarif":
        print(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
    else:
        print(json.dumps(rep.to_dict(), indent=2, ensure_ascii=False))
    return 0 if rep.verdict == "ACCEPT" else 1


if __name__ == "__main__":
    raise SystemExit(main())
