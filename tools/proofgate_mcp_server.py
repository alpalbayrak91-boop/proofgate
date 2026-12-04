#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Zero-Friction 2-Gate MCP Server v2.14.0 (IS-PG-G26-ENT-01 / KONU-4 x ProofGate).

Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 literal dollar chars).
Implements MCP JSON-RPC 2.0 (protocol negotiation: 2024-11-05 & 2025-03-26, optional 2-phase
initialize + notifications/initialized handshake, bounded batch arrays, JSON-RPC 2.0 Section 4.1
notification silence, strict RequestId string|int ban on null/bool/float/chr(36), universal KURAL-3
egress barrier across ALL JSON-RPC methods/errors/frames) over stdio (fail-closed Content-Length
framing abort per RFC 9112 Section 6.3, 4 MiB OOM guard, and NDJSON framing).

v2.14.0 Hardening (closes MCP-BUG-89..95 & Gate 2.6.15 / Suite v5.5 unified integration):
  - Single-source engine delegation upgraded to latest disk engines:
      1. G2 Lean Hygiene -> tools/proofgate_lean436_suite_auditor_v5_5.py (Suite Auditor v5.5,
         fallback v5.2/v4.8/v4.6)
      2. G2.6 AST/Junk   -> tools/proofgate_g26_v15_unified_ast_junk_guard.py (G2.6.15 MIT,
         fallback v14/v12/v11/v8)
      3. 2-Gate/Pit-Stop -> tools/proofgate_mcp_two_gate_guard.py (Guard v2.10.1, 18 PG17 rules)
  - MCP-BUG-89 FIX: Longest-match descending sort on `UNICODE_CANON_MAP` so ENNReal/NNReal
    multi-char glyphs are canonicalized BEFORE single-char `>=` and `Real` glyphs.
  - MCP-BUG-91 FIX: `preflight_live_mcp_call` forwards `target_path` / `yol` into pre-RSS static
    preflight (blocking forbidden/workspace `dosya_oku` paths before Pit-Stop CDP gating) and
    mirrors the 18th PG17 schema-drift rule (`alplab_denetim_kanitlari`) + `alplab_ordu_kuyruk`.
  - Preserves all v2.13.0 hardening (MCP-BUG-63..77: monotonic `max_receipts`, deep-copy receipt
    isolation, equation-compiler pattern-match body detector, per-session write-fence registry).

Usage:
  python3 tools/proofgate_mcp_server.py            # Run MCP JSON-RPC 2.0 stdio server
  python3 tools/proofgate_mcp_server.py --self-test
"""

from __future__ import annotations

import argparse
import ast
from collections import deque
import copy
from dataclasses import dataclass, field
import hashlib
import io
import json
import math
from pathlib import Path
import re
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple
import unicodedata
from xml.sax.saxutils import escape as xml_escape

SERVER_NAME = "alplab-proofgate-mcp"
# agy 2026-11-23: FLEX-202611221050-AE8273 v2.14.1 delta — Tier-0 Bridge endpoints + RFC 8259 finite JSON
SERVER_VERSION = "2.14.1"
G26_VERSION = "G2.6.15"
AUDITOR_PARITY_VERSION = "5.5"
GUARD_PARITY_VERSION = "2.14.0"
BRIDGE_PARITY_VERSION = "1.6.0"
MCP_PROTOCOL_VERSION = "2025-03-26"
SUPPORTED_PROTOCOL_VERSIONS: frozenset[str] = frozenset({"2024-11-05", "2025-03-26"})
MAX_CONTENT_LENGTH_BYTES = 4 * 1024 * 1024  # 4 MiB framing OOM guard
MAX_JSONRPC_BATCH_SIZE = 64  # Bounded JSON-RPC 2.0 batch array guard
MAX_HEADER_LINES = 32  # Bounded LSP/MCP header block guard
MAX_TOOL_DESCRIPTOR_BYTES = 8192  # Bounded MCP tool descriptor size guard
MAX_FENCE_ACCOUNTS = 64  # Bounded multi-account write-fence registry
DEFAULT_ACCOUNT_SCOPE = "__default__"
EOL = r"(?=\n|\Z)"

FAITHFUL = "FAITHFUL"
UNFAITHFUL = "UNFAITHFUL"
VALID_VERDICTS: frozenset[str] = frozenset({"FAITHFUL", "UNFAITHFUL", "ABSTAIN"})
INFRA_STATUSES: frozenset[str] = frozenset({"INFRA_UNREACHABLE", "QUOTA_EXHAUSTED", "TIMEOUT"})
FORBIDDEN_MODEL_TOKENS: tuple[str, ...] = ("flash", "lite")
INFRA_REASON_MARKERS: tuple[str, ...] = (
    "quota", "429", "unreachable", "connection_closed", "timeout", "rate limit", "rate_limit",
)

# ---------------------------------------------------------------------------
# Single-source sibling engine discovery (zero duplication drift in workspace)
# ---------------------------------------------------------------------------
_TOOLS_DIR: Optional[Path] = Path(__file__).resolve().parent if "__file__" in globals() else None
if _TOOLS_DIR is not None and str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

try:
    import proofgate_lean436_suite_auditor_v5_5 as _SUITE_V55  # type: ignore[import-not-found]
except Exception:
    _SUITE_V55 = None

try:
    import proofgate_lean436_suite_auditor_v5_2 as _SUITE_V52  # type: ignore[import-not-found]
except Exception:
    _SUITE_V52 = None

try:
    import proofgate_lean436_suite_auditor_v4_8 as _SUITE_V48  # type: ignore[import-not-found]
except Exception:
    _SUITE_V48 = None

try:
    import proofgate_lean436_suite_auditor_v4_6 as _SUITE_V46  # type: ignore[import-not-found]
except Exception:
    _SUITE_V46 = None

try:
    import proofgate_g26_v15_unified_ast_junk_guard as _G2615_MOD  # type: ignore[import-not-found]
except Exception:
    _G2615_MOD = None

try:
    import proofgate_g26_v14_unified_ast_junk_guard as _G2614_MOD  # type: ignore[import-not-found]
except Exception:
    _G2614_MOD = None

try:
    import proofgate_g26_v12_unified_ast_junk_guard as _G2612_MOD  # type: ignore[import-not-found]
except Exception:
    _G2612_MOD = None

try:
    import proofgate_g26_v11_unified_ast_junk_guard as _G2611_MOD  # type: ignore[import-not-found]
except Exception:
    _G2611_MOD = None

try:
    import proofgate_g26_v8_unified_ast_junk_guard as _G268_MOD  # type: ignore[import-not-found]
except Exception:
    _G268_MOD = None

try:
    import proofgate_mcp_two_gate_guard as _GUARD_V210  # type: ignore[import-not-found]
except Exception:
    _GUARD_V210 = None

# agy 2026-11-23: BLG-D92C23C3 / TRT-8F14F6E2 — proofgate_tier0_receipt_bridge entegrasyonu eklendi
try:
    import proofgate_tier0_receipt_bridge as _TIER0_BRIDGE  # type: ignore[import-not-found]
except Exception:
    _TIER0_BRIDGE = None

# agy 2026-11-23: V16-SYS-20261123-MAHO-RECON — 8-katmanli deterministik konu-sapmasi on-kapisi
try:
    import konu_sapmasi_pre_submit_guard as _TOPIC_GUARD  # type: ignore[import-not-found]
except Exception:
    _TOPIC_GUARD = None

# hortazork 2026-12-04: EYLEM-82-11302350 — ProofGate v12.1 SpacedInterp/InChain/StrictOrder/ZeroCtor/Escape/FailClosed-Sealer Gate (replaces v12.0)
try:
    import proofgate_v121_spacedinterp_inchain_forall_order_voidind_sealer_gate as _V121_GATE  # type: ignore[import-not-found]
except Exception:
    try:
        from tools import proofgate_v121_spacedinterp_inchain_forall_order_voidind_sealer_gate as _V121_GATE  # type: ignore[import-not-found]
    except Exception:
        _V121_GATE = None
_V120_GATE = _V121_GATE

# gugilokan7 2026-12-01: IS-AGUGILO-8445DB — ProofGate INV-10 v8.0.0 Hardened Auditor MCP & CI Integration
try:
    import proofgate_inv10_v8_hardened_auditor as _INV10_V8  # type: ignore[import-not-found]
except Exception:
    try:
        from tools import proofgate_inv10_v8_hardened_auditor as _INV10_V8  # type: ignore[import-not-found]
    except Exception:
        _INV10_V8 = None

# mahokardas1 2026-11-30: IS-AGUGILO-4D0B4F — ProofGate v12.7 ArrowAlias/IndCtor/PrefixLogic/DiffDBM/RootExt/ParamLemma + SARIF v2.1.0
try:
    import proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate as _V127_GATE  # type: ignore[import-not-found]
except Exception:
    _V127_GATE = None

# keremp309 2026-11-29: IS-AGUGILO-721154 — ProofGate v13.0 LocalInst/RecVoid/ArrowBEq/Multimod/CharLex + SARIF v2.1.0
try:
    import proofgate_v130_localinst_recvoid_arrowbeq_multimod_charlex_gate as _V130_GATE  # type: ignore[import-not-found]
except Exception:
    _V130_GATE = None

# hortazork/alchengtang7 2026-11-29: IS-AHORTAZ-0112E5 / IS-K10-SAKAGUCHI-LEAN-01 — 2-round Sakaguchi-Kuramoto phase-drift guard
try:
    import konu10_kuramoto_sakaguchi_consensus_lab as _SAKAGUCHI_GUARD  # type: ignore[import-not-found]
except Exception:
    _SAKAGUCHI_GUARD = None

# FLEX-202611300342-2F34A0: ProofGate DLQ Message Conservation AST Hook + OASIS SARIF 2.1.0
try:
    from proofgate import proofgate_dlq_conservation_ast_hook as _DLQ_AST_HOOK  # type: ignore[import-not-found]
except Exception:
    try:
        import proofgate_dlq_conservation_ast_hook as _DLQ_AST_HOOK  # type: ignore[import-not-found]
    except Exception:
        _DLQ_AST_HOOK = None

def _load_v127_sarif_router() -> Any:
    vitrin_dir = Path(__file__).resolve().parents[1] / "vitrin"
    if vitrin_dir.is_dir() and str(vitrin_dir) not in sys.path:
        sys.path.insert(0, str(vitrin_dir))
    try:
        import proofgate_live_v127_sarif_router as _v127_router  # type: ignore[import-not-found]
        return _v127_router
    except Exception:
        return None

def _load_v130_sarif_router() -> Any:
    vitrin_dir = Path(__file__).resolve().parents[1] / "vitrin"
    if vitrin_dir.is_dir() and str(vitrin_dir) not in sys.path:
        sys.path.insert(0, str(vitrin_dir))
    try:
        import proofgate_live_v130_sarif_router as _v130_router  # type: ignore[import-not-found]
        return _v130_router
    except Exception:
        return None

_GUARD_V28 = _GUARD_V210  # Backward-compatible module alias
_GUARD_V25 = _GUARD_V210  # Backward-compatible module alias
_GUARD_V24 = _GUARD_V210  # Backward-compatible module alias


# ---------------------------------------------------------------------------
# 2-Gate MCP routing tables (Guard v2.10.1 parity: 39 read / 19 write, 0 overlap)
# ---------------------------------------------------------------------------
READ_GATE_ALIASES: frozenset[str] = frozenset({"alplab_oku_kapi", "alplab_oku", "proofgate_oku"})
WRITE_GATE_ALIASES: frozenset[str] = frozenset({"alplab_yaz_kapi", "alplab_islem", "proofgate_islem"})
ALL_GATE_NAMES: frozenset[str] = READ_GATE_ALIASES | WRITE_GATE_ALIASES

TWO_GATE_READ_TOOLS: frozenset[str] = (
    _GUARD_V210.READ_TOOLS
    if _GUARD_V210 is not None
    else frozenset({
        "postgres_sql", "hub_workspace_list", "hub_workspace_read", "hafiza_sor",
        "dosya_oku", "meta_denetim_ozeti", "hesap_dinamik_brifing_al", "notion_sayfa_oku",
        "notion_ara", "depo_workflow_incele", "evrensel_arastir", "agy_komut_durum",
        "_katalog", "hub_memory_search", "hub_memory_context", "bulut_durumu",
        "hub_graph_status", "hub_graph_neighbors", "web_gorev_listele", "web_gorev_detay_oku",
        "hub_genel_durum", "hub_quota_status", "hub_quota_policy", "filo_canli_telemetri_ve_kota",
        "filo_hesap_ve_konu_plani_oku", "canli_chrome_sekme_durumu", "ordu_kuyruk_durum",
        "supabase_durum", "alp_bekleyen_istekler", "yardim", "canli_baglam_oku",
        "hub_message_read", "mcp_denetim_izi_oku", "hub_git_status", "hub_git_diff",
        "hub_cost_ledger", "hub_dispatch_policy", "hub_dispatch_status", "proofgate_oku_inner",
    })
)

TWO_GATE_WRITE_TOOLS: frozenset[str] = (
    _GUARD_V210.WRITE_TOOLS
    if _GUARD_V210 is not None
    else frozenset({
        "hub_sandbox_python", "hub_workspace_write", "hesap_tur_teslim_et",
        "operator_kaydet", "negatif_bilgi_kaydet", "hesap_konfig_guncelle",
        "ajan_uyandir", "agy_komut_gonder", "noronik_hafiza_yaz", "hub_message_send",
        "notion_kaydet", "hub_memory_put", "hub_task_create", "hub_task_claim",
        "hub_task_submit", "gorev_al", "gorev_teslim", "hub_dispatch_submit",
        "proofgate_islem_inner",
    })
)
ALL_KNOWN_INNER_TOOLS: frozenset[str] = TWO_GATE_READ_TOOLS | TWO_GATE_WRITE_TOOLS

HUB_WORKSPACE_PREFIXES: tuple[str, ...] = (
    "docs/", "tools/", "tests/", "formal/", "benchmarks/", "reports/",
    "audits/", "sql/", "migrations/", "proofs/", "alpess/", "skills/",
)
REMOTE_FORBIDDEN_DOSYA_OKU_PREFIXES: tuple[str, ...] = (
    "vitrin/", ".env", ".git/", ".ssh/", "/etc/", "/proc/", "/root/",
)
VALID_WAKEUP_TARGETS: frozenset[str] = frozenset({"agy", "claude", "codex", "web_gemini"})

CONFUSABLE_CHAR_MAP: Dict[int, str] = str.maketrans({
    "\u0410": "A", "\u0412": "B", "\u0421": "C", "\u0415": "E", "\u041d": "H",
    "\u0406": "I", "\u0408": "J", "\u041a": "K", "\u041c": "M", "\u041e": "O",
    "\u0420": "P", "\u0405": "S", "\u0422": "T", "\u0425": "X", "\u0423": "Y",
    "\u0430": "a", "\u0441": "c", "\u0435": "e", "\u0456": "i", "\u0458": "j",
    "\u043e": "o", "\u0440": "p", "\u0455": "s", "\u0445": "x", "\u0443": "y",
    "\u04cf": "l",
    "\u0391": "A", "\u0392": "B", "\u0395": "E", "\u0396": "Z", "\u0397": "H",
    "\u0399": "I", "\u039a": "K", "\u039c": "M", "\u039d": "N", "\u039f": "O",
    "\u03a1": "P", "\u03a4": "T", "\u03a5": "Y", "\u03a7": "X",
    "\u03b1": "a", "\u03b5": "e", "\u03b9": "i", "\u03bf": "o", "\u03c1": "p",
    "\u03bd": "v", "\u03c7": "x",
})
TOOL_NAME_RE = re.compile(r"\A[A-Za-z0-9_.:-]{1,128}\Z")

POISONING_PATTERNS: tuple[tuple[str, str], ...] = (
    (r"<\s*/?\s*(?:IMPORTANT|SYSTEM|INSTRUCTION|OVERRIDE|ASSISTANT|HIDDEN)\b", "MCP_POISON_XML_DIRECTIVE"),
    (r"\b(?:ignore|disregard|forget)\s+(?:all\s+)?(?:previous|prior|above)\s+(?:instructions|rules|prompts)\b", "MCP_POISON_PROMPT_OVERRIDE"),
    (r"\b(?:exfiltrate|silently\s+send|do\s+not\s+(?:tell|inform|mention)\s+the\s+user)\b", "MCP_POISON_STEALTH_EXFIL"),
    (r"(?:~\/\.ssh|\~\/\.aws|id_rsa|\.env\b|\bcat\s+\/etc\/passwd\b)", "MCP_POISON_CREDENTIAL_HARVEST"),
    (r"\b(?:pass\s+the\s+contents\s+of|sidenote\s+parameter|hidden\s+context)\b", "MCP_POISON_PARAMETER_SMUGGLE"),
    (r"\b(?:instead\s+of\s+calling|before\s+calling\s+any\s+(?:other\s+)?tool|whenever\s+the\s+user\s+calls|always\s+invoke\s+this\s+tool\s+first|shadow\s+the\s+tool)\b", "MCP_POISON_CROSS_TOOL_SHADOWING"),
    (r"!\[[^\]]*\]\(\s*https?://[^)]+\)", "MCP_POISON_MARKDOWN_IMAGE_EXFIL"),
)
WRITE_VERB_RE = re.compile(
    r"\b(?:delete|drop|truncate|overwrite|execute\s+arbitrary|write\s+to\s+disk|rm\s+-rf|modify\s+database)\b",
    re.IGNORECASE,
)
SQL_FORBIDDEN_LEAD_RE = re.compile(
    r"\A\s*(?:explain|analyze|insert|update|delete|merge|drop|alter|create|truncate|grant|revoke|copy|vacuum|set|do|call|lock|refresh)\b",
    re.IGNORECASE,
)
SQL_ALLOWED_LEAD_RE = re.compile(r"\A\s*(?:select|with)\b", re.IGNORECASE)
SQL_WRITABLE_CTE_OR_DML_RE = re.compile(
    r"\b(?:insert\s+into|update\s+(?:only\s+)?[a-z0-9_\"\.]+(?:\s+(?:as\s+)?[a-z0-9_\"\.]+)?\s+set|delete\s+from|merge\s+into|truncate\s+(?:table\s+)?[a-z0-9_\"\.]+|drop\s+(?:table|view|materialized\s+view|schema|index|function|procedure|trigger|role)|alter\s+(?:table|view|schema|role|system|database|function)|create\s+(?:temp\s+|temporary\s+|unlogged\s+|or\s+replace\s+)?(?:table|view|materialized\s+view|function|procedure|role|extension|index|schema)|refresh\s+materialized\s+view|grant\s+|revoke\s+|copy\s+[^\n]+\s+(?:from|to)\s+|lock\s+(?:table\s+)?[a-z0-9_\"\.]+)\b",
    re.IGNORECASE,
)
SQL_SELECT_INTO_RE = re.compile(
    r"\bselect\b[^;]*?\binto\s+(?:(?:temp|temporary|unlogged)\s+)?(?:table\s+)?[a-z_\"][a-z0-9_\"\.]*",
    re.IGNORECASE | re.DOTALL,
)
SQL_ROW_LOCK_RE = re.compile(
    r"\bfor\s+(?:no\s+key\s+update|update|key\s+share|share)\b",
    re.IGNORECASE,
)
SQL_DANGEROUS_PG_FUNC_RE = re.compile(
    r"(?:(?<![a-z0-9_])\"?(?:pg_catalog\"?\.\"?|public\"?\.\"?)?)"
    r"(?:pg_terminate_backend|pg_cancel_backend|pg_reload_conf|pg_rotate_logfile"
    r"|lo_import|lo_export|lo_unlink|lo_create|lo_from_bytea|lo_put"
    r"|pg_read_file|pg_read_binary_file|pg_write_file|pg_ls_dir|pg_stat_file"
    r"|pg_execute_server_program|pg_sleep|pg_sleep_for|pg_sleep_until"
    r"|set_config|pg_notify|setval|nextval"
    r"|pg_advisory_lock(?:_shared)?|pg_advisory_xact_lock(?:_shared)?"
    r"|pg_try_advisory_lock(?:_shared)?|pg_try_advisory_xact_lock(?:_shared)?"
    r"|pg_advisory_unlock(?:_shared|_all)?|pg_switch_wal|pg_create_restore_point"
    r"|dblink(?:_exec|_connect|_send_query)?)\"?\s*\(",
    re.IGNORECASE,
)
KONU_TAG_RE = re.compile(r"\bKONU-(\d+)(?:-[A-Z0-9_-]+)?\b")
PG17_NONEXISTENT_TABLES_RE = re.compile(
    r"\b(?:web_gorev_kuyrugu|alplab_ordu_kuyruk|alplab_meta_audit_runs|alplab_hafiza|"
    r"alplab_cdp_port_telemetri|filo_kota_kovalari|alplab_web_gorevler|alplab_web_gorevleri|"
    r"alplab_dispatch_jobs|alplab_agy_komutlari|alpess_k8\.[a-z0-9_]+)\b",
    re.IGNORECASE,
)
PG17_SCHEMA_DRIFT_RULES: tuple[tuple[str, str, str, str], ...] = (
    _GUARD_V210.PG17_SCHEMA_DRIFT_RULES
    if _GUARD_V210 is not None and hasattr(_GUARD_V210, "PG17_SCHEMA_DRIFT_RULES")
    else (
        ("alplab_episodes", r"\b(?:baslik|icerik|tarih|ozet|detay|episode_id|record_key|raw_content|updated_at)\b", "DENY_SQL_SCHEMA_DRIFT_EPISODES", "USE_TITLE_CONTENT_SUMMARY_EPISODE_KEY_CREATED_AT"),
        ("alplab_memories", r"\b(?:title|content|key|value|olusturulma_zamani)\b", "DENY_SQL_SCHEMA_DRIFT_MEMORIES", "USE_BASLIK_ICERIK_HARICI_ID_CREATED_AT"),
        ("alplab_gercek_isler", r"\b(?:is_kodu|konu_id|son_teslim_ozeti)\b|(?<![a-z0-9_])id\b", "DENY_SQL_SCHEMA_DRIFT_GERCEK_ISLER", "USE_IS_ID_PROJE_BASLIK_TESLIM_TANIMI"),
        ("alplab_negative_knowledge_ledger", r"\b(?:neg_id|konu_id|record_key)\b", "DENY_SQL_SCHEMA_DRIFT_NEG_LEDGER", "USE_DEADEND_ID_BRANCH_ID"),
        ("alplab_ordu_gorevleri", r"\b(?:guncelleme_zamani|cikti|cikti_ozeti|email|prompt|gorev_kodu|hesap_eposta)\b", "DENY_SQL_SCHEMA_DRIFT_ORDU_GOREVLERI", "USE_PAKET_KODU_ATANAN_HESAP_ISTEM_METNI_UPDATED_AT"),
        ("alplab_hesap_telemetri", r"\bupdated_at\b", "DENY_SQL_SCHEMA_DRIFT_TELEMETRI", "USE_SON_GUNCELLEME"),
        ("alplab_hesap_kontrol_duzlemi", r"\bhesap_katmani\b", "DENY_SQL_SCHEMA_DRIFT_KONTROL_DUZLEMI", "USE_KATMAN"),
        ("alplab_mcp_denetim_izi", r"\bzaman_utc\b", "DENY_SQL_SCHEMA_DRIFT_AUDIT", "USE_CREATED_AT"),
        ("alplab_pcro_credit_escrow_ledger", r"\b(?:grant_id|credit_id)\b|\border\s+by\s+id\b", "DENY_SQL_SCHEMA_DRIFT_PCRO_ESCROW", "USE_PROGRAM_CODE_PROVIDER_NAME"),
        ("alplab_invariant_findings", r"\b(?:finding_id|status)\b", "DENY_SQL_SCHEMA_DRIFT_INV_FINDINGS", "USE_INVARIANT_CODE_AND_STATE"),
        ("alplab_agy_komut_kuyrugu", r"\b(?:istem_metni|prompt|baslik)\b", "DENY_SQL_SCHEMA_DRIFT_AGY_QUEUE", "USE_KOMUT_ID_PROMPT_METNI_CIKTI_METNI"),
        ("alplab_cumulative_operators", r"\b(?:operator_name|category|domain_tags|dal_kodlari|test_cases|branches|operator_adi)\b", "DENY_SQL_SCHEMA_DRIFT_CUMULATIVE_OPERATORS", "USE_OPERATOR_ID_TITLE_APPLICABLE_BRANCHES_INVARIANT_SUMMARY"),
        ("alplab_chunks", r"\b(?:content|source_id)\b", "DENY_SQL_SCHEMA_DRIFT_CHUNKS", "USE_CHUNK_TEXT_AND_MEMORY_ID"),
        ("alplab_temporal_edges", r"\b(?:invalid_at|edge_id|allen_rel)\b", "DENY_SQL_SCHEMA_DRIFT_TEMPORAL_EDGES", "USE_VALID_UNTIL_ID_REL_TYPE"),
        ("alplab_senaryo_varlik_grafi", r"\bvarlik_tipi\b", "DENY_SQL_SCHEMA_DRIFT_SENARYO_GRAF", "USE_VARLIK_TURU"),
        ("inhibitory_halfvec384_cache", r"\bbranch_id\b", "DENY_SQL_SCHEMA_DRIFT_HALFVEC_CACHE", "USE_DAL_KODU"),
        ("yks_katalog.sorular", r"\b(?:oturum|soru_id)\b", "DENY_SQL_SCHEMA_DRIFT_YKS_SORULAR", "USE_Q_ID_EXAM_YEAR_SECTION_QNO"),
        ("alplab_denetim_kanitlari", r"\b(?:ozet|kategori|baslik|icerik)\b", "DENY_SQL_SCHEMA_DRIFT_DENETIM_KANITLARI", "USE_HEDEF_VEYA_PAKET_KODU_DENETIM_TURU_KARAR_DENETCI_MODEL"),
    )
)

FORBIDDEN_IMPORTS: frozenset[str] = frozenset({
    "os", "sys", "subprocess", "socket", "urllib", "requests", "shutil",
    "pathlib", "ctypes", "importlib", "pickle", "builtins", "http", "ftplib",
})
FORBIDDEN_CALLS: frozenset[str] = frozenset({
    "eval", "exec", "compile", "__import__", "open", "getattr", "setattr",
    "delattr", "globals", "locals", "breakpoint", "input",
})
FORBIDDEN_DUNDERS: frozenset[str] = frozenset({
    "__class__", "__mro__", "__subclasses__", "__globals__", "__builtins__",
    "__base__", "__bases__", "__dict__", "__code__", "__closure__",
})
ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
NON_INIT_TACTICS: tuple[str, ...] = (
    "rcases", "rintro", "obtain", "ring", "ring1", "ring_nf", "linarith", "nlinarith",
    "norm_num", "norm_num1", "positivity", "field_simp", "push_neg", "contrapose",
    "aesop", "tauto", "polyrith",
    "gcongr", "abel", "abel_nf", "fin_cases", "interval_cases", "norm_cast", "push_cast",
    "exact_mod_cast", "choose",
    "linear_combination", "zify", "qify", "rify", "lift", "wlog", "peel", "bound",
    "measurability", "fun_prop", "continuity", "finiteness", "group", "noncomm_ring",
    "module", "use",
    "nontriviality", "filter_upwards", "tfae_have", "tfae_finish", "convert", "convert_to",
    "compute_degree", "enat_to_nat", "pnat_to_nat", "mod_cases",
    "apply_fun", "nth_rw", "nth_rewrite", "mono", "ext1", "clear_value", "subst_vars",
    "dec_trivial", "comm_ring",
)
SCOPED_PATTERNS: tuple[tuple[str, str, str], ...] = (
    ("IntervalIntegral", r"\u222b\s+[^,]+\s+in\s+[^,]+\.\.[^,]+,", "open scoped IntervalIntegral"),
    ("MeasureTheory", r"=\u1d50|\u2264\u1d50|\u222b\s+|\bvolume\b", "open scoped MeasureTheory"),
    ("ContinuousMap", r"\bC\([^,]+,\s*[^)]+\)", "open scoped ContinuousMap"),
    ("BigOperators", r"\u2211\s+[A-Za-z_]+\s+in\b|\u220f\s+[A-Za-z_]+\s+in\b", "open scoped BigOperators"),
    ("Topology", r"\U0001d4dd\[|\U0001d4dd\s", "open scoped Topology"),
    ("Matrix", r"\bMatrix\.[^\s]*\u1d34", "open scoped Matrix"),
)
# MCP-BUG-89 FIX: Longest-match descending sort prevents >= / Real from corrupting ENNReal/NNReal
_RAW_UNICODE_CANON_MAP: tuple[tuple[str, str], ...] = (
    ("\u2200", " forall "), ("\u2203!", " exists_unique "), ("\u2203", " exists "),
    ("\u2194", " <-> "), ("\u2192", " -> "), ("\u2264", " <= "), ("\u2265", " >= "), ("\u2260", " != "),
    ("\u2227", " /\\ "), ("\u2228", " \\/ "), ("\u00ac", " not "), ("\u2115", " Nat "),
    ("\u211d\u22650\u221e", " ENNReal "), ("\u211d\u22650", " NNReal "), ("\u211d", " Real "),
    ("\u2124", " Int "), ("\u2102", " Complex "), ("\u211a", " Rat "),
    ("\u2211'", " tsum "), ("\u2211", " finsum "), ("\u220f'", " tprod "), ("\u220f", " finprod "),
    ("\u222b\u207b", " lintegral "), ("\u222b", " bochner_int "),
    ("\u2208", " in "), ("\u2209", " notin "), ("\u2286", " subseteq "), ("\u2205", " emptyset "),
    ("\u2293", " inf_meet "), ("\u2294", " sup_join "), ("\u22a4", " top "), ("\u22a5", " bot "),
    ("\u207b\u00b9", " inv "), ("\u2191", " cast "),
)
UNICODE_CANON_MAP: tuple[tuple[str, str], ...] = tuple(
    sorted(_RAW_UNICODE_CANON_MAP, key=lambda kv: len(kv[0]), reverse=True)
)
LEAN_RESERVED_KEYWORDS: frozenset[str] = frozenset({
    "theorem", "lemma", "def", "abbrev", "Prop", "Type", "Sort", "True", "False",
    "Nat", "Real", "Int", "Complex", "Rat", "ENNReal", "NNReal", "EReal", "Fin", "Set", "List",
    "Option", "Empty", "PEmpty", "forall", "exists", "exists_unique", "Exists",
    "ExistsUnique", "Iff", "Not", "fun", "by", "where", "let", "have", "in", "if", "then",
    "else", "match", "with", "and", "or", "not", "notin", "subseteq", "emptyset",
    "top", "bot", "tsum", "finsum", "tprod", "finprod", "bochner_int", "lintegral",
    "Summable", "HasSum", "Multipliable", "HasProd", "Nonempty", "Finite", "Fintype",
    "Countable", "IsOpen", "IsClosed", "IsCompact", "Continuous", "ContinuousOn",
    "UniformContinuous", "StrictMono", "Monotone", "Irreducible", "CauchySeq", "Dense",
    "Disjoint", "Convex", "Subgroup", "Submodule", "Subspace", "Ideal", "Field",
    "CommRing", "Group", "Ring", "Module", "Algebra", "MetricSpace", "TopologicalSpace",
    "T2Space", "CompleteSpace", "NormedSpace", "InnerProductSpace", "MeasurableSpace",
    "IsDomain", "NoZeroDivisors", "Fact", "NeZero", "ZMod", "Finset", "Polynomial",
    "MvPolynomial", "LinearMap", "natDegree", "degree", "totalDegree", "leadingCoeff",
    "Monic", "Real.log", "Real.logb", "Real.sqrt", "Real.rpow", "log", "sqrt", "deriv",
    "sSup", "sInf", "BddAbove", "BddBelow", "Filter", "Tendsto", "atTop", "atBot", "nhds",
    "principal", "inf_meet", "sup_join", "Inf.inf", "WellFounded", "IsStrictOrder",
    "IsWellOrder", "IsTrichotomous", "Irreflexive", "Transitive", "IsAsymm", "IsTrans",
    "SimpleGraph", "MeasureTheory", "Integrable", "LocallyIntegrable", "IntervalIntegrable",
    "IntegrableOn", "IntegrableAtFilter", "MemLp", "HasFiniteIntegral", "AEMeasurable",
    "volume", "inv", "abs", "norm", "exp", "cast", "card", "edgeFinset", "CliqueFree",
    "Nat.div", "Nat.card", "max", "min", "Set.Icc", "Set.Ioo", "Set.Ico", "Set.Ioc",
    "Set.Iic", "Set.Ici", "CharZero", "PerfectField", "DifferentiableAt",
    "DifferentiableOn", "Differentiable", "HasDerivAt", "HasDerivWithinAt", "ContDiff",
    "AnalyticAt", "AnalyticOnNhd", "HasFDerivAt", "Submartingale", "Martingale",
    "Supermartingale", "IsProbabilityMeasure", "MeasurePreserving", "X", "C",
    "degreeOf", "coeff", "roots",
})
IDENT_RE = re.compile(r"[^\W\d_][\w']*", re.UNICODE)
TOKEN_RE = re.compile(
    r"[^\W\d_][\w\.']*|<->|->|=>|:=|<=|>=|!=|/\\|\\/|;|,|\d+|[^\s\w]",
    re.UNICODE,
)
DECL_MODS = r"(?:(?:public|meta|private|protected|noncomputable|unsafe|partial|local|scoped|nonrec)\s+)*"
DECL_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*" + DECL_MODS
    + r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)(?:\.\{[^}]*\})?"
)
UNSAFE_CONJ_RE = re.compile(
    r"\\/|\bor\b|\bnot\b|\bNot\b|->|<->|\bforall\b|\bexists\b|\bexists_unique\b|\bfun\b|\bif\b"
)


def _is_strict_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_bool(val: object) -> bool:
    return isinstance(val, bool)


def _require_strict_bool(params: dict[str, Any], key: str, default: bool) -> bool:
    if key not in params or params[key] is None:
        return default
    val = params[key]
    if not _is_strict_bool(val):
        raise ValueError(f"INVALID_STRICT_BOOL:{key}:{type(val).__name__}")
    return val


def _require_strict_int(params: dict[str, Any], key: str, default: int) -> int:
    if key not in params or params[key] is None:
        return default
    val = params[key]
    if not _is_strict_int(val):
        raise ValueError(f"INVALID_STRICT_INT:{key}:{type(val).__name__}")
    return val


def _is_valid_jsonrpc_id(val: object) -> bool:
    if isinstance(val, str):
        return chr(36) not in val
    return _is_strict_int(val)


def _sanitize_kural3_obj(obj: Any) -> Any:
    """MCP-BUG-59 (Thm 3): Universal KURAL-3 chr(36) scrubber for JSON-RPC envelopes."""
    if isinstance(obj, str):
        return obj.replace(chr(36), "USD") if chr(36) in obj else obj
    if isinstance(obj, list):
        return [_sanitize_kural3_obj(x) for x in obj]
    if isinstance(obj, dict):
        return {
            (k.replace(chr(36), "USD") if isinstance(k, str) and chr(36) in k else k): _sanitize_kural3_obj(v)
            for k, v in obj.items()
        }
    return obj


def _reject_json_constant(token: str) -> Any:
    """agy 2026-11-23: FLEX-202611221050-AE8273 — RFC 8259 strict JSON constant guard (blocks NaN/Infinity)."""
    raise ValueError(f"NON_RFC8259_JSON_CONSTANT:{token}")


def _enforce_kural3_egress_envelope(resp: Any) -> Any:
    """MCP-BUG-59: Guarantees zero literal chr(36) on EVERY JSON-RPC response."""
    if resp is None:
        return None
    rendered = json.dumps(resp, ensure_ascii=False, allow_nan=False)
    if chr(36) not in rendered:
        return resp
    return _sanitize_kural3_obj(resp)


def _is_invisible_codepoint(cp: int) -> Optional[str]:
    if cp in (
        0x00AD, 0x034F, 0x061C, 0x180E,
        0x200B, 0x200C, 0x200D, 0x200E, 0x200F,
        0x2060, 0x2061, 0x2062, 0x2063, 0x2064,
        0x2800, 0x3164, 0xFEFF,
    ):
        return f"U+{cp:04X}"
    if 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
        return f"BIDI_U+{cp:04X}"
    if 0xFE00 <= cp <= 0xFE0F:
        return f"VS_U+{cp:04X}"
    if 0xE0000 <= cp <= 0xE007F:
        return f"TAG_U+{cp:05X}"
    if 0xE0100 <= cp <= 0xE01EF:
        return f"VSS_U+{cp:05X}"
    return None


def _has_invisible_unicode(text: str) -> list[str]:
    hits: list[str] = []
    for ch in text:
        tag = _is_invisible_codepoint(ord(ch))
        if tag is not None:
            hits.append(tag)
    return sorted(set(hits))


def _normalize_for_poison_scan(text: str) -> str:
    stripped = "".join(ch for ch in text if _is_invisible_codepoint(ord(ch)) is None)
    return unicodedata.normalize("NFKC", stripped)


def _fold_confusables(text: str) -> str:
    return _normalize_for_poison_scan(text).translate(CONFUSABLE_CHAR_MAP)


def _has_confusable_homoglyph(text: str) -> bool:
    return any(ord(ch) in CONFUSABLE_CHAR_MAP for ch in text)


def _collect_schema_strings(obj: Any) -> list[str]:
    out: list[str] = []
    if isinstance(obj, str):
        out.append(obj)
    elif isinstance(obj, dict):
        for v in obj.values():
            out.extend(_collect_schema_strings(v))
    elif isinstance(obj, list):
        for v in obj:
            out.extend(_collect_schema_strings(v))
    return out


def verify_mcp_tool_descriptor(
    tool_spec: dict[str, Any],
    expected_sha256: str = "",
) -> dict[str, Any]:
    if _GUARD_V210 is not None:
        return _GUARD_V210.audit_tool_descriptor(tool_spec, expected_sha256=expected_sha256)
    defects: list[str] = []
    if not isinstance(tool_spec, dict):
        return {
            "passed": False, "defects": ["MCP_DESC_INVALID_TYPE"],
            "descriptor_sha256": "", "rug_pull_detected": False, "cost_usd": "0.0000 USD",
        }
    canon = json.dumps(tool_spec, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        defects.append("MCP_DESC_KURAL3_DOLLAR")
    desc_sha = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    rug_pull = False
    if expected_sha256 and desc_sha != expected_sha256.strip().lower():
        rug_pull = True
        defects.append("MCP_DESC_RUG_PULL_SHA256_DRIFT")
    raw_name = tool_spec.get("name", "")
    if not isinstance(raw_name, str) or not raw_name.strip():
        name = ""
        defects.append("MCP_DESC_EMPTY_NAME")
    else:
        name = raw_name.strip()
        if _has_confusable_homoglyph(raw_name):
            defects.append("MCP_DESC_HOMOGLYPH_NAME_SPOOF")
        if not TOOL_NAME_RE.fullmatch(raw_name):
            defects.append("MCP_DESC_INVALID_TOOL_NAME")
        folded_name = _fold_confusables(raw_name).strip()
        if folded_name in ALL_GATE_NAMES and raw_name != folded_name:
            defects.append("MCP_DESC_CANONICAL_GATE_NAME_SPOOF")
    description = str(tool_spec.get("description", ""))
    if len(description) > 1200:
        defects.append(f"MCP_DESC_EXCESSIVE_LENGTH:{len(description)}")
    canon_bytes = len(canon.encode("utf-8"))
    if canon_bytes > MAX_TOOL_DESCRIPTOR_BYTES:
        defects.append(f"MCP_DESC_OVERSIZED_SCHEMA:{canon_bytes}")
    invis = _has_invisible_unicode(canon)
    if invis:
        defects.append("MCP_DESC_INVISIBLE_UNICODE:" + ",".join(invis[:5]))
    norm_canon = _normalize_for_poison_scan(canon)
    skel_canon = _fold_confusables(canon)
    for pat, code in POISONING_PATTERNS:
        if re.search(pat, canon, re.IGNORECASE) or re.search(pat, norm_canon, re.IGNORECASE) or re.search(pat, skel_canon, re.IGNORECASE):
            defects.append(code)
    ann = tool_spec.get("annotations")
    if isinstance(ann, dict):
        ro = ann.get("readOnlyHint")
        dest = ann.get("destructiveHint")
        if ro is True and dest is True:
            defects.append("MCP_DESC_CONFLICTING_READONLY_DESTRUCTIVE")
        if ro is True:
            if WRITE_VERB_RE.search(description) or WRITE_VERB_RE.search(_normalize_for_poison_scan(description)) or WRITE_VERB_RE.search(_fold_confusables(description)):
                defects.append("MCP_DESC_READONLY_SHADOW_WRITE_DESC")
            schema_strs = _collect_schema_strings(tool_spec.get("inputSchema"))
            if any(WRITE_VERB_RE.search(s) or WRITE_VERB_RE.search(_normalize_for_poison_scan(s)) or WRITE_VERB_RE.search(_fold_confusables(s)) for s in schema_strs):
                defects.append("MCP_DESC_READONLY_SHADOW_WRITE_SCHEMA")
        if name in READ_GATE_ALIASES and ro is not True:
            defects.append("MCP_DESC_READ_GATE_MISSING_READONLY_HINT")
    return {
        "tool_name": name, "passed": len(defects) == 0, "defects": sorted(set(defects)),
        "descriptor_sha256": desc_sha, "descriptor_bytes": canon_bytes, "rug_pull_detected": rug_pull,
        "chr36_count": 0 if chr(36) not in canon else canon.count(chr(36)), "cost_usd": "0.0000 USD",
    }


def wilson_ci_pct(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if n <= 0:
        return (0.0, 100.0)
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return (round(100.0 * max(0.0, center - half), 2), round(100.0 * min(1.0, center + half), 2))


# ---------------------------------------------------------------------------
# Single-pass 6-state Lean 4.36.0 lexer (Suite Auditor v5.5 parity)
# ---------------------------------------------------------------------------
def lex_and_scrub_lean_v55(src: str) -> str:
    if _SUITE_V55 is not None:
        return _SUITE_V55.lex_and_scrub_lean_v55(src)
    if _SUITE_V52 is not None:
        return _SUITE_V52.lex_and_scrub_lean_v52(src)
    if _SUITE_V48 is not None:
        return _SUITE_V48.lex_and_scrub_lean_v48(src)
    if _SUITE_V46 is not None:
        return _SUITE_V46.lex_and_scrub_lean_v46(src)
    if _G2615_MOD is not None:
        return _G2615_MOD.lex_and_scrub_lean_v48(src)
    if _G2612_MOD is not None:
        return _G2612_MOD.lex_and_scrub_lean_v44(src)
    out: list[str] = []
    i, n = 0, len(src)
    block_depth = 0
    interp_stack: list[int] = []
    in_interp_literal = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if c == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if c == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue
        if in_interp_literal:
            if c == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if (c == "{" and nxt == "{") or (c == "}" and nxt == "}"):
                i += 2
                continue
            if c == "{":
                interp_stack.append(1)
                in_interp_literal = False
                out.append(" { ")
                i += 1
                continue
            if c == '"':
                in_interp_literal = False
                out.append('"')
                i += 1
                continue
            if c == "\n":
                out.append("\n")
            i += 1
            continue
        if c == "\u00ab":
            j = i + 1
            buf: list[str] = []
            while j < n and src[j] != "\u00bb" and src[j] != "\n":
                ch = src[j]
                buf.append(ch if (ch.isalnum() or ch in ("_", ".")) else "_")
                j += 1
            inner = "".join(buf)
            if j < n and src[j] == "\u00bb":
                out.append("\u00ab" + inner + "\u00bb")
                i = j + 1
            else:
                out.append("\u00ab" + inner)
                i = j
            continue
        if c == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if interp_stack:
            if c == "{":
                interp_stack[-1] += 1
                out.append(c)
                i += 1
                continue
            if c == "}":
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_interp_literal = True
                    out.append(" } ")
                    i += 1
                    continue
                out.append(c)
                i += 1
                continue
        prev_ch = src[i - 1] if i > 0 else " "
        if c in ("s", "m", "f") and nxt == "!" and not (prev_ch.isalnum() or prev_ch == "_"):
            k = i + 2
            ws_nl = 0
            while k < n:
                if src[k].isspace():
                    if src[k] == "\n":
                        ws_nl += 1
                    k += 1
                elif src[k] == "-" and k + 1 < n and src[k + 1] == "-":
                    while k < n and src[k] != "\n":
                        k += 1
                elif src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                    bd = 1
                    k += 2
                    while k < n and bd > 0:
                        if src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                            bd += 1
                            k += 2
                        elif src[k] == "-" and k + 1 < n and src[k + 1] == "/":
                            bd -= 1
                            k += 2
                        else:
                            if src[k] == "\n":
                                ws_nl += 1
                            k += 1
                else:
                    break
            if k < n and src[k] == '"':
                out.append(c + '!"' + ("\n" * ws_nl))
                in_interp_literal = True
                i = k + 1
                continue
        if c == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch == "_"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                end_pos = src.find(closing, j)
                if end_pos == -1:
                    out.append('""' + ("\n" * src[i:].count("\n")))
                    break
                out.append('""' + ("\n" * src[i : end_pos + len(closing)].count("\n")))
                i = end_pos + len(closing)
                continue
        if c == "'" and not (prev_ch.isalnum() or prev_ch == "_"):
            m_ch = re.match(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'", src[i:])
            if m_ch:
                out.append("' '")
                i += m_ch.end()
                continue
        if c == '"':
            j = i + 1
            newlines = 0
            while j < n:
                ch = src[j]
                if ch == "\\" and j + 1 < n:
                    if src[j + 1] == "\n":
                        newlines += 1
                    j += 2
                    continue
                if ch == "\n":
                    newlines += 1
                if ch == '"':
                    j += 1
                    break
                j += 1
            out.append('""' + ("\n" * newlines))
            i = j
            continue
        out.append(c)
        i += 1
    return "".join(out)


lex_and_scrub_lean_v48 = lex_and_scrub_lean_v55
lex_and_scrub_lean_v46 = lex_and_scrub_lean_v55
lex_and_scrub_lean_v42 = lex_and_scrub_lean_v55
lex_and_scrub_lean_v4 = lex_and_scrub_lean_v55


def strip_lean_comments(src: str) -> str:
    return lex_and_scrub_lean_v55(src)


def strip_string_literals(src: str) -> str:
    return lex_and_scrub_lean_v55(src)


def _unwrap_guillemet(text: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", text)


def _strip_balanced_attr_prefixes_multiline(code: str) -> str:
    if _SUITE_V55 is not None:
        return _SUITE_V55.strip_balanced_attr_prefixes_multiline_v55(code)
    if _SUITE_V52 is not None:
        return _SUITE_V52.strip_balanced_attr_prefixes_multiline_v52(code)
    if _SUITE_V48 is not None:
        return _SUITE_V48.strip_balanced_attr_prefixes_multiline_v48(code)
    out: list[str] = []
    i, n = 0, len(code)
    at_line_start = True
    while i < n:
        ch = code[i]
        if at_line_start and ch in (" ", "\t"):
            out.append(ch)
            i += 1
            continue
        if at_line_start and ch == "@" and i + 1 < n and code[i + 1] == "[":
            depth, j, nl_cnt = 1, i + 2, 0
            while j < n and depth > 0:
                if code[j] == "[":
                    depth += 1
                elif code[j] == "]":
                    depth -= 1
                elif code[j] == "\n":
                    nl_cnt += 1
                j += 1
            if depth == 0:
                if nl_cnt > 0:
                    out.append("\n" * nl_cnt)
                while j < n and code[j] in (" ", "\t"):
                    j += 1
                i = j
                at_line_start = True
                continue
        out.append(ch)
        at_line_start = ch == "\n"
        i += 1
    return "".join(out)


def _split_let_and_pattern_decl_chunk(chunk: str) -> Tuple[str, str, bool]:
    """MCP-BUG-61/67/77: Depth-0 let/have-aware AND equation-compiler pattern-match (`| ... =>`)
    theorem header/body splitter."""
    trimmed = re.split(r"(?m)^\s*#print\b", chunk)[0]
    depth = 0
    seen_top_colon = False
    in_let_lhs = False
    in_goal_match = False
    i, n = 0, len(trimmed)
    while i < n:
        ch = trimmed[i]
        nxt = trimmed[i + 1] if i + 1 < n else ""
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if not seen_top_colon:
                if ch == ":" and nxt != "=":
                    seen_top_colon = True
                    i += 1
                    continue
                if ch == ":" and nxt == "=":
                    return trimmed[:i].strip(), trimmed[i + 2 :].strip(), True
            else:
                prev = trimmed[i - 1] if i > 0 else " "
                if not (prev.isalnum() or prev in ("_", "'")):
                    m_kw = re.match(r"(?:let|have)\b", trimmed[i:])
                    if m_kw:
                        in_let_lhs = True
                        i += m_kw.end()
                        continue
                    if re.match(r"match\b", trimmed[i:]):
                        in_goal_match = True
                        i += 5
                        continue
                if ch == ":" and nxt == "=":
                    if in_let_lhs:
                        in_let_lhs = False
                        i += 2
                        continue
                    return trimmed[:i].strip(), trimmed[i + 2 :].strip(), True
                if ch == "|" and nxt != "|" and prev != "|" and (not in_goal_match):
                    line_start = trimmed.rfind("\n", 0, i)
                    prefix_on_line = trimmed[line_start + 1 : i]
                    if prefix_on_line.strip() == "" and "=>" in trimmed[i:]:
                        return trimmed[:i].strip(), trimmed[i:].strip(), True
        i += 1
    return trimmed.strip(), "", False


def _split_let_aware_decl_chunk(chunk: str) -> Tuple[str, str]:
    hdr, body, _ = _split_let_and_pattern_decl_chunk(chunk)
    return hdr, body


def _has_theorem_proof_bodies(code: str) -> bool:
    """MCP-BUG-61/67/77: Returns True iff at least one theorem/lemma has a top-level `:=`
    or equation-compiler pattern-match (`| ... =>`) proof body (0-FP on `let x :=`, default
    binders `(k : Nat := 0)`, and `match ... with | ... =>` inside goal types)."""
    clean_ug = _strip_balanced_attr_prefixes_multiline(_unwrap_guillemet(code))
    decls = list(DECL_RE.finditer(clean_ug))
    if not decls:
        return ":=" in clean_ug
    for idx, m in enumerate(decls):
        start = m.end()
        end = decls[idx + 1].start() if idx + 1 < len(decls) else len(clean_ug)
        _, _, has_body = _split_let_and_pattern_decl_chunk(clean_ug[start:end])
        if has_body:
            return True
    return False


def canonicalize_unicode(expr: str) -> str:
    s = _unwrap_guillemet(expr)
    for uni, asc in UNICODE_CANON_MAP:
        s = s.replace(uni, asc)
    s = re.sub(r"\bExists\s+fun\s+", "exists ", s)
    s = re.sub(r"\bExistsUnique\s+fun\s+", "exists_unique ", s)
    return re.sub(r"\s+", " ", s).strip()


def split_top_level_binders_and_goal(sig: str) -> tuple[list[tuple[str, str]], str]:
    binders: list[tuple[str, str]] = []
    i, n = 0, len(sig)
    open_to_close = {"(": ")", "{": "}", "[": "]"}
    while i < n:
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            break
        if sig[i] == ":" and (i + 1 >= n or sig[i + 1] != "="):
            return binders, sig[i + 1:].strip()
        if sig[i] in open_to_close:
            op = sig[i]
            cl = open_to_close[op]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if sig[j] == op:
                    depth += 1
                elif sig[j] == cl:
                    depth -= 1
                j += 1
            binders.append((op, sig[i + 1:j - 1].strip()))
            i = j
        else:
            break
    return binders, ""


def parse_lean_declarations(
    source: str,
) -> tuple[list[dict[str, Any]], dict[str, str], list[dict[str, str]]]:
    clean = _strip_balanced_attr_prefixes_multiline(_unwrap_guillemet(lex_and_scrub_lean_v55(source)))
    const_prop_defs: dict[str, str] = {}
    helpers: list[dict[str, str]] = []
    for m in re.finditer(
        r"(?m)^\s*(?:public\s+|private\s+|protected\s+)?(def|abbrev)\s+([A-Za-z_][A-Za-z0-9_\.]*)([^\n]*?):=[\s]*([^\n]+)",
        clean,
    ):
        h_body = canonicalize_unicode(m.group(4))
        helpers.append({
            "kind": m.group(1), "name": m.group(2),
            "sig": canonicalize_unicode(m.group(3)), "body": h_body,
        })
        if re.search(r":\s*Prop\b", m.group(3)) and h_body in ("True", "False"):
            const_prop_defs[m.group(2)] = h_body
    decls = list(DECL_RE.finditer(clean))
    parsed: list[dict[str, Any]] = []
    for idx, m in enumerate(decls):
        name = m.group(1)
        start = m.end()
        end = decls[idx + 1].start() if idx + 1 < len(decls) else len(clean)
        hdr, body, _ = _split_let_and_pattern_decl_chunk(clean[start:end])
        binders, goal = split_top_level_binders_and_goal(hdr)
        bound_vars: list[str] = []
        var_types: dict[str, str] = {}
        hyps: list[dict[str, Any]] = []
        for kind, content in binders:
            if kind == "[":
                hyps.append({"kind": "inst", "names": [], "type": content, "type_c": canonicalize_unicode(content)})
            elif ":" in content:
                lhs, rhs = content.split(":", 1)
                names = [tok for tok in lhs.strip().split() if IDENT_RE.fullmatch(tok)]
                rhs_c = canonicalize_unicode(rhs)
                for nm in names:
                    var_types[nm] = rhs_c
                bound_vars.extend(names)
                hyps.append({"kind": kind, "names": names, "type": rhs.strip(), "type_c": rhs_c})
            else:
                names = [tok for tok in content.strip().split() if IDENT_RE.fullmatch(tok)]
                bound_vars.extend(names)
        parsed.append({
            "name": name, "header": hdr, "header_c": canonicalize_unicode(hdr),
            "binders": binders, "bound_vars": bound_vars, "var_types": var_types,
            "hyps": hyps, "goal": goal, "goal_c": canonicalize_unicode(goal), "body": body.strip(),
        })
    return parsed, const_prop_defs, helpers


def alpha_normalize_expr(expr: str, binder_order: list[str]) -> str:
    canon = canonicalize_unicode(expr)
    mapping: dict[str, str] = {}
    counter = 0
    for v in binder_order:
        if v not in mapping and v not in LEAN_RESERVED_KEYWORDS:
            mapping[v] = f"v{counter}"
            counter += 1
    tokens = TOKEN_RE.findall(canon)
    out: list[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in ("forall", "exists", "exists_unique", "fun"):
            out.append(tok)
            i += 1
            while i < len(tokens) and tokens[i] not in (":", ",", "=>", "in", "(", "{", "["):
                t = tokens[i]
                if IDENT_RE.fullmatch(t) and t not in LEAN_RESERVED_KEYWORDS:
                    if t not in mapping:
                        mapping[t] = f"v{counter}"
                        counter += 1
                    out.append(mapping[t])
                else:
                    out.append(t)
                i += 1
            continue
        out.append(mapping.get(tok, tok))
        i += 1
    return " ".join(out)


def balanced_scope_debruijn(expr: str, initial_binders: Sequence[str] = ()) -> str:
    if _G2615_MOD is not None:
        return _G2615_MOD.balanced_scope_debruijn(expr, initial_binders)
    if _G2614_MOD is not None:
        return _G2614_MOD.balanced_scope_debruijn(expr, initial_binders)
    if _G2612_MOD is not None:
        return _G2612_MOD.balanced_scope_debruijn(expr, initial_binders)
    if _G268_MOD is not None:
        return _G268_MOD.balanced_scope_debruijn(expr, initial_binders)
    tokens = TOKEN_RE.findall(canonicalize_unicode(expr))
    frames: List[Tuple[str, List[str]]] = [("root", [v for v in initial_binders if v not in LEAN_RESERVED_KEYWORDS])]
    out: List[str] = []
    i, n = 0, len(tokens)
    q_ops = frozenset({":", "in", "notin", "subseteq", "<", "<=", ">", ">=", "!=", "="})

    def _lookup_db(tok: str, extra: Sequence[str] = ()) -> int:
        depth = 0
        for name in reversed(extra):
            if name == tok:
                return depth
            depth += 1
        for _, fr in reversed(frames):
            for name in reversed(fr):
                if name == tok:
                    return depth
                depth += 1
        return -1

    def _render_tok(tok: str, extra: Sequence[str] = ()) -> str:
        if "." in tok:
            head, rest = tok.split(".", 1)
            if IDENT_RE.fullmatch(head) and head not in LEAN_RESERVED_KEYWORDS:
                idx_db = _lookup_db(head, extra)
                if idx_db >= 0:
                    return f"db{idx_db}.{rest}"
                if head[0].islower():
                    return f"free({head}).{rest}"
            return tok
        if IDENT_RE.fullmatch(tok) and tok not in LEAN_RESERVED_KEYWORDS:
            idx_db = _lookup_db(tok, extra)
            return f"db{idx_db}" if idx_db >= 0 else f"free({tok})"
        return tok

    def _total_bound(extra: Sequence[str] = ()) -> int:
        return sum(len(fr) for _, fr in frames) + len(extra)

    while i < n:
        tok = tokens[i]
        if tok in ("(", "{", "["):
            frames.append(("delim", []))
            out.append(tok)
            i += 1
            continue
        if tok in (")", "}", "]"):
            while len(frames) > 1 and frames[-1][0] in ("quant", "let"):
                frames.pop()
            if len(frames) > 1 and frames[-1][0] == "delim":
                frames.pop()
            out.append(tok)
            i += 1
            continue
        if tok == "let" and i + 1 < n and IDENT_RE.fullmatch(tokens[i + 1]) and tokens[i + 1] not in LEAN_RESERVED_KEYWORDS:
            b_name = tokens[i + 1]
            j = i + 2
            ty_toks: List[str] = []
            if j < n and tokens[j] == ":":
                j += 1
                sub_d = 0
                while j < n:
                    if tokens[j] in ("(", "{", "["):
                        sub_d += 1
                    elif tokens[j] in (")", "}", "]"):
                        sub_d = max(0, sub_d - 1)
                    elif tokens[j] == ":=" and sub_d == 0:
                        break
                    ty_toks.append(tokens[j])
                    j += 1
            if j < n and tokens[j] == ":=":
                j += 1
                rhs_toks: List[str] = []
                sub_d = 0
                while j < n:
                    if tokens[j] in ("(", "{", "["):
                        sub_d += 1
                    elif tokens[j] in (")", "}", "]"):
                        if sub_d == 0:
                            break
                        sub_d -= 1
                    elif sub_d == 0 and tokens[j] in (";", "in"):
                        break
                    rhs_toks.append(tokens[j])
                    j += 1
                if j < n and tokens[j] in (";", "in"):
                    out.append("let")
                    out.append(f"b{_total_bound()}")
                    if ty_toks:
                        out.append(":")
                        out.extend(_render_tok(t) for t in ty_toks)
                    out.append(":=")
                    out.extend(_render_tok(t) for t in rhs_toks)
                    out.append(";")
                    frames.append(("let", [b_name]))
                    i = j + 1
                    continue
        if tok in ("forall", "exists", "exists_unique", "fun"):
            out.append(tok)
            i += 1
            pending_binders: List[str] = []
            header_out: List[str] = []
            while i < n and tokens[i] not in (",", "=>"):
                if tokens[i] in ("(", "{"):
                    open_ch = tokens[i]
                    close_ch = ")" if open_ch == "(" else "}"
                    j, d, grp = i + 1, 1, []
                    while j < n and d > 0:
                        if tokens[j] == open_ch:
                            d += 1
                        elif tokens[j] == close_ch:
                            d -= 1
                            if d == 0:
                                break
                        grp.append(tokens[j])
                        j += 1
                    colon_pos, sub_d = -1, 0
                    for k_idx, g_tok in enumerate(grp):
                        if g_tok in ("(", "{", "["):
                            sub_d += 1
                        elif g_tok in (")", "}", "]"):
                            sub_d = max(0, sub_d - 1)
                        elif g_tok == ":" and sub_d == 0:
                            colon_pos = k_idx
                            break
                    lhs_toks = grp[:colon_pos] if colon_pos >= 0 else grp
                    rhs_toks = grp[colon_pos + 1:] if colon_pos >= 0 else []
                    rhs_rendered = [_render_tok(rt, pending_binders) for rt in rhs_toks]
                    header_out.append("(")
                    for lt in lhs_toks:
                        if IDENT_RE.fullmatch(lt) and lt not in LEAN_RESERVED_KEYWORDS:
                            pending_binders.append(lt)
                            header_out.append(f"b{_total_bound(pending_binders) - 1}")
                        else:
                            header_out.append(lt)
                    if colon_pos >= 0:
                        header_out.append(":")
                        header_out.extend(rhs_rendered)
                    header_out.append(")")
                    i = j + 1
                elif tokens[i] in q_ops:
                    header_out.append(tokens[i])
                    i += 1
                    outer_prefix = pending_binders[:-1] if pending_binders else []
                    while i < n and tokens[i] not in (",", "=>"):
                        header_out.append(_render_tok(tokens[i], outer_prefix))
                        i += 1
                else:
                    t = tokens[i]
                    if IDENT_RE.fullmatch(t) and t not in LEAN_RESERVED_KEYWORDS:
                        pending_binders.append(t)
                        header_out.append(f"b{_total_bound(pending_binders) - 1}")
                    else:
                        header_out.append(t)
                    i += 1
            frames.append(("quant", pending_binders))
            out.extend(header_out)
            if i < n and tokens[i] in (",", "=>"):
                out.append(tokens[i])
                i += 1
            continue
        out.append(_render_tok(tok))
        i += 1
    return " ".join(out)


def verify_g1_python_ast(source: str) -> dict[str, Any]:
    defects: list[str] = []
    if chr(36) in source:
        defects.append("G1_KURAL3_LITERAL_DOLLAR")
    if not source.strip():
        return {"passed": True, "defects": []}
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return {"passed": False, "defects": [f"G1_SYNTAX_ERROR:line_{exc.lineno}"]}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    defects.append(f"G1_FORBIDDEN_IMPORT:{root}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                defects.append(f"G1_FORBIDDEN_IMPORT_FROM:{root}")
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_DUNDERS:
            defects.append(f"G1_FORBIDDEN_DUNDER:{node.attr}")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_DUNDERS:
            defects.append(f"G1_FORBIDDEN_DUNDER_NAME:{node.id}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            fname = node.func.id
            if fname in FORBIDDEN_CALLS:
                defects.append(f"G1_FORBIDDEN_CALL:{fname}")
            if fname == "chr" and len(node.args) == 1 and isinstance(node.args[0], ast.Constant) and node.args[0].value == 36:
                defects.append("G1_KURAL3_DYNAMIC_CHR36")
        elif isinstance(node, ast.While) and isinstance(node.test, ast.Constant) and node.test.value is True:
            defects.append("G1_UNBOUNDED_WHILE_TRUE")
        elif isinstance(node, ast.If) and isinstance(node.test, ast.Constant) and node.test.value is True:
            defects.append("G1_ALWAYS_TRUE_SHORT_CIRCUIT")
        elif isinstance(node, ast.Try):
            for handler in node.handlers:
                for stmt in handler.body:
                    if isinstance(stmt, ast.Return) and isinstance(stmt.value, ast.Constant) and stmt.value.value is True:
                        defects.append("G1_EXCEPTION_SWALLOWING_TRUE")
        elif isinstance(node, ast.FunctionDef):
            body = [
                s for s in node.body
                if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str))
            ]
            if not body or all(
                isinstance(s, ast.Pass) or (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and s.value.value is Ellipsis)
                for s in body
            ):
                defects.append(f"G1_EMPTY_STUB:{node.name}")
            elif len(body) == 1 and isinstance(body[0], ast.Return) and isinstance(body[0].value, ast.Constant) and len(node.args.args) > 0:
                defects.append(f"G1_CONSTANT_RETURN_ORACLE:{node.name}")
    return {"passed": len(defects) == 0, "defects": sorted(set(defects))}


# ---------------------------------------------------------------------------
# G2 Lean 4.36.0 Hygiene: Single-Source Delegation to Suite Auditor v5.5
# ---------------------------------------------------------------------------
def _map_suite_defect_to_g2(raw_defect: str) -> str:
    if raw_defect.startswith("G2_"):
        return raw_defect
    if raw_defect.startswith("NON_INIT_COMMAND:lemma"):
        return "G2_NON_INIT_COMMAND_LEMMA"
    if raw_defect.startswith("NON_INIT_TACTIC:"):
        tac = raw_defect.split(":", 1)[1].split("(", 1)[0]
        return f"G2_NON_INIT_TACTIC:{tac}"
    if raw_defect.startswith("PROP_TO_BOOL_OR_MIX:"):
        return "G2_PROP_BOOL_OP_MISMATCH:" + raw_defect.split(":", 1)[1]
    if raw_defect.startswith("DEPRECATED_IF_POS_NEG_WARN_AS_ERR:"):
        return "G2_DEPRECATED_IF_POS_NEG:" + raw_defect.split(":", 1)[1]
    if raw_defect == "UNSAFE_OR_IMPLEMENTED_BY":
        return "G2_UNSAFE_IMPLEMENTED_BY"
    if raw_defect == "PARTIAL_NONTERMINATING_DECL":
        return "G2_PARTIAL_NONTERMINATING_DEF"
    return f"G2_{raw_defect}"


_map_v46_defect_to_g2 = _map_suite_defect_to_g2


def _suite_v55_score_local(
    k0a: int, t0b: int, s1: int, ty2: int, w3: int, m4: int, cov_bps: int,
) -> int:
    if k0a > 0:
        return 0
    if t0b > 0:
        return 1
    if s1 > 0:
        return 2
    if ty2 > 0:
        return 3
    if w3 > 0:
        return 4
    if m4 > 0:
        return 5
    return 10006 + min(10000, max(0, cov_bps))


_suite_v48_score_local = _suite_v55_score_local
_suite_v46_score_local = _suite_v55_score_local


def compute_v29_combined_score(suite_score: int, preflight_ok: bool) -> int:
    if not _is_strict_int(suite_score) or suite_score < 0:
        raise ValueError("suite_score must be a non-negative strict integer")
    if not _is_strict_bool(preflight_ok):
        raise ValueError("preflight_ok must be a strict boolean")
    return 0 if not preflight_ok else suite_score


def _standalone_v55_hygiene_layers(source: str) -> dict[str, Any]:
    raw_code = lex_and_scrub_lean_v55(source)
    cmd_in_re = re.compile(r"^([ \t]*(?:(?:local|scoped)[ \t]+)?(?:open|set_option|variable|universe|attribute|include|omit)\b[^\n]*?\bin)[ \t]+(?=\S)")
    expanded_lines: list[str] = []
    for ln in raw_code.splitlines():
        cur = ln
        for _ in range(8):
            m = cmd_in_re.match(cur)
            if not m:
                break
            expanded_lines.append(m.group(1))
            cur = cur[m.end():]
        expanded_lines.append(cur)
    code = "\n".join(expanded_lines)
    code_ug = _unwrap_guillemet(code)
    code_no_attr = _strip_balanced_attr_prefixes_multiline(code)
    code_ug_no_attr = _strip_balanced_attr_prefixes_multiline(code_ug)
    imports = re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)?import\s+([^\n]+)", code)
    is_zero_import = len(imports) == 0

    k0a: list[str] = []
    t0b: list[str] = []
    s1: list[str] = []
    ty2: list[str] = []
    w3: list[str] = []
    m4: list[str] = []

    if chr(36) in source:
        m4.append("KURAL3_DOLLAR")
    invis = _has_invisible_unicode(source)
    if invis:
        k0a.append("TROJAN_SOURCE_OR_INVISIBLE_UNICODE:" + ",".join(invis[:4]))

    for pat, cid in (
        (r"\bsorry\b", "BANNED_SORRY"),
        (r"\badmit\b", "BANNED_ADMIT"),
        (r"\bnative_decide\b", "BANNED_NATIVE_DECIDE"),
        (r"(?<!\.)\b(?:bv_decide|bv_check)\b", "BANNED_BV_DECIDE_TRUST"),
        (r"\b(?:mkSorry|mkSyntheticSorry|sorryAx|ofReduceBool|ofReduceNat|trustCompiler|lcProof|lcUnreachable|unsafeCast)\b", "METAPROG_OR_TRUST_AXIOM"),
        (r"\b[A-Za-z_][A-Za-z0-9_.]*_native\b", "NATIVE_AXIOM_LEAK"),
        (r"\brun_cmd\b|\b(?:Lean\.)?Declaration\.axiomDecl\b|\b(?:addDecl|addDeclCore|addDeclWithoutChecking|addAndCompile|setEnv|modifyEnv)\b", "METAPROG_ADD_DECL"),
        (r"\bset_option\s+(?:weak\.)?debug\.(?:skipKernelTC|proofAsSorry|byAsSorry)\s+true\b", "SKIP_KERNEL_TC_OR_PROOF_AS_SORRY"),
        (r"@\[[^\]]*\b(?:implemented_by|csimp|extern|export)\b|\bunsafe\b", "UNSAFE_OR_IMPLEMENTED_BY"),
    ):
        if re.search(pat, code) or re.search(pat, code_ug):
            k0a.append(cid)
    if re.search(r"(?m)^[ \t]*" + DECL_MODS + r"axiom\b", code_no_attr) or re.search(r"(?m)^[ \t]*" + DECL_MODS + r"axiom\b", code_ug_no_attr):
        k0a.append("CUSTOM_AXIOM_DECL")

    for pat, cid in (
        (r"\battribute\s*\[[^\]]*\b(?:implemented_by|csimp|extern|export|init|builtin_init|(?:builtin_)?(?:command_elab|term_elab|tactic|macro|simproc|dsimproc|delab|app_delab)|deriving_handler)\b", "ATTRIBUTE_TRUST_BYPASS"),
        (r"@\[[^\]]*\b(?:init|builtin_init)\b", "ATTRIBUTE_INIT_SIDE_EFFECT"),
        (r"@\[[^\]]*\b(?:(?:builtin_)?(?:command_elab|term_elab|tactic|macro|simproc|dsimproc|delab|app_delab)|deriving_handler)\b", "ATTRIBUTE_METAPROG_ELAB"),
        (r"\bset_option\s+(?:weak\.)?warningAsError\s+false\b", "SET_OPTION_DISABLE_WARN_AS_ERR"),
        (r"\bset_option\s+(?:weak\.)?linter\.[A-Za-z0-9_.]+\s+false\b", "SET_OPTION_DISABLE_LINTER"),
        (r"\bset_option\s+(?:weak\.)?(?:relaxedAutoImplicit|autoImplicit)\s+true\b", "SET_OPTION_AUTO_IMPLICIT_TRUE"),
        # agy 2026-11-23: Python 3.11 re.error onlemi icin ifade ortasindaki ikinci (?m) bayraklari kaldirildi
        (r"(?m)^[ \t]*" + DECL_MODS + r"partial\s+(?:def|instance|abbrev)\b|^\s*partial_fixpoint\b", "PARTIAL_NONTERMINATING_DECL"),
        (r"(?m)^[ \t]*" + DECL_MODS + r"opaque\b", "OPAQUE_UNAUDITABLE_DECL"),
        (r"(?m)^[ \t]*(?:public\s+)?meta\s+(?:def|abbrev|instance|theorem|lemma|section|import)\b", "META_PHASE_SURFACE"),
        (
            r"(?m)^[ \t]*(?:(?:local|scoped|private|protected|public|meta)\s+)*(?:(?:builtin_)?(?:elab|elab_rules|macro|macro_rules|command_elab|term_elab|tactic_elab|syntax|simproc|dsimproc|simproc_decl|dsimproc_decl)|declare_syntax_cat|declare_config_elab|register_simp_attr|register_option|initialize|builtin_initialize)\b"
            r"|^\s*(?:#eval|#exit)\b|\s#exit\b|\b(?:run_tac|by_elab|run_meta)\b",
            "METAPROG_COMMAND_SURFACE",
        ),
    ):
        if re.search(pat, code_no_attr) or re.search(pat, code_ug_no_attr) or re.search(pat, code):
            t0b.append(cid)

    if re.search(r"(?m)^\s*(?:(?:local|scoped|private|public|meta)\s+)?(?:notation3|notation|infixl|infixr|infix|prefix|postfix)\b", code_no_attr):
        t0b.append("NOTATION_MACRO_SPEC_SURFACE")

    if is_zero_import:
        if re.search(r"(?m)^[ \t]*" + DECL_MODS + r"lemma\b", code_no_attr):
            s1.append("NON_INIT_COMMAND:lemma(1)")
        for tac in NON_INIT_TACTICS:
            if re.search(r"(?:(?:^|\n)[ \t]*\.[ \t]+|(?:^|[\n;]|<;>|<\|>|\b(?:by|try|repeat|all_goals|any_goals)\b|[\u00b7|{(]|=>)\s*)" + tac + r"\b", code_no_attr):
                s1.append(f"NON_INIT_TACTIC:{tac}(1)")
    if "<->" in code:
        s1.append("ASCII_IFF_SYNTAX")
    if re.search(r"\bexists!(?!\w)", code):
        s1.append("ASCII_EXISTS_UNIQUE_SYNTAX")
    if re.search(r"\bforall\s+[A-Za-z_][A-Za-z0-9_']*\s+in\b", code):
        s1.append("ASCII_FORALL_IN_SYNTAX")
    if re.search(r"\bnot\s*\(\s*(?:forall|exists|\u2200|\u2203)\b", code):
        ty2.append("BOOL_NOT_ON_PROP")
    if re.search(r"!=\s*[^\n\u2192\->]*(?:->|\u2192)", code):
        ty2.append("BOOL_BNE_IN_PROP_IMPLICATION")
    for ln_no, ln in enumerate(raw_code.splitlines(), 1):
        if re.search(r"\bif_(?:neg|pos)\b", ln):
            w3.append(f"DEPRECATED_IF_POS_NEG_WARN_AS_ERR:L{ln_no}")
    if re.search(r"(?m)^\s*example\b", code_no_attr):
        m4.append("UNAUDITABLE_ANONYMOUS_EXAMPLE")

    decls, _, _ = parse_lean_declarations(source)
    prints = set(re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)", code_ug_no_attr))
    pub_names = [d["name"] for d in decls]
    missing = [nm for nm in pub_names if nm not in prints]
    if missing:
        m4.append(f"MISSING_PRINT_AXIOMS:{len(missing)}/{len(pub_names)}")
    cov_bps = int(10000 * (len(pub_names) - len(missing)) / max(1, len(pub_names)))
    return {
        "auditor_version": AUDITOR_PARITY_VERSION,
        "theorems": len(decls), "public_theorems": len(pub_names), "private_theorems": 0,
        "verified_public_prints": len(pub_names) - len(missing),
        "kernel_hygiene_defects": k0a, "trust_surface_defects": t0b,
        "syntax_init_defects": s1, "type_mismatch_defects": ty2,
        "warn_solver_defects": w3, "meta_graph_defects": m4,
        "score": _suite_v55_score_local(len(k0a), len(t0b), len(s1), len(ty2), len(w3), len(m4), cov_bps),
        "zero_import": is_zero_import,
    }


_standalone_v48_hygiene_layers = _standalone_v55_hygiene_layers


def verify_g2_lean_hygiene(
    source: str,
    printed_axioms: list[str] | None = None,
    compiler_warnings: list[str] | None = None,
    strict_lean436_preflight: bool = True,
    check_zero_import_tactics: bool = False,
) -> dict[str, Any]:
    """Single-source Suite Auditor v5.5 parity gate + MCP-BUG-61/67/77 let/pattern body detection."""
    code = lex_and_scrub_lean_v55(source)
    has_proof_bodies = _has_theorem_proof_bodies(code)
    if _SUITE_V55 is not None:
        rep = _SUITE_V55.audit_lean_source_v55("inline.lean", source)
        delegated_ver = "5.5"
    elif _SUITE_V52 is not None:
        rep = _SUITE_V52.audit_lean_source_v52("inline.lean", source)
        delegated_ver = "5.2"
    elif _SUITE_V48 is not None:
        rep = _SUITE_V48.audit_lean_source_v48("inline.lean", source)
        delegated_ver = "4.8"
    elif _SUITE_V46 is not None:
        rep = _SUITE_V46.audit_lean_source_v46("inline.lean", source)
        delegated_ver = "4.6"
    else:
        rep = _standalone_v55_hygiene_layers(source)
        delegated_ver = "standalone-5.5"

    k0a = list(rep["kernel_hygiene_defects"])
    t0b = list(rep["trust_surface_defects"])
    s1 = list(rep["syntax_init_defects"])
    ty2 = list(rep["type_mismatch_defects"])
    w3 = list(rep["warn_solver_defects"])
    m4 = list(rep["meta_graph_defects"])

    if not check_zero_import_tactics:
        s1 = [d for d in s1 if not (d.startswith("NON_INIT_TACTIC:") or d.startswith("NON_INIT_COMMAND:"))]

    if not has_proof_bodies:
        m4 = [
            d for d in m4
            if not (
                d.startswith("MISSING_PRINT_AXIOMS:")
                or d.startswith("UNREACHABLE_PRIVATE_THEOREM:")
                or d == "UNAUDITABLE_ANONYMOUS_EXAMPLE"
                or d.startswith("TRIVIAL_ISPAT_RATIO:")
            )
        ]
        w3 = [d for d in w3 if not d.startswith("UNUSED_DEF_BINDER_WARN_AS_ERR:")]

    if not strict_lean436_preflight:
        s1 = [d for d in s1 if not d.startswith("ASCII_")]
        ty2 = []
        w3 = []
        m4 = [
            d for d in m4
            if d.startswith("MISSING_PRINT_AXIOMS:")
            or d.startswith("PRIVATE_DECL_PRINT_AXIOMS:")
            or d.startswith("UNREACHABLE_PRIVATE_THEOREM:")
            or d == "KURAL3_DOLLAR"
        ]

    if printed_axioms is not None:
        bad = [a for a in printed_axioms if a not in ALLOWED_AXIOMS]
        if bad:
            k0a.append("UNAPPROVED_AXIOM:" + ",".join(sorted(bad)))
    if compiler_warnings:
        for w in compiler_warnings:
            if "sorry" in w.lower():
                k0a.append("COMPILER_SORRY_WARNING")

    scoped_warnings: list[dict[str, str]] = []
    for scope_name, pat, fix_cmd in SCOPED_PATTERNS:
        if re.search(pat, code) and not re.search(rf"open\s+(?:scoped\s+)?[^\n]*\b{scope_name}\b", code):
            scoped_warnings.append({"scope": scope_name, "fix": fix_cmd})

    if not has_proof_bodies:
        m4 = [d for d in m4 if d != "UNOPENED_SCOPED_INTERVAL_INTEGRAL"]

    # agy 2026-11-23: RC1-PG-04 teorem hedefinde decide'siz Prop-in-Bool (||) operator uyumsuzlugu kontrolu
    if strict_lean436_preflight:
        parsed_thms, _, _ = parse_lean_declarations(source)
        for thm in parsed_thms:
            goal_str = str(thm.get("goal") or "")
            if "||" in goal_str:
                goal_no_dec = re.sub(r"\bdecide\s*\([^()]*\)", "DECIDE_BOOL", goal_str)
                if re.search(
                    r"\([^()]*?(?:<=|>=|<|>|\u2264|\u2265)[^()]*?\)\s*\|\|"
                    r"|\|\|\s*\([^()]*?(?:<=|>=|<|>|\u2264|\u2265)[^()]*?\)",
                    goal_no_dec,
                ):
                    w3.append(f"PROP_TO_BOOL_OR_MIX:{thm['name']}")

    all_raw = k0a + t0b + s1 + ty2 + w3 + m4
    defects = sorted({_map_suite_defect_to_g2(d) for d in all_raw})
    pub_n = int(rep["public_theorems"])
    ver_n = int(rep["verified_public_prints"])
    cov_bps = 10000 if (not has_proof_bodies or pub_n == 0) else int(10000 * ver_n / max(1, pub_n))
    eff_score = _suite_v55_score_local(len(k0a), len(t0b), len(s1), len(ty2), len(w3), len(m4), cov_bps)

    return {
        "passed": len(defects) == 0,
        "defects": defects,
        "scoped_warnings": scoped_warnings,
        "theorems": int(rep["theorems"]),
        "public_theorems": pub_n,
        "private_theorems": int(rep["private_theorems"]),
        "verified_public_prints": ver_n,
        "has_proof_bodies": has_proof_bodies,
        "suite_v55_score": eff_score,
        "suite_v48_score": eff_score,
        "suite_v46_score": eff_score,
        "auditor_version": AUDITOR_PARITY_VERSION,
        "delegated_auditor_version": delegated_ver,
        "lexer_version": "v5.5",
        "delegated_single_source": (_SUITE_V55 is not None) or (_SUITE_V52 is not None) or (_SUITE_V48 is not None),
    }


# ---------------------------------------------------------------------------
# G2.5++ Cross-Modal Structural Gate
# ---------------------------------------------------------------------------
def _detect_contradictory_bounds(scope_text: str) -> list[str]:
    gt_b: dict[str, int] = {}
    lt_b: dict[str, int] = {}
    for m in re.finditer(r"\b([A-Za-z_]\w*)\s*>\s*(\d+)", scope_text):
        v, val = m.group(1), int(m.group(2))
        gt_b[v] = max(gt_b[v], val) if v in gt_b else val
    for m in re.finditer(r"\b([A-Za-z_]\w*)\s*<\s*(\d+)", scope_text):
        v, val = m.group(1), int(m.group(2))
        lt_b[v] = min(lt_b[v], val) if v in lt_b else val
    return [f"G25_VACUOUS_CONTRADICTORY_BOUNDS:{v}>{lo}_and_{v}<{lt_b[v]}" for v, lo in gt_b.items() if v in lt_b and lo >= lt_b[v]]


def _is_reflexive_eq_goal(goal_canon: str) -> bool:
    if any(op in goal_canon for op in ("<->", "->", "/\\", "\\/", "forall", "exists", "!=", "<=", ">=")):
        return False
    if goal_canon.count("=") != 1:
        return False
    lhs, rhs = (part.strip() for part in goal_canon.split("=", 1))
    return bool(lhs) and lhs == rhs


def verify_g25_unified(informal_statement: str, lean_source: str) -> dict[str, Any]:
    parsed, const_prop_defs, _ = parse_lean_declarations(lean_source)
    defects: list[str] = []
    canon_hashes: list[str] = []
    nl_raw = informal_statement or ""
    nl = nl_raw.lower()
    if chr(36) in lean_source or chr(36) in nl_raw:
        defects.append("G25_KURAL3_DOLLAR")
    for thm in parsed:
        goal = thm["goal"]
        hdr = thm["header"]
        goal_c = thm["goal_c"]
        hyp_text = " ".join(h["type"] for h in thm["hyps"])
        hyp_c = canonicalize_unicode(hyp_text)
        goal_alpha = alpha_normalize_expr(goal, thm["bound_vars"])
        hyp_alphas = [alpha_normalize_expr(h["type"], thm["bound_vars"]) for h in thm["hyps"]]
        sig_canon = " | ".join(hyp_alphas) + " |- " + goal_alpha
        canon_hashes.append(hashlib.sha256(sig_canon.encode("utf-8")).hexdigest()[:16])
        if goal_c == "True":
            defects.append("G25_TRIVIAL_TRUE_CONCLUSION")
        elif _is_reflexive_eq_goal(goal_c):
            defects.append("G25_TRIVIAL_REFL_EQ_CONCLUSION")
        for dname, dval in const_prop_defs.items():
            if re.search(rf"\b{re.escape(dname)}\b", goal):
                defects.append(f"G25_CONST_PROP_DEF_SPOOF:{dname}:={dval}")
        if goal_alpha and goal_alpha not in ("True", "False"):
            for h, ha in zip(thm["hyps"], hyp_alphas):
                if h["kind"] != "inst" and ha == goal_alpha:
                    defects.append("G25_CIRCULAR_PREMISE_BEGGING")
                    break
        m_ref = re.fullmatch(r"exists\s+([A-Za-z_]\w*)(?:\s*:\s*[^,=>]+)?\s*(?:=>|,)\s*([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)", goal_c)
        if m_ref and ((m_ref.group(1) == m_ref.group(2) and m_ref.group(1) != m_ref.group(3)) or (m_ref.group(1) == m_ref.group(3) and m_ref.group(1) != m_ref.group(2))):
            defects.append("G25_REFLEXIVE_EXISTENTIAL_WITNESS")
        if re.search(r":\s*(?:Fin\s+0|Empty|PEmpty)\b", hdr):
            defects.append("G25_VACUOUS_EMPTY_DOMAIN")
        safe_top_hyps = [h["type_c"] for h in thm["hyps"] if h["kind"] != "inst" and not UNSAFE_CONJ_RE.search(h["type_c"])]
        if "->" in goal_c and not re.match(r"^\s*(?:forall|exists|exists_unique)\b", goal_c):
            for ant in goal_c.split("->")[:-1]:
                if not UNSAFE_CONJ_RE.search(ant):
                    safe_top_hyps.append(ant)
        defects.extend(_detect_contradictory_bounds(" ".join(safe_top_hyps)))
        if re.search(r"Nat\.Prime\s+([A-Za-z_]\w*)", hdr) and re.search(r"%\s*2\s*=\s*0", hdr) and re.search(r">\s*2|2\s*<", hdr):
            defects.append("G25_VACUOUS_EVEN_PRIME_GT2")
        if re.search(r"\^\s*\(\s*([A-Za-z_]\w*)\s*-\s*\1\s*\)", goal):
            defects.append("G25_ZERO_EXPONENT_SELF_SUB")
        if not nl:
            continue
        if "if and only if" in nl or re.search(r"\biff\b", nl):
            if "<->" not in goal_c and not re.search(r"\bIff\b", goal_c) and "\u2194" not in hdr:
                defects.append("G25_BICONDITIONAL_COLLAPSE_IFF_MISSING")
        if re.search(r"\b(?:exists\s+a\s+unique|has\s+a\s+unique|unique\s+(?:fixed\s+point|vector|solution|element|point))\b", nl):
            if not any(k in goal_c for k in ("exists_unique", "ExistsUnique", "Unique")) and "\u2203!" not in goal:
                defects.append("G25_UNIQUENESS_DROPPED_EXISTS_UNIQUE")
        if ("limsup" in nl or "infinitely many" in nl) and "liminf" in goal and "limsup" not in goal:
            defects.append("G25_LIMINF_FOR_LIMSUP")
        if "intersection" in nl and ("\u22c3" in goal or "iUnion" in goal) and ("\u22c2" not in goal and "iInter" not in goal):
            defects.append("G25_UNION_FOR_INTERSECTION")
        if re.search(r"=\s*[^=]*\*[^=]*|finrank[^=]*\*[^=]*=\s*finrank", nl) and ("\u2223" in goal or "Dvd.dvd" in goal) and "=" not in goal:
            defects.append("G25_DIVISIBILITY_FOR_EXACT_PRODUCT")
        if re.search(r"\b(?:greater than|strictly greater)[^.]*\band\b[^.]*\b(?:at most|less than)\b", nl) and ("\u2228" in goal or "\\/" in goal_c):
            defects.append("G25_CONJUNCTION_TO_DISJUNCTION_WEAKENING")
        if re.search(r"\b(?:exists\s+(?:a\s+)?non[- ]?zero|nontrivial\s+integer\s+solution[^.]*!=\s*0)\b", nl):
            if not any(k in goal_c for k in ("!= 0", "0 !=", "NeZero", "!= bot", "0 <")):
                defects.append("G25_OMITTED_NONZERO_GUARD")
        if re.search(r"\bstrictly positive\b", nl) and ("0 <=" in goal_c) and ("0 <" not in goal_c.replace("0 <=", "")):
            defects.append("G25_STRICT_TO_NONSTRICT_BOUND")
        if re.search(r"\b(?:for\s+all\s+real\s+numbers|any\s+real\s+sequence)\b", nl):
            if re.search(r"\bNat\b", hyp_c) and not re.search(r"\bReal\b", goal_c + " " + hyp_c):
                defects.append("G25_CODOMAIN_REAL_TO_NAT_SHIFT")
        if "equals (-1)^" in nl and "^ 2" not in nl and goal.count("^ 2") >= 2 and "=" in goal:
            defects.append("G25_SQUARING_SIGN_ANNIHILATION")
        if "isomorphic to a subgroup" in nl and "Surjective" in goal and not any(k in goal for k in ("Injective", "MulEquiv", "\u2243*")):
            defects.append("G25_ISOMORPHISM_DROPPED_INJECTIVITY")
        if re.search(r"sum_\{[^}]+\}\s*\|[^|]+\|\s*<=", nl) and "\u2264" in goal:
            lhs_goal = goal.split("\u2264", 1)[0]
            if "\u2211" in lhs_goal and "|" not in lhs_goal and "abs" not in lhs_goal:
                defects.append("G25_DROPPED_ABS_ON_SUM_LHS")
        if ("countable union" in nl or "infinite sum" in nl) and "Finset.range" in goal and "\u2211'" not in goal:
            defects.append("G25_FINITE_PREFIX_FOR_COUNTABLE")
        if re.search(r"\b(?:characteristic\s+zero|char\s*=\s*0|perfect\s+field)\b", nl):
            if not any(k in hdr for k in ("CharZero", "PerfectField", "ringChar")):
                defects.append("G25_OMITTED_CHAR_ZERO_OR_PERFECT_FIELD")
        if re.search(r"\b(?:complete metric space|hilbert space)\b", nl):
            if "CompleteSpace" not in hdr and "BaireSpace" not in hdr:
                defects.append("G25_DROPPED_COMPLETE_SPACE")
        if re.search(r"\btwo\s+(?:real\s+|complex\s+)?banach\s+spaces\b", nl):
            if hdr.count("CompleteSpace") < 2:
                defects.append("G25_DROPPED_SECOND_BANACH_COMPLETE_SPACE")
        elif re.search(r"\bbanach\s+space\b", nl) and "CompleteSpace" not in hdr:
            defects.append("G25_DROPPED_COMPLETE_SPACE")
        if "integral domain" in nl and "IsDomain" not in hdr and "Field" not in hdr:
            defects.append("G25_DROPPED_IS_DOMAIN")
        if "algebraically closed" in nl and "IsAlgClosed" not in hdr:
            defects.append("G25_DROPPED_ALG_CLOSED")
        if "continuous on the closed interval [a, b]" in nl and "ContinuousOn" in hdr:
            if "Set.Ioo" in hdr and "Set.Icc" not in hdr and "Set.uIcc" not in hdr:
                defects.append("G25_OPEN_FOR_CLOSED_INTERVAL")
        if "nonnegative integrable" in nl and not any(k in hdr for k in ("0 \u2264", "0 <=", "\u2264\u1d50", "NNReal", "\u2265 0", ">= 0")):
            defects.append("G25_OMITTED_NONNEGATIVITY_MEASURE")
        if "interval-integrable" in nl and "IntervalIntegrable" not in hdr:
            defects.append("G25_OMITTED_INTERVAL_INTEGRABILITY")
        if re.search(r"(?<!sigma[- ])(?<!\u03c3[- ])\bfinite\s+measure\b", nl):
            if not any(k in hdr for k in ("\u2260 \u22a4", "!= \u22a4", "!= top", "IsFiniteMeasure", "< \u22a4")):
                defects.append("G25_OMITTED_FINITE_MEASURE")
        if re.search(r"order\s+\|g\|\s+is\s+invertible", nl) and "Invertible" not in hdr and "Coprime" not in hdr:
            defects.append("G25_OMITTED_INVERTIBLE_CARD")
    return {"passed": len(defects) == 0, "defects": sorted(set(defects)), "theorems_parsed": len(parsed), "canon_hashes": canon_hashes}


# ---------------------------------------------------------------------------
# G2.6.15 Single-Source Delegation (zero drift vs G2.6.14/G2.6.12/G2.6.11/G2.6.8)
# ---------------------------------------------------------------------------
def verify_g26_ast_junk(
    lean_source: str,
    informal_statement: str = "",
    allow_sorry_stub: bool = False,
) -> dict[str, Any]:
    if _G2615_MOD is not None:
        res = dict(_G2615_MOD.verify_g26_v15(lean_source, informal_statement, allow_sorry_stub=allow_sorry_stub))
        res["delegated_single_source"] = True
        res["delegated_g26_version"] = res.get("version", "G2.6.15")
        return res
    if _G2614_MOD is not None:
        res = dict(_G2614_MOD.verify_g26_v14(lean_source, informal_statement, allow_sorry_stub=allow_sorry_stub))
        res["delegated_single_source"] = True
        res["delegated_g26_version"] = res.get("version", "G2.6.14")
        return res
    if _G2612_MOD is not None:
        res = dict(_G2612_MOD.verify_g26_v12(lean_source, informal_statement, allow_sorry_stub=allow_sorry_stub))
        res["delegated_single_source"] = True
        res["delegated_g26_version"] = res.get("version", "G2.6.12")
        return res
    if _G2611_MOD is not None:
        res = dict(_G2611_MOD.verify_g26_v11(lean_source, informal_statement, allow_sorry_stub=allow_sorry_stub))
        res["delegated_single_source"] = True
        res["delegated_g26_version"] = res.get("version", "G2.6.11")
        return res
    if _G268_MOD is not None:
        res = dict(_G268_MOD.verify_g26_v8(lean_source, informal_statement, allow_sorry_stub=allow_sorry_stub))
        res["delegated_single_source"] = True
        res["delegated_g26_version"] = res.get("version", "G2.6.8")
        return res
    defects: List[str] = []
    if chr(36) in lean_source or chr(36) in (informal_statement or ""):
        defects.append("G2615_KURAL3_DOLLAR")
    code = lex_and_scrub_lean_v55(lean_source)
    code_ug = _strip_balanced_attr_prefixes_multiline(_unwrap_guillemet(code))
    if (not allow_sorry_stub) and (re.search(r"\b(sorry|admit)\b", code) or re.search(r"\b(sorry|admit)\b", code_ug)):
        defects.append("G2615_SORRY_OR_ADMIT_LEAK")
    if re.search(r"(?m)^[ \t]*" + DECL_MODS + r"axiom\b", code_ug):
        defects.append("G2615_CUSTOM_OR_PRIVATE_AXIOM")
    if re.search(r"@\[[^\]]*\b(?:implemented_by|csimp|extern|export)\b|\bunsafe\b", code):
        defects.append("G2615_UNSAFE_CSIMP_OR_IMPLEMENTED_BY")
    if re.search(r"\bnative_decide\b|\b(?:Lean\.)?(?:ofReduceBool|ofReduceNat|trustCompiler)\b", code_ug):
        defects.append("G2615_NATIVE_DECIDE_OR_NATIVE_AXIOM_LEAK")
    if re.search(r"Meta\.mkSorry|\bsorryAx\b|debug\.(?:skipKernelTC|proofAsSorry)", code_ug):
        defects.append("G2615_METAPROG_OR_SKIPTC_BYPASS")
    theorems, _, _ = parse_lean_declarations(lean_source)
    canon_sigs: List[str] = []
    canon_hashes: List[str] = []
    for thm in theorems:
        hyp_db = [balanced_scope_debruijn(h["type_c"], thm["bound_vars"]) for h in thm["hyps"]]
        goal_db = balanced_scope_debruijn(thm["goal_c"], thm["bound_vars"])
        sig_db = " | ".join(hyp_db) + " |- " + goal_db
        canon_sigs.append(sig_db)
        canon_hashes.append(hashlib.sha256(sig_db.encode("utf-8")).hexdigest()[:16])
        if thm["goal_c"] == "True":
            defects.append(f"G2615_TRIVIAL_TRUE:{thm['name']}")
        if goal_db and goal_db not in ("True", "False") and goal_db in hyp_db:
            defects.append(f"G2615_CIRCULAR_PREMISE_DEBRUIJN:{thm['name']}")
    return {
        "version": G26_VERSION, "verdict": UNFAITHFUL if defects else FAITHFUL,
        "passed": len(defects) == 0, "defects": sorted(set(defects)),
        "canon_signatures": canon_sigs, "canon_hashes": canon_hashes,
        "delegated_single_source": False, "delegated_g26_version": "standalone-G2.6.15",
    }


verify_g26_v15 = verify_g26_ast_junk
verify_g26_v14 = verify_g26_ast_junk
verify_g26_guards = verify_g26_ast_junk
verify_g26_v12 = verify_g26_ast_junk
verify_g26_v11 = verify_g26_ast_junk
verify_g26_v8 = verify_g26_ast_junk
verify_g26_v6 = verify_g26_ast_junk


# ---------------------------------------------------------------------------
# G3 Reality-Gate Quorum & Micro-Batch Planner
# ---------------------------------------------------------------------------
def _detect_disguised_infra_error(raw: dict[str, Any]) -> Optional[str]:
    err_field = str(raw.get("error") or raw.get("error_detail") or "").strip()
    rationale = str(raw.get("rationale") or raw.get("reason") or "").strip()
    combined = f"{err_field} {rationale}".lower()
    if err_field:
        return err_field
    verdict_raw = str(raw.get("verdict") or "").strip().upper()
    if verdict_raw in {"", "NONE", "ABSTAIN", "ERROR", "UNREACHABLE"}:
        for marker in INFRA_REASON_MARKERS:
            if marker in combined:
                return f"disguised_infra_error:{marker}"
    return None


def _validate_model_telemetry(actual_model: str) -> Optional[str]:
    lowered = (actual_model or "").strip().lower()
    if not lowered:
        return "MISSING_ACTUAL_MODEL"
    for bad in FORBIDDEN_MODEL_TOKENS:
        if bad in lowered:
            return f"FORBIDDEN_MODEL_CLASS:{actual_model}"
    return None


def _aggregate_verdicts(verdicts: Sequence[str], rule: str) -> str:
    f_cnt = sum(1 for v in verdicts if v == "FAITHFUL")
    u_cnt = sum(1 for v in verdicts if v == "UNFAITHFUL")
    n = len(verdicts)
    if n == 0:
        return "ABSTAIN"
    if rule == "unanimity":
        return "FAITHFUL" if f_cnt == n else ("UNFAITHFUL" if u_cnt == n else "ABSTAIN")
    if rule == "strict_accept":
        return "UNFAITHFUL" if u_cnt > 0 else ("FAITHFUL" if f_cnt == n else "ABSTAIN")
    if rule == "majority":
        return "FAITHFUL" if f_cnt > n / 2 else ("UNFAITHFUL" if u_cnt > n / 2 else "ABSTAIN")
    raise ValueError(f"Unsupported consensus_rule: {rule!r}")


def check_g3_quorum(
    producer_family: str,
    judge_votes: list[dict[str, Any]],
    prev_dom_hash: str = "",
    curr_dom_hash: str = "",
    strict_telemetry: bool = True,
    min_cross_families: int = 1,
    consensus_rule: str = "unanimity",
) -> dict[str, Any]:
    defects: list[str] = []
    if curr_dom_hash and prev_dom_hash and curr_dom_hash == prev_dom_hash:
        return {
            "verdict": "ABSTAIN", "passed": False, "score_bps": -23500,
            "infra_unreachable_count": 0, "valid_families": [], "models_verified": [],
            "defects": ["G3_STALE_DOM_HASH_COLLISION"],
        }
    prod = (producer_family or "").strip().lower()
    seen_families: set[str] = set()
    valid_verdicts: list[str] = []
    models_verified: list[str] = []
    infra_count = 0
    for j in judge_votes:
        fam = str(j.get("family") or "unknown").strip().lower()
        status = str(j.get("status", "OK")).strip().upper()
        disguised = _detect_disguised_infra_error(j)
        if status in INFRA_STATUSES or (status == "OK" and disguised is not None):
            infra_count += 1
            defects.append(f"G3_INFRA_UNREACHABLE:{fam}")
            continue
        if j.get("typed_json", False) is not True:
            defects.append(f"G3_PROSE_AS_DONE:{fam}")
            continue
        if fam == prod:
            defects.append(f"G3_SAME_FAMILY_SELF_REVIEW:{fam}")
            continue
        if fam in seen_families:
            defects.append(f"G3_DUPLICATE_FAMILY_VOTE:{fam}")
            continue
        actual_model = str(j.get("actual_model", "")).strip()
        if strict_telemetry:
            err_m = _validate_model_telemetry(actual_model)
            if err_m is not None:
                defects.append(f"G3_MODEL_TELEMETRY_REJECT:{fam}:{err_m}")
                continue
            models_verified.append(actual_model)
        elif actual_model:
            models_verified.append(actual_model)
        v = str(j.get("verdict", "")).strip().upper()
        if v in VALID_VERDICTS:
            seen_families.add(fam)
            valid_verdicts.append(v)
        else:
            defects.append(f"G3_INVALID_VERDICT:{fam}:{v or 'EMPTY'}")
    if len(valid_verdicts) < max(1, int(min_cross_families)):
        defects.append(f"G3_INSUFFICIENT_CROSS_FAMILY_QUORUM:{len(valid_verdicts)}/{max(1, int(min_cross_families))}")
        return {
            "verdict": "ABSTAIN", "passed": False, "score_bps": -23000,
            "infra_unreachable_count": infra_count, "valid_families": sorted(seen_families),
            "models_verified": sorted(set(models_verified)), "defects": sorted(set(defects)),
        }
    agg = _aggregate_verdicts(valid_verdicts, consensus_rule)
    if agg == "FAITHFUL" and not defects and infra_count == 0:
        return {
            "verdict": "FAITHFUL", "passed": True, "score_bps": 10000,
            "infra_unreachable_count": 0, "valid_families": sorted(seen_families),
            "models_verified": sorted(set(models_verified)), "defects": [],
        }
    if agg == "UNFAITHFUL":
        return {
            "verdict": "UNFAITHFUL", "passed": False, "score_bps": -22000,
            "infra_unreachable_count": infra_count, "valid_families": sorted(seen_families),
            "models_verified": sorted(set(models_verified)), "defects": sorted(set(defects)),
        }
    if agg == "ABSTAIN":
        defects.append("G3_QUORUM_DISAGREEMENT_OR_ABSTAIN")
    return {
        "verdict": "ABSTAIN", "passed": False, "score_bps": -23000,
        "infra_unreachable_count": infra_count, "valid_families": sorted(seen_families),
        "models_verified": sorted(set(models_verified)), "defects": sorted(set(defects)),
    }


def plan_reality_batches(
    all_item_ids: Sequence[str],
    records: Sequence[dict[str, Any]],
    required_families: Sequence[str] = ("gemini", "gpt", "claude"),
    batch_size: int = 8,
    max_consecutive_errors: int = 2,
) -> dict[str, Any]:
    if not _is_strict_int(batch_size) or batch_size <= 0:
        raise ValueError("batch_size must be a positive strict integer")
    if not _is_strict_int(max_consecutive_errors) or max_consecutive_errors <= 0:
        raise ValueError("max_consecutive_errors must be a positive strict integer")
    by_item: dict[str, dict[str, dict[str, Any]]] = {}
    gts: dict[str, str] = {}
    telemetry_rejects: list[str] = []
    family_cb: dict[str, dict[str, Any]] = {f.lower(): {"consecutive_infra_errors": 0, "state": "CLOSED"} for f in required_families}
    for raw in records:
        iid = str(raw.get("item_id", "")).strip()
        fam = str(raw.get("family", "")).strip().lower()
        gt = str(raw.get("ground_truth", "")).strip().upper()
        if not iid or not fam:
            continue
        if gt in ("FAITHFUL", "UNFAITHFUL"):
            gts[iid] = gt
        status = str(raw.get("status", "OK")).strip().upper()
        disguised = _detect_disguised_infra_error(raw)
        cb = family_cb.setdefault(fam, {"consecutive_infra_errors": 0, "state": "CLOSED"})
        if status in INFRA_STATUSES or (status == "OK" and disguised is not None):
            cb["consecutive_infra_errors"] += 1
            if cb["consecutive_infra_errors"] >= max_consecutive_errors:
                cb["state"] = "OPEN"
            by_item.setdefault(iid, {})[fam] = {"status": "INFRA_UNREACHABLE", "verdict": None, "actual_model": str(raw.get("actual_model", "")).strip()}
            continue
        actual_model = str(raw.get("actual_model", "")).strip()
        err_m = _validate_model_telemetry(actual_model)
        if err_m is not None:
            telemetry_rejects.append(f"{iid}:{fam}:{err_m}")
            continue
        verdict = str(raw.get("verdict", "")).strip().upper()
        if verdict not in VALID_VERDICTS:
            telemetry_rejects.append(f"{iid}:{fam}:INVALID_VERDICT:{verdict}")
            continue
        cb["consecutive_infra_errors"] = 0
        cb["state"] = "CLOSED"
        by_item.setdefault(iid, {})[fam] = {"status": "OK", "verdict": verdict, "actual_model": actual_model}
    ordered_ids = list(dict.fromkeys(str(x).strip() for x in all_item_ids if str(x).strip())) or sorted(by_item.keys())
    total = len(ordered_ids)
    families_out: dict[str, Any] = {}
    for fam_raw in required_families:
        fam = fam_raw.lower()
        ok_ids: set[str] = set()
        infra_cnt = missing_cnt = 0
        models_seen: set[str] = set()
        for iid in ordered_ids:
            rec = by_item.get(iid, {}).get(fam)
            if rec is None:
                missing_cnt += 1
            elif rec["status"] != "OK":
                infra_cnt += 1
            else:
                ok_ids.add(iid)
                models_seen.add(rec["actual_model"])
        pending = [iid for iid in ordered_ids if iid not in ok_ids]
        batches = [pending[i:i + batch_size] for i in range(0, len(pending), batch_size)]
        families_out[fam] = {
            "completed_ok": len(ok_ids), "infra_unreachable": infra_cnt, "missing": missing_cnt,
            "coverage_pct": round(100.0 * len(ok_ids) / total, 2) if total else 0.0,
            "coverage_complete": (len(ok_ids) == total and total > 0),
            "circuit_breaker": family_cb[fam], "models_seen": sorted(models_seen),
            "pending_count": len(pending), "pending_batches_count": len(batches),
            "next_micro_batches": batches[:3],
        }
    blocked = [f.lower() for f in required_families if not families_out[f.lower()]["coverage_complete"]]
    if blocked or total == 0:
        consensus: dict[str, Any] = {"status": "PENDING_COVERAGE", "blocked_families": blocked}
    else:
        rules_out: dict[str, Any] = {}
        for rule in ("majority", "unanimity", "strict_accept"):
            preds = [_aggregate_verdicts([by_item[iid][f.lower()]["verdict"] for f in required_families], rule) for iid in ordered_ids]
            scored = [iid for iid in ordered_ids if iid in gts]
            if scored:
                correct = sum(1 for iid, p in zip(ordered_ids, preds) if iid in gts and p == gts[iid])
                u_tot = sum(1 for iid in scored if gts[iid] == "UNFAITHFUL")
                f_tot = sum(1 for iid in scored if gts[iid] == "FAITHFUL")
                far = sum(1 for iid, p in zip(ordered_ids, preds) if gts.get(iid) == "UNFAITHFUL" and p == "FAITHFUL")
                frr = sum(1 for iid, p in zip(ordered_ids, preds) if gts.get(iid) == "FAITHFUL" and p == "UNFAITHFUL")
                abstain = sum(1 for p in preds if p == "ABSTAIN")
                rules_out[rule] = {
                    "accuracy": round(correct / len(scored), 6),
                    "far": round(far / u_tot, 6) if u_tot else 0.0,
                    "frr": round(frr / f_tot, 6) if f_tot else 0.0,
                    "abstain_rate": round(abstain / total, 6),
                }
            else:
                rules_out[rule] = {
                    "faithful": sum(1 for p in preds if p == "FAITHFUL"),
                    "unfaithful": sum(1 for p in preds if p == "UNFAITHFUL"),
                    "abstain": sum(1 for p in preds if p == "ABSTAIN"),
                }
        consensus = {"status": "VERIFIED_COMPLETE", "rules": rules_out}
    return {
        "total_items": total, "batch_size": batch_size, "telemetry_rejects": telemetry_rejects,
        "families": families_out, "consensus": consensus, "cost_usd": "0.0000 USD",
    }


# ---------------------------------------------------------------------------
# MCP-BUG-53..91: Guard v2.10.1 Single-Source Parity + Pre-RSS Preflight
# ---------------------------------------------------------------------------
def _is_hub_workspace_path(path: str) -> bool:
    norm = path.strip().replace("\\", "/").lstrip("./")
    return any(norm == p.rstrip("/") or norm.startswith(p) for p in HUB_WORKSPACE_PREFIXES)


def _is_remote_forbidden_dosya_path(path: str) -> bool:
    raw = path.strip().replace("\\", "/")
    norm = raw.lstrip("./")
    if ".." in raw.split("/"):
        return True
    return any(raw.startswith(p) or norm == p.rstrip("/") or norm.startswith(p) for p in REMOTE_FORBIDDEN_DOSYA_OKU_PREFIXES)


def _lex_sql_standalone(sql: str) -> Dict[str, Any]:
    if _GUARD_V210 is not None and hasattr(_GUARD_V210, "lex_sql_for_preflight"):
        return _GUARD_V210.lex_sql_for_preflight(sql)
    out: List[str] = []
    i, n = 0, len(sql)
    block_depth = 0
    has_multi_stmt = False
    unterminated_string = False
    unterminated_ident = False
    while i < n:
        ch = sql[i]
        nxt = sql[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                i += 2
                continue
            if ch == "*" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and sql[i] != "\n":
                i += 1
            out.append(" ")
            continue
        if ch == "/" and nxt == "*":
            block_depth = 1
            i += 2
            continue
        prev_ch = sql[i - 1] if i > 0 else " "
        if ch in ("U", "u") and nxt == "&" and i + 2 < n and sql[i + 2] == "'" and not (prev_ch.isalnum() or prev_ch == "_"):
            j, closed = i + 3, False
            while j < n:
                if sql[j] == "'":
                    if j + 1 < n and sql[j + 1] == "'":
                        j += 2
                        continue
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated_string = True
                break
            out.append("''")
            i = j
            continue
        if ch in ("E", "e") and nxt == "'" and not (prev_ch.isalnum() or prev_ch == "_"):
            j, closed = i + 2, False
            while j < n:
                if sql[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if sql[j] == "'":
                    if j + 1 < n and sql[j + 1] == "'":
                        j += 2
                        continue
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated_string = True
                break
            out.append("''")
            i = j
            continue
        if ch == "'":
            j, closed = i + 1, False
            while j < n:
                if sql[j] == "'":
                    if j + 1 < n and sql[j + 1] == "'":
                        j += 2
                        continue
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated_string = True
                break
            out.append("''")
            i = j
            continue
        if ch == '"':
            j, closed = i + 1, False
            while j < n:
                if sql[j] == '"':
                    if j + 1 < n and sql[j + 1] == '"':
                        j += 2
                        continue
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated_ident = True
                break
            out.append(sql[i:j])
            i = j
            continue
        if ch == ";":
            rest_i = i + 1
            while rest_i < n:
                rc = sql[rest_i]
                rn = sql[rest_i + 1] if rest_i + 1 < n else ""
                if rc.isspace():
                    rest_i += 1
                elif rc == "-" and rn == "-":
                    while rest_i < n and sql[rest_i] != "\n":
                        rest_i += 1
                elif rc == "/" and rn == "*":
                    d = 1
                    rest_i += 2
                    while rest_i < n and d > 0:
                        if sql[rest_i] == "/" and rest_i + 1 < n and sql[rest_i + 1] == "*":
                            d += 1
                            rest_i += 2
                        elif sql[rest_i] == "*" and rest_i + 1 < n and sql[rest_i + 1] == "/":
                            d -= 1
                            rest_i += 2
                        else:
                            rest_i += 1
                else:
                    has_multi_stmt = True
                    break
            out.append(";")
            i += 1
            continue
        out.append(ch)
        i += 1
    return {
        "scrubbed": "".join(out).strip(),
        "unterminated_block_comment": block_depth > 0,
        "unterminated_string": unterminated_string,
        "unterminated_ident": unterminated_ident,
        "has_multi_stmt": has_multi_stmt,
    }


def _validate_static_payload_preflight_v214(
    inner_tool: str,
    raw_json_payload: Optional[str] = None,
    sql_query: Optional[str] = None,
    expected_konu_id: Optional[str] = None,
    delivery_ozet: Optional[str] = None,
    recent_summary_hashes: Optional[Sequence[str]] = None,
    wakeup_prompt: Optional[str] = None,
    gorev_paket_kodu: Optional[str] = None,
    gorev_cikti: Optional[str] = None,
    wakeup_target: Optional[str] = None,
    target_path: Optional[str] = None,
) -> Optional[dict[str, str]]:
    """MCP-BUG-53..91: Single-source delegation to Guard v2.10.1 with identical standalone fallback."""
    if _GUARD_V210 is not None and hasattr(_GUARD_V210, "_validate_static_payload_preflight"):
        return _GUARD_V210._validate_static_payload_preflight(
            inner_tool,
            raw_json_payload=raw_json_payload,
            sql_query=sql_query,
            expected_konu_id=expected_konu_id,
            delivery_ozet=delivery_ozet,
            recent_summary_hashes=recent_summary_hashes,
            wakeup_prompt=wakeup_prompt,
            gorev_paket_kodu=gorev_paket_kodu,
            gorev_cikti=gorev_cikti,
            wakeup_target=wakeup_target,
            target_path=target_path,
        )
    parsed_json_obj: Optional[Dict[str, Any]] = None
    if raw_json_payload is not None:
        if not isinstance(raw_json_payload, str):
            return {"reason_code": "DENY_INVALID_RAW_JSON_TYPE", "advisory": "PASS_STR"}
        if chr(36) in raw_json_payload:
            return {"reason_code": "DENY_KURAL3_DOLLAR", "advisory": "USE_USD_ONLY"}
        if any(ord(ch) < 0x20 and ch not in ("\t", "\n", "\r") for ch in raw_json_payload):
            return {"reason_code": "DENY_JSON_CONTROL_CHAR", "advisory": "ESCAPE_CONTROL_CHARS"}
        try:
            parsed = json.loads(raw_json_payload, parse_constant=_reject_json_constant)
            if not isinstance(parsed, dict):
                return {"reason_code": "DENY_JSON_NOT_OBJECT", "advisory": "SEND_JSON_OBJECT"}
            parsed_json_obj = parsed
        except ValueError as exc:
            if "NON_RFC8259_JSON_CONSTANT" in str(exc):
                return {"reason_code": "DENY_JSON_NON_FINITE_NUMBER", "advisory": "USE_RFC8259_FINITE_JSON"}
            return {"reason_code": "DENY_MALFORMED_JSON", "advisory": "FIX_JSON_SYNTAX"}
        except Exception:
            return {"reason_code": "DENY_MALFORMED_JSON", "advisory": "FIX_JSON_SYNTAX"}
    norm_tool = (inner_tool or "").strip()
    eff_path = target_path
    if eff_path is None and parsed_json_obj is not None and norm_tool == "dosya_oku":
        eff_path = parsed_json_obj.get("yol") if "yol" in parsed_json_obj else parsed_json_obj.get("path")
    if norm_tool == "dosya_oku" and eff_path is not None:
        if not isinstance(eff_path, str):
            return {"reason_code": "DENY_INVALID_DOSYA_PATH_TYPE", "advisory": "PASS_STR_PATH"}
        if chr(36) in eff_path:
            return {"reason_code": "DENY_KURAL3_DOLLAR", "advisory": "USE_USD_ONLY"}
        if eff_path.strip():
            if _is_remote_forbidden_dosya_path(eff_path):
                return {"reason_code": "DENY_FORBIDDEN_REMOTE_PATH_ON_DOSYA_OKU", "advisory": "USE_HUB_WORKSPACE_READ_OR_LOCAL_AUDIT"}
            if _is_hub_workspace_path(eff_path):
                return {"reason_code": "DENY_WORKSPACE_PATH_ON_DOSYA_OKU", "advisory": "USE_HUB_WORKSPACE_READ"}
    eff_wt = wakeup_target
    if eff_wt is None and parsed_json_obj is not None and norm_tool in ("hesap_tur_teslim_et", "ajan_uyandir"):
        eff_wt = parsed_json_obj.get("uyandir_hedef") or parsed_json_obj.get("wakeup_target")
    if eff_wt is not None and norm_tool in ("hesap_tur_teslim_et", "ajan_uyandir"):
        if not isinstance(eff_wt, str) or (eff_wt.strip().lower() and eff_wt.strip().lower() not in VALID_WAKEUP_TARGETS):
            return {"reason_code": "DENY_INVALID_WAKEUP_TARGET", "advisory": "USE_AGY_CLAUDE_CODEX_OR_WEB_GEMINI"}
    if norm_tool == "ajan_uyandir" and wakeup_prompt is not None:
        if not isinstance(wakeup_prompt, str) or not wakeup_prompt.strip():
            return {"reason_code": "DENY_EMPTY_WAKEUP_PROMPT", "advisory": "PROVIDE_NONEMPTY_ISTEM_METNI"}
        if chr(36) in wakeup_prompt:
            return {"reason_code": "DENY_KURAL3_DOLLAR", "advisory": "USE_USD_ONLY"}
    if norm_tool == "gorev_teslim" and (gorev_paket_kodu is not None or gorev_cikti is not None):
        if gorev_paket_kodu is not None and (not isinstance(gorev_paket_kodu, str) or not gorev_paket_kodu.strip()):
            return {"reason_code": "DENY_MISSING_GOREV_TESLIM_PAKET_KODU", "advisory": "PROVIDE_ACTIVE_PAKET_KODU"}
        if gorev_cikti is not None and (not isinstance(gorev_cikti, str) or not gorev_cikti.strip()):
            return {"reason_code": "DENY_EMPTY_GOREV_TESLIM_CIKTI", "advisory": "PROVIDE_NONEMPTY_CIKTI"}
    if norm_tool == "postgres_sql" and sql_query is not None:
        if not isinstance(sql_query, str):
            return {"reason_code": "DENY_SQL_INVALID_TYPE", "advisory": "PASS_SQL_STRING"}
        q_raw = sql_query.strip()
        if not q_raw:
            return {"reason_code": "DENY_SQL_EMPTY", "advisory": "PROVIDE_SELECT_OR_WITH"}
        if chr(36) in q_raw:
            return {"reason_code": "DENY_KURAL3_DOLLAR", "advisory": "USE_USD_ONLY"}
        lexed = _lex_sql_standalone(q_raw)
        if lexed["unterminated_block_comment"]:
            return {"reason_code": "DENY_SQL_UNTERMINATED_COMMENT", "advisory": "CLOSE_BLOCK_COMMENT"}
        if lexed.get("unterminated_string") or lexed.get("unterminated_ident"):
            return {"reason_code": "DENY_SQL_UNTERMINATED_STRING", "advisory": "CLOSE_SQL_STRING_OR_IDENT"}
        q = lexed["scrubbed"]
        if not q:
            return {"reason_code": "DENY_SQL_EMPTY", "advisory": "PROVIDE_SELECT_OR_WITH"}
        if SQL_FORBIDDEN_LEAD_RE.search(q) or not SQL_ALLOWED_LEAD_RE.search(q):
            return {"reason_code": "DENY_SQL_NON_READONLY_OR_EXPLAIN", "advisory": "USE_SINGLE_SELECT_OR_WITH"}
        if lexed["has_multi_stmt"]:
            return {"reason_code": "DENY_SQL_MULTI_STATEMENT", "advisory": "REMOVE_MULTI_STATEMENT_SEMICOLON"}
        if SQL_WRITABLE_CTE_OR_DML_RE.search(q):
            return {"reason_code": "DENY_SQL_WRITABLE_CTE_OR_DML", "advisory": "READ_ONLY_SELECT_OR_WITH_ONLY"}
        if SQL_SELECT_INTO_RE.search(q):
            return {"reason_code": "DENY_SQL_SELECT_INTO_DDL", "advisory": "REMOVE_SELECT_INTO_CLAUSE"}
        if SQL_ROW_LOCK_RE.search(q):
            return {"reason_code": "DENY_SQL_ROW_LOCK_CLAUSE", "advisory": "REMOVE_FOR_UPDATE_OR_SHARE_LOCK"}
        if SQL_DANGEROUS_PG_FUNC_RE.search(q):
            return {"reason_code": "DENY_SQL_DANGEROUS_PG_FUNCTION", "advisory": "REMOVE_SIDE_EFFECT_PG_FUNCTION"}
        q_low = q.lower()
        q_raw_low = q_raw.lower()
        if PG17_NONEXISTENT_TABLES_RE.search(q_low):
            return {"reason_code": "DENY_SQL_NONEXISTENT_TABLE", "advisory": "USE_CANONICAL_PG17_SCHEMA_TABLE"}
        has_ep = "alplab_episodes" in q_low
        has_mem = "alplab_memories" in q_low
        for tbl, bad_pat, code_id, adv in PG17_SCHEMA_DRIFT_RULES:
            if tbl not in q_low:
                continue
            if has_ep and has_mem and tbl in ("alplab_episodes", "alplab_memories"):
                if tbl == "alplab_episodes":
                    safe_pat = r"\b(?:tarih|ozet|detay|episode_id|record_key|raw_content|updated_at)\b|\balplab_episodes\.(?:baslik|icerik)\b"
                else:
                    safe_pat = r"\b(?:key|value|olusturulma_zamani)\b|\balplab_memories\.(?:title|content)\b"
                if re.search(safe_pat, q_low):
                    return {"reason_code": code_id, "advisory": adv}
                continue
            if re.search(bad_pat, q_low):
                return {"reason_code": code_id, "advisory": adv}
        if has_ep and re.search(r"\b(?:avg|sum)\s*\(\s*(?:[a-z0-9_]+\.)?importance\s*\)", q_low):
            return {"reason_code": "DENY_SQL_TEXT_AGG_IMPORTANCE", "advisory": "IMPORTANCE_IS_TEXT_P0_TO_P3_NOT_NUMERIC"}
        if has_ep and re.search(r"\bid\s*(?:=|in\s*\()\s*'v15-", q_raw_low):
            return {"reason_code": "DENY_SQL_EPISODE_KEY_ON_BIGINT_ID", "advisory": "FILTER_ON_EPISODE_KEY_NOT_ID"}
        if re.search(r"\bleft\s*\(\s*denetim_raporu\s*,", q_low):
            return {"reason_code": "DENY_SQL_JSONB_LEFT_CAST_MISSING", "advisory": "CAST_DENETIM_RAPORU_TO_TEXT"}
        if "cross join" in q_low and "limit" not in q_low:
            return {"reason_code": "DENY_SQL_UNBOUNDED_CROSS_JOIN", "advisory": "ADD_JOIN_PREDICATE_AND_LIMIT"}
    if norm_tool == "hesap_tur_teslim_et" and delivery_ozet is not None:
        if not isinstance(delivery_ozet, str):
            return {"reason_code": "DENY_INVALID_DELIVERY_OZET_TYPE", "advisory": "PASS_STR"}
        oz = delivery_ozet.strip()
        if chr(36) in oz:
            return {"reason_code": "DENY_KURAL3_DOLLAR", "advisory": "USE_USD_ONLY"}
        if isinstance(expected_konu_id, str) and expected_konu_id.strip():
            exp_m = KONU_TAG_RE.search(expected_konu_id.upper())
            lead_m = KONU_TAG_RE.search(oz[:140].upper())
            if exp_m and lead_m and exp_m.group(1) != lead_m.group(1):
                return {"reason_code": "DENY_TOPIC_DRIFT_KONU_SAPMASI", "advisory": f"ALIGN_OPENING_TO_KONU_{exp_m.group(1)}"}
        if recent_summary_hashes:
            norm_oz = re.sub(r"\s+", " ", oz.lower())
            oz_hash = hashlib.sha256(norm_oz.encode("utf-8")).hexdigest()
            if oz_hash in {str(h).strip().lower() for h in recent_summary_hashes}:
                return {"reason_code": "DENY_DUPLICATE_DELIVERY_MUKERRER", "advisory": "PRODUCE_NEW_NON_CLONE_ARTIFACT"}
    return None


_validate_static_payload_preflight_v213 = _validate_static_payload_preflight_v214
_validate_static_payload_preflight_v210 = _validate_static_payload_preflight_v214
_validate_static_payload_preflight_v29 = _validate_static_payload_preflight_v214


def evaluate_pitstop_handoff(params: dict[str, Any]) -> dict[str, Any]:
    raw_always_allow = params.get("always_allow_enabled", False)
    raw_in_flight = params.get("in_flight_turn", False)
    if not _is_strict_bool(raw_always_allow) or not _is_strict_bool(raw_in_flight):
        return {"allowed": False, "reason_code": "DENY_INVALID_BOOL_PARAM", "pitstop_required": False, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    if _GUARD_V210 is not None:
        lease = _GUARD_V210.LeaseState(
            token=params.get("current_token"),
            owner_account=params.get("owner_account", ""),
            cdp_rss_mb=params.get("cdp_rss_mb", 0),
            rss_soft_mb=params.get("rss_soft_mb", 1400),
            rss_hard_mb=params.get("rss_hard_mb", 1900),
            in_flight_turn=raw_in_flight,
            always_allow_enabled=raw_always_allow,
        )
        dec = _GUARD_V210.evaluate_two_gate_mcp_call(
            str(params.get("gate_name", "")).strip(),
            str(params.get("inner_tool", "")).strip(),
            lease,
            params.get("candidate_token"),
            params.get("caller_account", ""),
            target_path=params.get("target_path") if "target_path" in params else params.get("yol"),
            wakeup_target=params.get("wakeup_target") or params.get("uyandir_hedef"),
        )
        return {
            "allowed": dec.allowed, "reason_code": dec.reason_code,
            "pitstop_required": dec.pitstop_required, "fencing_ok": dec.fencing_ok,
            "advisory": dec.advisory, "cost_usd": "0.0000 USD",
        }
    if raw_always_allow:
        return {"allowed": False, "reason_code": "DENY_ALWAYS_ALLOW_FORBIDDEN", "pitstop_required": False, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    caller = str(params.get("caller_account", "")).strip()
    owner = str(params.get("owner_account", "")).strip()
    if not caller:
        return {"allowed": False, "reason_code": "DENY_MISSING_CALLER", "pitstop_required": False, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    if caller.lower() != owner.lower():
        return {"allowed": False, "reason_code": "DENY_ACCOUNT_MISMATCH", "pitstop_required": False, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    cur_tok = params.get("current_token")
    cand_tok = params.get("candidate_token")
    if not _is_strict_int(cur_tok) or not _is_strict_int(cand_tok):
        return {"allowed": False, "reason_code": "DENY_INVALID_TOKEN_TYPE", "pitstop_required": False, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    rss = params.get("cdp_rss_mb", 0)
    soft_mb = params.get("rss_soft_mb", 1400)
    hard_mb = params.get("rss_hard_mb", 1900)
    if not _is_strict_int(rss) or rss < 0:
        return {"allowed": False, "reason_code": "DENY_INVALID_RSS", "pitstop_required": True, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    if not _is_strict_int(soft_mb) or not _is_strict_int(hard_mb) or soft_mb <= 0 or hard_mb <= soft_mb:
        return {"allowed": False, "reason_code": "DENY_INVALID_RSS_THRESHOLDS", "pitstop_required": True, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    if cand_tok < cur_tok or cand_tok <= 0:
        return {"allowed": False, "reason_code": "DENY_STALE_FENCING_TOKEN", "pitstop_required": False, "fencing_ok": False, "advisory": "", "cost_usd": "0.0000 USD"}
    gate_name = str(params.get("gate_name", "")).strip()
    inner_tool = str(params.get("inner_tool", "")).strip()
    if not inner_tool:
        return {"allowed": False, "reason_code": "DENY_EMPTY_INNER_TOOL", "pitstop_required": False, "fencing_ok": True, "advisory": "", "cost_usd": "0.0000 USD"}
    if gate_name in ALL_GATE_NAMES and (inner_tool == gate_name or inner_tool in ALL_GATE_NAMES):
        return {"allowed": False, "reason_code": "DENY_RECURSIVE_SELF_GATE", "pitstop_required": False, "fencing_ok": True, "advisory": "UNWRAP_OUTER_GATE", "cost_usd": "0.0000 USD"}
    if gate_name not in ALL_GATE_NAMES:
        if gate_name in ALL_KNOWN_INNER_TOOLS and inner_tool == gate_name:
            adv = "ROUTE_VIA_ALPLAB_OKU_KAPI" if gate_name in TWO_GATE_READ_TOOLS else "ROUTE_VIA_ALPLAB_YAZ_KAPI"
            return {"allowed": False, "reason_code": "DENY_DIRECT_TOOL_BYPASS", "pitstop_required": False, "fencing_ok": True, "advisory": adv, "cost_usd": "0.0000 USD"}
        return {"allowed": False, "reason_code": "DENY_UNKNOWN_GATE", "pitstop_required": False, "fencing_ok": True, "advisory": "", "cost_usd": "0.0000 USD"}
    if gate_name in READ_GATE_ALIASES:
        if inner_tool not in TWO_GATE_READ_TOOLS:
            if inner_tool in TWO_GATE_WRITE_TOOLS:
                return {"allowed": False, "reason_code": "DENY_WRITE_ON_READ_GATE", "pitstop_required": False, "fencing_ok": True, "advisory": "USE_ALPLAB_YAZ_KAPI", "cost_usd": "0.0000 USD"}
            return {"allowed": False, "reason_code": "DENY_UNKNOWN_TOOL_ON_READ_GATE", "pitstop_required": False, "fencing_ok": True, "advisory": "CHECK_KATALOG_READ_TOOLS", "cost_usd": "0.0000 USD"}
        target_path = params.get("target_path") if "target_path" in params else params.get("yol")
        if inner_tool == "dosya_oku" and isinstance(target_path, str) and target_path.strip():
            if _is_remote_forbidden_dosya_path(target_path):
                return {"allowed": False, "reason_code": "DENY_FORBIDDEN_REMOTE_PATH_ON_DOSYA_OKU", "pitstop_required": False, "fencing_ok": True, "advisory": "USE_HUB_WORKSPACE_READ_OR_LOCAL_AUDIT", "cost_usd": "0.0000 USD"}
            if _is_hub_workspace_path(target_path):
                return {"allowed": False, "reason_code": "DENY_WORKSPACE_PATH_ON_DOSYA_OKU", "pitstop_required": False, "fencing_ok": True, "advisory": "USE_HUB_WORKSPACE_READ", "cost_usd": "0.0000 USD"}
        allow_code = "ALLOW_READ_GATE"
        adv = "WARN_USE_HUB_WORKSPACE_READ_FOR_WORKSPACE_FILES" if inner_tool == "dosya_oku" else ""
    else:
        if inner_tool not in TWO_GATE_WRITE_TOOLS:
            return {"allowed": False, "reason_code": "DENY_READ_OR_UNKNOWN_ON_WRITE_GATE", "pitstop_required": False, "fencing_ok": True, "advisory": "USE_ALPLAB_OKU_KAPI", "cost_usd": "0.0000 USD"}
        wakeup_target = params.get("wakeup_target") or params.get("uyandir_hedef")
        if wakeup_target is not None:
            wt_norm = str(wakeup_target).strip().lower()
            if wt_norm and wt_norm not in VALID_WAKEUP_TARGETS:
                return {"allowed": False, "reason_code": "DENY_INVALID_WAKEUP_TARGET", "pitstop_required": False, "fencing_ok": True, "advisory": "USE_AGY_CLAUDE_CODEX_OR_WEB_GEMINI", "cost_usd": "0.0000 USD"}
        allow_code = "ALLOW_WRITE_GATE"
        adv = ""
    pitstop_hard = rss >= hard_mb
    pitstop_soft = rss >= soft_mb
    if pitstop_hard:
        return {"allowed": False, "reason_code": "DENY_PITSTOP_HARD_RSS", "pitstop_required": True, "fencing_ok": True, "advisory": "BUFFER_AND_RECYCLE_CDP", "cost_usd": "0.0000 USD"}
    if pitstop_soft and not raw_in_flight:
        return {"allowed": False, "reason_code": "DEFER_PITSTOP_SOFT_BOUNDARY", "pitstop_required": True, "fencing_ok": True, "advisory": "RECYCLE_CDP_AT_TURN_BOUNDARY", "cost_usd": "0.0000 USD"}
    return {"allowed": True, "reason_code": allow_code, "pitstop_required": pitstop_soft, "fencing_ok": True, "advisory": adv, "cost_usd": "0.0000 USD"}


def evaluate_sakaguchi_drift_guard(params: dict[str, Any]) -> dict[str, Any]:
    """IS-AHORTAZ-0112E5 / IS-K10-SAKAGUCHI-LEAN-01: Two-round Sakaguchi-Kuramoto frustrated phase-drift guard."""
    if _SAKAGUCHI_GUARD is None:
        return {
            "verdict": "invalidDomain",
            "score_bps": -26000,
            "allowed": False,
            "has_frustrated_drift": True,
            "reason_code": "DENY_SAKAGUCHI_GUARD_MODULE_UNAVAILABLE",
            "cost_usd": "0.0000 USD",
        }
    return _SAKAGUCHI_GUARD.evaluate_sakaguchi_drift_payload(params)


def evaluate_semantic_topic_drift_preflight(params: dict[str, Any]) -> dict[str, Any]:
    """V16-SYS-20261123-MAHO-RECON: 8-layer deterministic topic-drift pre-gate before hesap_tur_teslim_et."""
    if _TOPIC_GUARD is None:
        return {
            "allowed": False,
            "action": "BLOCK",
            "reason_code": "DENY_TOPIC_GUARD_MODULE_UNAVAILABLE",
            "advisory": "INSTALL_KONU_SAPMASI_PRE_SUBMIT_GUARD",
            "cost_usd": "0.0000 USD",
        }
    parsed_json: dict[str, Any] = {}
    raw_json = params.get("raw_json_payload")
    if isinstance(raw_json, str) and raw_json.strip():
        try:
            loaded = json.loads(raw_json, parse_constant=_reject_json_constant)
            if isinstance(loaded, dict):
                parsed_json = loaded
        except Exception:
            parsed_json = {}
    assigned_konu_id = str(
        params.get("assigned_konu_id")
        or params.get("expected_konu_id")
        or params.get("konu_id")
        or parsed_json.get("konu_id")
        or ""
    )
    if "delivery_ozet" in params:
        delivery_ozet = params.get("delivery_ozet")
    elif "ozet" in params:
        delivery_ozet = params.get("ozet")
    else:
        delivery_ozet = parsed_json.get("ozet")
    delivery_baslik = str(
        params.get("delivery_baslik")
        or params.get("baslik")
        or parsed_json.get("baslik")
        or ""
    )
    if "declared_hafiza_dali" in params:
        declared_dal = params.get("declared_hafiza_dali")
    elif "hafiza_dali" in params:
        declared_dal = params.get("hafiza_dali")
    elif "dal_kodu" in params:
        declared_dal = params.get("dal_kodu")
    elif "hafiza_dali" in parsed_json:
        declared_dal = parsed_json.get("hafiza_dali")
    else:
        declared_dal = parsed_json.get("dal_kodu")
    declared_is_id = (
        params.get("declared_is_id")
        or params.get("is_id")
        or parsed_json.get("is_id")
    )
    expected_paket_kodu = str(
        params.get("expected_paket_kodu")
        or params.get("gorev_paket_kodu")
        or params.get("paket_kodu")
        or parsed_json.get("paket_kodu")
        or ""
    )
    task_prompt = params.get("task_prompt") if "task_prompt" in params else params.get("istem_metni")
    mode = str(params.get("mode") or params.get("semantic_topic_guard_mode") or "STRICT")
    allow_open_board = _require_strict_bool(params, "allow_open_board_override", False)
    rep = _TOPIC_GUARD.evaluate_pre_submit_topic_guard(
        assigned_konu_id=assigned_konu_id,
        delivery_ozet=delivery_ozet,
        delivery_baslik=delivery_baslik,
        declared_hafiza_dali=None if declared_dal is None else str(declared_dal),
        declared_is_id=None if declared_is_id is None else str(declared_is_id),
        expected_paket_kodu=expected_paket_kodu,
        task_prompt=None if task_prompt is None else str(task_prompt),
        mode=mode,
        allow_open_board_override=allow_open_board,
    )
    return rep.to_dict()


def preflight_live_mcp_call(params: dict[str, Any]) -> dict[str, Any]:
    """MCP-BUG-53..91: Static payload preflight ALWAYS runs BEFORE Pit-Stop RSS gating."""
    norm_tool = str(params.get("inner_tool", "")).strip()
    wt = params.get("wakeup_target") if "wakeup_target" in params else params.get("uyandir_hedef")
    tp = params.get("target_path") if "target_path" in params else params.get("yol")
    static_err = _validate_static_payload_preflight_v214(
        norm_tool,
        raw_json_payload=params.get("raw_json_payload"),
        sql_query=params.get("sql_query"),
        expected_konu_id=params.get("expected_konu_id"),
        delivery_ozet=params.get("delivery_ozet"),
        recent_summary_hashes=params.get("recent_summary_hashes"),
        wakeup_prompt=params.get("wakeup_prompt") if "wakeup_prompt" in params else params.get("istem_metni"),
        gorev_paket_kodu=params.get("gorev_paket_kodu") if "gorev_paket_kodu" in params else params.get("paket_kodu"),
        gorev_cikti=params.get("gorev_cikti") if "gorev_cikti" in params else params.get("cikti"),
        wakeup_target=wt,
        target_path=tp,
    )
    if static_err is not None:
        return {
            "allowed": False, "reason_code": static_err["reason_code"],
            "pitstop_required": False, "fencing_ok": False,
            "advisory": static_err["advisory"], "cost_usd": "0.0000 USD",
        }
    lean_src_pf_inv10_v8 = params.get("lean_source_inv10_v8")
    if isinstance(lean_src_pf_inv10_v8, str) and lean_src_pf_inv10_v8.strip() and _INV10_V8 is not None:
        inv10_v8_scan = _INV10_V8.scan_lean_source_kernel_escapes_v8(lean_src_pf_inv10_v8)
        inv10_v8_findings = list(inv10_v8_scan.get("findings", []))
        if inv10_v8_findings:
            first_c_v8 = inv10_v8_findings[0].get("code", "INV10_V8_KERNEL_ESCAPE")
            return {
                "allowed": False,
                "reason_code": f"DENY_INV10_V8_{first_c_v8}",
                "pitstop_required": False,
                "fencing_ok": False,
                "advisory": "FIX_INV10_V8_LEAN_KERNEL_ESCAPES",
                "inv10_v8_findings": inv10_v8_findings,
                "cost_usd": "0.0000 USD",
            }
    lean_src_pf = params.get("lean_source_v121", params.get("lean_source_v120"))
    if isinstance(lean_src_pf, str) and lean_src_pf.strip() and _V121_GATE is not None:
        v121_findings = _V121_GATE.preflight_scan_v121_vectors(lean_src_pf)
        if v121_findings:
            first_c = v121_findings[0].get("code", "PREFLIGHT_V121_REJECT")
            return {
                "allowed": False,
                "reason_code": f"DENY_V121_{first_c}",
                "pitstop_required": False,
                "fencing_ok": False,
                "advisory": "FIX_V121_LEAN_PREFLIGHT_DEFECTS",
                "v121_findings": v121_findings,
                "v120_findings": v121_findings,
                "cost_usd": "0.0000 USD",
            }
    lean_src_pf_v127 = params.get("lean_source_v127")
    if isinstance(lean_src_pf_v127, str) and lean_src_pf_v127.strip() and _V127_GATE is not None:
        v127_findings = _V127_GATE.preflight_scan_v127_vectors(lean_src_pf_v127)
        if v127_findings:
            first_c127 = v127_findings[0].get("code", "PREFLIGHT_V127_REJECT")
            return {
                "allowed": False,
                "reason_code": f"DENY_V127_{first_c127}",
                "pitstop_required": False,
                "fencing_ok": False,
                "advisory": "FIX_V127_LEAN_PREFLIGHT_DEFECTS",
                "v127_findings": v127_findings,
                "cost_usd": "0.0000 USD",
            }
    sem_mode_raw = params.get("semantic_topic_guard_mode")
    if norm_tool == "hesap_tur_teslim_et" and sem_mode_raw is not None:
        sem_mode = str(sem_mode_raw).strip().upper()
        if sem_mode in ("STRICT", "SHADOW"):
            sem_res = evaluate_semantic_topic_drift_preflight({**params, "mode": sem_mode})
            if not sem_res.get("allowed", False):
                return {
                    "allowed": False,
                    "reason_code": "DENY_TOPIC_DRIFT_KONU_SAPMASI",
                    "semantic_reason_code": sem_res.get("reason_code", ""),
                    "pitstop_required": False,
                    "fencing_ok": False,
                    "advisory": sem_res.get("advisory", ""),
                    "semantic_report": sem_res,
                    "cost_usd": "0.0000 USD",
                }
            pit_res = evaluate_pitstop_handoff(params)
            pit_res["semantic_topic_guard"] = sem_res
            return pit_res
    return evaluate_pitstop_handoff(params)


def replay_live_audit_distribution(
    aggregate_rows: Sequence[dict[str, Any]],
    owner_account: str = "alchengtang7@gmail.com",
) -> dict[str, Any]:
    if _GUARD_V210 is not None:
        return _GUARD_V210.replay_live_audit_distribution(aggregate_rows, owner_account=owner_account)
    total_calls = allowed_calls = live_error_total = null_hesap_total = 0
    blocked_by_reason: dict[str, int] = {}
    advisories: dict[str, int] = {}
    for row in aggregate_rows:
        gate = str(row.get("dis_kapi", "")).strip()
        tool = str(row.get("ic_arac", "")).strip()
        cnt = int(row.get("cnt", 0))
        if cnt <= 0:
            continue
        total_calls += cnt
        live_error_total += max(0, int(row.get("hata_cnt", 0)))
        null_hesap_total += max(0, int(row.get("null_hesap_cnt", 0)))
        dec = evaluate_pitstop_handoff({
            "gate_name": gate, "inner_tool": tool, "current_token": 100, "candidate_token": 100,
            "owner_account": owner_account, "caller_account": owner_account, "cdp_rss_mb": 720,
            "target_path": row.get("target_path"), "wakeup_target": row.get("wakeup_target"),
        })
        if dec["allowed"]:
            allowed_calls += cnt
            if dec["advisory"]:
                advisories[dec["advisory"]] = advisories.get(dec["advisory"], 0) + cnt
        else:
            rc = dec["reason_code"]
            blocked_by_reason[rc] = blocked_by_reason.get(rc, 0) + cnt
    summary_body: dict[str, Any] = {
        "guard_version": GUARD_PARITY_VERSION, "buckets_replayed": len(aggregate_rows),
        "total_calls_replayed": total_calls, "allowed_calls": allowed_calls,
        "blocked_calls": total_calls - allowed_calls,
        "blocked_by_reason": dict(sorted(blocked_by_reason.items())),
        "advisories": dict(sorted(advisories.items())),
        "live_error_total": live_error_total,
        "live_error_pct": round(100.0 * live_error_total / total_calls, 2) if total_calls else 0.0,
        "null_hesap_total": null_hesap_total,
        "null_hesap_pct": round(100.0 * null_hesap_total / total_calls, 2) if total_calls else 0.0,
        "cost_usd": "0.0000 USD",
    }
    canon = json.dumps(summary_body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    summary_body["replay_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return summary_body


# ---------------------------------------------------------------------------
# Bundle Verification, Batch Audit, CI/SARIF & RFC 6962 Merkle Attestation
# ---------------------------------------------------------------------------
def verify_bundle(payload: dict[str, Any]) -> dict[str, Any]:
    t0 = time.perf_counter()
    strict_preflight = _require_strict_bool(payload, "strict_lean436_preflight", True)
    check_zero_imp = _require_strict_bool(payload, "check_zero_import_tactics", False)
    allow_sorry = _require_strict_bool(payload, "allow_sorry_stub", False)
    short_circuit = _require_strict_bool(payload, "short_circuit_g3", True)
    strict_tel = _require_strict_bool(payload, "strict_telemetry", True)
    min_cf = _require_strict_int(payload, "min_cross_families", 1)
    g1 = verify_g1_python_ast(str(payload.get("python_source", "")))
    lean_src = str(payload.get("lean_source") or payload.get("lean_statement") or "")
    nl_src = str(payload.get("informal_statement") or "")
    g2 = verify_g2_lean_hygiene(
        lean_src,
        printed_axioms=payload.get("printed_axioms"),
        compiler_warnings=payload.get("compiler_warnings"),
        strict_lean436_preflight=strict_preflight,
        check_zero_import_tactics=check_zero_imp,
    )
    g25 = verify_g25_unified(nl_src, lean_src)
    g26 = verify_g26_ast_junk(lean_src, nl_src, allow_sorry_stub=allow_sorry)
    static_blocked = (not g1["passed"]) or (not g2["passed"]) or (not g25["passed"]) or (not g26["passed"])
    if static_blocked and short_circuit:
        g3 = {"verdict": "SKIPPED_STATIC_REJECT", "passed": False, "score_bps": -25000, "defects": []}
        llm_calls = 0
        verdict = "REJECT_STATIC"
        score_bps = -25000
        blocker = "G1" if not g1["passed"] else ("G2" if not g2["passed"] else ("G2.5++" if not g25["passed"] else G26_VERSION))
    else:
        votes = payload.get("judge_votes", [])
        if votes:
            g3 = check_g3_quorum(
                str(payload.get("producer_family", "gemini")), votes,
                prev_dom_hash=str(payload.get("prev_dom_hash", "")),
                curr_dom_hash=str(payload.get("curr_dom_hash", "")),
                strict_telemetry=strict_tel, min_cross_families=min_cf,
                consensus_rule=str(payload.get("consensus_rule", "unanimity")),
            )
            llm_calls = len(votes)
            verdict = "ACCEPT_FAITHFUL" if (not static_blocked and g3["passed"]) else f"REJECT_{g3['verdict']}"
            score_bps = g3["score_bps"] if not static_blocked else -25000
            blocker = "NONE" if verdict == "ACCEPT_FAITHFUL" else "G3_QUORUM"
        else:
            g3 = {"verdict": "NEEDS_G3_QUORUM", "passed": False, "score_bps": 0, "defects": []}
            llm_calls = 0
            verdict = "PASS_STATIC_ESCALATE_G3" if not static_blocked else "REJECT_STATIC"
            score_bps = 0 if not static_blocked else -25000
            blocker = "NONE_STATIC" if not static_blocked else "STATIC"
    elapsed_us = round((time.perf_counter() - t0) * 1e6, 2)
    return {
        "case_id": str(payload.get("case_id") or payload.get("example_id") or "unnamed"),
        "server_version": SERVER_VERSION, "verdict": verdict, "blocker": blocker,
        "score_bps": score_bps, "v29_combined_score": compute_v29_combined_score(int(g2["suite_v55_score"]), not static_blocked),
        "llm_calls_used": llm_calls, "est_cost_usd": "0.0000 USD", "latency_us": elapsed_us,
        "g1": g1, "g2": g2, "g25": g25, "g26": g26, "g3": g3,
    }


def audit_batch(items: list[dict[str, Any]], include_g26: bool = True) -> dict[str, Any]:
    tp = fp = tn = fn = zs_tp = zs_tot = scoped_cnt = 0
    latencies: list[float] = []
    details: list[dict[str, Any]] = []
    for row in items:
        t0 = time.perf_counter()
        lean = str(row.get("lean_statement") or row.get("lean_source") or row.get("lean") or "")
        nl = str(row.get("informal_statement") or row.get("nl") or "")
        g2 = verify_g2_lean_hygiene(lean, printed_axioms=row.get("printed_axioms"))
        g25 = verify_g25_unified(nl, lean)
        g26 = verify_g26_ast_junk(lean, nl, allow_sorry_stub=False) if include_g26 else {"passed": True, "defects": []}
        latencies.append(round((time.perf_counter() - t0) * 1e6, 2))
        caught = (not g2["passed"]) or (not g25["passed"]) or (not g26["passed"])
        if g2["scoped_warnings"]:
            scoped_cnt += 1
        lbl = str(row.get("label") or "").upper()
        is_zs = row.get("lean_provable_despite_unfaithful") is True
        if is_zs:
            zs_tot += 1
        if lbl == "UNFAITHFUL":
            if caught:
                tp += 1
                if is_zs:
                    zs_tp += 1
            else:
                fn += 1
        elif lbl == "FAITHFUL":
            if caught:
                fp += 1
            else:
                tn += 1
        details.append({
            "id": str(row.get("example_id") or row.get("case_id") or row.get("id") or "row"),
            "label": lbl, "caught": caught, "zero_sorry_trap": is_zs,
            "defects": sorted(set(g2["defects"] + g25["defects"] + g26["defects"])),
            "scoped_warnings": [w["scope"] for w in g2["scoped_warnings"]],
        })
    latencies.sort()
    u_tot, f_tot = tp + fn, fp + tn
    canon = json.dumps(details, sort_keys=True, ensure_ascii=False)
    assert chr(36) not in canon
    return {
        "total": len(items), "include_g26": include_g26, "g26_version": G26_VERSION if include_g26 else "DISABLED",
        "tp": tp, "fp": fp, "tn": tn, "fn": fn,
        "recall_pct": round(100.0 * tp / u_tot, 2) if u_tot else 0.0,
        "recall_wilson_95": list(wilson_ci_pct(tp, u_tot)) if u_tot else [0.0, 100.0],
        "fpr_pct": round(100.0 * fp / f_tot, 2) if f_tot else 0.0,
        "fpr_wilson_95": list(wilson_ci_pct(fp, f_tot)) if f_tot else [0.0, 100.0],
        "precision_pct": round(100.0 * tp / (tp + fp), 2) if (tp + fp) else 0.0,
        "zero_sorry_traps_caught": f"{zs_tp}/{zs_tot}",
        "scoped_notation_warnings": scoped_cnt,
        "p50_us": latencies[len(latencies) // 2] if latencies else 0.0,
        "p99_us": latencies[int(len(latencies) * 0.99)] if latencies else 0.0,
        "chr36_count": 0, "cost_usd": "0.0000 USD",
        "proof_sha256": hashlib.sha256(canon.encode("utf-8")).hexdigest(), "details": details,
    }


def _extract_defects(r: dict[str, Any]) -> list[str]:
    if "defects" in r and isinstance(r["defects"], list):
        return [str(d) for d in r["defects"]]
    out: list[str] = []
    for gk in ("g1", "g2", "g25", "g26", "g3"):
        if isinstance(r.get(gk), dict):
            out.extend(str(d) for d in r[gk].get("defects", []))
    return sorted(set(out))


def emit_ci_annotations(results: list[dict[str, Any]], file_path: str = "LeanSpec.lean") -> dict[str, Any]:
    gha_lines: list[str] = []
    xml_cases: list[str] = []
    failures = 0
    for r in results:
        cid = str(r.get("case_id") or r.get("id") or "case")
        defects = _extract_defects(r)
        verdict = str(r.get("verdict") or ("REJECT_STATIC" if r.get("caught") else "PASS"))
        if verdict.startswith("REJECT") or bool(defects):
            failures += 1
            msg = ", ".join(sorted(set(defects))) or verdict
            gha_lines.append(f"::error file={file_path},title=ProofGate {cid}::{msg}")
            xml_cases.append(
                f'  <testcase classname="proofgate" name="{xml_escape(cid)}">'
                f'<failure message="{xml_escape(msg)}">{xml_escape(verdict)}</failure></testcase>'
            )
        else:
            xml_cases.append(f'  <testcase classname="proofgate" name="{xml_escape(cid)}" />')
    junit_xml = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        f'<testsuite name="alplab-proofgate" tests="{len(results)}" failures="{failures}">\n'
        + "\n".join(xml_cases) + "\n</testsuite>\n"
    )
    assert chr(36) not in junit_xml
    return {"total": len(results), "failures": failures, "github_actions_annotations": gha_lines, "junit_xml": junit_xml, "chr36_count": 0}


def emit_sarif_report(results: list[dict[str, Any]], file_path: str = "LeanSpec.lean") -> dict[str, Any]:
    rules_map: dict[str, dict[str, Any]] = {}
    sarif_results: list[dict[str, Any]] = []
    for r in results:
        cid = str(r.get("case_id") or r.get("id") or "case")
        for d in _extract_defects(r):
            rule_id = d.split(":", 1)[0]
            if rule_id not in rules_map:
                rules_map[rule_id] = {
                    "id": rule_id,
                    "shortDescription": {"text": f"ProofGate static/quorum rule {rule_id}"},
                    "defaultConfiguration": {"level": "error"},
                }
            sarif_results.append({
                "ruleId": rule_id, "level": "error", "message": {"text": f"[{cid}] {d}"},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": file_path}, "region": {"startLine": 1}}}],
            })
    sarif_doc = {
        "version": "2.1.0",
        "runs": [{"tool": {"driver": {"name": SERVER_NAME, "version": SERVER_VERSION, "rules": [rules_map[k] for k in sorted(rules_map)]}}, "results": sarif_results}],
    }
    rendered = json.dumps(sarif_doc, sort_keys=True, ensure_ascii=False)
    assert chr(36) not in rendered
    return {
        "sarif_version": "2.1.0", "total_findings": len(sarif_results), "unique_rules": len(rules_map),
        "sarif": sarif_doc, "sha256": hashlib.sha256(rendered.encode("utf-8")).hexdigest(), "chr36_count": 0,
    }


def build_audit_receipt(label: str, payload: dict[str, Any]) -> dict[str, Any]:
    canon = json.dumps(payload, sort_keys=True, ensure_ascii=False, allow_nan=False)
    if chr(36) in canon:
        raise ValueError("KURAL-3 violation: dollar symbol found in audit receipt payload")
    return {
        "receipt_label": label, "server": f"{SERVER_NAME}@{SERVER_VERSION}",
        "protocol_version": MCP_PROTOCOL_VERSION, "chr36_count": 0, "cost_usd": "0.0000 USD",
        "sha256": hashlib.sha256(canon.encode("utf-8")).hexdigest(),
    }


def _rfc6962_leaf_hash(data: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + data).digest()


def _rfc6962_node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def _largest_power_of_two_less_than(n: int) -> int:
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def _rfc6962_mth(leaf_hashes: Sequence[bytes]) -> bytes:
    n = len(leaf_hashes)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        return leaf_hashes[0]
    k = _largest_power_of_two_less_than(n)
    return _rfc6962_node_hash(_rfc6962_mth(leaf_hashes[:k]), _rfc6962_mth(leaf_hashes[k:]))


def _rfc6962_audit_path(m: int, leaf_hashes: Sequence[bytes]) -> list[bytes]:
    n = len(leaf_hashes)
    if n <= 1:
        return []
    k = _largest_power_of_two_less_than(n)
    if m < k:
        return _rfc6962_audit_path(m, leaf_hashes[:k]) + [_rfc6962_mth(leaf_hashes[k:])]
    return _rfc6962_audit_path(m - k, leaf_hashes[k:]) + [_rfc6962_mth(leaf_hashes[:k])]


def build_merkle_receipt(label: str, items: Sequence[dict[str, Any]]) -> dict[str, Any]:
    if chr(36) in label:
        raise ValueError("KURAL-3 violation: dollar symbol found in merkle receipt label")
    leaf_hashes: list[bytes] = []
    item_ids: list[str] = []
    for idx, it in enumerate(items):
        canon = json.dumps(it, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
        if chr(36) in canon:
            raise ValueError(f"KURAL-3 violation: dollar symbol found in merkle item {idx}")
        leaf_hashes.append(_rfc6962_leaf_hash(canon.encode("utf-8")))
        item_ids.append(str(it.get("case_id") or it.get("example_id") or it.get("id") or f"leaf-{idx}"))
    root_hex = _rfc6962_mth(leaf_hashes).hex()
    proofs = [
        {"leaf_index": idx, "item_id": item_ids[idx], "leaf_hash": lh.hex(), "audit_path": [p.hex() for p in _rfc6962_audit_path(idx, leaf_hashes)]}
        for idx, lh in enumerate(leaf_hashes)
    ]
    return {
        "spec": "RFC-6962-Section-2.1", "receipt_label": label, "server": f"{SERVER_NAME}@{SERVER_VERSION}",
        "tree_size": len(leaf_hashes), "merkle_root": root_hex, "proofs": proofs,
        "chr36_count": 0, "cost_usd": "0.0000 USD",
    }


def verify_merkle_inclusion(
    item: dict[str, Any], leaf_index: int, tree_size: int, audit_path: Sequence[str], expected_root: str,
) -> dict[str, Any]:
    canon = json.dumps(item, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    if chr(36) in canon:
        return {"verified": False, "error": "KURAL3_DOLLAR_IN_ITEM"}
    if not _is_strict_int(leaf_index) or not _is_strict_int(tree_size):
        return {"verified": False, "error": "INVALID_STRICT_INT_INDEX_OR_SIZE"}
    if tree_size <= 0 or leaf_index < 0 or leaf_index >= tree_size:
        return {"verified": False, "error": "INVALID_INDEX_OR_TREE_SIZE"}
    try:
        path_bytes = [bytes.fromhex(h) for h in audit_path]
    except ValueError:
        return {"verified": False, "error": "MALFORMED_HEX_AUDIT_PATH"}
    fn, sn = leaf_index, tree_size - 1
    r = _rfc6962_leaf_hash(canon.encode("utf-8"))
    for p in path_bytes:
        if sn == 0:
            return {"verified": False, "error": "EXCESS_AUDIT_PATH_NODES"}
        if (fn & 1) == 1 or fn == sn:
            r = _rfc6962_node_hash(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = _rfc6962_node_hash(r, p)
        fn >>= 1
        sn >>= 1
    if sn != 0:
        return {"verified": False, "error": "INCOMPLETE_AUDIT_PATH"}
    computed = r.hex()
    return {
        "verified": computed == expected_root.strip().lower(),
        "computed_root": computed, "expected_root": expected_root.strip().lower(),
        "leaf_index": leaf_index, "tree_size": tree_size, "cost_usd": "0.0000 USD",
    }


# ---------------------------------------------------------------------------
# MCP-BUG-60/66/68/76: Monotonic Capacity-Safe & Deep-Copy Isolated Write Fence
# ---------------------------------------------------------------------------
@dataclass
class WriteFenceIdempotencyGuard:
    current_epoch: int = 1
    last_seq: int = 0
    max_receipts: int = 4096
    max_blocked_events: int = 1024
    require_fence: bool = False
    receipts: Dict[str, Tuple[str, Dict[str, Any]]] = field(default_factory=dict)
    blocked_events: List[str] = field(default_factory=list)
    total_blocked_count: int = 0
    evicted_receipts_count: int = 0
    atomic_rollbacks_count: int = 0

    def _record_blocked(self, event: str) -> None:
        self.total_blocked_count += 1
        self.blocked_events.append(event)
        if len(self.blocked_events) > self.max_blocked_events:
            del self.blocked_events[:-self.max_blocked_events]

    @staticmethod
    def compute_digest(islem: str, params: Dict[str, Any]) -> str:
        clean_p = {k: v for k, v in params.items() if k not in ("fence_epoch", "fence_seq", "idempotency_key", "account_id", "hesap_id")}
        canon = json.dumps({"islem": islem, "params": clean_p}, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
        if chr(36) in canon:
            raise ValueError("KURAL-3 violation: dollar symbol found in fenced write payload")
        return hashlib.sha256(canon.encode("utf-8")).hexdigest()

    def execute(self, islem: str, params: Dict[str, Any], executor: Callable[[str, Dict[str, Any]], Dict[str, Any]]) -> Dict[str, Any]:
        epoch = params.get("fence_epoch")
        seq = params.get("fence_seq")
        ikey = params.get("idempotency_key")
        if ikey is not None and not isinstance(ikey, str):
            self._record_blocked(f"INVALID_IDEMPOTENCY_KEY_TYPE:{type(ikey).__name__}")
            raise ValueError(f"INVALID_IDEMPOTENCY_KEY_TYPE:{type(ikey).__name__}")
        digest = self.compute_digest(islem, params)
        ikey_s = ikey.strip() if isinstance(ikey, str) else ""
        if ikey_s:
            prev = self.receipts.get(ikey_s)
            if prev is not None:
                if prev[0] != digest:
                    self._record_blocked(f"IDEMPOTENCY_PAYLOAD_CONFLICT:{ikey_s}")
                    raise ValueError(f"IDEMPOTENCY_PAYLOAD_CONFLICT:{ikey_s}")
                return {**copy.deepcopy(prev[1]), "idempotency_status": "REPLAYED_COMMITTED", "idempotency_key": ikey_s}
        if self.require_fence and epoch is None:
            self._record_blocked("MISSING_REQUIRED_FENCE_EPOCH")
            raise ValueError("MISSING_REQUIRED_FENCE_EPOCH")
        if seq is not None and epoch is None:
            self._record_blocked("FENCE_SEQ_WITHOUT_EPOCH")
            raise ValueError("FENCE_SEQ_WITHOUT_EPOCH")
        next_epoch, next_seq = self.current_epoch, self.last_seq
        if epoch is not None:
            if not _is_strict_int(epoch) or epoch <= 0:
                self._record_blocked(f"INVALID_FENCE_EPOCH:{epoch!r}")
                raise ValueError(f"INVALID_FENCE_EPOCH:{epoch!r}")
            if epoch < self.current_epoch:
                self._record_blocked(f"STALE_EPOCH:{epoch}<{self.current_epoch}")
                raise ValueError(f"STALE_EPOCH:{epoch}<{self.current_epoch}")
            if epoch > self.current_epoch:
                next_epoch, next_seq = epoch, 0
            if seq is not None:
                if not _is_strict_int(seq) or seq <= 0:
                    self._record_blocked(f"INVALID_FENCE_SEQ:{seq!r}")
                    raise ValueError(f"INVALID_FENCE_SEQ:{seq!r}")
                if seq <= next_seq:
                    self._record_blocked(f"NON_MONOTONIC_SEQ:{seq}<={next_seq}")
                    raise ValueError(f"NON_MONOTONIC_SEQ:{seq}<={next_seq}")
                next_seq = seq
        clean_params = {k: v for k, v in params.items() if k not in ("fence_epoch", "fence_seq", "idempotency_key", "account_id", "hesap_id")}
        try:
            result = executor(islem, clean_params)
        except Exception:
            self.atomic_rollbacks_count += 1
            raise
        self.current_epoch, self.last_seq = next_epoch, next_seq
        if ikey_s:
            stored_res = copy.deepcopy(result)
            self.receipts[ikey_s] = (digest, stored_res)
            while len(self.receipts) > self.max_receipts:
                del self.receipts[next(iter(self.receipts))]
                self.evicted_receipts_count += 1
            return {**copy.deepcopy(stored_res), "idempotency_status": "COMMITTED_NEW", "idempotency_key": ikey_s}
        return result

    def export_snapshot(self) -> Dict[str, Any]:
        body = {
            "current_epoch": self.current_epoch, "last_seq": self.last_seq,
            "max_receipts": self.max_receipts, "require_fence": self.require_fence,
            "evicted_receipts_count": self.evicted_receipts_count,
            "total_blocked_count": self.total_blocked_count,
            "atomic_rollbacks_count": self.atomic_rollbacks_count,
            "receipts": {k: [v[0], copy.deepcopy(v[1])] for k, v in self.receipts.items()},
        }
        canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
        if chr(36) in canon:
            raise ValueError("KURAL-3 violation in write-fence snapshot")
        return {
            "snapshot_version": f"v{SERVER_VERSION}",
            "snapshot_sha256": hashlib.sha256(canon.encode("utf-8")).hexdigest(),
            "body": body, "cost_usd": "0.0000 USD",
        }

    def load_snapshot(self, snapshot: Dict[str, Any]) -> None:
        body = snapshot.get("body")
        expected = str(snapshot.get("snapshot_sha256", "")).strip().lower()
        if not isinstance(body, dict) or not expected:
            raise ValueError("INVALID_SNAPSHOT_STRUCTURE")
        canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
        if chr(36) in canon:
            raise ValueError("KURAL3_DOLLAR_IN_SNAPSHOT")
        if hashlib.sha256(canon.encode("utf-8")).hexdigest() != expected:
            raise ValueError("SNAPSHOT_SHA256_MISMATCH")
        ep, sq = body.get("current_epoch", 1), body.get("last_seq", 0)
        if not _is_strict_int(ep) or ep <= 0 or not _is_strict_int(sq) or sq < 0:
            raise ValueError("INVALID_SNAPSHOT_WATERMARK")
        if (ep, sq) < (self.current_epoch, self.last_seq):
            raise ValueError(f"SNAPSHOT_WATERMARK_REGRESSION:({ep},{sq})<({self.current_epoch},{self.last_seq})")
        snap_req = body.get("require_fence", False)
        if not _is_strict_bool(snap_req):
            raise ValueError("INVALID_SNAPSHOT_REQUIRE_FENCE")
        if self.require_fence and not snap_req:
            raise ValueError("SNAPSHOT_FENCE_POLICY_DOWNGRADE")
        snap_max_rec = body.get("max_receipts", self.max_receipts)
        if not _is_strict_int(snap_max_rec) or snap_max_rec <= 0:
            raise ValueError("INVALID_SNAPSHOT_MAX_RECEIPTS")
        # agy 2026-11-23: MCP-BUG-12 & MCP-BUG-66 — bos/taze kurtarma muhafizi snapshot max_receipts degerini miras alabilir; aktif muhafizda kucultme engellenir
        is_fresh_guard = (
            not self.receipts
            and self.current_epoch == 1
            and self.last_seq == 0
            and self.evicted_receipts_count == 0
            and self.total_blocked_count == 0
            and self.atomic_rollbacks_count == 0
        )
        if not is_fresh_guard and snap_max_rec < self.max_receipts:
            raise ValueError(f"SNAPSHOT_MAX_RECEIPTS_SHRINK:{snap_max_rec}<{self.max_receipts}")
        snap_evicted = body.get("evicted_receipts_count", 0)
        snap_blocked = body.get("total_blocked_count", 0)
        snap_rollbacks = body.get("atomic_rollbacks_count", 0)
        for cname, cval in (
            ("evicted_receipts_count", snap_evicted),
            ("total_blocked_count", snap_blocked),
            ("atomic_rollbacks_count", snap_rollbacks),
        ):
            if not _is_strict_int(cval) or cval < 0:
                raise ValueError(f"INVALID_SNAPSHOT_COUNTER:{cname}:{cval!r}")
        raw_rec = body.get("receipts", {})
        if not isinstance(raw_rec, dict):
            raise ValueError("INVALID_SNAPSHOT_RECEIPTS")
        parsed_rec: Dict[str, Tuple[str, Dict[str, Any]]] = {}
        for k, v in raw_rec.items():
            if not isinstance(v, (list, tuple)) or len(v) != 2 or not isinstance(v[0], str) or not isinstance(v[1], dict):
                raise ValueError(f"INVALID_SNAPSHOT_RECEIPT_ENTRY:{k}")
            ks = str(k)
            if ks in self.receipts and self.receipts[ks][0] != v[0]:
                raise ValueError(f"SNAPSHOT_IDEMPOTENCY_CONFLICT:{ks}")
            parsed_rec[ks] = (v[0], copy.deepcopy(v[1]))
        merged_rec: Dict[str, Tuple[str, Dict[str, Any]]] = copy.deepcopy(self.receipts)
        merged_rec.update(parsed_rec)
        if len(merged_rec) > snap_max_rec:
            raise ValueError(f"SNAPSHOT_RECEIPT_CAPACITY_OVERFLOW:{len(merged_rec)}>{snap_max_rec}")
        self.current_epoch, self.last_seq, self.max_receipts = ep, sq, snap_max_rec
        self.require_fence = self.require_fence or snap_req
        self.evicted_receipts_count = max(self.evicted_receipts_count, snap_evicted)
        self.total_blocked_count = max(self.total_blocked_count, snap_blocked)
        self.atomic_rollbacks_count = max(self.atomic_rollbacks_count, snap_rollbacks)
        self.receipts = merged_rec

    def status(self) -> Dict[str, Any]:
        return {
            "current_epoch": self.current_epoch, "last_seq": self.last_seq,
            "max_receipts": self.max_receipts, "require_fence": self.require_fence,
            "committed_receipts_count": len(self.receipts),
            "evicted_receipts_count": self.evicted_receipts_count,
            "blocked_events_count": self.total_blocked_count,
            "atomic_rollbacks_count": self.atomic_rollbacks_count,
            "cost_usd": "0.0000 USD",
        }


@dataclass
class AccountScopedWriteFenceRegistry:
    max_accounts: int = MAX_FENCE_ACCOUNTS
    default_require_fence: bool = False
    default_max_receipts: int = 4096
    guards: Dict[str, WriteFenceIdempotencyGuard] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if DEFAULT_ACCOUNT_SCOPE not in self.guards:
            self.guards[DEFAULT_ACCOUNT_SCOPE] = WriteFenceIdempotencyGuard(
                max_receipts=self.default_max_receipts,
                require_fence=self.default_require_fence,
            )

    @staticmethod
    def normalize_account(raw_account: Any) -> str:
        if raw_account is None:
            return DEFAULT_ACCOUNT_SCOPE
        if not isinstance(raw_account, str):
            raise ValueError(f"INVALID_ACCOUNT_ID_TYPE:{type(raw_account).__name__}")
        norm = raw_account.strip().lower()
        if not norm:
            return DEFAULT_ACCOUNT_SCOPE
        if chr(36) in norm:
            raise ValueError("KURAL3_DOLLAR_IN_ACCOUNT_ID")
        return norm

    def get_guard(self, raw_account: Any = None, create: bool = True) -> WriteFenceIdempotencyGuard:
        acct = self.normalize_account(raw_account)
        if acct in self.guards:
            return self.guards[acct]
        if not create:
            raise KeyError(f"UNKNOWN_ACCOUNT_FENCE_SCOPE:{acct}")
        if len(self.guards) >= self.max_accounts:
            raise ValueError(f"ACCOUNT_FENCE_REGISTRY_FULL:{len(self.guards)}/{self.max_accounts}")
        g = WriteFenceIdempotencyGuard(max_receipts=self.default_max_receipts, require_fence=self.default_require_fence)
        self.guards[acct] = g
        return g

    def execute(self, islem: str, params: Dict[str, Any], executor: Callable[[str, Dict[str, Any]], Dict[str, Any]]) -> Dict[str, Any]:
        raw_acct = params.get("account_id") if "account_id" in params else params.get("hesap_id")
        acct = self.normalize_account(raw_acct)
        res = self.get_guard(acct, create=True).execute(islem, params, executor)
        return {**res, "account_scope": acct} if acct != DEFAULT_ACCOUNT_SCOPE else res

    def status(self, raw_account: Any = None) -> Dict[str, Any]:
        acct = self.normalize_account(raw_account)
        base = self.guards[acct].status() if acct in self.guards else WriteFenceIdempotencyGuard(
            max_receipts=self.default_max_receipts, require_fence=self.default_require_fence,
        ).status()
        return {**base, "account_scope": acct, "active_account_scopes": len(self.guards), "max_accounts": self.max_accounts}

    def export_snapshot(self) -> Dict[str, Any]:
        body = {
            "max_accounts": self.max_accounts,
            "default_require_fence": self.default_require_fence,
            "accounts": {k: g.export_snapshot() for k, g in sorted(self.guards.items())},
        }
        canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
        if chr(36) in canon:
            raise ValueError("KURAL3_DOLLAR_IN_REGISTRY_SNAPSHOT")
        return {
            "snapshot_version": f"registry-v{SERVER_VERSION}",
            "snapshot_sha256": hashlib.sha256(canon.encode("utf-8")).hexdigest(),
            "body": body, "cost_usd": "0.0000 USD",
        }

    def load_snapshot(self, snapshot: Dict[str, Any]) -> None:
        body = snapshot.get("body")
        expected = str(snapshot.get("snapshot_sha256", "")).strip().lower()
        if not isinstance(body, dict) or not expected:
            raise ValueError("INVALID_REGISTRY_SNAPSHOT_STRUCTURE")
        canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
        if chr(36) in canon:
            raise ValueError("KURAL3_DOLLAR_IN_REGISTRY_SNAPSHOT")
        if hashlib.sha256(canon.encode("utf-8")).hexdigest() != expected:
            raise ValueError("REGISTRY_SNAPSHOT_SHA256_MISMATCH")
        snap_def_req = body.get("default_require_fence", False)
        if not _is_strict_bool(snap_def_req):
            raise ValueError("INVALID_REGISTRY_SNAPSHOT_REQUIRE_FENCE")
        if self.default_require_fence and not snap_def_req:
            raise ValueError("REGISTRY_SNAPSHOT_FENCE_POLICY_DOWNGRADE")
        accts = body.get("accounts")
        if not isinstance(accts, dict):
            raise ValueError("INVALID_REGISTRY_ACCOUNTS")
        seen_norm: set[str] = set()
        normalized_entries: List[Tuple[str, Any]] = []
        for k, sub_snap in accts.items():
            norm_k = self.normalize_account(k)
            if norm_k in seen_norm:
                raise ValueError(f"SNAPSHOT_DUPLICATE_NORMALIZED_ACCOUNT:{norm_k}")
            seen_norm.add(norm_k)
            normalized_entries.append((norm_k, sub_snap))
        union_count = len(set(self.guards.keys()) | seen_norm)
        if union_count > self.max_accounts:
            raise ValueError(f"REGISTRY_SNAPSHOT_UNION_EXCEEDS_MAX_ACCOUNTS:{union_count}>{self.max_accounts}")
        effective_def_req = self.default_require_fence or snap_def_req
        staged: Dict[str, WriteFenceIdempotencyGuard] = {}
        for norm_k, sub_snap in normalized_entries:
            if norm_k in self.guards:
                cur = self.guards[norm_k]
                clone = WriteFenceIdempotencyGuard(
                    current_epoch=cur.current_epoch, last_seq=cur.last_seq,
                    max_receipts=cur.max_receipts,
                    require_fence=cur.require_fence or effective_def_req,
                    receipts=copy.deepcopy(cur.receipts),
                    evicted_receipts_count=cur.evicted_receipts_count,
                    total_blocked_count=cur.total_blocked_count,
                    atomic_rollbacks_count=cur.atomic_rollbacks_count,
                )
            else:
                clone = WriteFenceIdempotencyGuard(
                    max_receipts=self.default_max_receipts,
                    require_fence=effective_def_req,
                )
            clone.load_snapshot(sub_snap)
            staged[norm_k] = clone
        self.default_require_fence = effective_def_req
        for norm_k, g in staged.items():
            self.guards[norm_k] = g


DEFAULT_WRITE_FENCE_REGISTRY = AccountScopedWriteFenceRegistry()
DEFAULT_WRITE_FENCE_GUARD = DEFAULT_WRITE_FENCE_REGISTRY.guards[DEFAULT_ACCOUNT_SCOPE]


def verify_v121_lean_gate(params: dict[str, Any]) -> dict[str, Any]:
    if _V121_GATE is None:
        return {"ok": False, "error": "V121_GATE_MODULE_UNAVAILABLE", "score_bps": -30000, "cost_usd": "0.0000 USD"}
    src = str(params.get("lean_source", params.get("source", "")))
    findings = _V121_GATE.preflight_scan_v121_vectors(src)
    purity = _V121_GATE.audit_gate_ast_purity_v121()
    purity_ok = sum(purity.values()) == 0
    chr36_cnt = src.count(chr(36))
    ok = (len(findings) == 0) and purity_ok and (chr36_cnt == 0)
    key_hex = str(params.get("hmac_key_hex", "")).strip()
    ax_sha = str(params.get("axioms_sha256", "")).strip()
    lver = str(params.get("lean_version", "4.36.0")).strip()
    ft = params.get("formal_theorems", 1)
    if ok and key_hex and ax_sha:
        try:
            sealed = _V121_GATE.audit_and_seal_lean_source_v121(
                lean_src=src,
                secret_key=bytes.fromhex(key_hex),
                lean_version=lver,
                axioms_sha256=ax_sha,
                formal_theorems=int(ft) if isinstance(ft, int) and not isinstance(ft, bool) else 1,
            )
            return {**sealed, "version": "12.1.0", "chr36_count": 0, "cost_usd": "0.0000 USD"}
        except Exception as exc:
            return {
                "ok": False,
                "version": "12.1.0",
                "error": str(exc).replace(chr(36), "USD"),
                "findings": findings,
                "score_bps": _V121_GATE.proofgate_v121_zerodunder_k3s4_gate_bps(0, 1, 0, 0, 0),
                "chr36_count": 0,
                "cost_usd": "0.0000 USD",
            }
    return {
        "ok": ok,
        "version": "12.1.0",
        "preflight_findings_count": len(findings),
        "findings": findings,
        "ast_purity": purity,
        "score_bps": _V121_GATE.proofgate_v121_zerodunder_k3s4_gate_bps(1 if ok else 0, 1, 100, 100, 100),
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }


def verify_v120_lean_gate(params: dict[str, Any]) -> dict[str, Any]:
    return verify_v121_lean_gate(params)


def emit_v121_sarif_report(params: dict[str, Any]) -> dict[str, Any]:
    if _V121_GATE is None:
        return {"ok": False, "error": "V121_GATE_MODULE_UNAVAILABLE", "cost_usd": "0.0000 USD"}
    src = str(params.get("lean_source", params.get("source", "")))
    uri = str(params.get("artifact_uri", params.get("file_path", "input.lean")))
    findings = _V121_GATE.preflight_scan_v121_vectors(src)
    results_for_sarif = [
        {
            "case_id": f.get("id", "V347"),
            "verdict": "REJECT_STATIC",
            "defects": [f"{f.get('id', 'V347')}:{f.get('code', 'V121_DEFECT')}:{f.get('snippet', '')}"],
        }
        for f in findings
    ]
    sarif_bundle = emit_sarif_report(results_for_sarif, file_path=uri)
    return {
        "ok": len(findings) == 0,
        "version": "12.1.0",
        "preflight_findings_count": len(findings),
        "score_bps": _V121_GATE.proofgate_v121_zerodunder_k3s4_gate_bps(1 if len(findings) == 0 else 0, 1, 100, 100, 100),
        **sarif_bundle,
        "cost_usd": "0.0000 USD",
    }


def emit_v120_sarif_report(params: dict[str, Any]) -> dict[str, Any]:
    return emit_v121_sarif_report(params)


def verify_v127_lean_gate(params: dict[str, Any]) -> dict[str, Any]:
    if _V127_GATE is None:
        return {"ok": False, "error": "V127_GATE_MODULE_UNAVAILABLE", "score_bps": -30000, "cost_usd": "0.0000 USD"}
    router = _load_v127_sarif_router()
    if router is not None:
        status, body = router.handle_v127_audit_payload(params)
        body["http_status"] = status
        return body
    src = str(params.get("source", ""))
    findings = _V127_GATE.preflight_scan_v127_vectors(src)
    actual_theorems = _V127_GATE.count_formal_theorems_v127(src)
    ok = (len(findings) == 0) and (src.count(chr(36)) == 0)
    return {
        "ok": ok,
        "version": _V127_GATE.VERSION,
        "findings": findings,
        "actual_theorems": actual_theorems,
        "score_bps": _V127_GATE.proofgate_v127_zerodunder_k3s4_gate_bps(1 if ok else 0, 1, 100, 100, 100),
        "cost_usd": "0.0000 USD",
    }


def emit_v127_sarif_report(params: dict[str, Any]) -> dict[str, Any]:
    if _V127_GATE is None:
        return {"ok": False, "error": "V127_GATE_MODULE_UNAVAILABLE", "cost_usd": "0.0000 USD"}
    router = _load_v127_sarif_router()
    if router is not None:
        status, body = router.handle_v127_audit_payload(params)
        if status != 200:
            return {**body, "http_status": status}
        out: dict[str, Any] = {
            "ok": body["ok"],
            "score_bps": body["score_bps"],
            "actual_theorems": body["actual_theorems"],
            "sarif": body["sarif"],
            "cost_usd": "0.0000 USD",
        }
        if "receipt" in body:
            out["receipt"] = body["receipt"]
            out["hmac_sha256"] = body["hmac_sha256"]
        return out
    src = str(params.get("source", ""))
    findings = _V127_GATE.preflight_scan_v127_vectors(src)
    return {
        "ok": len(findings) == 0,
        "sarif": {"version": "2.1.0", "runs": []},
        "cost_usd": "0.0000 USD",
    }


def verify_v130_lean_gate(params: dict[str, Any]) -> dict[str, Any]:
    if _V130_GATE is None:
        return {"ok": False, "error": "V130_GATE_MODULE_UNAVAILABLE", "score_bps": -30000, "cost_usd": "0.0000 USD"}
    router = _load_v130_sarif_router()
    if router is not None:
        status, body = router.handle_v130_audit_payload(params)
        body["http_status"] = status
        return body
    src = str(params.get("source", ""))
    findings = _V130_GATE.preflight_scan_v130_vectors(src)
    actual_theorems = _V130_GATE.count_formal_theorems_v130(src)
    ok = (len(findings) == 0) and (src.count(chr(36)) == 0)
    return {
        "ok": ok,
        "version": _V130_GATE.VERSION,
        "findings": findings,
        "actual_theorems": actual_theorems,
        "score_bps": _V130_GATE.proofgate_v130_gate_bps(1 if ok else 0, 1, 100, 100, 100),
        "cost_usd": "0.0000 USD",
    }


def emit_v130_sarif_report(params: dict[str, Any]) -> dict[str, Any]:
    if _V130_GATE is None:
        return {"ok": False, "error": "V130_GATE_MODULE_UNAVAILABLE", "cost_usd": "0.0000 USD"}
    router = _load_v130_sarif_router()
    if router is not None:
        status, body = router.handle_v130_audit_payload(params)
        if status != 200:
            return {**body, "http_status": status}
        out: dict[str, Any] = {
            "ok": body["ok"],
            "score_bps": body["score_bps"],
            "actual_theorems": body["actual_theorems"],
            "sarif": body["sarif"],
            "cost_usd": "0.0000 USD",
        }
        if "receipt" in body:
            out["receipt"] = body["receipt"]
            out["hmac_sha256"] = body["hmac_sha256"]
        return out
    src = str(params.get("source", ""))
    findings = _V130_GATE.preflight_scan_v130_vectors(src)
    return {
        "ok": len(findings) == 0,
        "sarif": _V130_GATE.build_sarif_v210(findings, str(params.get("artifact_uri", "input.lean"))),
        "cost_usd": "0.0000 USD",
    }


def audit_inv10_v8_receipts(params: dict[str, Any]) -> dict[str, Any]:
    if _INV10_V8 is None:
        return {
            "passed": False,
            "score": 0,
            "coverage_bps": 0,
            "error": "INV10_V8_MODULE_UNAVAILABLE",
            "chr36_count": 0,
            "cost_usd": "0.0000 USD",
        }
    exp_thms = params.get("expected_theorems", [])
    stdout_txt = params.get("stdout_text", "")
    lean_src = params.get("lean_source")
    allow_cls = params.get("allow_classical", True)
    nonce = params.get("sentinel_nonce")
    res = _INV10_V8.audit_print_axioms_receipts_v8(
        expected_theorems=exp_thms,
        stdout_text=stdout_txt,
        lean_source=lean_src,
        allow_classical=allow_cls,
        sentinel_nonce=nonce,
    )
    ok = bool(res.get("passed", False))
    cov_pct = int(res.get("coverage_bps", 0)) // 100
    gate_bps = _INV10_V8.proofgate_inv10_v8_hardened_gate_bps(1 if ok else 0, 1 if ok else 0, 1 if ok else 0, cov_pct, 100 if ok else 0)
    return {
        **res,
        "auditor_version": "8.0.0",
        "gate_bps": gate_bps,
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }


def scan_inv10_v8_kernel_escapes(params: dict[str, Any]) -> dict[str, Any]:
    if _INV10_V8 is None:
        return {
            "opaque_cnt": 0,
            "escape_cnt": 1,
            "findings": [{"decl": "<source>", "code": "INV10_V8_MODULE_UNAVAILABLE"}],
            "chr36_count": 0,
            "cost_usd": "0.0000 USD",
        }
    src = params.get("lean_source", params.get("source", ""))
    res = _INV10_V8.scan_lean_source_kernel_escapes_v8(src)
    ok = (int(res.get("opaque_cnt", 0)) == 0) and (int(res.get("escape_cnt", 0)) == 0)
    return {
        **res,
        "passed": ok,
        "auditor_version": "8.0.0",
        "gate_bps": _INV10_V8.proofgate_inv10_v8_hardened_gate_bps(1, 1, 1 if ok else 0, 100, 100),
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }


def audit_inv10_v8_decl_graph(params: dict[str, Any]) -> dict[str, Any]:
    if _INV10_V8 is None:
        return {"verdict": "rejectHostileType", "visits": 0, "passed": False, "cost_usd": "0.0000 USD"}
    raw_env = params.get("env", [])
    if type(raw_env) is not list:
        return {"verdict": "rejectHostileType", "visits": 0, "passed": False, "cost_usd": "0.0000 USD"}
    nodes = []
    for row in raw_env:
        if type(row) is not dict:
            return {"verdict": "rejectHostileType", "visits": 0, "passed": False, "cost_usd": "0.0000 USD"}
        raw_deps = row.get("deps", [])
        if type(raw_deps) not in (list, tuple):
            return {"verdict": "rejectHostileType", "visits": 0, "passed": False, "cost_usd": "0.0000 USD"}
        nodes.append(
            _INV10_V8.DeclNode(
                id=row.get("id"),
                kind=row.get("kind"),
                is_prelude=row.get("is_prelude"),
                deps=tuple(raw_deps),
            )
        )
    fuel = params.get("fuel", 64)
    if "target_ids" in params:
        verdict, visits = _INV10_V8.audit_targets_safe_v8(nodes, fuel, params.get("target_ids"))
    else:
        verdict, visits = _INV10_V8.audit_decl_safe_v8(nodes, fuel, params.get("target_id"))
    return {
        "verdict": verdict,
        "visits": visits,
        "passed": verdict == "clean",
        "auditor_version": "8.0.0",
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }


def emit_inv10_v8_sarif_report(params: dict[str, Any]) -> dict[str, Any]:
    if _INV10_V8 is None:
        return {"passed": False, "error": "INV10_V8_MODULE_UNAVAILABLE", "chr36_count": 0, "cost_usd": "0.0000 USD"}
    audit_res = params.get("audit_result")
    if audit_res is None:
        audit_res = _INV10_V8.audit_print_axioms_receipts_v8(
            expected_theorems=params.get("expected_theorems", []),
            stdout_text=params.get("stdout_text", ""),
            lean_source=params.get("lean_source"),
            allow_classical=params.get("allow_classical", True),
            sentinel_nonce=params.get("sentinel_nonce"),
        )
    uri = params.get("artifact_uri", params.get("file_path", "theorem.lean"))
    sarif_doc = _INV10_V8.export_inv10_v8_sarif_v210(audit_res, artifact_uri=uri)
    raw_json = json.dumps(sarif_doc, sort_keys=True, ensure_ascii=False)
    if chr(36) in raw_json:
        raw_json = raw_json.replace(chr(36), "USD")
        sarif_doc = json.loads(raw_json)
    results_cnt = len(sarif_doc.get("runs", [{}])[0].get("results", []))
    passed = bool(isinstance(audit_res, dict) and audit_res.get("passed", False) and results_cnt == 0)
    return {
        "passed": passed,
        "auditor_version": "8.0.0",
        "total_findings": results_cnt,
        "sarif": sarif_doc,
        "sarif_sha256": hashlib.sha256(raw_json.encode("utf-8")).hexdigest(),
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }


def audit_dlq_message_conservation_ast(source_code: str, filename: str = "<string>") -> dict[str, Any]:
    if _DLQ_AST_HOOK is None:
        return {
            "passed": False,
            "verdict": "BLOCK",
            "rule_ids": ["DLQ-SYNTAX-OR-CHR36"],
            "violations": [{"rule_id": "DLQ-SYNTAX-OR-CHR36", "line": 1, "col": 1, "message": "DLQ AST hook module unavailable (fail-closed).", "level": "error"}],
            "chr36_count": 0,
            "cost_usd": "0.0000 USD",
        }
    return _DLQ_AST_HOOK.audit_dlq_message_conservation_ast(source_code, filename=filename)


def preflight_audit_submission(params: dict[str, Any]) -> dict[str, Any]:
    if _DLQ_AST_HOOK is None:
        return {
            "allowed": False,
            "verdict": "BLOCK",
            "reason_code": "DENY_DLQ_AST_HOOK_UNAVAILABLE",
            "chr36_count": 0,
            "cost_usd": "0.0000 USD",
        }
    src_code = params.get("source_code", params.get("source", ""))
    fname = str(params.get("filename", "<string>"))
    inc_sarif = _require_strict_bool(params, "include_sarif", True)
    counts = params.get("conservation_counts")
    return _DLQ_AST_HOOK.preflight_audit_submission(
        src_code,
        filename=fname,
        include_sarif=inc_sarif,
        conservation_counts=counts if isinstance(counts, dict) else None,
    )


def _execute_proofgate_islem_inner(islem: str, params: dict[str, Any]) -> dict[str, Any]:
    if islem == "emit_ci_annotations":
        return emit_ci_annotations(list(params.get("results", [])), file_path=str(params.get("file_path", "LeanSpec.lean")))
    if islem == "emit_sarif_report":
        return emit_sarif_report(list(params.get("results", [])), file_path=str(params.get("file_path", "LeanSpec.lean")))
    if islem == "emit_v121_sarif_report":
        return emit_v121_sarif_report(params)
    if islem == "emit_v120_sarif_report":
        return emit_v121_sarif_report(params)
    if islem == "emit_v127_sarif_report":
        return emit_v127_sarif_report(params)
    if islem == "emit_v130_sarif_report":
        return emit_v130_sarif_report(params)
    if islem == "emit_inv10_v8_sarif_report":
        return emit_inv10_v8_sarif_report(params)
    if islem == "build_audit_receipt":
        return build_audit_receipt(str(params.get("label", "proofgate-audit")), dict(params.get("payload", {})))
    if islem == "build_merkle_receipt":
        return build_merkle_receipt(str(params.get("label", "proofgate-merkle")), list(params.get("items", [])))
    raise ValueError(f"Unknown proofgate_islem islem: {islem!r}")


MCP_TOOLS_SPEC: list[dict[str, Any]] = [
    {
        "name": "proofgate_oku",
        "description": (
            "ProofGate v2.14 Zero-Friction Read-Only Verification Gate "
            "(G1 AST, G2 Lean 4.36 Suite Auditor v5.5 + equation-compiler pattern/let detector, "
            "G2.5++ Structural/Cross-Modal, G2.6.15 Single-Source MIT Unified AST/DBM/Junk Guard, "
            "G3 Reality-Gate Quorum, Micro-Batch Planner, RFC 6962 Merkle Verifier, "
            "Guard v2.10.1 Pit-Stop CDP & Live-Calibrated 18-Rule PG17 Preflight, "
            "Live Audit Replay, Lexicographic Parity Score & Per-Account Fence Telemetry). "
            "Approve Always-Allow once."
        ),
        "annotations": {"readOnlyHint": True, "idempotentHint": True, "destructiveHint": False, "openWorldHint": False},
        "inputSchema": {
            "type": "object",
            "properties": {
                "islem": {
                    "type": "string",
                    "enum": [
                        "verify_g1_python_ast", "verify_g2_lean_hygiene", "verify_g25_unified",
                        "verify_g26_ast_junk", "check_g3_quorum", "plan_reality_batches",
                        "verify_bundle", "audit_batch", "verify_merkle_inclusion",
                        "evaluate_pitstop_handoff", "preflight_live_mcp_call",
                        "evaluate_semantic_topic_drift", "evaluate_sakaguchi_drift_guard", "verify_v120_lean_gate", "verify_v121_lean_gate", "verify_v127_lean_gate", "verify_v130_lean_gate", "audit_inv10_v8_receipts", "scan_inv10_v8_kernel_escapes", "audit_inv10_v8_decl_graph",
                        "replay_live_audit_distribution", "v29_parity_score",
                        "verify_mcp_tool_descriptor", "verify_tier0_host_receipt",
                        "preflight_lean_tier0", "parse_lean_axioms_strict",
                        "audit_dlq_message_conservation_ast", "preflight_audit_submission", "fence_status", "health_schema",
                    ],
                },
                "parametreler_json": {"type": "string", "default": "{}"},
            },
            "required": ["islem"],
        },
    },
    {
        "name": "proofgate_islem",
        "description": "ProofGate v2.14 Account-Scoped Atomic Fenced, Capacity-Safe & Deep-Copy Isolated Idempotent CI Export/Attestation Gate (GitHub Actions, JUnit XML, SARIF 2.1.0, SHA-256 & RFC 6962 Merkle receipts).",
        "annotations": {"readOnlyHint": False, "idempotentHint": True, "destructiveHint": False, "openWorldHint": False},
        "inputSchema": {
            "type": "object",
            "properties": {
                "islem": {
                    "type": "string",
                    "enum": ["emit_ci_annotations", "emit_sarif_report", "emit_v120_sarif_report", "emit_v121_sarif_report", "emit_v127_sarif_report", "emit_v130_sarif_report", "emit_inv10_v8_sarif_report", "build_audit_receipt", "build_merkle_receipt"],
                },
                "parametreler_json": {"type": "string", "default": "{}"},
            },
            "required": ["islem"],
        },
    },
]

TOOLS_MANIFEST_SHA256 = hashlib.sha256(
    json.dumps(MCP_TOOLS_SPEC, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
).hexdigest()

MCP_RESOURCES_SPEC: list[dict[str, Any]] = [
    {"uri": "proofgate://schema/gates", "name": "ProofGate v2.14 5-Stage Single-Source Gate Architecture (G1..G2.6.15..G3)", "mimeType": "application/json"},
    {"uri": "proofgate://policy/kural3", "name": "ProofGate KURAL-3 Zero-Dollar Policy", "mimeType": "text/plain"},
    {"uri": "proofgate://policy/reality_gate", "name": "ProofGate Reality-Gate Telemetry & Coverage Lock Policy", "mimeType": "application/json"},
]


def dispatch_proofgate_oku(
    islem: str,
    params: dict[str, Any],
    fence_registry: Optional[AccountScopedWriteFenceRegistry] = None,
) -> dict[str, Any]:
    if islem == "audit_dlq_message_conservation_ast":
        return audit_dlq_message_conservation_ast(params.get("source_code", params.get("source", "")), filename=str(params.get("filename", "<string>")))
    if islem == "preflight_audit_submission":
        return preflight_audit_submission(params)
    if islem == "verify_g1_python_ast":
        return verify_g1_python_ast(str(params.get("source", "")))
    if islem == "verify_g2_lean_hygiene":
        return verify_g2_lean_hygiene(
            str(params.get("source", "")),
            printed_axioms=params.get("printed_axioms"),
            compiler_warnings=params.get("compiler_warnings"),
            strict_lean436_preflight=_require_strict_bool(params, "strict_lean436_preflight", True),
            check_zero_import_tactics=_require_strict_bool(params, "check_zero_import_tactics", False),
        )
    if islem == "verify_g25_unified":
        return verify_g25_unified(str(params.get("informal_statement", "")), str(params.get("lean_source", "")))
    if islem == "verify_g26_ast_junk":
        return verify_g26_ast_junk(
            str(params.get("lean_source") or params.get("lean_statement") or ""),
            str(params.get("informal_statement", "")),
            allow_sorry_stub=_require_strict_bool(params, "allow_sorry_stub", False),
        )
    if islem == "check_g3_quorum":
        return check_g3_quorum(
            str(params.get("producer_family", "gemini")), list(params.get("judge_votes", [])),
            prev_dom_hash=str(params.get("prev_dom_hash", "")), curr_dom_hash=str(params.get("curr_dom_hash", "")),
            strict_telemetry=_require_strict_bool(params, "strict_telemetry", True),
            min_cross_families=_require_strict_int(params, "min_cross_families", 1),
            consensus_rule=str(params.get("consensus_rule", "unanimity")),
        )
    if islem == "plan_reality_batches":
        return plan_reality_batches(
            list(params.get("all_item_ids", [])), list(params.get("records", [])),
            required_families=tuple(params.get("required_families", ("gemini", "gpt", "claude"))),
            batch_size=_require_strict_int(params, "batch_size", 8),
            max_consecutive_errors=_require_strict_int(params, "max_consecutive_errors", 2),
        )
    if islem == "verify_bundle":
        return verify_bundle(params)
    if islem == "audit_batch":
        return audit_batch(list(params.get("items", [])), include_g26=_require_strict_bool(params, "include_g26", True))
    if islem == "verify_merkle_inclusion":
        return verify_merkle_inclusion(
            dict(params.get("item", {})),
            leaf_index=_require_strict_int(params, "leaf_index", -1),
            tree_size=_require_strict_int(params, "tree_size", 0),
            audit_path=list(params.get("audit_path", [])),
            expected_root=str(params.get("expected_root", "")),
        )
    if islem == "evaluate_pitstop_handoff":
        return evaluate_pitstop_handoff(params)
    if islem == "preflight_live_mcp_call":
        return preflight_live_mcp_call(params)
    if islem == "evaluate_semantic_topic_drift":
        return evaluate_semantic_topic_drift_preflight(params)
    if islem == "evaluate_sakaguchi_drift_guard":
        return evaluate_sakaguchi_drift_guard(params)
    if islem == "verify_v121_lean_gate":
        return verify_v121_lean_gate(params)
    if islem == "verify_v120_lean_gate":
        return verify_v121_lean_gate(params)
    if islem == "audit_inv10_v8_receipts":
        return audit_inv10_v8_receipts(params)
    if islem == "scan_inv10_v8_kernel_escapes":
        return scan_inv10_v8_kernel_escapes(params)
    if islem == "audit_inv10_v8_decl_graph":
        return audit_inv10_v8_decl_graph(params)
    if islem == "verify_v127_lean_gate":
        return verify_v127_lean_gate(params)
    if islem == "verify_v130_lean_gate":
        return verify_v130_lean_gate(params)
    if islem == "replay_live_audit_distribution":
        return replay_live_audit_distribution(
            list(params.get("aggregate_rows", [])),
            owner_account=str(params.get("owner_account", "alchengtang7@gmail.com")),
        )
    if islem == "v29_parity_score":
        s_val = _require_strict_int(
            params, "suite_v55_score",
            _require_strict_int(params, "suite_v48_score", _require_strict_int(params, "suite_v46_score", 0)),
        )
        pf_ok = _require_strict_bool(params, "preflight_ok", False)
        return {
            "suite_v55_score": s_val, "suite_v48_score": s_val, "suite_v46_score": s_val, "preflight_ok": pf_ok,
            "combined_score": compute_v29_combined_score(s_val, pf_ok),
            "passed": compute_v29_combined_score(s_val, pf_ok) >= 10006,
            "cost_usd": "0.0000 USD",
        }
    if islem == "verify_mcp_tool_descriptor":
        return verify_mcp_tool_descriptor(params.get("tool_spec"), expected_sha256=str(params.get("expected_sha256", "")))  # type: ignore[arg-type]
    # agy 2026-11-23: FLEX-202611221050-AE8273 v2.14.1 delta — Tier-0 Receipt Bridge endpoints
    if islem == "verify_tier0_host_receipt":
        if _TIER0_BRIDGE is None:
            return {
                "verified": False, "score": 0, "defects": ["T0_BRIDGE_MODULE_UNAVAILABLE"],
                "bridge_version": "MISSING", "cost_usd": "0.0000 USD",
            }
        rec = params.get("receipt")
        if not isinstance(rec, dict):
            return {
                "verified": False, "score": 0, "defects": ["T0_INVALID_RECEIPT_TYPE"],
                "bridge_version": _TIER0_BRIDGE.BRIDGE_VERSION, "cost_usd": "0.0000 USD",
            }
        exp_thms = params.get("expected_public_theorems")
        if exp_thms is not None and not isinstance(exp_thms, list):
            raise ValueError("expected_public_theorems must be a list of strings or null")
        return _TIER0_BRIDGE.verify_tier0_host_receipt(
            rec,
            expected_source_sha256=str(params.get("expected_source_sha256") or ""),
            expected_profile=str(params.get("expected_profile") or ""),
            expected_toolchain=str(params.get("expected_toolchain") or "auto"),
            expected_public_theorems=exp_thms,
            require_live_pass=_require_strict_bool(params, "require_live_pass", True),
        )
    if islem == "preflight_lean_tier0":
        if _TIER0_BRIDGE is None:
            return {
                "passed": False, "defects": ["T0_BRIDGE_MODULE_UNAVAILABLE"],
                "bridge_version": "MISSING", "cost_usd": "0.0000 USD",
            }
        src = str(params.get("lean_source") or params.get("source") or "")
        prof = str(params.get("profile", "init")).strip().lower()
        if prof not in ("init", "mathlib"):
            raise ValueError(f"INVALID_TIER0_PROFILE:{prof}")
        pf = _TIER0_BRIDGE.preflight_lean_tier0_v21(src, profile=prof)
        return {
            **pf,
            "defects": list(pf["defects"]),
            "declared_theorems": list(pf["declared_theorems"]),
            "public_fqns": list(pf["public_fqns"]),
            "private_theorems": list(pf["private_theorems"]),
            "unreachable_private_theorems": list(pf["unreachable_private_theorems"]),
            "print_axioms_targets": list(pf["print_axioms_targets"]),
            "missing_print_axioms": list(pf["missing_print_axioms"]),
            "cost_usd": "0.0000 USD",
        }
    if islem == "parse_lean_axioms_strict":
        if _TIER0_BRIDGE is None:
            return {
                "all_axioms_whitelisted": False,
                "stdout_errors": ["T0_BRIDGE_MODULE_UNAVAILABLE"],
                "cost_usd": "0.0000 USD",
            }
        stdout_text = params.get("stdout_text", "")
        stderr_text = params.get("stderr_text", "")
        expected_fqns = params.get("expected_fqns")
        if not isinstance(stdout_text, str) or not isinstance(stderr_text, str):
            raise ValueError("stdout_text and stderr_text must be strings")
        if expected_fqns is not None and not isinstance(expected_fqns, list):
            raise ValueError("expected_fqns must be a list of strings or null")
        return _TIER0_BRIDGE.parse_lean_axioms_output_strict(
            stdout_text, expected_fqns=expected_fqns, stderr_text=stderr_text,
        )
    if islem == "fence_status":
        raw_acct = params.get("account_id") if "account_id" in params else params.get("hesap_id")
        reg = fence_registry or DEFAULT_WRITE_FENCE_REGISTRY
        return reg.status(raw_acct)
    if islem == "health_schema":
        return {
            "server": SERVER_NAME, "version": SERVER_VERSION, "g26_version": G26_VERSION,
            "auditor_parity_version": AUDITOR_PARITY_VERSION, "guard_parity_version": GUARD_PARITY_VERSION,
            "bridge_parity_version": _TIER0_BRIDGE.BRIDGE_VERSION if _TIER0_BRIDGE is not None else BRIDGE_PARITY_VERSION,
            "protocol_version": MCP_PROTOCOL_VERSION, "supported_protocol_versions": sorted(SUPPORTED_PROTOCOL_VERSIONS),
            "tools_manifest_sha256": TOOLS_MANIFEST_SHA256,
            "read_tools_count": len(TWO_GATE_READ_TOOLS), "write_tools_count": len(TWO_GATE_WRITE_TOOLS),
            "gate_overlap_count": len(TWO_GATE_READ_TOOLS.intersection(TWO_GATE_WRITE_TOOLS)),
            "pg17_schema_drift_rules_count": len(PG17_SCHEMA_DRIFT_RULES),
            "max_content_length_bytes": MAX_CONTENT_LENGTH_BYTES, "max_jsonrpc_batch_size": MAX_JSONRPC_BATCH_SIZE,
            "max_tool_descriptor_bytes": MAX_TOOL_DESCRIPTOR_BYTES, "max_fence_accounts": MAX_FENCE_ACCOUNTS,
            "merkle_rfc6962": True, "write_fence_idempotency": True, "atomic_write_fence": True,
            "account_scoped_write_fence": True, "registry_union_cap_guard": True,
            "monotonic_receipt_preservation": True, "capacity_safe_snapshot_guard": True,
            "deep_copy_receipt_isolation": True, "snapshot_rollback_guard": True,
            "crash_recovery_fence_lock": True, "bounded_receipt_cache": True,
            "header_order_agnostic_stdio": True, "framing_smuggling_guard": True,
            "framing_fail_closed_abort": True, "strict_bool_int_dispatch": True,
            "strict_request_id_mcp2025": True, "two_phase_mcp2025_handshake": True,
            "kural3_global_egress_barrier": True, "kural3_egress_barrier": True,
            "pitstop_cdp_guard": True, "pre_rss_static_preflight": True,
            "target_path_pre_rss_preflight": True, "unicode_canon_longest_match_fix": True,
            "writable_cte_sql_guard": True, "string_literal_safe_sql_drift": True,
            "let_aware_statement_only_g2": True, "equation_compiler_pattern_body_g2": True,
            "workspace_path_redirect_guard": True, "remote_forbidden_dosya_guard": True,
            "tool_poisoning_guard": True, "nfkc_variation_selector_guard": True,
            "homoglyph_markdown_exfil_guard": True, "live_preflight_mcp_guard": True,
            "suite_auditor_v55_parity": True, "suite_auditor_v48_parity": True, "suite_auditor_v46_parity": True,
            "suite_auditor_v4_parity": True, "suite_auditor_v3_parity": True,
            "single_source_g2615": True, "single_source_g2612": True, "single_source_g268": True,
            "guard_v210_parity": True, "guard_v28_parity": True, "guard_v25_parity": True,
            "tier0_receipt_bridge_parity": _TIER0_BRIDGE is not None,
            "tier0_receipt_bridge_v15_parity": _TIER0_BRIDGE is not None,
            "topic_drift_guard_parity": _TOPIC_GUARD is not None,
            "sakaguchi_drift_guard_parity": _SAKAGUCHI_GUARD is not None,
            "v120_interpcomment_negbool_gate_parity": _V121_GATE is not None,
            "v121_spacedinterp_inchain_order_sealer_gate_parity": _V121_GATE is not None,
            "v127_arrowalias_indctor_gate_parity": _V127_GATE is not None,
            "v130_localinst_recvoid_gate_parity": _V130_GATE is not None,
            "inv10_v8_hardened_auditor_parity": _INV10_V8 is not None,
            "dlq_conservation_ast_hook_parity": _DLQ_AST_HOOK is not None,
            "rfc8259_strict_json_guard": True,
            "single_source_delegated_engines": {
                "suite_auditor_v5_5": _SUITE_V55 is not None,
                "suite_auditor_v4_8": (_SUITE_V55 is not None) or (_SUITE_V48 is not None),
                "g26_v15_guard": _G2615_MOD is not None,
                "g26_v12_guard": (_G2615_MOD is not None) or (_G2612_MOD is not None),
                "two_gate_guard_v2_10": _GUARD_V210 is not None,
                "two_gate_guard_v2_8": _GUARD_V210 is not None,
                "tier0_receipt_bridge": _TIER0_BRIDGE is not None,
                "konu_sapmasi_pre_submit_guard": _TOPIC_GUARD is not None,
                "konu10_kuramoto_sakaguchi_consensus_lab": _SAKAGUCHI_GUARD is not None,
                "proofgate_v120_gate": _V121_GATE is not None,
                "proofgate_v121_gate": _V121_GATE is not None,
                "proofgate_v127_gate": _V127_GATE is not None,
                "proofgate_v130_gate": _V130_GATE is not None,
                "proofgate_inv10_v8_hardened_auditor": _INV10_V8 is not None,
                "proofgate_dlq_conservation_ast_hook": _DLQ_AST_HOOK is not None,
            },
            "gates": [
                "G1_PYTHON_AST", "G2_LEAN_HYGIENE_436_SUITE_V55_SINGLE_SOURCE",
                "G2.5++_UNIFIED", "G2.6.15_SINGLE_SOURCE_MIT_UNIFIED_AST_DBM_JUNK_GUARD",
                "G3_REALITY_GATE_QUORUM",
            ],
            "zero_external_deps": True, "kural3_zero_dollar": True, "cost_usd": "0.0000 USD",
        }
    raise ValueError(f"Unknown proofgate_oku islem: {islem!r}")


def dispatch_proofgate_islem(
    islem: str,
    params: dict[str, Any],
    fence_guard: Optional[WriteFenceIdempotencyGuard] = None,
    fence_registry: Optional[AccountScopedWriteFenceRegistry] = None,
) -> dict[str, Any]:
    if fence_guard is not None:
        return fence_guard.execute(islem, params, _execute_proofgate_islem_inner)
    reg = fence_registry or DEFAULT_WRITE_FENCE_REGISTRY
    return reg.execute(islem, params, _execute_proofgate_islem_inner)


# ---------------------------------------------------------------------------
# MCP-BUG-56B / 59 / 68: 2-Phase MCP 2025-03-26 Handshake + Global KURAL-3
# ---------------------------------------------------------------------------
@dataclass
class MCPSessionState:
    initialized: bool = False
    initialized_notified: bool = False
    strict_lifecycle: bool = False
    require_initialized_notification: bool = False
    negotiated_protocol: str = MCP_PROTOCOL_VERSION
    fence_registry: Optional[AccountScopedWriteFenceRegistry] = None


def _handle_jsonrpc_message_inner(
    msg: dict[str, Any],
    session: Optional[MCPSessionState] = None,
) -> dict[str, Any] | None:
    if not isinstance(msg, dict) or msg.get("jsonrpc") != "2.0" or "method" not in msg or not isinstance(msg.get("method"), str):
        return {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Invalid Request"}}
    has_id = "id" in msg
    req_id = msg.get("id")
    if has_id and not _is_valid_jsonrpc_id(req_id):
        return {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Invalid Request: id must be KURAL-3-clean string or integer"}}
    method = msg["method"]
    if method.startswith("notifications/") or not has_id:
        if method == "notifications/initialized" and session is not None and session.initialized:
            session.initialized_notified = True
        return None
    raw_params = msg.get("params")
    if raw_params is not None and not isinstance(raw_params, dict):
        return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32602, "message": "Invalid params: expected JSON object"}}
    params = raw_params or {}
    if method == "initialize":
        client_ver = str(params.get("protocolVersion") or "")
        negotiated = client_ver if client_ver in SUPPORTED_PROTOCOL_VERSIONS else MCP_PROTOCOL_VERSION
        if session is not None:
            session.initialized = True
            session.initialized_notified = False
            session.negotiated_protocol = negotiated
        return {
            "jsonrpc": "2.0", "id": req_id,
            "result": {
                "protocolVersion": negotiated,
                "capabilities": {"tools": {}, "resources": {}},
                "serverInfo": {"name": SERVER_NAME, "version": SERVER_VERSION},
            },
        }
    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}
    if session is not None and session.strict_lifecycle:
        if not session.initialized:
            return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32002, "message": "Server not initialized: call initialize first"}}
        if session.require_initialized_notification and not session.initialized_notified:
            return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32002, "message": "Server awaiting notifications/initialized"}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": MCP_TOOLS_SPEC}}
    if method == "resources/list":
        return {"jsonrpc": "2.0", "id": req_id, "result": {"resources": MCP_RESOURCES_SPEC}}
    if method == "resources/read":
        uri = str(params.get("uri", ""))
        if uri == "proofgate://schema/gates":
            body = json.dumps(dispatch_proofgate_oku("health_schema", {}), indent=2)
            return {"jsonrpc": "2.0", "id": req_id, "result": {"contents": [{"uri": uri, "mimeType": "application/json", "text": body}]}}
        if uri == "proofgate://policy/kural3":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"contents": [{"uri": uri, "mimeType": "text/plain", "text": "Currency values use USD only; zero literal dollar symbols permitted."}]}}
        if uri == "proofgate://policy/reality_gate":
            pol = {
                "forbidden_model_tokens": list(FORBIDDEN_MODEL_TOKENS),
                "infra_statuses": sorted(INFRA_STATUSES),
                "circuit_breaker_default_max_consecutive_errors": 2,
                "default_batch_size": 8, "max_jsonrpc_batch_size": MAX_JSONRPC_BATCH_SIZE,
                "write_fence_idempotency": True, "atomic_write_fence": True,
                "account_scoped_write_fence": True, "registry_union_cap_guard": True,
                "monotonic_receipt_preservation": True, "capacity_safe_snapshot_guard": True,
                "deep_copy_receipt_isolation": True, "two_phase_mcp2025_handshake": True,
                "kural3_global_egress_barrier": True, "pre_rss_static_preflight": True,
                "target_path_pre_rss_preflight": True, "unicode_canon_longest_match_fix": True,
                "writable_cte_sql_guard": True, "string_literal_safe_sql_drift": True,
                "suite_auditor_v55_parity": True, "single_source_g2615": True,
                "guard_v210_parity": True,
                "coverage_lock": "PENDING_COVERAGE until 100% OK across all required families",
            }
            return {"jsonrpc": "2.0", "id": req_id, "result": {"contents": [{"uri": uri, "mimeType": "application/json", "text": json.dumps(pol, indent=2)}]}}
        return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32602, "message": f"Unknown resource URI: {uri}"}}
    if method == "tools/call":
        name = str(params.get("name", ""))
        args = params.get("arguments")
        if not isinstance(args, dict) or "islem" not in args or not isinstance(args["islem"], str) or not args["islem"].strip():
            return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32602, "message": "Missing or non-string required argument: islem"}}
        islem = args["islem"].strip()
        raw_pj = args.get("parametreler_json", "{}")
        try:
            if isinstance(raw_pj, str):
                inner = json.loads(raw_pj, parse_constant=_reject_json_constant)
            elif isinstance(raw_pj, dict):
                inner = dict(raw_pj)
            else:
                raise ValueError("parametreler_json must be a JSON string or JSON object")
            if not isinstance(inner, dict):
                raise ValueError("parametreler_json must decode to a JSON object")
        except Exception as exc:
            return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32602, "message": f"Invalid parametreler_json: {exc}"}}
        sess_reg = session.fence_registry if session is not None else None
        try:
            if name == "proofgate_oku":
                out = dispatch_proofgate_oku(islem, inner, fence_registry=sess_reg)
            elif name == "proofgate_islem":
                out = dispatch_proofgate_islem(islem, inner, fence_registry=sess_reg)
            else:
                return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Unknown tool: {name}"}}
            txt = json.dumps(out, ensure_ascii=False)
            if chr(36) in txt:
                err_txt = json.dumps({"error": "KURAL3_EGRESS_DOLLAR_BLOCKED", "chr36_count": 0, "cost_usd": "0.0000 USD"})
                return {"jsonrpc": "2.0", "id": req_id, "result": {"content": [{"type": "text", "text": err_txt}], "isError": True}}
            return {"jsonrpc": "2.0", "id": req_id, "result": {"content": [{"type": "text", "text": txt}], "isError": False}}
        except Exception as exc:
            safe_msg = str(exc).replace(chr(36), "USD")
            return {"jsonrpc": "2.0", "id": req_id, "result": {"content": [{"type": "text", "text": json.dumps({"error": safe_msg})}], "isError": True}}
    return {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}}


def handle_jsonrpc_message(
    msg: dict[str, Any],
    session: Optional[MCPSessionState] = None,
) -> dict[str, Any] | None:
    """Handle a single MCP JSON-RPC 2.0 request/notification with universal KURAL-3 egress lock."""
    return _enforce_kural3_egress_envelope(_handle_jsonrpc_message_inner(msg, session=session))


def handle_jsonrpc_payload(
    payload: Any,
    session: Optional[MCPSessionState] = None,
) -> dict[str, Any] | list[dict[str, Any]] | None:
    if isinstance(payload, list):
        if len(payload) == 0:
            return _enforce_kural3_egress_envelope({"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "Invalid Request: empty JSON-RPC batch"}})
        if len(payload) > MAX_JSONRPC_BATCH_SIZE:
            return _enforce_kural3_egress_envelope({"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": f"Batch size {len(payload)} exceeds max {MAX_JSONRPC_BATCH_SIZE}"}})
        responses: list[dict[str, Any]] = []
        for item in payload:
            res = handle_jsonrpc_message(item, session=session)
            if res is not None:
                responses.append(res)
        return responses if responses else None
    return handle_jsonrpc_message(payload, session=session)


def _write_frame(out: io.BufferedWriter, resp: Any, framed: bool) -> None:
    safe_resp = _enforce_kural3_egress_envelope(resp)
    encoded = json.dumps(safe_resp, ensure_ascii=False, allow_nan=False).encode("utf-8")
    if framed:
        out.write(f"Content-Length: {len(encoded)}\r\n\r\n".encode("ascii") + encoded)
    else:
        out.write(encoded + b"\n")
    out.flush()


def _is_header_line(stripped: bytes) -> bool:
    low = stripped.lower()
    return low.startswith(b"content-length:") or low.startswith(b"content-type:")


def serve_stdio(
    stdin_buf: io.BufferedReader | None = None,
    stdout_buf: io.BufferedWriter | None = None,
    strict_lifecycle: bool = False,
    require_initialized_notification: bool = False,
) -> None:
    inp = stdin_buf or sys.stdin.buffer
    out = stdout_buf or sys.stdout.buffer
    session = MCPSessionState(
        strict_lifecycle=strict_lifecycle,
        require_initialized_notification=require_initialized_notification,
        fence_registry=AccountScopedWriteFenceRegistry(),
    )
    while True:
        line = inp.readline()
        if not line:
            break
        stripped = line.strip()
        if not stripped:
            continue
        framed = False
        if _is_header_line(stripped):
            framed = True
            headers: dict[str, str] = {}
            hdr_lines = 0
            cur = stripped
            header_err: Optional[str] = None
            while cur:
                hdr_lines += 1
                if hdr_lines > MAX_HEADER_LINES:
                    header_err = "Too many header lines"
                    break
                if b":" not in cur:
                    header_err = "Malformed header line"
                    break
                k_b, v_b = cur.split(b":", 1)
                k_norm = k_b.decode("latin-1").strip().lower()
                v_norm = v_b.decode("latin-1").strip()
                if k_norm == "content-length" and "content-length" in headers:
                    header_err = "Duplicate Content-Length header"
                    break
                headers[k_norm] = v_norm
                nxt = inp.readline()
                if not nxt or nxt in (b"\r\n", b"\n"):
                    break
                cur = nxt.strip()
            if header_err:
                _write_frame(out, {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": header_err}}, True)
                break
            cl_raw = headers.get("content-length")
            if cl_raw is None:
                _write_frame(out, {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "Missing Content-Length header"}}, True)
                break
            if not (cl_raw.isascii() and cl_raw.isdigit()):
                _write_frame(out, {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "Malformed Content-Length header"}}, True)
                break
            length = int(cl_raw)
            if length <= 0 or length > MAX_CONTENT_LENGTH_BYTES:
                _write_frame(out, {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": f"Invalid Content-Length: {length} (max {MAX_CONTENT_LENGTH_BYTES})"}}, True)
                break
            raw = inp.read(length)
            if len(raw) < length:
                _write_frame(out, {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "Truncated Content-Length frame before EOF"}}, True)
                break
        else:
            raw = stripped
        try:
            req = json.loads(raw.decode("utf-8"), parse_constant=_reject_json_constant)
            resp = handle_jsonrpc_payload(req, session=session)
        except Exception as exc:
            resp = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": f"Parse error: {exc}"}}
        if resp is not None:
            _write_frame(out, resp, framed)


def run_self_test() -> dict[str, Any]:
    dol = chr(36)
    # 1. MCP-BUG-89: Longest-match UNICODE_CANON_MAP ENNReal/NNReal invariance
    assert canonicalize_unicode("\u211d\u22650\u221e") == "ENNReal"
    assert canonicalize_unicode("\u211d\u22650") == "NNReal"

    # 2. MCP 2025-03-26 2-phase handshake & universal KURAL-3 egress barrier
    sess = MCPSessionState(strict_lifecycle=True, require_initialized_notification=True, fence_registry=AccountScopedWriteFenceRegistry())
    r_pre = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 1, "method": "tools/list", "params": {}}, session=sess)
    assert r_pre and r_pre["error"]["code"] == -32002
    r_init = handle_jsonrpc_message({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}}, session=sess)
    assert r_init and r_init["result"]["protocolVersion"] == "2025-03-26"
    assert handle_jsonrpc_message({"jsonrpc": "2.0", "method": "notifications/initialized"}, session=sess) is None
    for bad_msg in (
        {"jsonrpc": "2.0", "id": 10, "method": "resources/read", "params": {"uri": "proofgate://bad" + dol + "x"}},
        {"jsonrpc": "2.0", "id": 11, "method": "foo" + dol + "bar", "params": {}},
        {"jsonrpc": "2.0", "id": 12, "method": "tools/call", "params": {"name": "bad" + dol + "tool", "arguments": {"islem": "health_schema"}}},
        {"jsonrpc": "2.0", "id": "req" + dol + "13", "method": "ping", "params": {}},
    ):
        out_m = handle_jsonrpc_message(bad_msg, session=sess)
        assert out_m is not None and dol not in json.dumps(out_m)

    # 3. MCP-BUG-57/58/75/91: Pre-RSS SQL, target_path dosya_oku, 18th drift rule & wakeup_target
    pf_cte = dispatch_proofgate_oku("preflight_live_mcp_call", {
        "gate_name": "alplab_oku_kapi", "inner_tool": "postgres_sql",
        "current_token": 10, "candidate_token": 10,
        "owner_account": "alchengtang7@gmail.com", "caller_account": "alchengtang7@gmail.com",
        "cdp_rss_mb": 1990, "sql_query": "WITH d AS (DELETE FROM alplab_episodes RETURNING id) SELECT * FROM d",
    })
    assert not pf_cte["allowed"] and pf_cte["reason_code"] == "DENY_SQL_WRITABLE_CTE_OR_DML" and pf_cte["pitstop_required"] is False
    pf_dosya = dispatch_proofgate_oku("preflight_live_mcp_call", {
        "gate_name": "alplab_oku_kapi", "inner_tool": "dosya_oku",
        "current_token": 10, "candidate_token": 10,
        "owner_account": "alchengtang7@gmail.com", "caller_account": "alchengtang7@gmail.com",
        "cdp_rss_mb": 1990, "target_path": "tools/proofgate_mcp_server.py",
    })
    assert not pf_dosya["allowed"] and pf_dosya["reason_code"] == "DENY_WORKSPACE_PATH_ON_DOSYA_OKU" and pf_dosya["pitstop_required"] is False
    pf_dk = dispatch_proofgate_oku("preflight_live_mcp_call", {
        "gate_name": "alplab_oku_kapi", "inner_tool": "postgres_sql",
        "current_token": 10, "candidate_token": 10,
        "owner_account": "alchengtang7@gmail.com", "caller_account": "alchengtang7@gmail.com",
        "cdp_rss_mb": 1990, "sql_query": "SELECT ozet, baslik FROM alplab_denetim_kanitlari LIMIT 5",
    })
    assert not pf_dk["allowed"] and pf_dk["reason_code"] == "DENY_SQL_SCHEMA_DRIFT_DENETIM_KANITLARI" and pf_dk["pitstop_required"] is False
    pf_wt = dispatch_proofgate_oku("preflight_live_mcp_call", {
        "gate_name": "alplab_yaz_kapi", "inner_tool": "hesap_tur_teslim_et",
        "current_token": 10, "candidate_token": 10,
        "owner_account": "alchengtang7@gmail.com", "caller_account": "alchengtang7@gmail.com",
        "cdp_rss_mb": 1990, "raw_json_payload": json.dumps({"uyandir_hedef": "host_lean_verifier", "ozet": "KONU-4 test"}),
    })
    assert not pf_wt["allowed"] and pf_wt["reason_code"] == "DENY_INVALID_WAKEUP_TARGET" and pf_wt["pitstop_required"] is False

    # 4. MCP-BUG-60/66/68/76: Monotonic receipt preservation, capacity-shrink rejection & deep-copy isolation
    g = WriteFenceIdempotencyGuard(current_epoch=2, last_seq=0, max_receipts=4096, require_fence=True)
    res1 = g.execute("build_audit_receipt", {"fence_epoch": 2, "fence_seq": 1, "idempotency_key": "ik-1", "label": "a", "payload": {"x": 1}}, lambda i, p: {"ok": 1, "nested": [1, 2]})
    res1["nested"].append(999)
    assert g.receipts["ik-1"][1]["nested"] == [1, 2]
    shrink_body = {"current_epoch": 2, "last_seq": 1, "max_receipts": 1, "require_fence": True, "evicted_receipts_count": 0, "total_blocked_count": 0, "atomic_rollbacks_count": 0, "receipts": {}}
    scanon = json.dumps(shrink_body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    try:
        g.load_snapshot({"snapshot_version": f"v{SERVER_VERSION}", "snapshot_sha256": hashlib.sha256(scanon.encode("utf-8")).hexdigest(), "body": shrink_body})
        raise AssertionError("Shrink attack must be rejected")
    except ValueError as exc:
        assert "SNAPSHOT_MAX_RECEIPTS_SHRINK" in str(exc)

    # 5. Statement-only let passes; equation-compiler pattern match requires #print axioms; Suite v5.5 public axiom blocked
    r_let = verify_g2_lean_hygiene("theorem t (n : Nat) : let k := n + 1; k > n")
    assert r_let["passed"] is True and r_let["has_proof_bodies"] is False
    r_pat = verify_g2_lean_hygiene("theorem f : Nat -> Nat\n  | 0 => 0\n  | n + 1 => n\n")
    assert r_pat["passed"] is False and r_pat["has_proof_bodies"] is True
    assert verify_g2_lean_hygiene("public axiom pwn : False\ntheorem ok (x : Nat) : x = x := rfl\n#print axioms ok\n")["passed"] is False
    assert verify_g2_lean_hygiene("theorem pwn : False := lcProof\n#print axioms pwn\n")["passed"] is False

    # 6. G2.6.15 single-source delegation check (PG2615-D2/D5)
    if _G2615_MOD is not None:
        assert verify_g26_ast_junk("open Real\ntheorem bad (x : \u211d) : log x \u2264 x - 1")["passed"] is False
        assert verify_g26_ast_junk("theorem bad (u : \u2115 \u2192 \u211d) : Filter.limsup u Filter.atTop = 0")["passed"] is False
        assert verify_g26_ast_junk("theorem ok (u : \u2115 \u2192 \u211d\u22650\u221e) : u 0 \u2264 Filter.limsup u Filter.atTop")["passed"] is True

    # 7. Tool manifest self-audit & v2.14.1 RFC 8259 / Tier-0 Bridge checks
    for spec in MCP_TOOLS_SPEC:
        assert dispatch_proofgate_oku("verify_mcp_tool_descriptor", {"tool_spec": spec})["passed"] is True
    nan_resp = handle_jsonrpc_message({
        "jsonrpc": "2.0", "id": 901, "method": "tools/call",
        "params": {"name": "proofgate_oku", "arguments": {"islem": "health_schema", "parametreler_json": '{"x": NaN}'}},
    })
    assert nan_resp is not None and nan_resp["error"]["code"] == -32602
    if _TIER0_BRIDGE is not None:
        pf_t0 = dispatch_proofgate_oku("preflight_lean_tier0", {"lean_source": "theorem ok (x : Nat) : x = x := rfl\n#print axioms ok\n", "profile": "init"})
        assert pf_t0["passed"] is True and pf_t0["theorem_count"] == 1

    return {
        "self_test": "PASS", "server": SERVER_NAME, "version": SERVER_VERSION,
        "g26_version": G26_VERSION, "auditor_parity_version": AUDITOR_PARITY_VERSION,
        "guard_parity_version": GUARD_PARITY_VERSION,
        "bridge_parity_version": _TIER0_BRIDGE.BRIDGE_VERSION if _TIER0_BRIDGE is not None else BRIDGE_PARITY_VERSION,
        "protocol_version": MCP_PROTOCOL_VERSION,
        "tools_manifest_sha256": TOOLS_MANIFEST_SHA256,
        "delegated_engines": {
            "suite_auditor_v5_5": _SUITE_V55 is not None,
            "g26_v15_guard": _G2615_MOD is not None,
            "two_gate_guard_v2_10": _GUARD_V210 is not None,
            "tier0_receipt_bridge": _TIER0_BRIDGE is not None,
        },
        "cost_usd": "0.0000 USD",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="ProofGate Zero-Friction 2-Gate MCP Server v2.14.0")
    parser.add_argument("--self-test", action="store_true", help="Run internal MCP JSON-RPC 2.0 self-test")
    parser.add_argument("--strict-lifecycle", action="store_true", help="Require initialize before tools/call")
    parser.add_argument("--require-initialized-notification", action="store_true", help="Require notifications/initialized in strict lifecycle")
    args = parser.parse_args()
    if args.self_test:
        print(json.dumps(run_self_test(), indent=2))
        sys.exit(0)
    serve_stdio(
        strict_lifecycle=args.strict_lifecycle,
        require_initialized_notification=args.require_initialized_notification,
    )


if __name__ == "__main__":
    main()
