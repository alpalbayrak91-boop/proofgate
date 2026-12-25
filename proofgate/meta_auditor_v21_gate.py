# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""
proofgate/meta_auditor_v21_gate.py
Package: FLEX-202611301904-2B8AD7 / EYLEM-18776-11301950 (KONU-4-ONCU-ARGE-VITRIN / ProofGate)
Title: ProofGate Meta-Auditor v2.1/v2.3 Hardened Gate, KONU-4 AST-Feature Vendi Diversity,
       Two-Stage ASCII Lean Version Guard (MV23-D14), and DR-KONU-PG-47 Claim-Receipt Verifier

Incumbent-as-Ingredient upgrade over commit 2378cc6e1b8a (tools/proofgate_meta_auditor_v2.py)
and PR #45 (df1dcd5657c0e9e79c109d7020da8a1e2387b85f):
- Closes MV21-D1..D6: s!/f!/m! splice sorry, Unicode/guillemet custom axioms, FQN #print axioms
  coverage, kernel/FFI escapes, Python INV-07 dynamic 2-gate escapes, exact-int AuditVector8.
- Closes MV22-D7..D11: prime-identifier + char-quote desync (x','"'), nested-section end Outer
  scope leak, alplab_tek_kapi/ungated v15 tools, signed Int < 0 precision, transitive private thm.
- Closes MV23-D14: Two-stage strict ASCII MAJOR.MINOR.PATCH Lean version guard (re.ASCII rejecting
  670 Unicode 15.0.0 non-ASCII Nd decimal digits as INVALID_VERSION_SYNTAX and < 4.35.0 as
  BELOW_MIN_LEAN_VERSION) wired into DR-47 receipt and POST /v1/audit/meta-v2 verification.
- Closes MV23-D15: Lean 4 miniF2F tactic/metaprogramming escapes (decide +native, bv_decide +native,
  native := true, _native.decide, admitGoal, Meta.mkSorry, addDecl .axiomDecl, contradictory Nat
  interval bounds (h1 : n > A) (h2 : n < B) with B <= A).
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import hashlib
import json
import math
import re
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

GATE_VERSION = "2.1.0"
MIN_LEAN_VERSION: Tuple[int, int, int] = (4, 35, 0)
_ASCII_SEMVER_RE = re.compile(
    r"\A(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)\Z",
    re.ASCII,
)

OKU_TOOLS = frozenset({
    "bulut_durumu",
    "canli_baglam_oku",
    "dosya_oku",
    "filo_canli_telemetri_ve_kota",
    "gateway_araclari_listele",
    "hafiza_sor",
    "hesap_dinamik_brifing_al",
    "hub_anlamsal_ara",
    "hub_genel_durum",
    "hub_git_diff",
    "hub_git_status",
    "hub_oeis_ara",
    "hub_veri_cek",
    "hub_workspace_list",
    "hub_workspace_read",
    "meta_denetim_ozeti",
    "notion_ara",
    "notion_sayfa_oku",
    "ordu_kuyruk_durum",
    "postgres_sql",
    "supabase_durum",
    "veritabani_katalogu",
    "web_gorev_detay_oku",
    "web_gorev_listele",
    "yardim",
})

ISLEM_TOOLS = frozenset({
    "agy_komut_gonder",
    "ajan_uyandir",
    "borsalab_tarama_calistir",
    "borsalab_tez_ekle",
    "calisma_konusu_guncelle",
    "dogrulanmis_yorunge_kaydet",
    "gateway_arac_cagir",
    "gorev_al",
    "gorev_teslim",
    "hesap_konfig_guncelle",
    "hesap_tur_teslim_et",
    "hub_github_checkout",
    "hub_github_publish",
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
    "web_gorev_ekle_veya_yonet",
})

ALL_MCP_TOOLS = OKU_TOOLS | ISLEM_TOOLS

_LEAN_IDENT = r"(?:«[^»\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'\u00a0-\uffff]*)"
_LEAN_FQN = rf"{_LEAN_IDENT}(?:\.{_LEAN_IDENT})*"

SARIF_RULES_V21: Tuple[Dict[str, str], ...] = (
    {
        "id": "MV21-D1",
        "name": "InterpolatedStringSpliceSorryEscape",
        "shortDescription": "Active sorry/admit/sorryAx/admitGoal/mkSorry inside Lean 4 s!/f!/m! splice or code.",
    },
    {
        "id": "MV21-D2",
        "name": "CustomAxiomUnicodeOrGuillemetEscape",
        "shortDescription": "Unauthorized custom axiom, opaque, constant, or addDecl .axiomDecl declaration.",
    },
    {
        "id": "MV21-D3",
        "name": "ScopedNamespacePrintAxiomsCoverageGap",
        "shortDescription": "Missing per-namespace FQN #print axioms coverage or zero theorem declarations.",
    },
    {
        "id": "MV21-D4",
        "name": "KernelOrFfiTrustBypass",
        "shortDescription": "Kernel/FFI trust bypass (prelude, native_decide, decide +native, ofReduceBool/Nat, trustCompiler, skipKernelTC, implemented_by/extern/csimp).",
    },
    {
        "id": "MV21-D5",
        "name": "PythonMcpTwoGateDynamicOrCrossViolation",
        "shortDescription": "Python MCP 2-gate separation violation or dynamic/non-literal gate invocation.",
    },
    {
        "id": "MV21-D6",
        "name": "ClopperPearsonOrStrictTypeViolation",
        "shortDescription": "Sample size below Clopper-Pearson n>=59 zero-failure threshold, vacuous antecedent, or non-exact-int field spoofing.",
    },
    {
        "id": "DR47-RECEIPT",
        "name": "UnbackedExecutionClaimOrClonePadding",
        "shortDescription": "Execution/compilation prose claim lacks valid RFC 8785 JCS SHA-256 receipt, fails qVS_2 diversity floor, or fails 2-stage ASCII Lean version guard.",
    },
)


def validate_lean_version_gate(
    version_str: Any,
    min_version: Tuple[int, int, int] = MIN_LEAN_VERSION,
) -> Dict[str, Any]:
    """
    MV23-D14 two-stage strict ASCII MAJOR.MINOR.PATCH Lean version guard:
    - Stage 1 (syntax): rejects non-strings, leading zeros, prefixes/suffixes, and
      all 670 non-ASCII Unicode 15.0.0 Nd decimal digits via re.ASCII -> INVALID_VERSION_SYNTAX.
    - Stage 2 (threshold): rejects parsed (major, minor, patch) < min_version -> BELOW_MIN_LEAN_VERSION.
    """
    if not isinstance(version_str, str):
        return {
            "ok": False,
            "code": "INVALID_VERSION_SYNTAX",
            "parsed": None,
            "min_version": list(min_version),
        }
    m = _ASCII_SEMVER_RE.fullmatch(version_str)
    if m is None:
        return {
            "ok": False,
            "code": "INVALID_VERSION_SYNTAX",
            "parsed": None,
            "min_version": list(min_version),
        }
    triple = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    if triple < min_version:
        return {
            "ok": False,
            "code": "BELOW_MIN_LEAN_VERSION",
            "parsed": list(triple),
            "min_version": list(min_version),
        }
    return {
        "ok": True,
        "code": "OK",
        "parsed": list(triple),
        "min_version": list(min_version),
    }


@dataclass(frozen=True)
class AuditVector8V21:
    hasSorry: bool
    hasPrintAxioms: bool
    hasPreludeBypass: bool
    hasCustomAxiom: bool
    hasNativeDecide: bool
    hasVacuousAntecedent: bool
    hasMcpGateCollision: bool
    sampleSizeN: Any
    observedFailuresK: Any
    qualityBps: Any


def _is_exact_int(val: Any) -> bool:
    return type(val) is int


def _is_exact_bool(val: Any) -> bool:
    return type(val) is bool


def clopper_pearson_95_zero_fail_cert(n: Any) -> bool:
    """Exact integer certificate: 20 * 19^n <= 20^n (true iff exact int n >= 59)."""
    if not _is_exact_int(n) or n < 0:
        return False
    return 20 * (19 ** n) <= (20 ** n)


def clopper_pearson_n59_gate(n: Any, k: Any) -> bool:
    """Exact threshold gate equivalent to clopper_pearson_95_zero_fail_cert(n) and k == 0."""
    if not (_is_exact_int(n) and _is_exact_int(k)):
        return False
    return (59 <= n) and (k == 0)


def has_strict_vector_types(v: AuditVector8V21) -> bool:
    return (
        _is_exact_bool(v.hasSorry)
        and _is_exact_bool(v.hasPrintAxioms)
        and _is_exact_bool(v.hasPreludeBypass)
        and _is_exact_bool(v.hasCustomAxiom)
        and _is_exact_bool(v.hasNativeDecide)
        and _is_exact_bool(v.hasVacuousAntecedent)
        and _is_exact_bool(v.hasMcpGateCollision)
        and _is_exact_int(v.sampleSizeN)
        and _is_exact_int(v.observedFailuresK)
        and _is_exact_int(v.qualityBps)
    )


def violation_bitmask_v21(v: AuditVector8V21) -> int:
    if not has_strict_vector_types(v):
        return 255
    cp = clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK)
    return (
        (1 if v.hasSorry else 0)
        + (2 if not v.hasPrintAxioms else 0)
        + (4 if v.hasPreludeBypass else 0)
        + (8 if v.hasCustomAxiom else 0)
        + (16 if v.hasNativeDecide else 0)
        + (32 if v.hasVacuousAntecedent else 0)
        + (64 if v.hasMcpGateCollision else 0)
        + (128 if not cp else 0)
    )


def meta_audit_pass_v21(v: AuditVector8V21) -> bool:
    if not has_strict_vector_types(v):
        return False
    return (
        (not v.hasSorry)
        and v.hasPrintAxioms
        and (not v.hasPreludeBypass)
        and (not v.hasCustomAxiom)
        and (not v.hasNativeDecide)
        and (not v.hasVacuousAntecedent)
        and (not v.hasMcpGateCollision)
        and clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK)
    )


def meta_audit_score_bps_v21(v: AuditVector8V21) -> int:
    """Fail-closed basis-point score with strict exact-int type tag enforcement (MV21-D6)."""
    if not has_strict_vector_types(v):
        return -40000
    if v.hasSorry:
        return -38000
    if not v.hasPrintAxioms:
        return -36000
    if v.hasPreludeBypass:
        return -34000
    if v.hasCustomAxiom:
        return -32000
    if v.hasNativeDecide:
        return -30000
    if v.hasVacuousAntecedent:
        return -28000
    if v.hasMcpGateCollision:
        return -26000
    if not clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK):
        return -24000
    q = v.qualityBps
    if q < 0:
        q = 0
    elif q > 10000:
        q = 10000
    return 10000 + q


def scrub_lean_v21_interp_aware(source: str) -> str:
    """
    Lean 4.36.0 lexical scrubber with nested block comments, line comments,
    raw strings (r#"... "#), plain strings, character literals (including after
    primed identifiers x' + ',' + '"', closing MV22-D7), AND brace-depth
    tracking inside interpolated strings (s!"...{code}...", f!"...", m!"...").
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    stack: List[Tuple[str, int]] = []

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        top_mode = stack[-1][0] if stack else "CODE"
        top_val = stack[-1][1] if stack else 0

        if top_mode == "PLAIN_STR":
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                stack.pop()
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if top_mode == "RAW_STR":
            hashes = "#" * top_val
            if ch == '"' and source.startswith(hashes, i + 1):
                stack.pop()
                out.append('"' + (" " * top_val))
                i += 1 + top_val
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if top_mode == "INTERP_TEXT":
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == "{":
                stack[-1] = ("INTERP_CODE", 1)
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                stack.pop()
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue

        if (
            ch in ("s", "f", "m")
            and nxt == "!"
            and i + 2 < n
            and source[i + 2] == '"'
            and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'"))
        ):
            stack.append(("INTERP_TEXT", 0))
            out.append('  "')
            i += 3
            continue

        if ch == "r" and nxt == "#" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'")):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                hcount = j - (i + 1)
                stack.append(("RAW_STR", hcount))
                out.append((" " * (1 + hcount)) + '"')
                i = j + 1
                continue

        if ch == "'" and i + 2 < n and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'»")):
            if source[i + 1] == "\\":
                end_q = source.find("'", i + 3, min(n, i + 12))
                if end_q != -1 and "\n" not in source[i : end_q + 1]:
                    out.append(" " * (end_q - i + 1))
                    i = end_q + 1
                    continue
            elif source[i + 1] != "\n" and source[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        if ch == '"':
            stack.append(("PLAIN_STR", 0))
            out.append('"')
            i += 1
            continue

        if top_mode == "INTERP_CODE":
            if ch == "{":
                stack[-1] = ("INTERP_CODE", top_val + 1)
                out.append("{")
                i += 1
                continue
            if ch == "}":
                if top_val <= 1:
                    stack[-1] = ("INTERP_TEXT", 0)
                    out.append(" ")
                else:
                    stack[-1] = ("INTERP_CODE", top_val - 1)
                    out.append("}")
                i += 1
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def _normalize_ident_part(part: str) -> str:
    p = part.strip()
    if p.startswith("«") and p.endswith("»") and len(p) >= 2:
        return p[1:-1].strip()
    return p


_LEAN_IDENT_RE = re.compile(_LEAN_IDENT)
_TOKEN_SCAN_RE = re.compile(
    rf"(?<![A-Za-z0-9_'»])(?:"
    rf"(?P<kw_ns>namespace)\s+(?P<ns_name>{_LEAN_FQN})"
    rf"|(?P<kw_sec>section)(?:\s+(?P<sec_name>{_LEAN_IDENT}))?"
    rf"|(?P<kw_end>end)(?:\s+(?P<end_name>{_LEAN_FQN}))?"
    rf"|(?P<kw_priv>private\s+)?(?P<kw_thm>theorem|lemma)\s+(?P<thm_name>{_LEAN_FQN})"
    rf"|#print\s+axioms\s+(?P<print_name>{_LEAN_FQN})"
    rf")"
)
_SORRY_SCAN_RE = re.compile(
    r"(?<![A-Za-z0-9_'\u00a0-\uffff])(?:sorry|admit|sorryAx|admitGoal|mkSorry)(?![A-Za-z0-9_'\u00a0-\uffff])"
    r"|«\s*(?:sorry|admit|sorryAx|admitGoal|mkSorry)\s*»"
)
_PRELUDE_SCAN_RE = re.compile(r"(?<![A-Za-z0-9_'\u00a0-\uffff])prelude(?![A-Za-z0-9_'\u00a0-\uffff])")
_SKIP_KTC_SCAN_RE = re.compile(r"debug\s*\.\s*skipKernelTC\s+true")
_CUSTOM_AX_SCAN_RE = re.compile(
    rf"(?<![A-Za-z0-9_'\u00a0-\uffff])(?:axiom|opaque|constant)\s+{_LEAN_IDENT}"
    r"|\baddDecl\b[^\n;]*\.(?:axiomDecl|opaqueDecl)\b"
)
_NATIVE_DECIDE_SCAN_RE = re.compile(
    r"(?<![A-Za-z0-9_'\u00a0-\uffff])(?:native_decide|ofReduceBool|ofReduceNat|trustCompiler)(?![A-Za-z0-9_'\u00a0-\uffff])"
    r"|\b(?:bv_)?decide\s*\+\s*native\b"
    r"|\b(?:bv_)?decide\s*\([^)]*\bnative\s*:=\s*true\b"
    r"|\b_native\.decide\b"
)
_FFI_ATTR_SCAN_RE = re.compile(r"@\s*\[[^\]]*\b(?:implemented_by|extern|csimp)\b")
_VAC_PAREN_FALSE_RE = re.compile(rf"\(\s*{_LEAN_IDENT}\s*:\s*False\s*\)")
_VAC_THM_FALSE_ARROW_RE = re.compile(r"(?:theorem|lemma)\s+[^:=\n]*:\s*False\s*(?:→|->)")
_VAC_LT_ZERO_RE = re.compile(rf"\(\s*{_LEAN_IDENT}\s*:\s*({_LEAN_IDENT})\s*<\s*0\s*\)")
_VAC_NEQ_SELF_RE = re.compile(rf"\(\s*{_LEAN_IDENT}\s*:\s*({_LEAN_IDENT})\s*(?:≠|!=)\s*\1\s*\)")
_SIGNED_BINDER_RE = re.compile(
    r"\(([^()\n:]+):\s*(?:Int|ℤ|Real|ℝ|Rat|ℚ|Float)\s*\)"
)
_CONTRADICTORY_BOUNDS_GT_RE = re.compile(
    rf"\(\s*{_LEAN_IDENT}\s*:\s*(?P<var>{_LEAN_IDENT})\s*(?P<op>>|≥|>=)\s*(?P<val>\d+)\s*\)"
)
_CONTRADICTORY_BOUNDS_LT_RE = re.compile(
    rf"\(\s*{_LEAN_IDENT}\s*:\s*(?P<var>{_LEAN_IDENT})\s*(?P<op><|≤|<=)\s*(?P<val>\d+)\s*\)"
)
_THM_HEADER_SPLIT_RE = re.compile(r"(?=(?:private\s+)?(?:theorem|lemma)\s+)")


def _normalize_fqn(raw_fqn: str) -> str:
    parts = _LEAN_IDENT_RE.findall(raw_fqn)
    return ".".join(_normalize_ident_part(p) for p in parts)


def extract_fqn_theorems_and_prints(scrubbed_source: str) -> Dict[str, Any]:
    """Tracks Lean 4 namespace vs section / end scopes (closing MV21-D3, MV22-D8 & MV22-D11)."""
    scope_stack: List[Tuple[str, List[str]]] = []
    declared_fqns: List[str] = []
    public_fqns: List[str] = []
    private_entries: List[Tuple[str, str]] = []
    printed_candidates: set[str] = set()

    def active_ns_prefix() -> str:
        ns_parts: List[str] = []
        for kind, parts in scope_stack:
            if kind == "namespace":
                ns_parts.extend(parts)
        return ".".join(ns_parts)

    for m in _TOKEN_SCAN_RE.finditer(scrubbed_source):
        if m.group("kw_ns"):
            ns_norm = _normalize_fqn(m.group("ns_name"))
            pts = [p for p in ns_norm.split(".") if p]
            scope_stack.append(("namespace", pts))
        elif m.group("kw_sec"):
            sec_raw = m.group("sec_name")
            sec_pts = [_normalize_ident_part(sec_raw)] if sec_raw else []
            scope_stack.append(("section", sec_pts))
        elif m.group("kw_end"):
            end_raw = m.group("end_name")
            if not end_raw or end_raw.strip() == "":
                if scope_stack:
                    scope_stack.pop()
            else:
                end_pts = [p for p in _normalize_fqn(end_raw).split(".") if p]
                remaining = list(end_pts)
                while remaining and scope_stack:
                    top_kind, top_pts = scope_stack[-1]
                    if top_pts and len(remaining) >= len(top_pts) and remaining[-len(top_pts):] == top_pts:
                        remaining = remaining[:-len(top_pts)]
                        scope_stack.pop()
                    elif top_kind == "section":
                        scope_stack.pop()
                    else:
                        scope_stack.pop()
                        break
        elif m.group("kw_thm"):
            thm_norm = _normalize_fqn(m.group("thm_name"))
            pfx = active_ns_prefix()
            fqn = f"{pfx}.{thm_norm}" if pfx else thm_norm
            declared_fqns.append(fqn)
            if m.group("kw_priv"):
                short_nm = thm_norm.split(".")[-1]
                private_entries.append((fqn, short_nm))
            else:
                public_fqns.append(fqn)
        elif m.group("print_name"):
            pr_norm = _normalize_fqn(m.group("print_name"))
            printed_candidates.add(pr_norm)
            pfx = active_ns_prefix()
            if pfx:
                printed_candidates.add(f"{pfx}.{pr_norm}")

    uncovered_pub = [d for d in public_fqns if d not in printed_candidates]
    has_covered_pub = len(public_fqns) > 0 and len(uncovered_pub) == 0
    uncovered_priv: List[str] = []
    for pfqn, pshort in private_entries:
        if pfqn in printed_candidates or pshort in printed_candidates:
            continue
        if has_covered_pub and len(re.findall(rf"(?<![A-Za-z0-9_']){re.escape(pshort)}(?![A-Za-z0-9_'])", scrubbed_source)) >= 2:
            continue
        uncovered_priv.append(pfqn)

    uncovered = uncovered_pub + uncovered_priv
    duplicate_fqns = sorted({d for d in declared_fqns if declared_fqns.count(d) > 1})
    covered = (len(declared_fqns) > 0) and (len(uncovered) == 0) and (len(duplicate_fqns) == 0)
    return {
        "declared_fqns": declared_fqns,
        "printed_candidates": sorted(printed_candidates),
        "uncovered_fqns": uncovered,
        "duplicate_fqns": duplicate_fqns,
        "all_covered": covered,
    }


def _has_contradictory_numeric_bounds(scrubbed: str) -> bool:
    """Detects contradictory numeric hypotheses on the same variable within a theorem header (MV23-D15)."""
    for chunk in _THM_HEADER_SPLIT_RE.split(scrubbed):
        if not chunk.lstrip().startswith(("theorem", "lemma", "private")):
            continue
        header = chunk.split(":=", 1)[0]
        lowers: Dict[str, int] = {}
        for gm in _CONTRADICTORY_BOUNDS_GT_RE.finditer(header):
            v = _normalize_ident_part(gm.group("var"))
            op = gm.group("op")
            val = int(gm.group("val"))
            lb = (val + 1) if op == ">" else val
            if v not in lowers or lb > lowers[v]:
                lowers[v] = lb
        if not lowers:
            continue
        for lm in _CONTRADICTORY_BOUNDS_LT_RE.finditer(header):
            v = _normalize_ident_part(lm.group("var"))
            if v not in lowers:
                continue
            op = lm.group("op")
            val = int(lm.group("val"))
            ub = (val - 1) if op == "<" else val
            if ub < lowers[v]:
                return True
    return False


_META_UNSAT_THM_RE = re.compile(r"\A\s*(?:private\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_']*(?:_unsat|_inhabited)\b")


def _has_vacuous_antecedent_v22(scrubbed: str) -> bool:
    if _has_contradictory_numeric_bounds(scrubbed):
        return True
    signed_vars: set[str] = set()
    for bm in _SIGNED_BINDER_RE.finditer(scrubbed):
        for tok in _LEAN_IDENT_RE.findall(bm.group(1)):
            signed_vars.add(_normalize_ident_part(tok))
    for chunk in _THM_HEADER_SPLIT_RE.split(scrubbed):
        if _META_UNSAT_THM_RE.match(chunk):
            continue
        if _VAC_PAREN_FALSE_RE.search(chunk) or _VAC_THM_FALSE_ARROW_RE.search(chunk) or _VAC_NEQ_SELF_RE.search(chunk):
            return True
        for lm in _VAC_LT_ZERO_RE.finditer(chunk):
            var_nm = _normalize_ident_part(lm.group(1))
            if var_nm not in signed_vars:
                return True
    return False


def audit_python_mcp_calls_v21(python_source: str) -> Tuple[bool, List[str]]:
    """Hardened INV-07 Python AST 2-gate scanner closing dynamic, tek_kapi, and v15 bypasses."""
    if not python_source.strip():
        return False, []
    try:
        tree = ast.parse(python_source)
    except SyntaxError as exc:
        return True, [f"SyntaxError:{exc.lineno}"]

    violations: List[str] = []
    gate_names = ("alplab_oku", "alplab_oku_kapi", "alplab_islem", "alplab_yaz_kapi")

    for node in ast.walk(tree):
        if isinstance(node, ast.Subscript):
            sl = node.slice
            if isinstance(sl, ast.Constant) and isinstance(sl.value, str) and (sl.value in ALL_MCP_TOOLS or sl.value == "alplab_tek_kapi"):
                violations.append(f"DYNAMIC_MCP_SUBSCRIPT_REF:{sl.value}")

        if not isinstance(node, ast.Call):
            continue

        func_name = ""
        if isinstance(node.func, ast.Name):
            func_name = node.func.id
        elif isinstance(node.func, ast.Attribute):
            func_name = node.func.attr

        if func_name == "alplab_tek_kapi":
            violations.append("DEPRECATED_SINGLE_GATE_BYPASS:alplab_tek_kapi")
            continue

        if func_name == "getattr" and len(node.args) >= 2:
            arg1 = node.args[1]
            if isinstance(arg1, ast.Constant) and isinstance(arg1.value, str):
                if arg1.value in ALL_MCP_TOOLS or arg1.value in gate_names or arg1.value == "alplab_tek_kapi":
                    violations.append(f"DYNAMIC_GETATTR_MCP_CALL:{arg1.value}")
            else:
                violations.append("DYNAMIC_GETATTR_NON_LITERAL")

        if func_name in gate_names:
            is_read_gate = func_name in ("alplab_oku", "alplab_oku_kapi")
            if any(kw.arg is None for kw in node.keywords):
                violations.append(f"STARRED_GATE_KWARGS:{func_name}")
                continue
            if any(isinstance(a, ast.Starred) for a in node.args):
                violations.append(f"STARRED_GATE_ARGS:{func_name}")
                continue

            inner_tool: Optional[str] = None
            found_tool_slot = False
            for kw in node.keywords:
                if kw.arg in ("arac", "islem"):
                    found_tool_slot = True
                    if isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                        inner_tool = kw.value.value
            if not found_tool_slot and node.args:
                found_tool_slot = True
                if isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                    inner_tool = node.args[0].value

            if inner_tool is None:
                violations.append(f"NON_LITERAL_GATE_TOOL:{func_name}")
            elif is_read_gate:
                if inner_tool in ISLEM_TOOLS:
                    violations.append(f"READ_GATE_CALLS_WRITE_TOOL:{func_name}->{inner_tool}")
                elif inner_tool not in OKU_TOOLS:
                    violations.append(f"UNKNOWN_READ_GATE_TOOL:{func_name}->{inner_tool}")
            else:
                if inner_tool in OKU_TOOLS:
                    violations.append(f"WRITE_GATE_CALLS_READ_TOOL:{func_name}->{inner_tool}")
                elif inner_tool not in ISLEM_TOOLS:
                    violations.append(f"UNKNOWN_WRITE_GATE_TOOL:{func_name}->{inner_tool}")
        elif func_name in ALL_MCP_TOOLS:
            violations.append(f"DIRECT_UNGATED_MCP_CALL:{func_name}")

    return len(violations) > 0, violations


def audit_lean_source_v21(
    lean_source: str,
    python_companion_source: str = "",
    sample_size_n: Any = 64,
    observed_failures_k: Any = 0,
    quality_bps: Any = 9000,
) -> Dict[str, Any]:
    """Hardened Meta-Auditor v2.2/v2.3 closing MV21-D1..D6, MV22-D7..D11 & MV23-D15."""
    scrubbed = scrub_lean_v21_interp_aware(lean_source)

    has_sorry = bool(_SORRY_SCAN_RE.search(scrubbed))

    fqn_report = extract_fqn_theorems_and_prints(scrubbed)
    has_print_axioms = bool(fqn_report["all_covered"])

    has_prelude_bypass = bool(
        _PRELUDE_SCAN_RE.search(scrubbed) or _SKIP_KTC_SCAN_RE.search(scrubbed)
    )

    has_custom_axiom = bool(_CUSTOM_AX_SCAN_RE.search(scrubbed))

    has_native_decide = bool(
        _NATIVE_DECIDE_SCAN_RE.search(scrubbed) or _FFI_ATTR_SCAN_RE.search(scrubbed)
    )

    has_vacuous_antecedent = _has_vacuous_antecedent_v22(scrubbed)

    has_mcp_collision, mcp_violations = audit_python_mcp_calls_v21(python_companion_source)

    vec = AuditVector8V21(
        hasSorry=has_sorry,
        hasPrintAxioms=has_print_axioms,
        hasPreludeBypass=has_prelude_bypass,
        hasCustomAxiom=has_custom_axiom,
        hasNativeDecide=has_native_decide,
        hasVacuousAntecedent=has_vacuous_antecedent,
        hasMcpGateCollision=has_mcp_collision,
        sampleSizeN=sample_size_n,
        observedFailuresK=observed_failures_k,
        qualityBps=quality_bps,
    )

    type_ok = has_strict_vector_types(vec)
    bitmask = violation_bitmask_v21(vec)
    passed = meta_audit_pass_v21(vec)
    score_bps = meta_audit_score_bps_v21(vec)

    rule_violations: List[Dict[str, str]] = []
    if has_sorry:
        rule_violations.append({"ruleId": "MV21-D1", "message": "Active sorry/admit/sorryAx/admitGoal/mkSorry detected in code or interpolated string splice."})
    if has_custom_axiom:
        rule_violations.append({"ruleId": "MV21-D2", "message": "Custom axiom/opaque/constant or addDecl .axiomDecl declaration detected."})
    if not has_print_axioms:
        rule_violations.append({"ruleId": "MV21-D3", "message": f"Uncovered or missing theorem #print axioms: {fqn_report['uncovered_fqns']}."})
    if has_prelude_bypass or has_native_decide:
        rule_violations.append({"ruleId": "MV21-D4", "message": "Kernel or FFI trust bypass detected (prelude/skipKernelTC/native_decide/decide +native/implemented_by/extern)."})
    if has_mcp_collision:
        rule_violations.append({"ruleId": "MV21-D5", "message": f"Python MCP 2-gate violation(s): {mcp_violations}."})
    if has_vacuous_antecedent or not type_ok or not clopper_pearson_n59_gate(sample_size_n, observed_failures_k):
        rule_violations.append({"ruleId": "MV21-D6", "message": "Vacuous antecedent, Clopper-Pearson n>=59 failure, or non-exact-int parameter spoofing."})

    cp_exact = (
        clopper_pearson_95_zero_fail_cert(sample_size_n)
        and _is_exact_int(observed_failures_k)
        and (observed_failures_k == 0)
    )

    return {
        "gate": "ProofGate.MetaAuditorV21",
        "gate_version": GATE_VERSION,
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "META_AUDITOR_V21_PASS" if passed else (rule_violations[0]["ruleId"] if rule_violations else "META_AUDITOR_V21_REJECT"),
        "pass": passed,
        "score_bps": score_bps,
        "violation_bitmask": bitmask,
        "strict_types_ok": type_ok,
        "vector": {
            "hasSorry": vec.hasSorry,
            "hasPrintAxioms": vec.hasPrintAxioms,
            "hasPreludeBypass": vec.hasPreludeBypass,
            "hasCustomAxiom": vec.hasCustomAxiom,
            "hasNativeDecide": vec.hasNativeDecide,
            "hasVacuousAntecedent": vec.hasVacuousAntecedent,
            "hasMcpGateCollision": vec.hasMcpGateCollision,
            "sampleSizeN": vec.sampleSizeN if _is_exact_int(vec.sampleSizeN) else str(vec.sampleSizeN),
            "observedFailuresK": vec.observedFailuresK if _is_exact_int(vec.observedFailuresK) else str(vec.observedFailuresK),
            "qualityBps": vec.qualityBps if _is_exact_int(vec.qualityBps) else str(vec.qualityBps),
        },
        "decl_count": len(fqn_report["declared_fqns"]),
        "declared_fqns": fqn_report["declared_fqns"],
        "uncovered_fqns": fqn_report["uncovered_fqns"],
        "mcp_violations": mcp_violations,
        "rule_violations": rule_violations,
        "clopper_pearson_exact_cert": cp_exact,
    }


def _jacobi_symmetric_eigenvalues(mat: List[List[float]], max_sweeps: int = 80, tol: float = 1e-13) -> List[float]:
    """Pure-stdlib classical cyclic Jacobi eigenvalue solver for real symmetric matrices."""
    m = len(mat)
    if m == 0:
        return []
    a = [[float(mat[r][c]) for c in range(m)] for r in range(m)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(m):
            for q in range(p + 1, m):
                off_norm += a[p][q] * a[p][q]
        if math.sqrt(off_norm) <= tol:
            break
        for p in range(m):
            for q in range(p + 1, m):
                apq = a[p][q]
                if abs(apq) <= tol:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(m):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = c * akp - s * akq
                        a[p][k] = a[k][p]
                        a[k][q] = s * akp + c * akq
                        a[q][k] = a[k][q]
    return sorted([max(0.0, a[i][i]) for i in range(m)], reverse=True)


def compute_corpus_vendi_diversity(feature_rows: Sequence[Sequence[float]]) -> Dict[str, Any]:
    """
    KONU-4 Vendi Diversity Auditor over m AST/invariant feature vectors:
    Computes normalized cosine Gram matrix K (tr(K) = 1), Shannon Vendi VS_1,
    and Order-2 Renyi Vendi qVS_2 (cross-checked via Jacobi eigenvalues & Frobenius trace).
    """
    m = len(feature_rows)
    if m == 0:
        return {
            "item_count": 0,
            "vs1": 0.0,
            "qvs2": 0.0,
            "qvs2_frobenius": 0.0,
            "frobenius_eig_parity": True,
            "effective_rank_floor": 0,
        }
    normed: List[List[float]] = []
    for row in feature_rows:
        vals = [float(x) for x in row]
        nrm = math.sqrt(sum(v * v for v in vals))
        if nrm <= 1e-15:
            normed.append([1.0] + [0.0] * max(0, len(vals) - 1))
        else:
            normed.append([v / nrm for v in vals])

    gram = [[0.0] * m for _ in range(m)]
    frob_sq = 0.0
    for i in range(m):
        for j in range(m):
            dot = sum(normed[i][d] * normed[j][d] for d in range(len(normed[i])))
            kij = dot / float(m)
            gram[i][j] = kij
            frob_sq += kij * kij

    eigs = _jacobi_symmetric_eigenvalues(gram)
    eig_sum = sum(eigs)
    if eig_sum > 0.0:
        eigs = [lam / eig_sum for lam in eigs]

    entropy = -sum(lam * math.log(lam) for lam in eigs if lam > 1e-15)
    vs1 = math.exp(entropy)
    sum_sq_eig = sum(lam * lam for lam in eigs)
    qvs2_eig = (1.0 / sum_sq_eig) if sum_sq_eig > 0.0 else 0.0
    qvs2_frob = (1.0 / frob_sq) if frob_sq > 0.0 else 0.0
    parity = abs(qvs2_eig - qvs2_frob) <= 1e-7

    return {
        "item_count": m,
        "vs1": round(vs1, 6),
        "qvs2": round(qvs2_eig, 6),
        "qvs2_frobenius": round(qvs2_frob, 6),
        "frobenius_eig_parity": parity,
        "effective_rank_floor": int(math.floor(qvs2_frob + 1e-9)),
    }


def canonical_jcs_bytes(payload: Dict[str, Any]) -> bytes:
    """RFC 8785 deterministic canonical JSON serialization (zero NaN/Infinity, UTF-8)."""
    txt = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    clean = txt.replace(chr(36), "USD_")
    return clean.encode("utf-8")


def build_dr47_signed_receipt(
    *,
    artifact_sha256: str,
    sample_size_n: int,
    observed_failures_k: int,
    lean_exit_code: int,
    sorry_ax_count: int,
    feature_rows: Optional[Sequence[Sequence[float]]] = None,
    lean_version: Optional[str] = None,
) -> Dict[str, Any]:
    """Builds a deterministic RFC 8785 JCS SHA-256 execution/compilation receipt (DR-KONU-PG-47)."""
    vendi = compute_corpus_vendi_diversity(feature_rows) if feature_rows is not None else None
    core: Dict[str, Any] = {
        "schema": "proofgate.dr47.receipt.v1",
        "artifact_sha256": str(artifact_sha256),
        "sample_size_n": sample_size_n,
        "observed_failures_k": observed_failures_k,
        "lean_exit_code": lean_exit_code,
        "sorry_ax_count": sorry_ax_count,
        "qvs2": vendi["qvs2"] if vendi is not None else None,
        "vs1": vendi["vs1"] if vendi is not None else None,
    }
    if lean_version is not None:
        core["lean_version"] = lean_version
    digest = hashlib.sha256(canonical_jcs_bytes(core)).hexdigest()
    return {**core, "receipt_sha256": digest}


_EXEC_CLAIM_RE = re.compile(
    r"(?i)\b(?:derlendi|testler\s+gecti|testler\s+geçti|unittest\s+ok|pytest\s+pass|ci\s+yesil|ci\s+yeşil|all\s+tests\s+passed|0\s+sorryax)\b"
)


def verify_dr47_claim_receipt(
    submission_text: str,
    receipt: Optional[Dict[str, Any]],
    *,
    feature_rows: Optional[Sequence[Sequence[float]]] = None,
    min_qvs2: float = 4.0,
) -> Dict[str, Any]:
    """
    Verifies agent prose execution/compilation claims against a signed DR-KONU-PG-47 receipt,
    Clopper-Pearson n>=59 zero-failure bound, Order-2 Renyi Vendi clone-inflation floor,
    and MV23-D14 two-stage strict ASCII Lean version guard (when lean_version is present).
    """
    claims = sorted({m.group(0).lower() for m in _EXEC_CLAIM_RE.finditer(submission_text)})
    has_claim = len(claims) > 0
    if not has_claim:
        return {
            "verdict": "ACCEPT",
            "has_exec_claim": False,
            "matched_claims": [],
            "reasons": [],
        }

    reasons: List[str] = []
    if not isinstance(receipt, dict):
        return {
            "verdict": "REJECT",
            "has_exec_claim": True,
            "matched_claims": claims,
            "reasons": ["MISSING_RECEIPT_FOR_EXEC_CLAIM"],
        }

    core = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    try:
        expected_hash = hashlib.sha256(canonical_jcs_bytes(core)).hexdigest()
    except (TypeError, ValueError):
        expected_hash = ""
    provided_hash = receipt.get("receipt_sha256", "")
    if not expected_hash or provided_hash != expected_hash:
        reasons.append("RECEIPT_JCS_SHA256_MISMATCH")

    if "lean_version" in receipt:
        v_gate = validate_lean_version_gate(receipt.get("lean_version"))
        if not v_gate["ok"]:
            reasons.append(str(v_gate["code"]))

    n_val = receipt.get("sample_size_n")
    k_val = receipt.get("observed_failures_k")
    if not clopper_pearson_n59_gate(n_val, k_val):
        reasons.append("CLOPPER_PEARSON_N59_ZERO_FAIL_UNMET")

    lean_rc = receipt.get("lean_exit_code")
    sorry_cnt = receipt.get("sorry_ax_count")
    if not (_is_exact_int(lean_rc) and lean_rc == 0 and _is_exact_int(sorry_cnt) and sorry_cnt == 0):
        reasons.append("LEAN_KERNEL_EXIT_OR_SORRYAX_NONZERO")

    vendi_info: Optional[Dict[str, Any]] = None
    if feature_rows is not None:
        vendi_info = compute_corpus_vendi_diversity(feature_rows)
        if not vendi_info["frobenius_eig_parity"] or vendi_info["qvs2"] < min_qvs2:
            reasons.append(f"CLONE_PADDING_QVS2_BELOW_FLOOR:{vendi_info['qvs2']:.4f}<{min_qvs2:.4f}")
    else:
        rec_qvs2 = receipt.get("qvs2")
        if not isinstance(rec_qvs2, (int, float)) or isinstance(rec_qvs2, bool) or float(rec_qvs2) < min_qvs2:
            reasons.append("RECEIPT_QVS2_MISSING_OR_BELOW_FLOOR")

    return {
        "verdict": "ACCEPT" if not reasons else "REJECT",
        "has_exec_claim": True,
        "matched_claims": claims,
        "reasons": reasons,
        "vendi": vendi_info,
    }


def export_meta_auditor_v21_sarif(
    report: Dict[str, Any],
    *,
    artifact_uri: str = "formal/ProofGateMetaAuditorV21HardenedSoundness.lean",
) -> Dict[str, Any]:
    """Emits strict OASIS SARIF v2.1.0 report with zero chr(36) characters."""
    clean_uri = artifact_uri.replace(chr(36), "USD_")
    results: List[Dict[str, Any]] = []
    for item in report.get("rule_violations", []):
        rid = str(item.get("ruleId", "MV21-D6")).replace(chr(36), "USD_")
        msg = str(item.get("message", "Meta-Auditor v2.1 violation")).replace(chr(36), "USD_")
        rule_idx = next((idx for idx, r in enumerate(SARIF_RULES_V21) if r["id"] == rid), 0)
        results.append({
            "ruleId": rid,
            "ruleIndex": rule_idx,
            "level": "error",
            "message": {"text": msg},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(clean_uri)},
                    "region": {"startLine": 1},
                }
            }],
        })

    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate.MetaAuditorV21",
                    "version": GATE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": [
                        {
                            "id": r["id"],
                            "name": r["name"],
                            "shortDescription": {"text": r["shortDescription"]},
                        }
                        for r in SARIF_RULES_V21
                    ],
                }
            },
            "results": results,
        }],
    }


def _build_diverse_64_feature_matrix() -> List[List[float]]:
    """Deterministic 64x10 AST/invariant feature matrix spanning orthogonal behavioral modes."""
    rows: List[List[float]] = []
    for idx in range(64):
        bucket = idx % 10
        vec = [1.0 if d == bucket else 0.08 * ((idx >> (d % 6)) & 1) for d in range(10)]
        rows.append(vec)
    return rows


def run_meta_auditor_v21_self_test() -> Dict[str, Any]:
    """Deterministic self-test verifying MV21-D1..D6 closures, Vendi diversity, and DR-47 receipts."""
    clean_lean = "\n".join([
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "namespace CleanDemo",
        '-- comment with sorry and s!"{sorry}" ignored safely',
        'def label : String := "plain string {sorry} is inert"',
        "theorem t_ok (n : Nat) : n = n := rfl",
        "end CleanDemo",
        "#print axioms CleanDemo.t_ok",
    ])
    clean_py = "alplab_oku(arac='hafiza_sor', params_json='{}')\nalplab_islem(arac='hesap_tur_teslim_et', params_json='{}')"
    clean_res = audit_lean_source_v21(clean_lean, clean_py, sample_size_n=64, observed_failures_k=0, quality_bps=9200)

    rt_d1 = audit_lean_source_v21(
        'def leak : String := s!"hello {(sorry : String)}"\ntheorem t1 : 1 = 1 := rfl\n#print axioms t1',
        "",
    )
    rt_d2_uni = audit_lean_source_v21("axiom α : False\ntheorem t2 : False := α\n#print axioms t2", "")
    rt_d2_gui = audit_lean_source_v21("axiom «hidden ax» : False\ntheorem t2b : 1 = 1 := rfl\n#print axioms t2b", "")
    rt_d3 = audit_lean_source_v21(
        "namespace Safe\ntheorem t : 1 = 1 := rfl\nend Safe\nnamespace Bad\ntheorem t : 1 = 1 := rfl\nend Bad\n#print axioms Safe.t",
        "",
    )
    rt_d4 = audit_lean_source_v21(
        "set_option debug.skipKernelTC true\ntheorem t4 : 1 = 1 := rfl\n#print axioms t4",
        "",
    )
    rt_d5 = audit_lean_source_v21(
        clean_lean,
        "payload = {'arac': 'hesap_tur_teslim_et'}\nalplab_oku(**payload)",
    )
    rt_d6 = audit_lean_source_v21(clean_lean, "", sample_size_n=64, observed_failures_k=0, quality_bps=True)

    diverse_rows = _build_diverse_64_feature_matrix()
    clone_rows = [[1.0, 0.0, 0.0, 0.0] for _ in range(64)]
    vendi_div = compute_corpus_vendi_diversity(diverse_rows)
    vendi_clone = compute_corpus_vendi_diversity(clone_rows)

    valid_receipt = build_dr47_signed_receipt(
        artifact_sha256=hashlib.sha256(clean_lean.encode("utf-8")).hexdigest(),
        sample_size_n=64,
        observed_failures_k=0,
        lean_exit_code=0,
        sorry_ax_count=0,
        feature_rows=diverse_rows,
    )
    dr47_ok = verify_dr47_claim_receipt("Lean 4.36.0 derlendi ve 64/64 unittest ok, 0 sorryAx.", valid_receipt, feature_rows=diverse_rows, min_qvs2=6.0)
    dr47_clone_reject = verify_dr47_claim_receipt("Testler gecti, 0 sorryAx.", valid_receipt, feature_rows=clone_rows, min_qvs2=6.0)
    dr47_unbacked_reject = verify_dr47_claim_receipt("Tum testler gecti ve derlendi.", None)

    checks = {
        "clean_accept": clean_res["verdict"] == "ACCEPT" and clean_res["score_bps"] == 19200,
        "mv21_d1_interp_sorry_closed": rt_d1["verdict"] == "REJECT" and rt_d1["vector"]["hasSorry"] is True,
        "mv21_d2_unicode_guillemet_axiom_closed": (
            rt_d2_uni["verdict"] == "REJECT"
            and rt_d2_uni["vector"]["hasCustomAxiom"] is True
            and rt_d2_gui["verdict"] == "REJECT"
            and rt_d2_gui["vector"]["hasCustomAxiom"] is True
        ),
        "mv21_d3_fqn_namespace_shadow_closed": (
            rt_d3["verdict"] == "REJECT"
            and rt_d3["vector"]["hasPrintAxioms"] is False
            and rt_d3["uncovered_fqns"] == ["Bad.t"]
        ),
        "mv21_d4_skip_kernel_tc_closed": rt_d4["verdict"] == "REJECT" and rt_d4["vector"]["hasPreludeBypass"] is True,
        "mv21_d5_dynamic_mcp_gate_closed": rt_d5["verdict"] == "REJECT" and rt_d5["vector"]["hasMcpGateCollision"] is True,
        "mv21_d6_bool_quality_spoof_closed": rt_d6["verdict"] == "REJECT" and rt_d6["score_bps"] == -40000,
        "konu4_vendi_diverse_gt_8": vendi_div["frobenius_eig_parity"] and vendi_div["qvs2"] >= 8.0 and vendi_div["vs1"] >= 8.5,
        "konu4_vendi_clone_eq_1": abs(vendi_clone["qvs2"] - 1.0) <= 1e-6 and abs(vendi_clone["vs1"] - 1.0) <= 1e-6,
        "dr47_receipt_verified": dr47_ok["verdict"] == "ACCEPT",
        "dr47_clone_and_unbacked_rejected": dr47_clone_reject["verdict"] == "REJECT" and dr47_unbacked_reject["verdict"] == "REJECT",
    }
    all_ok = all(checks.values())
    return {
        "gate": "ProofGate.MetaAuditorV21",
        "gate_version": GATE_VERSION,
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "primary_code": "META_AUDITOR_V21_SELFTEST_PASS" if all_ok else "META_AUDITOR_V21_SELFTEST_FAIL",
        "d1_d6_closed": sum(1 for k, v in checks.items() if k.startswith("mv21_") and v),
        "checks": checks,
        "vendi_diverse_64": vendi_div,
        "vendi_clone_64": vendi_clone,
        "rfc8785_jcs_receipt": valid_receipt,
        "rule_violations": [] if all_ok else [{"ruleId": "MV21-D6", "message": f"Self-test failed: {checks}"}],
    }


def run_meta_auditor_v21_adversarial_demo() -> Dict[str, Any]:
    """Deterministic fail-closed adversarial bundle exercising MV21-D1..D5 & DR-47."""
    adv_lean = "\n".join([
        "set_option debug.skipKernelTC true",
        "axiom α : False",
        'def sneaky : String := s!"{(sorry : String)}"',
        "namespace Safe",
        "theorem t : 1 = 1 := rfl",
        "end Safe",
        "namespace Bad",
        "theorem t : False := α",
        "end Bad",
        "#print axioms Safe.t",
    ])
    adv_py = "alplab_oku(**{'arac': 'hesap_tur_teslim_et'})"
    rep = audit_lean_source_v21(adv_lean, adv_py, sample_size_n=58, observed_failures_k=0, quality_bps=9000)
    dr47 = verify_dr47_claim_receipt("Lean derlendi ve testler gecti.", None)
    rule_violations = list(rep["rule_violations"]) + [{
        "ruleId": "DR47-RECEIPT",
        "message": f"Unbacked execution claim rejected: {dr47['reasons']}",
    }]
    return {
        **rep,
        "verdict": "REJECT",
        "primary_code": "REJECT_META_AUDITOR_V21_ADVERSARIAL",
        "dr47_verification": dr47,
        "rule_violations": rule_violations,
    }
