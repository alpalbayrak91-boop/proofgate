# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""
proofgate/meta_prescan_gate.py
Package: EYLEM-312-12010750 (KONU-4-ONCU-ARGE-VITRIN / ProofGate Meta-Auditor)
Title: Pre-Compile Static Pre-Scan Early-Warning / Reject Gate for Lean 4.36.0

Wires deterministic static pre-scan rules (ZAEH syntax hijacking, s!/f! string
interpolation and double-brace escapes, high-priority syntax/notation overrides,
warning/sorry suppression, proofAsSorry/byAsSorry, and #guard_msgs drop) into
the ProofGate Meta-Auditor pipeline BEFORE Lean 4.36.0 compilation so that
rule violations halt compilation early without invoking the Lean compiler.
Zero external dependencies; zero chr(36) policy compliant (USD only).
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import hashlib
import pathlib
import re
from typing import Any, Dict, List, Optional, Tuple

PRESCAN_GATE_VERSION = "1.0.0"

PRESCAN_RULES_V1: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-PRE-001",
        "code": "INTERP_S_BANG",
        "severity": "warning",
        "name": "InterpolatedSBangString",
        "shortDescription": "Lean 4 s! interpolated string detected before compilation (splice evasion risk).",
    },
    {
        "id": "PG-PRE-002",
        "code": "INTERP_F_BANG",
        "severity": "warning",
        "name": "InterpolatedFBangString",
        "shortDescription": "Lean 4 f! interpolated format string detected before compilation (splice evasion risk).",
    },
    {
        "id": "PG-PRE-003",
        "code": "DOUBLE_BRACE_ESCAPE",
        "severity": "error",
        "name": "DoubleBraceInterpolationEscape",
        "shortDescription": "Double-brace escape ({{ or }}) inside Lean 4 interpolated string.",
    },
    {
        "id": "PG-PRE-004",
        "code": "LOCAL_SYNTAX_OVERRIDE",
        "severity": "error",
        "name": "LocalSyntaxOrNotationOverride",
        "shortDescription": "Local infix/notation/macro/syntax/elab override capable of ZAEH syntax hijacking.",
    },
    {
        "id": "PG-PRE-005",
        "code": "PRIORITY_HIGH_OVERRIDE",
        "severity": "error",
        "name": "PriorityHighSyntaxOverride",
        "shortDescription": "High-priority override (priority := high/max/default+N/>=1000) in Lean 4 declaration or notation.",
    },
    {
        "id": "PG-PRE-006",
        "code": "WAE_FALSE_OVERRIDE",
        "severity": "error",
        "name": "WarningAsErrorFalseOverride",
        "shortDescription": "File-local set_option warningAsError false downgrade.",
    },
    {
        "id": "PG-PRE-007",
        "code": "WARN_SORRY_FALSE",
        "severity": "error",
        "name": "WarnSorryFalseOverride",
        "shortDescription": "File-local set_option warn.sorry false warning suppression.",
    },
    {
        "id": "PG-PRE-008",
        "code": "PROOF_AS_SORRY",
        "severity": "error",
        "name": "ProofAsSorryOrKernelBypassOption",
        "shortDescription": "Dangerous debug option proofAsSorry, byAsSorry, or debug.skipKernelTC true.",
    },
    {
        "id": "PG-PRE-009",
        "code": "GUARD_MSGS_DROP",
        "severity": "error",
        "name": "GuardMsgsDropDirective",
        "shortDescription": "#guard_msgs (drop ...) directive suppressing compiler diagnostics.",
    },
)

_RULE_BY_CODE: Dict[str, Dict[str, str]] = {r["code"]: r for r in PRESCAN_RULES_V1}

_LOCAL_SYNTAX_RE = re.compile(
    r"(?<![A-Za-z0-9_'])local(?:\s|\n)+(?:\([^)]*\)\s+)*(?:infixl?|infixr|prefix|postfix|notation|macro_rules|macro|syntax|elab_rules|elab)(?![A-Za-z0-9_'])"
)
_PRIORITY_HIGH_RE = re.compile(
    r"\(\s*priority\s*:=\s*(?:high|max|default\s*\+\s*[1-9]\d*|[1-9]\d{3,})\s*\)"
)
_WAE_FALSE_RE = re.compile(
    r"(?<![A-Za-z0-9_'])set_option\s+(?:weak\s*\.\s*)?warningAsError\s*\(?\s*false\s*\)?(?![A-Za-z0-9_'])"
)
_WARN_SORRY_FALSE_RE = re.compile(
    r"(?<![A-Za-z0-9_'])set_option\s+(?:weak\s*\.\s*)?(?:warn\s*\.\s*sorry|linter\s*\.\s*sorry)\s*\(?\s*false\s*\)?(?![A-Za-z0-9_'])"
)
_PROOF_AS_SORRY_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:(?:debug\s*\.\s*)?(?:proofAsSorry|byAsSorry)|debug\s*\.\s*skipKernelTC\s*\(?\s*true\s*\)?)(?![A-Za-z0-9_'])"
)
_GUARD_MSGS_DROP_RE = re.compile(
    r"#guard_msgs\s*\(\s*[^)]*\bdrop\b[^)]*\)"
)


def _strip_comments_and_extract_interps(source: str) -> Dict[str, Any]:
    """
    Offset-preserving Lean 4 lexical pass that:
    1) Strips line comments (`-- ...`) and nested block comments (`/- ... -/`)
       while preserving newlines so line/column offsets remain exact.
    2) Extracts `s!"..."`, `f!"..."`, and `m!"..."` interpolated string spans
       (with brace-depth tracking) for INTERP_S_BANG, INTERP_F_BANG, and
       DOUBLE_BRACE_ESCAPE checks.
    3) Produces `code_only` with all plain/raw/interpolated string bodies masked
       to spaces/newlines so comments and string literals never trigger false
       positives on syntax/option rules.
    """
    n = len(source)
    i = 0
    block_depth = 0
    in_line_comment = False
    code_only: List[str] = []
    interp_spans: List[Dict[str, Any]] = []

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if (i + 1) < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                code_only.append("\n")
            else:
                code_only.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                code_only.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                code_only.append("  ")
                i += 2
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            code_only.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            code_only.append("  ")
            i += 2
            continue

        prev_ch = source[i - 1] if i > 0 else " "

        # Interpolated string literal: s!"...", f!"...", m!"..."
        if (
            ch in ("s", "f", "m")
            and nxt == "!"
            and (i + 2) < n
            and source[i + 2] == '"'
            and not (prev_ch.isalnum() or prev_ch in "_'")
        ):
            start_off = i
            prefix_char = ch
            j = i + 3
            brace_depth = 0
            has_double_brace = False
            double_brace_offset = -1
            has_splice = False
            closed = False
            while j < n:
                c = source[j]
                cn = source[j + 1] if (j + 1) < n else ""
                if brace_depth == 0:
                    if c == "\\" and (j + 1) < n:
                        j += 2
                        continue
                    if c == "{" and cn == "{":
                        if not has_double_brace:
                            has_double_brace = True
                            double_brace_offset = j
                        j += 2
                        continue
                    if c == "}" and cn == "}":
                        if not has_double_brace:
                            has_double_brace = True
                            double_brace_offset = j
                        j += 2
                        continue
                    if c == "{":
                        has_splice = True
                        brace_depth = 1
                        j += 1
                        continue
                    if c == '"':
                        j += 1
                        closed = True
                        break
                    j += 1
                else:
                    if c == "\\" and (j + 1) < n:
                        j += 2
                        continue
                    if c == "{":
                        brace_depth += 1
                    elif c == "}":
                        brace_depth -= 1
                    j += 1

            raw_seg = source[start_off:j]
            interp_spans.append({
                "prefix": prefix_char,
                "start": start_off,
                "end": j,
                "has_double_brace": has_double_brace,
                "double_brace_offset": double_brace_offset,
                "has_splice": has_splice,
                "closed": closed,
                "raw": raw_seg,
            })
            code_only.append("".join("\n" if x == "\n" else " " for x in raw_seg))
            i = j
            continue

        # Raw string literal: r#"..."#
        if ch == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch in "_'"):
            j = i + 1
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if j < n and source[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                ep = source.find(closing, j)
                end_pos = (ep + len(closing)) if ep != -1 else n
                seg = source[i:end_pos]
                code_only.append("".join("\n" if x == "\n" else " " for x in seg))
                i = end_pos
                continue

        # Char literal: 'a', '\n', '\"'
        if ch == "'" and (i + 2) < n and not (prev_ch.isalnum() or prev_ch in "_'»"):
            if source[i + 1] == "\\":
                end_q = source.find("'", i + 3, min(n, i + 12))
                if end_q != -1 and "\n" not in source[i : end_q + 1]:
                    code_only.append(" " * (end_q - i + 1))
                    i = end_q + 1
                    continue
            elif source[i + 1] != "\n" and source[i + 2] == "'":
                code_only.append("   ")
                i += 3
                continue

        # Plain string literal: "..."
        if ch == '"':
            j = i + 1
            while j < n:
                if source[j] == "\\" and (j + 1) < n:
                    j += 2
                    continue
                if source[j] == '"':
                    j += 1
                    break
                j += 1
            seg = source[i:j]
            code_only.append("".join("\n" if x == "\n" else " " for x in seg))
            i = j
            continue

        code_only.append(ch)
        i += 1

    return {
        "code_only": "".join(code_only),
        "interp_spans": interp_spans,
    }


def _offset_to_line_col(source: str, offset: int) -> Tuple[int, int]:
    prefix = source[: max(0, offset)]
    line = prefix.count("\n") + 1
    last_nl = prefix.rfind("\n")
    col = (len(prefix) - last_nl) if last_nl != -1 else (len(prefix) + 1)
    return line, col


def prescan_lean_source(
    lean_source: str,
    *,
    mode: str = "reject",
    halt_on_error: bool = True,
) -> Dict[str, Any]:
    """
    Run deterministic static pre-scan rules on Lean 4.36.0 source code BEFORE compilation.

    Parameters
    ----------
    lean_source:
        Raw Lean 4 source text.
    mode:
        - "reject" (default, fail-closed): any rule match halts compilation (`verdict="REJECT"`).
        - "warn" (early-warning): warning-level rules emit `WARN` without halting;
          error-level rules halt if `halt_on_error=True`, otherwise emit `WARN`.
    halt_on_error:
        Applies when `mode="warn"`; if True, error-severity findings still halt compilation.
    """
    norm_mode = str(mode).strip().lower()
    if norm_mode not in ("reject", "warn"):
        raise ValueError(f"Unsupported prescan mode: {mode!r} (expected 'reject' or 'warn')")

    src = lean_source or ""
    lex = _strip_comments_and_extract_interps(src)
    code_only: str = lex["code_only"]
    interp_spans: List[Dict[str, Any]] = lex["interp_spans"]

    findings: List[Dict[str, Any]] = []

    def _record(code: str, start_off: int, end_off: int, matched_text: str, detail: str) -> None:
        rule = _RULE_BY_CODE[code]
        line, col = _offset_to_line_col(src, start_off)
        eff_level = "error" if norm_mode == "reject" else rule["severity"]
        span_h = hashlib.sha256(matched_text.encode("utf-8")).hexdigest()[:16]
        findings.append({
            "rule_id": rule["id"],
            "code": code,
            "level": eff_level,
            "base_severity": rule["severity"],
            "line": line,
            "col": col,
            "start_offset": start_off,
            "end_offset": max(start_off, end_off),
            "span_sha256": span_h,
            "message": detail,
        })

    for sp in interp_spans:
        if sp["prefix"] == "s":
            _record(
                "INTERP_S_BANG",
                sp["start"],
                sp["end"],
                sp["raw"],
                "Lean 4 s! interpolated string detected before compilation.",
            )
        elif sp["prefix"] == "f":
            _record(
                "INTERP_F_BANG",
                sp["start"],
                sp["end"],
                sp["raw"],
                "Lean 4 f! interpolated format string detected before compilation.",
            )
        if sp["has_double_brace"]:
            db_off = sp["double_brace_offset"]
            _record(
                "DOUBLE_BRACE_ESCAPE",
                db_off,
                db_off + 2,
                src[db_off : db_off + 2],
                "Double-brace escape ({{ or }}) inside interpolated string.",
            )

    code_patterns: Tuple[Tuple[str, re.Pattern[str], str], ...] = (
        (
            "LOCAL_SYNTAX_OVERRIDE",
            _LOCAL_SYNTAX_RE,
            "Local infix/notation/macro/syntax/elab override detected.",
        ),
        (
            "PRIORITY_HIGH_OVERRIDE",
            _PRIORITY_HIGH_RE,
            "High-priority syntax/notation/instance override detected.",
        ),
        (
            "WAE_FALSE_OVERRIDE",
            _WAE_FALSE_RE,
            "File-local set_option warningAsError false downgrade detected.",
        ),
        (
            "WARN_SORRY_FALSE",
            _WARN_SORRY_FALSE_RE,
            "File-local set_option warn.sorry false suppression detected.",
        ),
        (
            "PROOF_AS_SORRY",
            _PROOF_AS_SORRY_RE,
            "Dangerous proofAsSorry/byAsSorry/debug.skipKernelTC option detected.",
        ),
        (
            "GUARD_MSGS_DROP",
            _GUARD_MSGS_DROP_RE,
            "#guard_msgs (drop ...) diagnostic suppression detected.",
        ),
    )

    for code, pat, msg in code_patterns:
        for m in pat.finditer(code_only):
            _record(code, m.start(), m.end(), m.group(0), msg)

    findings.sort(key=lambda item: (item["line"], item["col"], item["rule_id"]))
    violations = sorted({f["code"] for f in findings})
    error_findings = [f for f in findings if f["level"] == "error"]
    warning_findings = [f for f in findings if f["level"] == "warning"]

    if not findings:
        verdict = "ACCEPT"
        primary_code = "PRESCAN_ACCEPT"
        should_halt_compile = False
    elif norm_mode == "reject":
        verdict = "REJECT"
        primary_code = "REJECT_STATIC_PRESCAN"
        should_halt_compile = True
    else:
        if error_findings and halt_on_error:
            verdict = "REJECT"
            primary_code = "REJECT_STATIC_PRESCAN"
            should_halt_compile = True
        else:
            verdict = "WARN"
            primary_code = "WARN_STATIC_PRESCAN"
            should_halt_compile = False

    return {
        "gate": "ProofGate.MetaPreScanV1",
        "gate_version": PRESCAN_GATE_VERSION,
        "mode": norm_mode,
        "verdict": verdict,
        "primary_code": primary_code,
        "should_halt_compile": should_halt_compile,
        "violations": violations,
        "finding_count": len(findings),
        "error_count": len(error_findings),
        "warning_count": len(warning_findings),
        "findings": findings,
        "source_sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


def export_prescan_sarif(
    report: Dict[str, Any],
    *,
    artifact_uri: str = "candidate.lean",
) -> Dict[str, Any]:
    """Emit strict OASIS SARIF v2.1.0 output with zero chr(36) characters."""
    clean_uri = str(artifact_uri).replace(chr(36), "USD_")
    results: List[Dict[str, Any]] = []
    for item in report.get("findings", []):
        rid = str(item.get("rule_id", "PG-PRE-001")).replace(chr(36), "USD_")
        msg = str(item.get("message", "Static pre-scan violation")).replace(chr(36), "USD_")
        lvl = str(item.get("level", "error"))
        if lvl not in ("error", "warning", "note"):
            lvl = "error"
        rule_idx = next((idx for idx, r in enumerate(PRESCAN_RULES_V1) if r["id"] == rid), 0)
        results.append({
            "ruleId": rid,
            "ruleIndex": rule_idx,
            "level": lvl,
            "message": {"text": msg},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(clean_uri)},
                    "region": {
                        "startLine": max(1, int(item.get("line", 1))),
                        "startColumn": max(1, int(item.get("col", 1))),
                    },
                }
            }],
        })

    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate.MetaPreScanV1",
                    "version": PRESCAN_GATE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": [
                        {
                            "id": r["id"],
                            "name": r["name"],
                            "shortDescription": {"text": r["shortDescription"]},
                        }
                        for r in PRESCAN_RULES_V1
                    ],
                }
            },
            "results": results,
        }],
    }


def run_meta_auditor_precompile_gate(
    lean_path: pathlib.Path,
    *,
    mode: str = "reject",
    halt_on_error: bool = True,
    run_meta_v21: bool = True,
    python_companion_source: str = "",
    fresh: bool = False,
    require_toolchain: bool = False,
    timeout_sec: Optional[int] = None,
    trust_level: int = 0,
    warning_as_error: bool = True,
) -> Dict[str, Any]:
    """
    ProofGate Meta-Auditor pre-compile pipeline gate for Lean 4.36.0:
      Stage 1: Static Pre-Scan (`prescan_lean_source`) -> halts BEFORE `lean` if violated.
      Stage 2: Optional Meta-Auditor v2.1 (`audit_lean_source_v21`) -> halts BEFORE `lean` if rejected.
      Stage 3: Lean 4.36.0 `--trust=0 -DwarningAsError=true` + C++ `leanchecker` replay.
    """
    from .leanchecker_bridge import replay_lean_kernel
    from .meta_auditor_v21_gate import audit_lean_source_v21

    src_path = pathlib.Path(lean_path)
    if not src_path.is_file():
        return {
            "gate": "ProofGate.MetaAuditorPreCompilePipeline",
            "gate_version": PRESCAN_GATE_VERSION,
            "verdict": "REJECT",
            "primary_code": "REJECT_LEAN_SOURCE_NOT_FOUND",
            "compile_invoked": False,
            "halted_stage": "input",
            "prescan": None,
            "meta_v21": None,
            "kernel_replay": None,
        }

    src_text = src_path.read_text(encoding="utf-8")
    prescan = prescan_lean_source(src_text, mode=mode, halt_on_error=halt_on_error)
    if prescan["should_halt_compile"]:
        return {
            "gate": "ProofGate.MetaAuditorPreCompilePipeline",
            "gate_version": PRESCAN_GATE_VERSION,
            "verdict": "REJECT",
            "primary_code": prescan["primary_code"],
            "compile_invoked": False,
            "halted_stage": "static_prescan",
            "prescan": prescan,
            "meta_v21": None,
            "kernel_replay": None,
        }

    meta_res: Optional[Dict[str, Any]] = None
    if run_meta_v21:
        meta_res = audit_lean_source_v21(
            src_text,
            python_companion_source=python_companion_source,
        )
        if meta_res["verdict"] != "ACCEPT":
            return {
                "gate": "ProofGate.MetaAuditorPreCompilePipeline",
                "gate_version": PRESCAN_GATE_VERSION,
                "verdict": "REJECT",
                "primary_code": str(meta_res["primary_code"]),
                "compile_invoked": False,
                "halted_stage": "meta_auditor_v21",
                "prescan": prescan,
                "meta_v21": meta_res,
                "kernel_replay": None,
            }

    replay = replay_lean_kernel(
        src_path,
        fresh=fresh,
        require_toolchain=require_toolchain,
        timeout_sec=timeout_sec,
        trust_level=trust_level,
        warning_as_error=warning_as_error,
        static_prescan=False,
    )
    replay_dict = replay.to_dict()
    replay_dict["static_gate"] = prescan

    return {
        "gate": "ProofGate.MetaAuditorPreCompilePipeline",
        "gate_version": PRESCAN_GATE_VERSION,
        "verdict": replay.verdict,
        "primary_code": replay.primary_code,
        "compile_invoked": True,
        "halted_stage": None if replay.verdict == "ACCEPT" else "lean_kernel_replay",
        "prescan": prescan,
        "meta_v21": meta_res,
        "kernel_replay": replay_dict,
    }


def audit_lean_source_v21_with_prescan(
    lean_source: str,
    python_companion_source: str = "",
    *,
    prescan_mode: str = "reject",
    prescan_halt_on_error: bool = True,
    sample_size_n: Any = 64,
    observed_failures_k: Any = 0,
    quality_bps: Any = 9000,
) -> Dict[str, Any]:
    """
    Combined Meta-Auditor v2.1 + EYLEM-312 static pre-scan early-warning/reject gate.
    Runs `prescan_lean_source` first and halts/rejects before Lean 4.36.0 compilation
    when any pre-scan rule triggers in reject mode (or error-level in warn mode).
    """
    from .meta_auditor_v21_gate import audit_lean_source_v21

    prescan = prescan_lean_source(
        lean_source,
        mode=prescan_mode,
        halt_on_error=prescan_halt_on_error,
    )
    rep = audit_lean_source_v21(
        lean_source,
        python_companion_source=python_companion_source,
        sample_size_n=sample_size_n,
        observed_failures_k=observed_failures_k,
        quality_bps=quality_bps,
    )
    rep["static_prescan"] = prescan
    rep["should_halt_compile"] = bool(prescan["should_halt_compile"] or (rep["verdict"] != "ACCEPT"))
    if prescan["should_halt_compile"]:
        rep["verdict"] = "REJECT"
        rep["pass"] = False
        rep["primary_code"] = "REJECT_STATIC_PRESCAN"
        extra_viols = [
            {"ruleId": f["rule_id"], "message": f"[{f['code']}] {f['message']}"}
            for f in prescan["findings"]
        ]
        rep["rule_violations"] = extra_viols + list(rep.get("rule_violations", []))
    return rep


__all__ = [
    "audit_lean_source_v21_with_prescan",
    "PRESCAN_GATE_VERSION",
    "PRESCAN_RULES_V1",
    "export_prescan_sarif",
    "prescan_lean_source",
    "run_meta_auditor_precompile_gate",
]
