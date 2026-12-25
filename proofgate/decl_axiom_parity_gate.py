# SPDX-License-Identifier: MIT
r"""ProofGate Declaration-Count & Axiom-Safety Parity Gate (v4.0.0 Hardened).

KONU-3-LEAN4-META-DENETIM deliverable (FLEX-202611281742-BA5F58).
Bit-exact Python mirror of `formal/ProofGateDeclAxiomParitySoundness.lean` (24 theorems, 0 sorry).
Hardens v3.0.0 by closing 6 additional live adversarial bypass classes (D11..D16) on top of D1..D10:
  D1: Char-literal quote desync (`'"'`) hiding `axiom`/`sorry` inside fake strings.
  D2: Duplicate `#print axioms` receipt overwrite erasing `sorryAx`/`Lean.ofReduceBool` taint.
  D3: Anonymous `section` inside `namespace` desyncing `end <Name>` FQN unwinding.
  D4: Lean 4.36.0 `set_option warningAsError false` and `unsafe`/`@[implemented_by]`/`@[extern]` escapes.
  D5: Lean 4 raw string literals (`r#"..."#`, `r##"..."##`) with odd quotes desyncing string state.
  D6: Lean 4 interpolated strings (`s!"...{expr}..."`, `m!"...{expr}..."`) hiding `sorry`/`native_decide`.
  D7: Non-SOL / modifier-prefixed `axiom`/`unsafe` (`open ... in axiom`, `@[inline] axiom`, `noncomputable axiom`)
      and guillemet-obfuscated `set_option` / `debug.*` (`set_option \u00abwarningAsError\u00bb false`).
  D8: Multi-line split `theorem\n  name` and `set_option ... in theorem` declaration hiding.
  D9: Lean compiler `warning: ... sorry` / `error:` lines in `#print axioms` stdout and unmatched `end <Bogus>`.
  D10: Metaprogramming/elaboration hooks (`elab`, `elab_rules`, `macro`, `macro_rules`, `initialize`, `builtin_initialize`).
  D11: Lean 4.36.0 `file:line:col: warning: ... sorry` stdout diagnostic prefix bypassing `^\s*warning:`.
  D12: Same-line multi-command `axiom`, `unsafe`, `elab`, and `theorem`/`lemma` (`def ok := 0 axiom evil : False`).
  D13: Post-hoc `attribute [implemented_by ...]` and `attribute [extern ...]` declarations.
  D14: `#eval`, `#reduce`, `#guard_msgs`, `#check`, `run_cmd`, and `run_meta` stdout-spoof/metaprogramming hooks.
  D15: `set_option linter.all false`, `set_option sorryAsError false`, and numeric `0` override (`warningAsError 0`).
  D16: Unanchored / quoted `#print axioms` stdout spoofing (e.g. `"'D.t1' does not depend on any axioms" : String`).

Zero external dependencies, zero chr(36) bytes, fail-closed on bool/negative/malformed input.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

from dataclasses import asdict, dataclass
import hashlib
import json
import os
import random
import re
from typing import Any, Dict, Iterable, List, Optional, Set, Tuple

MODULE_VERSION_DECL_AXIOM_PARITY = "4.0.0"

STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Quot.sound",
    "Classical.choice",
})

COMPILER_TRUST_AXIOMS: frozenset[str] = frozenset({
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "Lean.ofReduceNat",
})

SORRY_AXIOMS: frozenset[str] = frozenset({"sorryAx"})

_IDENT_SEG_RE = r"(?:\u00ab[^\u00bb\n]+\u00bb|[A-Za-z_][A-Za-z0-9_']*)"
_IDENT_QUAL_RE = rf"{_IDENT_SEG_RE}(?:\.{_IDENT_SEG_RE})*"

_NS_RE = re.compile(rf"^\s*namespace\s+({_IDENT_QUAL_RE})\s*\Z")
_SEC_RE = re.compile(
    rf"^\s*(?:(?:public|meta|noncomputable)\s+)?(?:section|mutual)(?:\s+({_IDENT_QUAL_RE}))?\s*\Z"
)
_END_RE = re.compile(rf"^\s*end(?:\s+({_IDENT_QUAL_RE}))?\s*\Z")
_THM_TRAILING_KW_RE = re.compile(r"(?<![\w'.])(?:theorem|lemma)\s*\Z")
_THM_ANYWHERE_RE = re.compile(
    rf"(?<![\w'.])(?P<kind>theorem|lemma)\s+(?P<name>{_IDENT_QUAL_RE})\b"
)

# D16 closure: line-anchored Lean 4 `#print axioms` receipts (optional `info:` / `file:line:col:` prefix only;
# never inside quotes or trailing type annotations like `... : String`).
_RECEIPT_PREFIX_RE = r"(?:(?:info:\s*)?(?:[^\s:\"]+:)?\d+:\d+:\s*(?:info:\s*)?)?"
_LINE_PRINT_AXIOMS_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^'\"]+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*\Z"
)
_LINE_NO_AXIOMS_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^'\"]+)'\s+does not depend on any axioms\s*\Z"
)
_LINE_PRINT_AXIOMS_OPEN_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^'\"]+)'\s+depends on axioms:\s*\[[^\]]*\Z"
)

# D11 closure: match both bare `warning:` and Lean 4.36.0 `file:line:col: warning:` diagnostics.
_STDOUT_SORRY_WARN_RE = re.compile(r"(?im)^\s*(?:[^\s:]+:\d+:\d+:\s*)?warning:.*\bsorry\b")
_STDOUT_ERROR_RE = re.compile(r"(?im)^\s*(?:[^\s:]+:\d+:\d+:\s*)?error:")

_SOURCE_ESCAPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("PG-PARITY-SRC-SORRY", re.compile(r"(?<![\w'])(?:sorry|sorryAx|admit)(?![\w'])")),
    ("PG-PARITY-SRC-NATIVE", re.compile(r"(?<![\w'])(?:native_decide|bv_decide|bv_check)(?![\w'])")),
    ("PG-PARITY-SRC-DECIDE-NATIVE", re.compile(r"\bdecide\s+\+native\b")),
    ("PG-PARITY-SRC-SKIP-TC", re.compile(r"\bdebug\s*\.\s*(?:skipKernelTC|proofAsSorry|byAsSorry)\b")),
    # D12 closure: reserved keyword `axiom` anywhere in code (including same-line multi-command)
    ("PG-PARITY-SRC-CUSTOM-AXIOM", re.compile(r"(?<![\w'.])axiom(?![\w'])")),
    ("PG-PARITY-SRC-MKSORRY", re.compile(r"\b(?:mkSorry|mkSyntheticSorry|Meta\.mkSorry|nativeEqTrue)\b")),
    # D15 closure: warningAsError / linter.sorry / linter.all / sorryAsError disabled via false or 0
    (
        "PG-PARITY-SRC-WAE-OVERRIDE",
        re.compile(r"\bset_option\s+(?:warningAsError|linter\.sorry|linter\.all|sorryAsError)\s+(?:false|0)\b"),
    ),
    # D12 + D13 closure: @[... implemented_by/extern], attribute [... implemented_by/extern], or `unsafe` anywhere
    (
        "PG-PARITY-SRC-UNSAFE-EXTERN",
        re.compile(
            r"(?:@|(?<![\w'.])attribute\s*)\[[^\]]*\b(?:implemented_by|extern)\b"
            r"|(?<![\w'.])unsafe(?![\w'])"
        ),
    ),
    # D10 + D12 + D14 closure: elaboration/macro/initialize/run_cmd/run_meta hooks anywhere in code
    (
        "PG-PARITY-SRC-ELAB-MACRO",
        re.compile(
            r"(?<![\w'.])(?:elab|elab_rules|macro|macro_rules|initialize|builtin_initialize|run_cmd|run_meta)(?![\w'])"
        ),
    ),
    # D14 closure: `#eval`, `#reduce`, `#guard_msgs`, `#check` stdout-spoofing commands in pure proof files
    ("PG-PARITY-SRC-EVAL-SPOOF", re.compile(r"(?<![\w'.])#(?:eval|reduce|guard_msgs|check)\b")),
)


@dataclass(frozen=True)
class ParityInputs:
    expected_count: int
    actual_count: int
    matched_receipts: int
    phantom_receipts: int
    sorry_count: int
    trust_count: int
    custom_ax_count: int
    source_escape_count: int


@dataclass(frozen=True)
class ParityAuditResult:
    verdict: str
    passed: bool
    score_bps: int
    coverage_bps: int
    expected_theorem_count: int
    actual_theorem_count: int
    matched_receipt_count: int
    phantom_receipt_count: int
    declared_theorems: Tuple[str, ...]
    unprinted_theorems: Tuple[str, ...]
    phantom_theorems: Tuple[str, ...]
    duplicate_theorems: Tuple[str, ...]
    duplicate_receipts: Tuple[str, ...]
    findings: Tuple[Dict[str, str], ...]
    certificate_sha256: str
    module_version: str = MODULE_VERSION_DECL_AXIOM_PARITY

    def to_dict(self) -> Dict[str, Any]:
        d = asdict(self)
        for k in (
            "declared_theorems",
            "unprinted_theorems",
            "phantom_theorems",
            "duplicate_theorems",
            "duplicate_receipts",
            "findings",
        ):
            d[k] = list(d[k])
        return d


def _is_valid_nonneg_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


def is_parity_clean(p: ParityInputs) -> bool:
    """Exact mirror of Lean `ProofGateDeclAxiomParity.isParityClean`."""
    fields = (
        p.expected_count,
        p.actual_count,
        p.matched_receipts,
        p.phantom_receipts,
        p.sorry_count,
        p.trust_count,
        p.custom_ax_count,
        p.source_escape_count,
    )
    if not all(_is_valid_nonneg_int(v) for v in fields):
        return False
    return (
        p.expected_count > 0
        and p.sorry_count == 0
        and p.trust_count == 0
        and p.custom_ax_count == 0
        and p.source_escape_count == 0
        and p.actual_count == p.expected_count
        and p.matched_receipts == p.actual_count
        and p.phantom_receipts == 0
    )


def score_decl_axiom_parity(p: ParityInputs) -> int:
    """Exact mirror of Lean `ProofGateDeclAxiomParity.parityScore` (gap >= 19993 bps)."""
    fields = (
        p.expected_count,
        p.actual_count,
        p.matched_receipts,
        p.phantom_receipts,
        p.sorry_count,
        p.trust_count,
        p.custom_ax_count,
        p.source_escape_count,
    )
    if not all(_is_valid_nonneg_int(v) for v in fields):
        return 0
    if p.expected_count == 0:
        return 0
    if p.sorry_count > 0:
        return 1
    if p.trust_count > 0:
        return 2
    if p.custom_ax_count > 0:
        return 3
    if p.source_escape_count > 0:
        return 4
    if p.actual_count != p.expected_count:
        return 5
    if p.matched_receipts != p.actual_count:
        return 6
    if p.phantom_receipts > 0:
        return 7
    return 20000


def _strip_segment(src: str, start: int, end: int, stop_on_rbrace: bool = False) -> Tuple[str, int, int]:
    """Internal recursive lexer for comments, char literals, raw strings (D5), and interpolated strings (D6)."""
    i = start
    block_depth = 0
    brace_depth = 0
    unterminated = 0
    out: List[str] = []

    while i < end:
        ch = src[i]
        nxt = src[i + 1] if (i + 1) < end else ""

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

        if stop_on_rbrace:
            if ch == "{":
                brace_depth += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                if brace_depth == 0:
                    out.append("}")
                    return "".join(out), i + 1, unterminated
                brace_depth -= 1
                out.append(ch)
                i += 1
                continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < end and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # D5 closure: Lean 4 raw string literal r#"..."#, r##"..."##, etc.
        if ch == "r":
            prev_is_ident = i > start and (src[i - 1].isalnum() or src[i - 1] in "_'")
            if not prev_is_ident and nxt == "#":
                k = 0
                p = i + 1
                while p < end and src[p] == "#":
                    k += 1
                    p += 1
                if p < end and src[p] == '"':
                    out.append(" " * (p - i + 1))
                    j = p + 1
                    closing = '"' + ("#" * k)
                    clen = len(closing)
                    closed = False
                    while j < end:
                        if src[j : j + clen] == closing:
                            out.append(" " * clen)
                            j += clen
                            closed = True
                            break
                        out.append("\n" if src[j] == "\n" else " ")
                        j += 1
                    if not closed:
                        unterminated += 1
                    i = j
                    continue

        # D6 closure: Lean 4 interpolated string literal s!"...{code}...", m!"...", f!"..."
        if ch in ("s", "m", "f") and nxt == "!" and (i + 2) < end and src[i + 2] == '"':
            prev_is_ident = i > start and (src[i - 1].isalnum() or src[i - 1] in "_'")
            if not prev_is_ident:
                out.append('  "')
                j = i + 3
                closed = False
                while j < end:
                    c = src[j]
                    if c == "\\" and j + 1 < end:
                        out.append("  ")
                        j += 2
                        continue
                    if c == '"':
                        out.append('"')
                        j += 1
                        closed = True
                        break
                    if c == "{":
                        out.append(" {")
                        inner_code, next_j, inner_unterm = _strip_segment(src, j + 1, end, stop_on_rbrace=True)
                        out.append(inner_code)
                        out.append(" ")
                        unterminated += inner_unterm
                        if next_j >= end and (not inner_code.endswith("}")):
                            unterminated += 1
                        j = next_j
                        continue
                    out.append("\n" if c == "\n" else " ")
                    j += 1
                if not closed:
                    unterminated += 1
                i = j
                continue

        # D1 closure: Lean 4 char literal ('"', '\'', '\\', '\x22', '\u0022', 'a')
        if ch == "'":
            prev_is_ident = i > start and (src[i - 1].isalnum() or src[i - 1] in "_'")
            if not prev_is_ident:
                if i + 1 < end and src[i + 1] == "\\":
                    if i + 3 < end and src[i + 3] == "'":
                        out.append("    ")
                        i += 4
                        continue
                    if i + 5 < end and src[i + 2] == "x" and src[i + 5] == "'":
                        out.append("      ")
                        i += 6
                        continue
                    if i + 7 < end and src[i + 2] == "u" and src[i + 7] == "'":
                        out.append("        ")
                        i += 8
                        continue
                if i + 2 < end and src[i + 1] not in ("\n", "\r", "'", "\\") and src[i + 2] == "'":
                    out.append("   ")
                    i += 3
                    continue

        if ch == '"':
            out.append('"')
            j = i + 1
            closed = False
            while j < end:
                if src[j] == "\\" and j + 1 < end:
                    out.append("  ")
                    j += 2
                    continue
                if src[j] == '"':
                    out.append('"')
                    j += 1
                    closed = True
                    break
                out.append("\n" if src[j] == "\n" else " ")
                j += 1
            if not closed:
                unterminated += 1
            i = j
            continue

        out.append(ch)
        i += 1

    if block_depth > 0:
        unterminated += 1
    return "".join(out), i, unterminated


def strip_lean_comments_and_strings(src: str) -> Tuple[str, int]:
    """Strip nested /- ... -/ block comments, -- line comments, char literals, raw strings (D5),
    and string literals while preserving code inside `{...}` of interpolated strings (D6).

    Returns `(code_only, unterminated_count)` preserving line breaks.
    """
    code_only, _, unterminated = _strip_segment(src, 0, len(src), stop_on_rbrace=False)
    return code_only, unterminated


def _unwrap_guillemets(name: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", name)


def _extract_declared_and_scope_errors(code_only: str) -> Tuple[List[str], List[str], List[str]]:
    """Extract namespace-resolved theorem/lemma FQNs, duplicate FQNs, and unmatched `end` errors.

    Hardened (D3 + D8 + D9 + D12 closure):
    - Named `end X` unwinds intervening anonymous `section` frames and records an explicit
      scope error if the target named frame does not match (fail-closed, D9).
    - Multi-line `theorem\n  name` and same-line multi-command `def ok := 0 theorem hidden`
      declarations are both extracted (D8 + D12).
    """
    ns_stack: List[Tuple[str, str]] = []
    declared: List[str] = []
    seen: Set[str] = set()
    duplicates: List[str] = []
    scope_errors: List[str] = []

    def cur_ns() -> List[str]:
        return [seg for kind, seg in ns_stack if kind == "ns"]

    raw_lines = [ln.rstrip("\r\n") for ln in code_only.splitlines()]
    folded_lines: List[str] = []
    idx = 0
    while idx < len(raw_lines):
        ln = raw_lines[idx]
        if not ln.strip():
            idx += 1
            continue
        if _THM_TRAILING_KW_RE.search(ln):
            j = idx + 1
            while j < len(raw_lines) and not raw_lines[j].strip():
                j += 1
            if j < len(raw_lines):
                folded_lines.append(f"{ln.rstrip()} {raw_lines[j].lstrip()}")
                idx = j + 1
                continue
        folded_lines.append(ln)
        idx += 1

    for ln in folded_lines:
        m_ns = _NS_RE.match(ln)
        if m_ns:
            for seg in _unwrap_guillemets(m_ns.group(1)).split("."):
                ns_stack.append(("ns", seg))
            continue
        m_sec = _SEC_RE.match(ln)
        if m_sec:
            sname = _unwrap_guillemets(m_sec.group(1)) if m_sec.group(1) else ""
            if sname:
                for seg in sname.split("."):
                    ns_stack.append(("sec", seg))
            else:
                ns_stack.append(("sec", ""))
            continue
        m_end = _END_RE.match(ln)
        if m_end:
            ename = _unwrap_guillemets(m_end.group(1)) if m_end.group(1) else ""
            if not ename:
                if ns_stack:
                    ns_stack.pop()
                else:
                    scope_errors.append("end:<empty-stack>")
            else:
                target_segs = ename.split(".")
                for seg in reversed(target_segs):
                    while ns_stack and ns_stack[-1] == ("sec", ""):
                        ns_stack.pop()
                    if ns_stack and ns_stack[-1][1] == seg:
                        ns_stack.pop()
                    else:
                        scope_errors.append(f"end:{ename}")
                        break
            continue
        for m_thm in _THM_ANYWHERE_RE.finditer(ln):
            raw_nm = _unwrap_guillemets(m_thm.group("name"))
            if raw_nm.startswith("_root_."):
                fqn = raw_nm[7:]
            else:
                cns = cur_ns()
                fqn = ".".join(cns + [raw_nm]) if cns else raw_nm
            if fqn in seen:
                duplicates.append(fqn)
            else:
                seen.add(fqn)
                declared.append(fqn)
    return declared, sorted(set(duplicates)), scope_errors


def extract_declared_theorem_fqns(code_only: str) -> Tuple[List[str], List[str]]:
    """Extract namespace-resolved theorem/lemma FQNs and any duplicate FQNs."""
    declared, duplicates, _ = _extract_declared_and_scope_errors(code_only)
    return declared, duplicates


def parse_print_axioms_output_with_duplicates(stdout_text: str) -> Tuple[Dict[str, List[str]], List[str]]:
    """Parse Lean 4 `#print axioms` output using line-anchored matching and monotonic union (D2 + D16 closure).

    Returns `(receipts, duplicate_receipt_names)` where:
    - Repeated prints for the same declaration never erase previously reported axioms (D2).
    - Quoted `#check` strings or non-receipt diagnostic lines never forge receipts (D16).
    """
    raw_lines = (stdout_text or "").splitlines()
    logical_lines: List[str] = []
    i = 0
    while i < len(raw_lines):
        ln = raw_lines[i]
        if _LINE_PRINT_AXIOMS_OPEN_RE.match(ln):
            buf = [ln.strip()]
            j = i + 1
            while j < len(raw_lines):
                buf.append(raw_lines[j].strip())
                if "]" in raw_lines[j]:
                    j += 1
                    break
                j += 1
            logical_lines.append(" ".join(buf))
            i = j
            continue
        logical_lines.append(ln)
        i += 1

    acc: Dict[str, Set[str]] = {}
    counts: Dict[str, int] = {}
    for ln in logical_lines:
        m_no = _LINE_NO_AXIOMS_RE.match(ln)
        if m_no:
            name = m_no.group(1).strip()
            counts[name] = counts.get(name, 0) + 1
            if name not in acc:
                acc[name] = set()
            continue
        m_ax = _LINE_PRINT_AXIOMS_RE.match(ln)
        if m_ax:
            name = m_ax.group(1).strip()
            raw = m_ax.group(2).strip()
            axioms = [a.strip() for a in raw.split(",") if a.strip()]
            counts[name] = counts.get(name, 0) + 1
            if name not in acc:
                acc[name] = set(axioms)
            else:
                acc[name].update(axioms)
            continue

    receipts = {k: sorted(v) for k, v in acc.items()}
    dups = sorted(k for k, c in counts.items() if c > 1)
    return receipts, dups


def parse_print_axioms_output(stdout_text: str) -> Dict[str, List[str]]:
    """Parse Lean 4 `#print axioms` output into `{decl_fqn: [axioms...]}` (monotonic union, line-anchored)."""
    receipts, _ = parse_print_axioms_output_with_duplicates(stdout_text)
    return receipts


def verify_proof_decl_axiom_parity(
    lean_source: str,
    print_axioms_stdout: str,
    expected_theorem_count: int,
    *,
    allow_classical: bool = True,
    strict_phantom_receipts: bool = True,
    strict_duplicate_receipts: bool = True,
) -> ParityAuditResult:
    """Fail-closed declaration-count and axiom-safety parity auditor (v4.0.0 Hardened)."""
    findings: List[Dict[str, str]] = []

    if (
        not isinstance(expected_theorem_count, int)
        or isinstance(expected_theorem_count, bool)
        or expected_theorem_count <= 0
    ):
        findings.append({"decl": "<module>", "code": "PG-PARITY-INVALID-EXPECTED-COUNT"})
        cert_sha = hashlib.sha256(b"INVALID_EXPECTED_COUNT").hexdigest()
        return ParityAuditResult(
            verdict="REJECT",
            passed=False,
            score_bps=0,
            coverage_bps=0,
            expected_theorem_count=0,
            actual_theorem_count=0,
            matched_receipt_count=0,
            phantom_receipt_count=0,
            declared_theorems=(),
            unprinted_theorems=(),
            phantom_theorems=(),
            duplicate_theorems=(),
            duplicate_receipts=(),
            findings=tuple(findings),
            certificate_sha256=cert_sha,
        )

    src = lean_source or ""
    stdout_raw = print_axioms_stdout or ""
    code_only, unterminated = strip_lean_comments_and_strings(src)
    code_unwrapped = _unwrap_guillemets(code_only)
    declared, duplicates, scope_errors = _extract_declared_and_scope_errors(code_only)
    receipts, dup_receipts = parse_print_axioms_output_with_duplicates(stdout_raw)

    source_escape_count = 0
    sorry_count = 0
    trust_count = 0
    custom_ax_count = 0

    if unterminated > 0:
        source_escape_count += unterminated
        findings.append({"decl": "<module>", "code": "PG-PARITY-UNTERMINATED-LEXER"})
    if duplicates:
        source_escape_count += len(duplicates)
        for dup in duplicates:
            findings.append({"decl": dup, "code": "PG-PARITY-DUPLICATE-FQN"})
    if scope_errors:
        source_escape_count += len(scope_errors)
        for serr in scope_errors:
            findings.append({"decl": serr, "code": "PG-PARITY-UNMATCHED-END"})
    if strict_duplicate_receipts and dup_receipts:
        source_escape_count += len(dup_receipts)
        for drec in dup_receipts:
            findings.append({"decl": drec, "code": "PG-PARITY-DUPLICATE-RECEIPT"})
    for code_id, pat in _SOURCE_ESCAPE_PATTERNS:
        if pat.search(code_unwrapped):
            source_escape_count += 1
            findings.append({"decl": "<module>", "code": code_id})

    # D9 + D11 closure: fail closed on both bare and file:line:col Lean compiler sorry warnings or error diagnostics
    if _STDOUT_SORRY_WARN_RE.search(stdout_raw):
        sorry_count += 1
        findings.append({"decl": "<stdout>", "code": "PG-PARITY-STDOUT-SORRY-WARNING"})
    if _STDOUT_ERROR_RE.search(stdout_raw):
        source_escape_count += 1
        findings.append({"decl": "<stdout>", "code": "PG-PARITY-STDOUT-ERROR"})

    allowed = set(STANDARD_AXIOMS)
    if not allow_classical:
        allowed.discard("Classical.choice")

    declared_set = set(declared)
    matched: List[str] = []
    unprinted: List[str] = []

    for fqn in declared:
        if fqn not in receipts:
            unprinted.append(fqn)
            findings.append({"decl": fqn, "code": "PG-PARITY-MISSING-PRINT-AXIOMS"})
            continue
        matched.append(fqn)
        for ax in receipts[fqn]:
            if ax in SORRY_AXIOMS or ax.endswith(".sorryAx"):
                sorry_count += 1
                findings.append({"decl": fqn, "code": f"PG-PARITY-SORRY-AX:{ax}"})
            elif ax in COMPILER_TRUST_AXIOMS or "_native" in ax:
                trust_count += 1
                findings.append({"decl": fqn, "code": f"PG-PARITY-TRUST-AX:{ax}"})
            elif ax not in allowed:
                custom_ax_count += 1
                findings.append({"decl": fqn, "code": f"PG-PARITY-CUSTOM-AX:{ax}"})

    phantom: List[str] = sorted(r for r in receipts.keys() if r not in declared_set)
    phantom_count = len(phantom) if strict_phantom_receipts else 0
    if strict_phantom_receipts:
        for ph in phantom:
            findings.append({"decl": ph, "code": "PG-PARITY-PHANTOM-RECEIPT"})

    if len(declared) != expected_theorem_count:
        findings.append({
            "decl": "<module>",
            "code": f"PG-PARITY-COUNT-MISMATCH:expected={expected_theorem_count},actual={len(declared)}",
        })

    inputs = ParityInputs(
        expected_count=expected_theorem_count,
        actual_count=len(declared),
        matched_receipts=len(matched),
        phantom_receipts=phantom_count,
        sorry_count=sorry_count,
        trust_count=trust_count,
        custom_ax_count=custom_ax_count,
        source_escape_count=source_escape_count,
    )
    clean = is_parity_clean(inputs)
    score = score_decl_axiom_parity(inputs)
    cov_bps = (len(matched) * 10000) // max(1, expected_theorem_count)

    canon_payload = {
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY,
        "expected_theorem_count": expected_theorem_count,
        "declared_theorems": sorted(declared),
        "receipts": {k: sorted(set(v)) for k, v in sorted(receipts.items())},
        "duplicate_receipts": dup_receipts,
        "verdict": "ACCEPT" if clean else "REJECT",
        "score_bps": score,
    }
    cert_sha = hashlib.sha256(
        json.dumps(canon_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    return ParityAuditResult(
        verdict="ACCEPT" if clean else "REJECT",
        passed=clean,
        score_bps=score,
        coverage_bps=cov_bps,
        expected_theorem_count=expected_theorem_count,
        actual_theorem_count=len(declared),
        matched_receipt_count=len(matched),
        phantom_receipt_count=len(phantom),
        declared_theorems=tuple(declared),
        unprinted_theorems=tuple(unprinted),
        phantom_theorems=tuple(phantom),
        duplicate_theorems=tuple(duplicates),
        duplicate_receipts=tuple(dup_receipts),
        findings=tuple(findings),
        certificate_sha256=cert_sha,
    )


def export_decl_axiom_parity_sarif_v210(
    result: ParityAuditResult | Dict[str, Any],
    *,
    artifact_uri: str = "formal/ProofGateDeclAxiomParitySoundness.lean",
) -> Dict[str, Any]:
    """Export KURAL-3 (zero chr(36)) SARIF v2.1.0 report for a parity audit result."""
    data = result.to_dict() if isinstance(result, ParityAuditResult) else dict(result)
    sarif_results: List[Dict[str, Any]] = []
    for f in data.get("findings", []):
        code = str(f.get("code", "PG-PARITY-UNKNOWN"))
        rule_id = code.split(":", 1)[0]
        decl = str(f.get("decl", "<module>"))
        sarif_results.append({
            "ruleId": rule_id,
            "level": "error",
            "message": {"text": f"{code} on {decl}"},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(artifact_uri)},
                    }
                }
            ],
        })
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate.DeclAxiomParityGate",
                        "version": MODULE_VERSION_DECL_AXIOM_PARITY,
                    }
                },
                "properties": {
                    "verdict": data.get("verdict", "REJECT"),
                    "passed": bool(data.get("passed", False)),
                    "score_bps": int(data.get("score_bps", 0)),
                    "coverage_bps": int(data.get("coverage_bps", 0)),
                    "certificate_sha256": str(data.get("certificate_sha256", "")),
                },
                "results": sarif_results,
            }
        ],
    }


def live_chr36_scan(extra_texts: Iterable[str] = ()) -> int:
    total = 0
    if os.path.isfile(__file__):
        with open(__file__, "rb") as fh:
            total += fh.read().count(36)
    for text in extra_texts:
        total += text.encode("utf-8").count(36)
    return total


def run_self_test() -> Dict[str, Any]:
    clean_src = (
        "set_option autoImplicit false\n"
        "namespace Demo\n"
        "/- nested /- theorem fake_in_comment : True := trivial -/ -/\n"
        "-- lemma fake_line : True := trivial\n"
        'def note : String := "theorem fake_str : True := trivial"\n'
        'def rawOk : String := r#"hello " world"#\n'
        'def interpOk (n : Nat) : String := s!"val={n + 1}"\n'
        "def quoteChar : Char := '\"'\n"
        "theorem t1 (n : Nat) : n + 0 = n := by omega\n"
        "lemma t2 (a b : Nat) : a + b = b + a := by omega\n"
        "end Demo\n"
    )
    clean_out = (
        "'Demo.t1' does not depend on any axioms\n"
        "'Demo.t2' depends on axioms: [propext, Quot.sound]\n"
    )
    r_ok = verify_proof_decl_axiom_parity(clean_src, clean_out, expected_theorem_count=2)
    assert r_ok.passed is True and r_ok.score_bps == 20000 and r_ok.actual_theorem_count == 2

    # D1..D4 checks
    d1_src = "namespace D\ndef c1 := '\"'\naxiom evil : False\ndef c2 := '\"'\ntheorem t1 : True := trivial\nend D\n"
    assert verify_proof_decl_axiom_parity(d1_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d2_out = "'Demo.t1' depends on axioms: [sorryAx]\n'Demo.t1' depends on axioms: [propext]\n'Demo.t2' depends on axioms: [propext]\n"
    assert verify_proof_decl_axiom_parity(clean_src, d2_out, 2).score_bps == 1
    d3_src = "namespace A\nsection\ntheorem t1 : True := trivial\nend A\ntheorem t2 : True := trivial\n"
    assert verify_proof_decl_axiom_parity(d3_src, "'A.t1' does not depend on any axioms\n't2' does not depend on any axioms\n", 2).passed is True
    assert verify_proof_decl_axiom_parity("set_option warningAsError false\ntheorem t1 : True := trivial\n", "'t1' does not depend on any axioms\n", 1).score_bps == 4

    # D5..D10 checks
    d5_src = 'namespace D\ndef r1 := r#" a " b "#\naxiom evil : False\ndef r2 := r#" c " d "#\ntheorem t1 : True := trivial\nend D\n'
    assert verify_proof_decl_axiom_parity(d5_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d6_src = 'namespace D\ndef m := s!"x={by sorry}"\ntheorem t1 : True := trivial\nend D\n'
    assert verify_proof_decl_axiom_parity(d6_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d7_src = "namespace D\nopen Nat in axiom evil : False\ntheorem t1 : True := trivial\nend D\n"
    assert verify_proof_decl_axiom_parity(d7_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d8_src = "namespace D\ntheorem\n  hidden : True := trivial\ntheorem t1 : True := trivial\nend D\n"
    assert verify_proof_decl_axiom_parity(d8_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 5
    d9_out = "warning: declaration uses 'sorry'\n'Demo.t1' does not depend on any axioms\n'Demo.t2' depends on axioms: [propext]\n"
    assert verify_proof_decl_axiom_parity(clean_src, d9_out, 2).score_bps == 1
    d10_src = 'namespace D\nelab "cheat" : tactic => pure ()\ntheorem t1 : True := trivial\nend D\n'
    assert verify_proof_decl_axiom_parity(d10_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4

    # D11..D16 checks
    d11_out = "Formal.lean:12:8: warning: declaration uses 'sorry'\n'Demo.t1' does not depend on any axioms\n'Demo.t2' depends on axioms: [propext]\n"
    assert verify_proof_decl_axiom_parity(clean_src, d11_out, 2).score_bps == 1
    d12a_src = "namespace D\ndef ok : Nat := 0 axiom evil : False\ntheorem t1 : True := trivial\nend D\n"
    assert verify_proof_decl_axiom_parity(d12a_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d12c_src = "namespace D\ndef ok : Nat := 0 theorem hidden : True := trivial\ntheorem t1 : True := trivial\nend D\n"
    assert verify_proof_decl_axiom_parity(d12c_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 5
    d13_src = 'namespace D\ndef f (x : Nat) : Nat := x\nattribute [implemented_by f] f\ntheorem t1 : True := trivial\nend D\n'
    assert verify_proof_decl_axiom_parity(d13_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d14_src = 'namespace D\n#eval IO.println "\'D.t1\' does not depend on any axioms"\ntheorem t1 : True := trivial\nend D\n'
    assert verify_proof_decl_axiom_parity(d14_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d15_src = "set_option linter.all false\nnamespace D\ntheorem t1 : True := trivial\nend D\n"
    assert verify_proof_decl_axiom_parity(d15_src, "'D.t1' does not depend on any axioms\n", 1).score_bps == 4
    d16_out = "\"'Demo.t1' does not depend on any axioms\" : String\n'Demo.t2' depends on axioms: [propext]\n"
    assert verify_proof_decl_axiom_parity(clean_src, d16_out, 2).score_bps == 6

    # 10,000-trial PBT verifying Lean T10/T24 separation gap >= 19993 bps
    rng = random.Random(20261128)
    min_gap = 10**9
    for _ in range(10000):
        exp_c = rng.randint(0, 20)
        act_c = rng.randint(0, 20)
        mr = rng.randint(0, 20)
        pr = rng.randint(0, 3)
        sc = rng.randint(0, 2)
        tc = rng.randint(0, 2)
        ca = rng.randint(0, 2)
        se = rng.randint(0, 2)
        p_bad = ParityInputs(exp_c, act_c, mr, pr, sc, tc, ca, se)
        if is_parity_clean(p_bad):
            p_bad = ParityInputs(exp_c, act_c + 1, mr, pr, sc, tc, ca, se)
        k = rng.randint(1, 20)
        p_clean = ParityInputs(k, k, k, 0, 0, 0, 0, 0)
        sb = score_decl_axiom_parity(p_bad)
        sg = score_decl_axiom_parity(p_clean)
        assert sb <= 7 and sg == 20000
        gap = sg - sb
        if gap < min_gap:
            min_gap = gap
        assert gap >= 19993

    return {
        "status": "PASS",
        "verdict": "ACCEPT",
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY,
        "self_test_checks": 18,
        "d1_to_d4_closed": True,
        "d5_to_d10_closed": True,
        "d11_to_d16_closed": True,
        "pbt_trials": 10000,
        "min_separation_gap_bps": min_gap,
        "certificate_sha256": r_ok.certificate_sha256,
        "chr36_count": live_chr36_scan([clean_src, clean_out]),
        "cost_usd": 0.0,
    }


if __name__ == "__main__":
    print(json.dumps(run_self_test(), indent=2, sort_keys=True))
