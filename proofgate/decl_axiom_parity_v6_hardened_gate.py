# SPDX-License-Identifier: MIT
r"""ProofGate Declaration-Count & Axiom-Safety Parity Gate (v6.0.0 Hardened).

KONU-3-LEAN4-META-DENETIM deliverable (IS-K3-PG-DECL-AXIOM-PARITY-V6-20261128).
Bit-exact Python mirror of `formal/ProofGateDeclAxiomParityV6Soundness.lean` (20 theorems, 0 sorry).
Hardens v5.0.0 (`decl_axiom_parity_v5_hardened_gate.py`) by closing 6 additional live adversarial
bypass / false-positive classes (D23..D28) on top of D1..D22:
  D1..D22: Preserved from v5.0.0 (comments, char/raw/interp strings, guillemet lexer desync,
           guillemet/prime theorem names, same-line scopes, multi-flag decide +native, csimp,
           attribute elab hooks, import all, monotonic receipt union, line-anchored receipts).
  D23: Unicode Lean 4 theorem/lemma/namespace identifiers (`theorem α_hidden`, `theorem t₁`,
       Greek/Cyrillic/math-letter starts and Unicode subscript/superscript continuations) were
       silently dropped by ASCII-only `_IDENT_SEG_RE`.
  D24: Multiline `namespace\n  D24` / `section\n  S` / `end\n  D24` keyword-name splits were
       not folded by `folded_lines` (which only folded `theorem|lemma`), causing namespace stack
       desync (accepting forged `'t24'` receipts and falsely rejecting genuine `'D24.t24'`).
  D25: Unbounded elaboration resource-limit disables (`set_option maxHeartbeats 0`,
       `set_option maxRecDepth 0`, including parenthesized `(0)`/`(false)`) bypassed v5.0.0.
  D26: Lean 4 MetaM simplification hooks (`simproc`, `dsimproc`, `builtin_simproc`,
       `builtin_dsimproc`, `@[simproc]`, `@[dsimproc]`, `@[builtin_tactic]`,
       `@[builtin_command_elab]`, `@[builtin_term_elab]`) bypassed `PG-PARITY-SRC-ELAB-MACRO`.
  D27: Guillemet-quoted special-char theorem names (`theorem «a b»`) produce genuine Lean 4.36.0
       receipts `'D27.«a b»' does not depend on any axioms`; v5.0.0 unwrapped declared names to
       `D27.a b` without canonicalizing receipt names, causing a false-positive REJECT.
  D28: Re-enabling implicit binders (`set_option autoImplicit true`,
       `set_option relaxedAutoImplicit true`, including `(true)`) bypassed v5.0.0.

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
from typing import Any, Dict, Iterable, List, Set, Tuple

MODULE_VERSION_DECL_AXIOM_PARITY_V6 = "6.0.0"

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

# D23 closure: Unicode-aware Lean 4 identifier segments (Greek, math letters, subscripts, superscripts, primes).
_UNI_SUB_SUP = r"\u2070-\u209f\u00b2\u00b3\u00b9"
_IDENT_START_CH = r"(?:[^\W\d_]|_)"
_IDENT_CONT_CH = rf"(?:\w|'|[{_UNI_SUB_SUP}])"
_IDENT_SEG_RE = rf"(?:\u00ab[^\u00bb\n]+\u00bb|{_IDENT_START_CH}{_IDENT_CONT_CH}*)"
_IDENT_QUAL_RE = rf"{_IDENT_SEG_RE}(?:\.{_IDENT_SEG_RE})*"
_IDENT_BOUNDARY_AFTER = rf"(?![\w'.\u00ab\u00bb{_UNI_SUB_SUP}])"
_IDENT_BOUNDARY_BEFORE = rf"(?<![\w'.{_UNI_SUB_SUP}])"

_SCOPE_NON_NAME_KEYWORDS: frozenset[str] = frozenset({
    "theorem", "lemma", "def", "abbrev", "opaque", "axiom", "constant",
    "structure", "inductive", "class", "instance", "namespace", "section",
    "mutual", "end", "private", "protected", "noncomputable", "unsafe",
    "partial", "scoped", "local", "open", "variable", "universe", "import",
    "set_option", "attribute", "where", "by", "in", "with", "match", "if",
    "then", "else", "fun", "let", "have", "show", "do", "public", "meta",
})

# D24 closure: fold multiline `theorem`, `lemma`, `namespace`, `section`, `mutual`, and `end`.
# Note: `end` is folded only if the next non-empty line is a single identifier (not a new command).
_ALWAYS_FOLD_KW_RE = re.compile(rf"{_IDENT_BOUNDARY_BEFORE}(?:theorem|lemma|namespace)\s*\Z")
_MAYBE_FOLD_SCOPE_KW_RE = re.compile(rf"{_IDENT_BOUNDARY_BEFORE}(?:section|mutual|end)\s*\Z")
_STANDALONE_IDENT_LINE_RE = re.compile(rf"^\s*({_IDENT_QUAL_RE})\s*\Z")

# D18 + D19 + D20 + D23 + D24 closure: ordered token-stream regex for scope & theorem extraction.
_DECL_AND_SCOPE_TOKEN_RE = re.compile(
    rf"{_IDENT_BOUNDARY_BEFORE}(?:"
    rf"(?P<ns_kw>namespace)\s+(?P<ns_name>{_IDENT_QUAL_RE}){_IDENT_BOUNDARY_AFTER}"
    rf"|(?:(?:public|meta|noncomputable)\s+)?(?P<sec_kw>section|mutual)(?:\s+(?P<sec_name>{_IDENT_QUAL_RE}){_IDENT_BOUNDARY_AFTER})?"
    rf"|(?P<end_kw>end)(?:\s+(?P<end_name>{_IDENT_QUAL_RE}){_IDENT_BOUNDARY_AFTER})?"
    rf"|(?P<thm_kw>theorem|lemma)\s+(?P<thm_name>{_IDENT_QUAL_RE}){_IDENT_BOUNDARY_AFTER}"
    rf")"
)

# D16 + D19 + D27 closure: line-anchored Lean 4 `#print axioms` receipts supporting primes and guillemets.
_RECEIPT_PREFIX_RE = r"(?:(?:info:\s*)?(?:[^\s:\"]+:)?\d+:\d+:\s*(?:info:\s*)?)?"
_LINE_PRINT_AXIOMS_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^\r\n]+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*\Z"
)
_LINE_NO_AXIOMS_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^\r\n]+)'\s+does not depend on any axioms\s*\Z"
)
_LINE_PRINT_AXIOMS_OPEN_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^\r\n]+)'\s+depends on axioms:\s*\[[^\]]*\Z"
)

# D11 closure: match both bare `warning:` and Lean 4.36.0 `file:line:col: warning:` diagnostics.
_STDOUT_SORRY_WARN_RE = re.compile(r"(?im)^\s*(?:[^\s:]+:\d+:\d+:\s*)?warning:.*\bsorry\b")
_STDOUT_ERROR_RE = re.compile(r"(?im)^\s*(?:[^\s:]+:\d+:\d+:\s*)?error:")

_SOURCE_ESCAPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("PG-PARITY-SRC-SORRY", re.compile(r"(?<![\w'])(?:sorry|sorryAx|admit)(?![\w'])")),
    ("PG-PARITY-SRC-NATIVE", re.compile(r"(?<![\w'])(?:native_decide|bv_decide|bv_check)(?![\w'])")),
    # D21 closure: multi-flag `decide +revert +native` (while keeping `decide +kernel` clean)
    (
        "PG-PARITY-SRC-DECIDE-NATIVE",
        re.compile(r"\bdecide(?:\s+[+-][A-Za-z_][A-Za-z0-9_]*)*\s+\+native(?![\w'])"),
    ),
    ("PG-PARITY-SRC-SKIP-TC", re.compile(r"\bdebug\s*\.\s*(?:skipKernelTC|proofAsSorry|byAsSorry)\b")),
    ("PG-PARITY-SRC-CUSTOM-AXIOM", re.compile(r"(?<![\w'.])axiom(?![\w'])")),
    ("PG-PARITY-SRC-MKSORRY", re.compile(r"\b(?:mkSorry|mkSyntheticSorry|Meta\.mkSorry|nativeEqTrue)\b")),
    # D25 closure: WAE / linter / sorryAsError / maxHeartbeats 0 / maxRecDepth 0 (incl. parenthesized)
    (
        "PG-PARITY-SRC-WAE-OVERRIDE",
        re.compile(
            r"\bset_option\s+(?:weak\s*\.\s*)?(?:warningAsError|linter\.sorry|linter\.all|sorryAsError)\s+\(?\s*(?:false|0)\s*\)?\b"
            r"|\bset_option\s+(?:weak\s*\.\s*)?(?:maxHeartbeats|maxRecDepth)\s+\(?\s*0\s*\)?\b"
        ),
    ),
    # D28 closure: autoImplicit / relaxedAutoImplicit re-enable
    (
        "PG-PARITY-SRC-AUTOIMPLICIT-ENABLE",
        re.compile(
            r"\bset_option\s+(?:weak\s*\.\s*)?(?:autoImplicit|relaxedAutoImplicit)\s+\(?\s*true\s*\)?\b"
        ),
    ),
    # D12 + D13 + D22 closure: implemented_by, extern, csimp, and unsafe
    (
        "PG-PARITY-SRC-UNSAFE-EXTERN",
        re.compile(
            r"(?:@|(?<![\w'.])attribute\s*)\[[^\]]*\b(?:implemented_by|extern|csimp)\b"
            r"|(?<![\w'.])unsafe(?![\w'])"
        ),
    ),
    # D10 + D12 + D14 + D22 + D26 closure: elab/macro/initialize/run_cmd/simproc/dsimproc/builtin_* hooks
    (
        "PG-PARITY-SRC-ELAB-MACRO",
        re.compile(
            r"(?<![\w'.])(?:elab|elab_rules|macro|macro_rules|initialize|builtin_initialize|run_cmd|run_meta|simproc|dsimproc|builtin_simproc|builtin_dsimproc)(?![\w'])"
            r"|(?:@|(?<![\w'.])attribute\s*)\[[^\]]*\b(?:command_elab|term_elab|tactic|macro|simproc|dsimproc|builtin_command_elab|builtin_term_elab|builtin_tactic)\b"
        ),
    ),
    ("PG-PARITY-SRC-EVAL-SPOOF", re.compile(r"(?<![\w'.])#(?:eval|reduce|guard_msgs|check)\b")),
    # D22 closure: Lean 4.36+/4.37 cross-module `import all` private-scope leak
    ("PG-PARITY-SRC-IMPORT-ALL", re.compile(r"(?<![\w'.])import\s+all(?![\w'])")),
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
    module_version: str = MODULE_VERSION_DECL_AXIOM_PARITY_V6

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
    """Exact mirror of Lean `ProofGateDeclAxiomParityV6.isParityCleanV6`."""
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
    """Exact mirror of Lean `ProofGateDeclAxiomParityV6.parityScoreV6` (gap >= 19993 bps)."""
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
    """Recursive lexer for comments, guillemet identifiers (D17), char literals (D1),
    raw strings (D5), and interpolated strings (D6).
    """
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

        # D17 closure: French-guillemet identifier `«...»` consumed atomically
        if ch == "\u00ab":
            j = i + 1
            closed = False
            while j < end and src[j] != "\n":
                if src[j] == "\u00bb":
                    closed = True
                    j += 1
                    break
                j += 1
            if not closed:
                unterminated += 1
            out.append(src[i:j])
            i = j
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

        # D1 closure: Lean 4 char literal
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
    """Strip nested comments, char literals, raw strings, and strings while keeping guillemets (D17)
    and interpolated `{...}` expressions (D6) intact.
    """
    code_only, _, unterminated = _strip_segment(src, 0, len(src), stop_on_rbrace=False)
    return code_only, unterminated


def _unwrap_guillemets(name: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", name)


def canonicalize_lean_fqn(name: str) -> str:
    """D27 closure: canonicalize Lean 4 FQN by unwrapping guillemets consistently on both
    declared theorem names and `#print axioms` receipts (e.g. `D27.«a b»` -> `D27.a b`).
    """
    return _unwrap_guillemets(name.strip())


def _extract_declared_and_scope_errors(code_only: str) -> Tuple[List[str], List[str], List[str]]:
    """Extract namespace-resolved theorem/lemma FQNs, duplicate FQNs, and unmatched `end` errors.

    Hardened (D3 + D8 + D9 + D12 + D18 + D19 + D20 + D23 + D24 closure):
    - Folds multiline `theorem`/`lemma`/`namespace` unconditionally and `section`/`mutual`/`end`
      when followed by a standalone identifier line (D24).
    - Supports full Unicode Lean 4 identifiers including Greek letters and subscripts (D23).
    - Preserves guillemet-wrapped (D18) and prime-suffixed (D19) names across same-line scopes (D20).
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
        if _ALWAYS_FOLD_KW_RE.search(ln):
            j = idx + 1
            while j < len(raw_lines) and not raw_lines[j].strip():
                j += 1
            if j < len(raw_lines):
                folded_lines.append(f"{ln.rstrip()} {raw_lines[j].lstrip()}")
                idx = j + 1
                continue
        elif _MAYBE_FOLD_SCOPE_KW_RE.search(ln):
            j = idx + 1
            while j < len(raw_lines) and not raw_lines[j].strip():
                j += 1
            if j < len(raw_lines):
                m_id = _STANDALONE_IDENT_LINE_RE.match(raw_lines[j])
                if m_id and _unwrap_guillemets(m_id.group(1)) not in _SCOPE_NON_NAME_KEYWORDS:
                    folded_lines.append(f"{ln.rstrip()} {raw_lines[j].lstrip()}")
                    idx = j + 1
                    continue
        folded_lines.append(ln)
        idx += 1

    for ln in folded_lines:
        pos = 0
        ln_len = len(ln)
        while pos < ln_len:
            m = _DECL_AND_SCOPE_TOKEN_RE.search(ln, pos)
            if not m:
                break
            if m.group("ns_kw"):
                for seg in _unwrap_guillemets(m.group("ns_name")).split("."):
                    ns_stack.append(("ns", seg))
                pos = m.end()
                continue
            if m.group("sec_kw"):
                raw_sec = m.group("sec_name")
                if raw_sec and raw_sec not in _SCOPE_NON_NAME_KEYWORDS:
                    for seg in _unwrap_guillemets(raw_sec).split("."):
                        ns_stack.append(("sec", seg))
                    pos = m.end()
                else:
                    ns_stack.append(("sec", ""))
                    pos = m.end("sec_kw")
                continue
            if m.group("end_kw"):
                raw_end = m.group("end_name")
                if raw_end and raw_end not in _SCOPE_NON_NAME_KEYWORDS:
                    ename = _unwrap_guillemets(raw_end)
                    target_segs = ename.split(".")
                    for seg in reversed(target_segs):
                        while ns_stack and ns_stack[-1] == ("sec", ""):
                            ns_stack.pop()
                        if ns_stack and ns_stack[-1][1] == seg:
                            ns_stack.pop()
                        else:
                            scope_errors.append(f"end:{ename}")
                            break
                    pos = m.end()
                else:
                    if ns_stack:
                        ns_stack.pop()
                    else:
                        scope_errors.append("end:<empty-stack>")
                    pos = m.end("end_kw")
                continue
            if m.group("thm_kw"):
                raw_nm = _unwrap_guillemets(m.group("thm_name"))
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
                pos = m.end()
                continue
            pos = m.end()
    return declared, sorted(set(duplicates)), scope_errors


def extract_declared_theorem_fqns(code_only: str) -> Tuple[List[str], List[str]]:
    """Extract namespace-resolved theorem/lemma FQNs and any duplicate FQNs."""
    declared, duplicates, _ = _extract_declared_and_scope_errors(code_only)
    return declared, duplicates


def parse_print_axioms_output_with_duplicates(stdout_text: str) -> Tuple[Dict[str, List[str]], List[str]]:
    """Parse Lean 4 `#print axioms` output using line-anchored matching, prime-safe and
    guillemet-canonicalized names (D19 + D27), and monotonic union (D2 + D16).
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
            name = canonicalize_lean_fqn(m_no.group(1))
            counts[name] = counts.get(name, 0) + 1
            if name not in acc:
                acc[name] = set()
            continue
        m_ax = _LINE_PRINT_AXIOMS_RE.match(ln)
        if m_ax:
            name = canonicalize_lean_fqn(m_ax.group(1))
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
    """Parse Lean 4 `#print axioms` output into `{decl_fqn: [axioms...]}`."""
    receipts, _ = parse_print_axioms_output_with_duplicates(stdout_text)
    return receipts


def verify_proof_decl_axiom_parity_v6(
    lean_source: str,
    print_axioms_stdout: str,
    expected_theorem_count: int,
    *,
    allow_classical: bool = True,
    strict_phantom_receipts: bool = True,
    strict_duplicate_receipts: bool = True,
) -> ParityAuditResult:
    """Fail-closed declaration-count and axiom-safety parity auditor (v6.0.0 Hardened)."""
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
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY_V6,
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


verify_proof_decl_axiom_parity = verify_proof_decl_axiom_parity_v6


def export_decl_axiom_parity_sarif_v210(
    result: ParityAuditResult | Dict[str, Any],
    *,
    artifact_uri: str = "formal/ProofGateDeclAxiomParityV6Soundness.lean",
) -> Dict[str, Any]:
    """Export KURAL-3 (zero chr(36)) SARIF v2.1.0 report for a v6.0.0 parity audit result."""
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
                        "name": "ProofGate.DeclAxiomParityGateV6",
                        "version": MODULE_VERSION_DECL_AXIOM_PARITY_V6,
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
    # D23a + D23b: Unicode theorems must be extracted (not silently dropped)
    d23a = "namespace D23\ntheorem α_hidden : True := trivial\ntheorem t_ascii : True := trivial\nend D23\n"
    r23a = verify_proof_decl_axiom_parity_v6(d23a, "'D23.t_ascii' does not depend on any axioms\n", 1)
    assert r23a.passed is False and r23a.score_bps == 5 and r23a.actual_theorem_count == 2
    r23a_ok = verify_proof_decl_axiom_parity_v6(
        d23a,
        "'D23.α_hidden' does not depend on any axioms\n'D23.t_ascii' does not depend on any axioms\n",
        2,
    )
    assert r23a_ok.passed is True and r23a_ok.score_bps == 20000

    d23b = "namespace D23\ntheorem t₁ : True := trivial\ntheorem t_ascii : True := trivial\nend D23\n"
    r23b = verify_proof_decl_axiom_parity_v6(d23b, "'D23.t_ascii' does not depend on any axioms\n", 1)
    assert r23b.passed is False and r23b.score_bps == 5 and r23b.actual_theorem_count == 2

    # D24a + D24b: Multiline namespace/end folding
    d24_open = "namespace\n  D24\ntheorem t24 : True := trivial\n"
    r24_forged = verify_proof_decl_axiom_parity_v6(d24_open, "'t24' does not depend on any axioms\n", 1)
    assert r24_forged.passed is False and r24_forged.score_bps == 6
    d24_closed = "namespace\n  D24\ntheorem t24 : True := trivial\nend\n  D24\n"
    r24_real = verify_proof_decl_axiom_parity_v6(d24_closed, "'D24.t24' does not depend on any axioms\n", 1)
    assert r24_real.passed is True and r24_real.score_bps == 20000

    # D25: maxHeartbeats 0
    d25 = "namespace D25\nset_option maxHeartbeats 0 in\ntheorem t25 : True := trivial\nend D25\n"
    assert verify_proof_decl_axiom_parity_v6(d25, "'D25.t25' does not depend on any axioms\n", 1).score_bps == 4

    # D26a + D26b: simproc & dsimproc
    d26a = "import Lean\nnamespace D26\nsimproc mySimproc (_) := fun _ => pure .continue\ntheorem t26 : True := trivial\nend D26\n"
    assert verify_proof_decl_axiom_parity_v6(d26a, "'D26.t26' does not depend on any axioms\n", 1).score_bps == 4
    d26b = "import Lean\nnamespace D26\ndsimproc myDSimproc (_) := fun _ => pure .continue\ntheorem t26 : True := trivial\nend D26\n"
    assert verify_proof_decl_axiom_parity_v6(d26b, "'D26.t26' does not depend on any axioms\n", 1).score_bps == 4

    # D27: Genuine guillemet receipt `'D27.«a b»'` accepted with 0 FP
    d27 = "namespace D27\ntheorem «a b» : True := trivial\nend D27\n"
    r27 = verify_proof_decl_axiom_parity_v6(d27, "'D27.«a b»' does not depend on any axioms\n", 1)
    assert r27.passed is True and r27.score_bps == 20000

    # D28: autoImplicit true
    d28 = "namespace D28\nset_option autoImplicit true in\ntheorem t28 : True := trivial\nend D28\n"
    assert verify_proof_decl_axiom_parity_v6(d28, "'D28.t28' does not depend on any axioms\n", 1).score_bps == 4

    rng = random.Random(20261128)
    min_gap = 10**9
    for _ in range(10000):
        p_bad = ParityInputs(
            rng.randint(0, 20), rng.randint(0, 20), rng.randint(0, 20), rng.randint(0, 3),
            rng.randint(0, 2), rng.randint(0, 2), rng.randint(0, 2), rng.randint(0, 2),
        )
        if is_parity_clean(p_bad):
            p_bad = ParityInputs(p_bad.expected_count, p_bad.actual_count + 1, p_bad.matched_receipts, 0, 0, 0, 0, 0)
        k = rng.randint(1, 20)
        p_clean = ParityInputs(k, k, k, 0, 0, 0, 0, 0)
        gap = score_decl_axiom_parity(p_clean) - score_decl_axiom_parity(p_bad)
        if gap < min_gap:
            min_gap = gap
        assert gap >= 19993

    return {
        "status": "PASS",
        "verdict": "ACCEPT",
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY_V6,
        "d23_to_d28_closed": True,
        "pbt_trials": 10000,
        "min_separation_gap_bps": min_gap,
        "chr36_count": live_chr36_scan([d23a, d24_closed, d27]),
        "cost_usd": 0.0,
    }


if __name__ == "__main__":
    print(json.dumps(run_self_test(), indent=2, sort_keys=True))
