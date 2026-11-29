r"""ProofGate Declaration-Count & Axiom-Safety Parity Gate (v5.0.0 Hardened).

KONU-3-LEAN4-META-DENETIM deliverable (IS-K3-PG-DECL-AXIOM-PARITY-V5-20261128).
Bit-exact Python mirror of `formal/ProofGateDeclAxiomParityV5Soundness.lean` (30 theorems, 0 sorry).
Hardens v4.0.0 (`decl_axiom_parity_gate.py`) by closing 6 additional live adversarial bypass / FP
classes (D17..D22) on top of D1..D16:
  D1..D16: Preserved from v4.0.0 (char/raw/interp strings, monotonic receipt union, anonymous
           sections, WAE/unsafe/extern/elab/eval escapes, file:line:col diagnostics, unanchored
           receipt spoofing).
  D17: French-guillemet identifier lexer desync (`def «a"b» := 0` or `def «a/-b» := 0`) opening
       a fake string or block comment that hides `axiom`/`sorry`/`theorem` until a closing token.
  D18: Guillemet-wrapped theorem/lemma names (`theorem «hidden» : True := trivial`) silently
       dropped by trailing `\b` regex boundary because `»` is non-word (`\W`).
  D19: Prime-suffixed theorem/lemma names (`theorem t1' : True := trivial`) truncated by `\b`
       (`t1'` -> `t1`), simultaneously accepting forged `'D19.t1'` receipts AND falsely rejecting
       genuine Lean 4.36.0 `'D19.t1''` receipts (`[^'\"]+` excluded internal/trailing primes).
  D20: Same-line `namespace`/`section`/`mutual`/`end` scope desync (`def x : Nat := 0 end D20`
       or `namespace D theorem t1 : True := trivial end D`) ignored by full-line `^\s*...\s*\Z`.
  D21: Multi-flag `decide +revert +native` (and `decide -kernel +revert +native`) bypassing
       `\bdecide\s+\+native\b` while preserving `decide +kernel` zero-FP.
  D22: `@[csimp]` / `attribute [csimp]` runtime replacement, attribute-form elaboration hooks
       (`@[command_elab ...]`, `@[term_elab ...]`, `@[tactic ...]`, `@[macro ...]`), and
       Lean 4.36+/4.37 `import all` private-scope leak.

Zero external dependencies, zero chr(36) bytes, fail-closed on bool/negative/malformed input.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
import os
import random
import re
from typing import Any, Dict, Iterable, List, Set, Tuple

MODULE_VERSION_DECL_AXIOM_PARITY_V5 = "5.0.0"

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

_SCOPE_NON_NAME_KEYWORDS: frozenset[str] = frozenset({
    "theorem", "lemma", "def", "abbrev", "opaque", "axiom", "constant",
    "structure", "inductive", "class", "instance", "namespace", "section",
    "mutual", "end", "private", "protected", "noncomputable", "unsafe",
    "partial", "scoped", "local", "open", "variable", "universe", "import",
    "set_option", "attribute", "where", "by", "in", "with", "match", "if",
    "then", "else", "fun", "let", "have", "show", "do", "public", "meta",
})

_THM_TRAILING_KW_RE = re.compile(r"(?<![\w'.])(?:theorem|lemma)\s*\Z")

# D18 + D19 + D20 closure: single ordered token-stream regex for same-line scope & theorem extraction.
# Uses `(?![\w'.\u00ab\u00bb])` instead of `\b` so trailing `»` (D18) and `'` (D19) are preserved intact.
_DECL_AND_SCOPE_TOKEN_RE = re.compile(
    rf"(?<![\w'.])(?:"
    rf"(?P<ns_kw>namespace)\s+(?P<ns_name>{_IDENT_QUAL_RE})(?![\w'.\u00ab\u00bb])"
    rf"|(?:(?:public|meta|noncomputable)\s+)?(?P<sec_kw>section|mutual)(?:\s+(?P<sec_name>{_IDENT_QUAL_RE})(?![\w'.\u00ab\u00bb]))?"
    rf"|(?P<end_kw>end)(?:\s+(?P<end_name>{_IDENT_QUAL_RE})(?![\w'.\u00ab\u00bb]))?"
    rf"|(?P<thm_kw>theorem|lemma)\s+(?P<thm_name>{_IDENT_QUAL_RE})(?![\w'.\u00ab\u00bb])"
    rf")"
)

# D16 + D19 closure: line-anchored Lean 4 `#print axioms` receipts supporting prime-suffixed names
# such as `'D19.t1'' does not depend on any axioms` while still rejecting quoted `#check` spoofs.
_RECEIPT_PREFIX_RE = r"(?:(?:info:\s*)?(?:[^\s:\"]+:)?\d+:\d+:\s*(?:info:\s*)?)?"
_LINE_PRINT_AXIOMS_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^\r\n\"]+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*\Z"
)
_LINE_NO_AXIOMS_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^\r\n\"]+)'\s+does not depend on any axioms\s*\Z"
)
_LINE_PRINT_AXIOMS_OPEN_RE = re.compile(
    rf"^\s*{_RECEIPT_PREFIX_RE}'([^\r\n\"]+)'\s+depends on axioms:\s*\[[^\]]*\Z"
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
    (
        "PG-PARITY-SRC-WAE-OVERRIDE",
        re.compile(r"\bset_option\s+(?:warningAsError|linter\.sorry|linter\.all|sorryAsError)\s+(?:false|0)\b"),
    ),
    # D12 + D13 + D22 closure: implemented_by, extern, csimp, and unsafe
    (
        "PG-PARITY-SRC-UNSAFE-EXTERN",
        re.compile(
            r"(?:@|(?<![\w'.])attribute\s*)\[[^\]]*\b(?:implemented_by|extern|csimp)\b"
            r"|(?<![\w'.])unsafe(?![\w'])"
        ),
    ),
    # D10 + D12 + D14 + D22 closure: elaboration/macro/initialize/run_cmd/run_meta + attribute elab hooks
    (
        "PG-PARITY-SRC-ELAB-MACRO",
        re.compile(
            r"(?<![\w'.])(?:elab|elab_rules|macro|macro_rules|initialize|builtin_initialize|run_cmd|run_meta)(?![\w'])"
            r"|(?:@|(?<![\w'.])attribute\s*)\[[^\]]*\b(?:command_elab|term_elab|tactic|macro)\b"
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
    module_version: str = MODULE_VERSION_DECL_AXIOM_PARITY_V5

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
    """Exact mirror of Lean `ProofGateDeclAxiomParityV5.isParityClean`."""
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
    """Exact mirror of Lean `ProofGateDeclAxiomParityV5.parityScore` (gap >= 19993 bps)."""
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

        # D17 closure: French-guillemet identifier `«...»` must be consumed atomically so internal
        # quotes (`«a"b»`), comment openers (`«a/-b»`, `«a--b»`), or raw-string prefixes never desync
        # the lexer. Unterminated `«` before newline/EOF increments `unterminated` (fail-closed).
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
    """Strip nested comments, char literals, raw strings, and strings while keeping guillemets (D17)
    and interpolated `{...}` expressions (D6) intact.
    """
    code_only, _, unterminated = _strip_segment(src, 0, len(src), stop_on_rbrace=False)
    return code_only, unterminated


def _unwrap_guillemets(name: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", name)


def _extract_declared_and_scope_errors(code_only: str) -> Tuple[List[str], List[str], List[str]]:
    """Extract namespace-resolved theorem/lemma FQNs, duplicate FQNs, and unmatched `end` errors.

    Hardened (D3 + D8 + D9 + D12 + D18 + D19 + D20 closure):
    - Token-stream scan processes `namespace`, `section`/`mutual`, `end`, and `theorem`/`lemma`
      in exact left-to-right order, even when multiple commands share a single line (D20).
    - Preserves guillemet-wrapped theorem names (`theorem «hidden»`, D18) and prime-suffixed
      theorem names (`theorem t1'`, D19).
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
    """Parse Lean 4 `#print axioms` output using line-anchored matching, prime-safe names (D19),
    and monotonic union (D2 + D16 closure).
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
    """Parse Lean 4 `#print axioms` output into `{decl_fqn: [axioms...]}`."""
    receipts, _ = parse_print_axioms_output_with_duplicates(stdout_text)
    return receipts


def verify_proof_decl_axiom_parity_v5(
    lean_source: str,
    print_axioms_stdout: str,
    expected_theorem_count: int,
    *,
    allow_classical: bool = True,
    strict_phantom_receipts: bool = True,
    strict_duplicate_receipts: bool = True,
) -> ParityAuditResult:
    """Fail-closed declaration-count and axiom-safety parity auditor (v5.0.0 Hardened)."""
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
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY_V5,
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


verify_proof_decl_axiom_parity = verify_proof_decl_axiom_parity_v5


def export_decl_axiom_parity_sarif_v210(
    result: ParityAuditResult | Dict[str, Any],
    *,
    artifact_uri: str = "formal/ProofGateDeclAxiomParityV5Soundness.lean",
) -> Dict[str, Any]:
    """Export KURAL-3 (zero chr(36)) SARIF v2.1.0 report for a v5.0.0 parity audit result."""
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
                        "artifactLocation": {"uri": artifact_uri},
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
                        "name": "ProofGate.DeclAxiomParityGateV5",
                        "version": MODULE_VERSION_DECL_AXIOM_PARITY_V5,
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
        "theorem t1' (n : Nat) : n + 0 = n := by omega\n"
        "lemma «t2_ok» (a b : Nat) : a + b = b + a := by omega\n"
        "theorem t3 (b : Bool) : (b || !b) = true := by decide +kernel\n"
        "end Demo\n"
    )
    clean_out = (
        "'Demo.t1'' does not depend on any axioms\n"
        "'Demo.t2_ok' depends on axioms: [propext, Quot.sound]\n"
        "'Demo.t3' does not depend on any axioms\n"
    )
    r_ok = verify_proof_decl_axiom_parity_v5(clean_src, clean_out, expected_theorem_count=3)
    assert r_ok.passed is True and r_ok.score_bps == 20000 and r_ok.actual_theorem_count == 3

    # D17a + D17b: guillemet quote/comment lexer desync
    d17a = 'namespace D17\ndef «a"b» : Nat := 0\naxiom evil : False\ndef «c"d» : Nat := 0\ntheorem t1 : True := trivial\nend D17\n'
    assert verify_proof_decl_axiom_parity_v5(d17a, "'D17.t1' does not depend on any axioms\n", 1).score_bps == 4
    d17b = "namespace D17b\ndef «a/-b» : Nat := 0\naxiom evil2 : False\ndef «c-/d» : Nat := 0\ntheorem t1 : True := trivial\nend D17b\n"
    assert verify_proof_decl_axiom_parity_v5(d17b, "'D17b.t1' does not depend on any axioms\n", 1).score_bps == 4

    # D18: guillemet-wrapped theorem must not be dropped
    d18 = "namespace D18\ntheorem «hidden» : True := trivial\ntheorem t1 : True := trivial\nend D18\n"
    r18 = verify_proof_decl_axiom_parity_v5(d18, "'D18.t1' does not depend on any axioms\n", 1)
    assert r18.passed is False and r18.score_bps == 5 and r18.actual_theorem_count == 2

    # D19a (forged truncated receipt rejected) + D19b (genuine prime receipt accepted, 0 FP)
    d19 = "namespace D19\ntheorem t1' : True := trivial\nend D19\n"
    r19a = verify_proof_decl_axiom_parity_v5(d19, "'D19.t1' does not depend on any axioms\n", 1)
    assert r19a.passed is False and r19a.score_bps == 6
    r19b = verify_proof_decl_axiom_parity_v5(d19, "'D19.t1'' does not depend on any axioms\n", 1)
    assert r19b.passed is True and r19b.score_bps == 20000

    # D20: same-line `end D20` unwinds namespace before `theorem t20`
    d20 = "namespace D20\ndef x : Nat := 0 end D20\ntheorem t20 : True := trivial\n"
    r20_forged = verify_proof_decl_axiom_parity_v5(d20, "'D20.t20' does not depend on any axioms\n", 1)
    assert r20_forged.passed is False and r20_forged.score_bps == 6
    r20_real = verify_proof_decl_axiom_parity_v5(d20, "'t20' does not depend on any axioms\n", 1)
    assert r20_real.passed is True and r20_real.score_bps == 20000

    # D21: multi-flag `decide +revert +native`
    d21 = "namespace D21\ntheorem t21 (b : Bool) : (b || !b) = true := by decide +revert +native\nend D21\n"
    assert verify_proof_decl_axiom_parity_v5(d21, "'D21.t21' does not depend on any axioms\n", 1).score_bps == 4

    # D22: `@[csimp]`, `@[command_elab]`, `import all`
    d22a = "namespace D22\ndef slowId (n : Nat) : Nat := n\ndef fastId (n : Nat) : Nat := n\n@[csimp] theorem slowId_eq_fastId : @slowId = @fastId := rfl\nend D22\n"
    assert verify_proof_decl_axiom_parity_v5(d22a, "'D22.slowId_eq_fastId' does not depend on any axioms\n", 1).score_bps == 4
    d22b = "namespace D22\n@[command_elab foo] def myElab := 0\ntheorem t1 : True := trivial\nend D22\n"
    assert verify_proof_decl_axiom_parity_v5(d22b, "'D22.t1' does not depend on any axioms\n", 1).score_bps == 4
    d22c = "import all Mathlib.Internal.Private\ntheorem t1 : True := trivial\n"
    assert verify_proof_decl_axiom_parity_v5(d22c, "'t1' does not depend on any axioms\n", 1).score_bps == 4

    # 10,000-trial PBT verifying Lean T10/T30 separation gap >= 19993 bps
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
        "module_version": MODULE_VERSION_DECL_AXIOM_PARITY_V5,
        "self_test_checks": 12,
        "d17_to_d22_closed": True,
        "pbt_trials": 10000,
        "min_separation_gap_bps": min_gap,
        "certificate_sha256": r_ok.certificate_sha256,
        "chr36_count": live_chr36_scan([clean_src, clean_out]),
        "cost_usd": 0.0,
    }


if __name__ == "__main__":
    print(json.dumps(run_self_test(), indent=2, sort_keys=True))
