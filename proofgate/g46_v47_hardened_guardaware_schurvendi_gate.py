# SPDX-License-Identifier: MIT
"""ProofGate Gate 4.6 -> v4.7.0 Hardened (rev 4.7.1-cm6) Guard-Aware, Per-Declaration Scope,
Schur-Safe Vendi VS_2, Zero-Dunder Singleton Gate, Cloud Run HTTP & SARIF v2.1.0 Module.

Closes 5 v4.6.0 structural soundness defects (G46-V47-D1..D5) AND 6 KONU-3 counter-model
defects (G46-V471-CM1..CM6):
- D1 / CM1: Char-literal ('"', '\\x22', '\\u0022'), #^k raw-string, French guillemet («...»),
            unclosed block/string/raw-string/guillemet fail-closed lexer, ZWSP strip
- D2 / CM2: Per-declaration polarized conjunctive binder guard isolation (blocking negated,
            implication-antecedent, and disjunctive guard spoofing + disjunctive interval FPs),
            Nat >= 0 implicit lower bound, Unicode tsum (\\u2211') + lambda tsum, reciprocal x^-1
- CM3:      Parenthesized zero division (/ (0)), multiline ': True' goal, and '(h : False)'
            binder premise fail-closed rejection
- D3 / CM4: Fail-closed NaN/Inf/negative norms_sq & kernel entries, m==1 min_eig >= -psd_tol,
            dynamic O(m^2) Jacobi sweep budget, mandatory kernel_matrix == candidate_count
            parity, and full-cardinality DUR = vs2 / n (blocking zero-norm dummy padding)
- D4 / CM5: Zero-dunder, zero-warning, zero-call, zero-floordiv, co_names=() CPython [-5..105]
            singleton 5-slot strictly supermodular gate with biconditional verdict parity
            (verdict == ACCEPT <-> violations == [] and gate_bps >= 4200)
- D5 / CM6: Fixed-point 16-round iterative-unquote SARIF URI canonicalizer blocking residual
            percent-encoding, 5+ round %2525.. traversal, javascript:, data:, control chars,
            %00, and chr(36).

Paired with Pure-Init Lean 4.36.0 soundness suite:
  formal/ProofGateG46V47HardenedSoundness.lean (18/18 #print axioms, 0 sorryAx, --trust=0).
Wired into CLI (`proofgate check-g46-guardaware`) and Cloud Run HTTP
(`/v1/audit/g46-guardaware`, `/v1/audit/g46-guardaware/sarif`, `/v1/audit/g46-guardaware/health`).
SPDX-License-Identifier: MIT
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import math
import re
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
import urllib.parse
from urllib.parse import parse_qs, urlparse

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

TOOL_NAME = "ProofGate-G46-V47-Hardened-GuardAware-SchurVendi"
TOOL_VERSION = "4.7.0"
HARDENED_REVISION = "4.7.1-cm6"
TOOL_URI = "https://github.com/alpalbayrak91-boop/proofgate"
FORMAL_SOUNDNESS_LEAN_PATH = "formal/ProofGateG46V47HardenedSoundness.lean"
FORMAL_SOUNDNESS_LEAN_SHA256 = "0dae95e05e0ad36653bf9d1f26579ea05dfa1b511fb62f3f54098f3dacbf1e5d"
DEFAULT_MIN_VS2 = 3.0
DEFAULT_PSD_TOL = 1e-9
MAX_HTTP_BODY_BYTES = 262_144
MAX_CANDIDATES = 64
MAX_LEAN_SOURCE_BYTES = 65_536
AWS_OSS_PROGRAM = "AWS-OSS-NOV30-2026"
AWS_REQUESTED_CREDIT_USD = "1000.00 USD"
AWS_LOCK80_CAP_USD = "800.00 USD"
COUNTERMODELS_CLOSED: Tuple[str, ...] = (
    "G46-V471-CM1",
    "G46-V471-CM2",
    "G46-V471-CM3",
    "G46-V471-CM4",
    "G46-V471-CM5",
    "G46-V471-CM6",
)

STRICT_HTTP_HEADERS_V47: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

G46_V47_RULE_CATALOG: Dict[str, Tuple[str, str, str, str, str]] = {
    "BidirectionalIntervalUnsatGuard": (
        "PG-G46-001",
        "Unsatisfiable interval or integer-empty bounds",
        "error",
        "CWE-570",
        "Exact per-declaration conjunctive interval propagation (including implicit Nat >= 0) detected contradictory lower/upper bounds or integer-empty strict bounds.",
    ),
    "DeBruijnScopeStackGuard": (
        "PG-G46-002",
        "Out-of-scope De Bruijn index",
        "error",
        "CWE-129",
        "De Bruijn index exceeds active binder scope depth after nested comment/string/raw-string/char-literal stripping.",
    ),
    "LogNonPosGuard": (
        "PG-G46-003",
        "Unguarded Real.log domain",
        "error",
        "CWE-682",
        "Real.log applied without positive conjunctive guard (0 < x) in the same declaration hypothesis; returns junk value 0 on non-positive inputs.",
    ),
    "DivByZeroGuard": (
        "PG-G46-004",
        "Unguarded division or reciprocal by zero",
        "error",
        "CWE-369",
        "Division (/ 0, / (0), Nat.div _ 0, / d) or reciprocal (x^-1, Inv.inv x) used without conjunctive non-zero or positivity guard in declaration hypotheses.",
    ),
    "NatSubUnderflowGuard": (
        "PG-G46-005",
        "Unguarded Nat.sub underflow",
        "error",
        "CWE-191",
        "Nat.sub a b used without dominating conjunctive guard (b <= a) in declaration hypotheses, silently truncating to junk value 0.",
    ),
    "JunkTsumGuard": (
        "PG-G46-006",
        "Unguarded or degenerate tsum/Finset.sum",
        "error",
        "CWE-682",
        "Degenerate zero/empty sum or tsum/Unicode sum used without conjunctive Summable guard in declaration hypotheses.",
    ),
    "PolyZeroGuard": (
        "PG-G46-007",
        "Degenerate zero polynomial construct",
        "error",
        "CWE-682",
        "Degenerate Polynomial.zero, 0 * X, or Polynomial.C 0 construct in theorem statement.",
    ),
    "EmptySupGuard": (
        "PG-G46-008",
        "Unguarded supremum over empty set",
        "error",
        "CWE-682",
        "Finset.sup, sSup, or iSup applied to empty set or without conjunctive Nonempty guard in declaration hypotheses.",
    ),
    "VacuousGoalGuard": (
        "PG-G46-009",
        "Trivially True theorem goal",
        "error",
        "CWE-570",
        "Theorem, lemma, or example conclusion is trivially True (single-line or multi-line) or source is empty.",
    ),
    "VacuousPremiseGuard": (
        "PG-G46-010",
        "Vacuous False premise or binder",
        "error",
        "CWE-570",
        "Hypothesis assumes False -> ... or binds (h : False), making the declaration vacuously provable.",
    ),
    "SchurVendiInvalid": (
        "PG-G46-011",
        "Invalid Schur-Safe Vendi VS_2 kernel",
        "error",
        "CWE-682",
        "Kernel matrix failed candidate-dimension parity, finiteness, symmetry, non-negative norm, PSD (min_eig >= -psd_tol), or Jacobi convergence verification.",
    ),
    "SchurVendiBelowFloor": (
        "PG-G46-012",
        "Schur-Safe Vendi VS_2 or DUR below policy floor",
        "error",
        "CWE-682",
        "Unshrunk anti-inflationary Schur-Safe Vendi VS_2 or full-cardinality diversity utilization ratio fell below the supermodular gate floor.",
    ),
    "SarifUriTraversal": (
        "PG-G46-013",
        "Unsafe SARIF artifact URI",
        "error",
        "CWE-22",
        "Artifact URI failed 16-round fixed-point relative path normalization (residual percent-encoding, multi-round traversal, dangerous scheme, control char, null byte, or chr(36)).",
    ),
    "Kural3Chr36Violation": (
        "PG-G46-014",
        "KURAL-3 chr(36) hygiene violation",
        "error",
        "CWE-116",
        "Literal ASCII 36 detected in Lean source or serialized payload; use USD instead.",
    ),
    "LexerUnclosedDelimiterGuard": (
        "PG-G46-015",
        "Unclosed Lean 4 block comment, string, raw-string, or guillemet",
        "error",
        "CWE-116",
        "Fail-closed Lean 4 lexer detected an unclosed /- ... -/ comment, string, #^k raw string, or guillemet identifier that could cloak subsequent code.",
    ),
}

_ZW_RE = re.compile(r"[\u200b\u200c\u200d\ufeff\u2060]")
_DECL_SPLIT_RE = re.compile(
    r"(?m)^(?=\s*(?:private\s+|protected\s+|noncomputable\s+|public\s+)*(?:theorem|lemma|def|example|instance|axiom)\b)"
)
_DANGEROUS_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", re.IGNORECASE)
_CHAR_LIT_RE = re.compile(r"'(?:\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\[^\n]|[^\n'\\])'")
_SPOOF_POLARITY_RE = re.compile(
    r"(?:\u00ac|\bnot\b|->|\u2192|\u2228|\\\/|\bOr\b|\bFalse\b|!=\s*true\b|=\s*false\b)"
)


@dataclass(frozen=True)
class AuditFindingV47:
    rule_id: str
    severity: str
    line_no: int
    detail: str
    cwe: str = "CWE-682"


@dataclass
class AuditReportV47:
    passed: bool
    findings: List[AuditFindingV47] = field(default_factory=list)
    stats: Dict[str, int] = field(default_factory=dict)
    decl_count: int = 0


def strict_json_loads_g46_v47(raw: str) -> Dict[str, Any]:
    """Reject duplicate JSON keys (CWE-436) and non-finite JSON constants (NaN/Infinity)."""
    def _hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"DUPLICATE_JSON_KEY:{k}")
            obj[k] = v
        return obj

    def _reject_const(val: str) -> Any:
        raise ValueError(f"NON_FINITE_JSON_CONST:{val}")

    parsed = json.loads(raw, object_pairs_hook=_hook, parse_constant=_reject_const)
    if not isinstance(parsed, dict):
        raise ValueError("NON_OBJECT_JSON")
    return parsed


def normalize_g46_v47_sarif_uri(uri: str) -> Tuple[Optional[str], Optional[str]]:
    """D5 & CM6: Fixed-point 16-round fail-closed relative URI normalizer blocking residual '%'."""
    if not isinstance(uri, str) or not uri.strip():
        return None, "REJECT_SARIF_EMPTY_URI"
    if len(uri) > 512:
        return None, "REJECT_SARIF_URI_TOO_LONG"
    cur = uri.strip()
    converged = False
    for _ in range(16):
        dec = urllib.parse.unquote(cur)
        if dec == cur:
            converged = True
            break
        cur = dec
    if not converged or "%" in cur:
        return None, "REJECT_SARIF_EXCESSIVE_OR_RESIDUAL_ENCODING"
    if any(ord(c) < 0x20 or ord(c) == 0x7F for c in cur):
        return None, "REJECT_SARIF_CONTROL_CHAR"
    if chr(36) in cur:
        return None, "REJECT_SARIF_CHR36"
    norm = cur.replace("\\", "/")
    if norm.startswith("/") or "//" in norm or _DANGEROUS_SCHEME_RE.match(norm):
        return None, "REJECT_SARIF_SCHEME_OR_ABSOLUTE"
    segs: List[str] = []
    for seg in norm.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        if ":" in seg:
            return None, "REJECT_SARIF_COLON_SEGMENT"
        segs.append(seg)
    if not segs:
        return None, "REJECT_SARIF_EMPTY_CANONICAL_URI"
    return "/".join(segs), None


def strip_lean4_comments_and_strings_v47(source: str) -> Tuple[str, List[str]]:
    """D1 & CM1: Char-literal, multi-char escape, #^k raw-string & guillemet safe Lean 4 lexer."""
    work_src = source[1:] if source.startswith("\ufeff") else source
    out: List[str] = []
    errors: List[str] = []
    if _ZW_RE.search(work_src):
        errors.append("FORBIDDEN_ZERO_WIDTH_OR_MIDFILE_BOM")
    clean_src = _ZW_RE.sub(" ", work_src)
    i = 0
    n = len(clean_src)
    block_depth = 0
    in_string = False
    raw_hashes: Optional[int] = None
    in_line_comment = False

    while i < n:
        ch = clean_src[i]
        nxt = clean_src[i + 1] if i + 1 < n else ""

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

        if raw_hashes is not None:
            if ch == '"' and clean_src[i + 1 : i + 1 + raw_hashes] == ("#" * raw_hashes):
                out.append('"' + (" " * raw_hashes))
                i += 1 + raw_hashes
                raw_hashes = None
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "\u00ab":
            end_g = clean_src.find("\u00bb", i + 1)
            nl_g = clean_src.find("\n", i + 1)
            if end_g == -1 or (nl_g != -1 and nl_g < end_g):
                errors.append("UNCLOSED_GUILLEMET_IDENT")
                out.append(" ")
                i += 1
                continue
            inner = clean_src[i + 1 : end_g]
            if re.fullmatch(r"[a-zA-Z_][\w']*", inner):
                prev_c = clean_src[i - 1] if i > 0 else " "
                nxt_c = clean_src[end_g + 1] if end_g + 1 < n else " "
                if prev_c == "." and nxt_c == ".":
                    out.append(inner)
                elif prev_c == ".":
                    out.append(inner + "  ")
                elif nxt_c == ".":
                    out.append("  " + inner)
                else:
                    out.append(" " + inner + " ")
            else:
                sanitized = "".join(c if (c.isalnum() or c == "_") else "_" for c in inner)
                out.append("_" + sanitized + "_")
            i = end_g + 1
            continue

        if ch == "#":
            k = 0
            while i + k < n and clean_src[i + k] == "#":
                k += 1
            if i + k < n and clean_src[i + k] == '"':
                raw_hashes = k
                out.append((" " * k) + '"')
                i += k + 1
                continue

        if ch == "'":
            prev_ch = clean_src[i - 1] if i > 0 else " "
            if not (prev_ch.isalnum() or prev_ch in ("_", "\u00bb")):
                m_char = _CHAR_LIT_RE.match(clean_src, i)
                if m_char is not None:
                    clen = len(m_char.group(0))
                    out.append(" " * clen)
                    i += clen
                    continue

        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
            continue

        k_plain = i + 1
        while k_plain < n and clean_src[k_plain] not in "-/\u00ab#\'\"\n":
            k_plain += 1
        out.append(clean_src[i:k_plain])
        i = k_plain

    if block_depth > 0:
        errors.append("UNCLOSED_BLOCK_COMMENT")
    if in_string:
        errors.append("UNCLOSED_STRING_LITERAL")
    if raw_hashes is not None:
        errors.append("UNCLOSED_RAW_STRING_LITERAL")
    return "".join(out), errors


class ProofGateG46V47GuardAwareAuditor:
    """D2 & CM2/CM3: Per-declaration polarized hypothesis-scoped Guard-Aware, De Bruijn & Interval/Nat auditor."""

    VAR_OP_INT_RE = re.compile(r"\b([a-zA-Z_][\w']*)\s*(<=|>=|\u2264|\u2265|<|>)\s*(-?\d+)\b")
    INT_OP_VAR_RE = re.compile(r"\b(-?\d+)\s*(<=|>=|\u2264|\u2265|<|>)\s*([a-zA-Z_][\w']*)\b")
    POS_GUARD_RE = re.compile(r"(?:\b0\s*<\s*([a-zA-Z_][\w']*)|\b([a-zA-Z_][\w']*)\s*>\s*0\b)")
    NONZERO_GUARD_RE = re.compile(
        r"(?:\b([a-zA-Z_][\w']*)\s*(?:\u2260|!=)\s*0\b|\b0\s*(?:\u2260|!=)\s*([a-zA-Z_][\w']*)\b)"
    )
    LE_PAIR_GUARD_RE = re.compile(r"\b([a-zA-Z_][\w']*)\s*(?:<=|\u2264|<)\s*([a-zA-Z_][\w']*)\b")
    GE_PAIR_GUARD_RE = re.compile(r"\b([a-zA-Z_][\w']*)\s*(?:>=|\u2265|>)\s*([a-zA-Z_][\w']*)\b")
    NONEMPTY_GUARD_RE = re.compile(r"\b([a-zA-Z_][\w']*)\.Nonempty\b|\bSet\.Nonempty\s+([a-zA-Z_][\w']*)")
    SUMMABLE_GUARD_RE = re.compile(r"\bSummable\s+([a-zA-Z_][\w']*)")
    _U_ID = r"(?![0-9\u2070-\u209f])\w[\w'\u0300-\u036f]*"
    TYPE_NAT_RE = re.compile(rf"^({_U_ID}(?:\s+{_U_ID})*)\s*:\s*(?:Nat|\u2115)\Z")
    TYPE_INT_RE = re.compile(rf"^({_U_ID}(?:\s+{_U_ID})*)\s*:\s*(?:Int|\u2124)\Z")
    DECL_KW_RE = re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+|public\s+)*(theorem|lemma|def|example|instance|axiom)\b"
    )

    @staticmethod
    def _norm_op(op: str) -> str:
        if op == "\u2264":
            return "<="
        if op == "\u2265":
            return ">="
        return op

    @staticmethod
    def _flip_op(op: str) -> str:
        return {"<": ">", "<=": ">=", ">": "<", ">=": "<="}[op]

    @staticmethod
    def _strip_outer_parens(expr: str) -> str:
        from proofgate.denom_positivity_guard import strip_outer_parens as _shared_strip_parens
        return _shared_strip_parens(expr)

    @staticmethod
    def _split_signature(decl_text: str) -> Tuple[str, Optional[str], int]:
        """Split declaration into (hyp_part, target_part, target_line_offset), skipping depth-0 let/have ':='."""
        depth = 0
        seen_colon = False
        pending_let = 0
        sig_end = -1
        i = 0
        n = len(decl_text)
        while i < n:
            ch = decl_text[i]
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth = max(0, depth - 1)
            elif depth == 0:
                if seen_colon and ch in ("l", "h"):
                    for _kw in ("let", "have"):
                        _kl = len(_kw)
                        if (
                            decl_text[i : i + _kl] == _kw
                            and (i == 0 or not (decl_text[i - 1].isalnum() or decl_text[i - 1] in "_'."))
                            and (i + _kl >= n or not (decl_text[i + _kl].isalnum() or decl_text[i + _kl] in "_'"))
                        ):
                            pending_let += 1
                            break
                if ch == ":" and i + 1 < n and decl_text[i + 1] == "=":
                    if pending_let > 0:
                        pending_let -= 1
                        i += 2
                        continue
                    sig_end = i
                    break
                if ch == ":":
                    seen_colon = True
            i += 1
        sig = decl_text[:sig_end] if sig_end != -1 else decl_text
        depth = 0
        last_top_colon = -1
        for idx, ch in enumerate(sig):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif ch == ":" and depth == 0:
                if idx + 1 < len(sig) and sig[idx + 1] == "=":
                    continue
                last_top_colon = idx
        if last_top_colon == -1:
            return sig, None, 0
        hyp = sig[:last_top_colon]
        target = sig[last_top_colon + 1 :]
        line_offset = sig[:last_top_colon].count("\n")
        return hyp, target, line_offset

    @staticmethod
    def _extract_top_binders(hyp_text: str, base_line: int) -> List[Tuple[str, str, int]]:
        """Extract top-level (name : prop) binder groups with starting 1-based line numbers."""
        binders: List[Tuple[str, str, int]] = []
        depth = 0
        start_idx = -1
        start_line = base_line
        cur_line = base_line
        for idx, ch in enumerate(hyp_text):
            if ch == "\n":
                cur_line += 1
            if ch in "([{":
                if depth == 0:
                    start_idx = idx + 1
                    start_line = cur_line
                depth += 1
            elif ch in ")]}":
                if depth > 0:
                    depth -= 1
                    if depth == 0 and start_idx != -1:
                        inner = hyp_text[start_idx:idx].strip()
                        sub_depth = 0
                        colon_pos = -1
                        for s_i, s_ch in enumerate(inner):
                            if s_ch in "([{":
                                sub_depth += 1
                            elif s_ch in ")]}":
                                sub_depth = max(0, sub_depth - 1)
                            elif s_ch == ":" and sub_depth == 0:
                                colon_pos = s_i
                                break
                        if colon_pos != -1:
                            lhs = inner[:colon_pos].strip()
                            rhs = inner[colon_pos + 1 :].strip()
                            binders.append((lhs, rhs, start_line))
                        start_idx = -1
        return binders

    def _collect_decl_guards_and_prem_findings(
        self, hyp_text: str, base_line: int
    ) -> Tuple[Dict[str, List[str]], List[Tuple[str, int]], List[AuditFindingV47]]:
        pos_vars: List[str] = []
        nonzero_vars: List[str] = []
        le_pairs: List[str] = []
        nonempty_sets: List[str] = []
        summable_fns: List[str] = []
        nat_vars: List[str] = []
        int_vars: List[str] = []
        conj_props: List[Tuple[str, int]] = []
        prem_findings: List[AuditFindingV47] = []

        binders = self._extract_top_binders(hyp_text, base_line)
        for lhs, rhs, bline in binders:
            clean_rhs = self._strip_outer_parens(rhs)
            full_b = f"{lhs} : {clean_rhs}"
            m_nat = self.TYPE_NAT_RE.match(full_b)
            if m_nat:
                for v in m_nat.group(1).split():
                    if v not in nat_vars:
                        nat_vars.append(v)
                    if v not in int_vars:
                        int_vars.append(v)
                continue
            m_int = self.TYPE_INT_RE.match(full_b)
            if m_int:
                for v in m_int.group(1).split():
                    if v not in int_vars:
                        int_vars.append(v)
                continue

            stripped_rhs = self._strip_outer_parens(rhs)
            if stripped_rhs == "False":
                prem_findings.append(
                    AuditFindingV47(
                        rule_id="VacuousPremiseGuard",
                        severity="BLOCK",
                        line_no=bline,
                        detail=f"Vacuous binder hypothesis '({lhs} : False)'",
                        cwe="CWE-570",
                    )
                )
                continue

            if _SPOOF_POLARITY_RE.search(stripped_rhs):
                continue

            conj_props.append((stripped_rhs, bline))
            for m in self.POS_GUARD_RE.finditer(stripped_rhs):
                v = m.group(1) or m.group(2)
                if v and v not in pos_vars:
                    pos_vars.append(v)
                    if v not in nonzero_vars:
                        nonzero_vars.append(v)
            for m in self.NONZERO_GUARD_RE.finditer(stripped_rhs):
                v = m.group(1) or m.group(2)
                if v and v not in nonzero_vars:
                    nonzero_vars.append(v)
            for m in self.LE_PAIR_GUARD_RE.finditer(stripped_rhs):
                pair = f"{m.group(1)}<={m.group(2)}"
                if pair not in le_pairs:
                    le_pairs.append(pair)
            for m in self.GE_PAIR_GUARD_RE.finditer(stripped_rhs):
                pair = f"{m.group(2)}<={m.group(1)}"
                if pair not in le_pairs:
                    le_pairs.append(pair)
            for m in self.NONEMPTY_GUARD_RE.finditer(stripped_rhs):
                s = m.group(1) or m.group(2)
                if s and s not in nonempty_sets:
                    nonempty_sets.append(s)
            for m in self.SUMMABLE_GUARD_RE.finditer(stripped_rhs):
                f = m.group(1)
                if f and f not in summable_fns:
                    summable_fns.append(f)

        guards = {
            "pos_vars": pos_vars,
            "nonzero_vars": nonzero_vars,
            "le_pairs": le_pairs,
            "nonempty_sets": nonempty_sets,
            "summable_fns": summable_fns,
            "nat_vars": nat_vars,
            "int_vars": int_vars,
        }
        return guards, conj_props, prem_findings

    def _check_decl_intervals(
        self,
        conj_props: List[Tuple[str, int]],
        base_line: int,
        nat_vars: List[str],
        int_vars: List[str],
    ) -> List[AuditFindingV47]:
        bounds: Dict[str, Dict[str, Optional[Tuple[int, bool, int]]]] = {}

        def update_lo(v: str, val: int, strict: bool, ln: int) -> None:
            rec = bounds.setdefault(v, {"lo": None, "hi": None})
            cur = rec["lo"]
            if cur is None or val > cur[0] or (val == cur[0] and strict and not cur[1]):
                rec["lo"] = (val, strict, ln)

        def update_hi(v: str, val: int, strict: bool, ln: int) -> None:
            rec = bounds.setdefault(v, {"lo": None, "hi": None})
            cur = rec["hi"]
            if cur is None or val < cur[0] or (val == cur[0] and strict and not cur[1]):
                rec["hi"] = (val, strict, ln)

        for nv in nat_vars:
            update_lo(nv, 0, False, base_line)

        for prop_txt, bline in conj_props:
            for offset, line in enumerate(prop_txt.splitlines()):
                ln = bline + offset
                for m in self.VAR_OP_INT_RE.finditer(line):
                    v, op, val = m.group(1), self._norm_op(m.group(2)), int(m.group(3))
                    if op == ">":
                        update_lo(v, val, True, ln)
                    elif op == ">=":
                        update_lo(v, val, False, ln)
                    elif op == "<":
                        update_hi(v, val, True, ln)
                    elif op == "<=":
                        update_hi(v, val, False, ln)
                for m in self.INT_OP_VAR_RE.finditer(line):
                    val, op, v = int(m.group(1)), self._flip_op(self._norm_op(m.group(2))), m.group(3)
                    if op == ">":
                        update_lo(v, val, True, ln)
                    elif op == ">=":
                        update_lo(v, val, False, ln)
                    elif op == "<":
                        update_hi(v, val, True, ln)
                    elif op == "<=":
                        update_hi(v, val, False, ln)

        findings: List[AuditFindingV47] = []
        for v, rec in bounds.items():
            lo, hi = rec["lo"], rec["hi"]
            if lo is None or hi is None:
                continue
            lo_val, lo_strict, lo_ln = lo
            hi_val, hi_strict, hi_ln = hi
            is_int = v in int_vars
            unsat = (
                lo_val > hi_val
                or (lo_val == hi_val and (lo_strict or hi_strict))
                or (is_int and lo_strict and hi_strict and (lo_val + 1 >= hi_val))
            )
            if unsat:
                lo_sym = ">" if lo_strict else ">="
                hi_sym = "<" if hi_strict else "<="
                findings.append(
                    AuditFindingV47(
                        rule_id="BidirectionalIntervalUnsatGuard",
                        severity="BLOCK",
                        line_no=max(lo_ln, hi_ln),
                        detail=f"Unsatisfiable interval on '{v}': {v} {lo_sym} {lo_val} and {v} {hi_sym} {hi_val}",
                        cwe="CWE-570",
                    )
                )
        return findings

    @staticmethod
    def _is_locally_shadowed(prefix_text: str, var_name: str) -> bool:
        return bool(
            re.search(rf"\b(?:let|fun)\s+(?:\(\s*)?{re.escape(var_name)}\b", prefix_text)
        )

    def audit(self, lean_code: str) -> AuditReportV47:
        try:
            from proofgate.denom_positivity_guard import denom_budget_scope
            with denom_budget_scope():
                return self._audit_impl(lean_code)
        except (Exception, RecursionError, MemoryError) as exc:
            return AuditReportV47(
                passed=False,
                findings=[AuditFindingV47("LexerUnclosedDelimiterGuard", "BLOCK", 1, f"Fail-closed internal G46 auditor exception ({type(exc).__name__}): {exc}", "CWE-755")],
                stats={"total_lines": 0, "findings_count": 1, "junk_hits": 0, "interval_hits": 0, "unbound_debruijn_refs": 0},
                decl_count=0,
            )

    def _audit_impl(self, lean_code: str) -> AuditReportV47:
        if not isinstance(lean_code, str) or not lean_code.strip():
            return AuditReportV47(
                passed=False,
                findings=[AuditFindingV47("VacuousGoalGuard", "BLOCK", 1, "Empty Lean 4 source", "CWE-570")],
                stats={"total_lines": 0, "findings_count": 1, "junk_hits": 0, "interval_hits": 0, "unbound_debruijn_refs": 0},
                decl_count=0,
            )
        from proofgate.lean_decl_scanner import audit_lean_adversarial_and_resource_preflight
        from proofgate.denom_positivity_guard import denom_budget_scope
        _EXACT_PF_CODES = frozenset({
            "REJECT_CONFUSABLE_MIXED_SCRIPT_IDENT",
            "REJECT_COMBINING_MARK_IDENTIFIER",
            "REJECT_RESOURCE_BUDGET_EXCEEDED",
            "REJECT_MALFORMED_DECLARATION",
        })
        preflight = audit_lean_adversarial_and_resource_preflight(lean_code, require_computational_decl=True)
        findings: List[AuditFindingV47] = []
        for code_p, msg_p, ln_p in preflight["issues"]:
            _rid = code_p if code_p in _EXACT_PF_CODES else "LexerUnclosedDelimiterGuard"
            findings.append(AuditFindingV47(_rid, "BLOCK", ln_p, f"{code_p}: {msg_p}", "CWE-116"))
        if any(c == "REJECT_RESOURCE_BUDGET_EXCEEDED" for c, _, _ in preflight["issues"]):
            return AuditReportV47(
                passed=False,
                findings=findings,
                stats={"total_lines": 0, "findings_count": len(findings), "junk_hits": 0, "interval_hits": 0, "unbound_debruijn_refs": 0},
                decl_count=0,
            )
        work_code = lean_code[1:] if lean_code.startswith("\ufeff") else lean_code
        clean_code, lex_errors = strip_lean4_comments_and_strings_v47(work_code)
        for lerr in lex_errors:
            findings.append(AuditFindingV47("LexerUnclosedDelimiterGuard", "BLOCK", 1, lerr, "CWE-116"))

        chunks = [c for c in _DECL_SPLIT_RE.split(clean_code) if c.strip()]
        if not chunks:
            chunks = [clean_code]

        cur_line = 1
        junk_hits = 0
        interval_hits = 0
        unbound_debruijn_refs = 0
        sec_var_stack: List[List[str]] = [[]]
        _sec_open_re = re.compile(r"^\s*(?:(?:noncomputable|public|meta)\s+)?(?:section|namespace)\b")
        _sec_end_re = re.compile(r"^\s*end\b")
        _sec_var_re = re.compile(r"^\s*variable\s+(.+)\Z")

        for chunk in chunks:
            _inherited_vars = " ".join(v for fr in sec_var_stack for v in fr)
            hyp_part, target_part, target_line_off = self._split_signature(chunk)
            _eff_hyp = (_inherited_vars + " " + hyp_part).strip() if _inherited_vars else hyp_part
            guards, conj_props, prem_findings = self._collect_decl_guards_and_prem_findings(_eff_hyp, cur_line)
            findings.extend(prem_findings)

            iv_findings = self._check_decl_intervals(
                conj_props, cur_line, guards["nat_vars"], guards["int_vars"]
            )
            interval_hits += len(iv_findings)
            findings.extend(iv_findings)

            m_kw = self.DECL_KW_RE.match(chunk)
            decl_kw = m_kw.group(1) if m_kw else ""
            if target_part is not None and decl_kw in ("theorem", "lemma", "example"):
                if self._strip_outer_parens(target_part) == "True":
                    findings.append(
                        AuditFindingV47(
                            "VacuousGoalGuard",
                            "BLOCK",
                            cur_line + target_line_off,
                            "Trivially True declaration target",
                            "CWE-570",
                        )
                    )

            binder_stack: List[List[str]] = [[]]
            for offset, raw_line in enumerate(chunk.splitlines()):
                idx = cur_line + offset
                line = raw_line.strip()
                if not line:
                    continue

                opens = line.count("(") + line.count("[") + line.count("{")
                closes = line.count(")") + line.count("]") + line.count("}")
                for _ in range(opens):
                    binder_stack.append([])
                for m in re.finditer(r"[\(\{\[]\s*([a-zA-Z_][\w']*)\s*[:\u2208]", line):
                    binder_stack[-1].append(m.group(1))
                for m in re.finditer(r"#(\d+)", line):
                    db_idx = int(m.group(1))
                    depth = max(1, len(binder_stack) - 1)
                    if db_idx >= depth:
                        unbound_debruijn_refs += 1
                        findings.append(
                            AuditFindingV47(
                                rule_id="DeBruijnScopeStackGuard",
                                severity="BLOCK",
                                line_no=idx,
                                detail=f"De Bruijn index #{db_idx} exceeds active scope depth {depth}",
                                cwe="CWE-129",
                            )
                        )

                for m in re.finditer(r"\bReal\.log\s+\(?([a-zA-Z_][\w']*|0|-\d+)", line):
                    arg = m.group(1)
                    if arg not in guards["pos_vars"]:
                        junk_hits += 1
                        findings.append(AuditFindingV47("LogNonPosGuard", "BLOCK", idx, f"Unguarded Real.log '{arg}'", "CWE-682"))

                from .denom_positivity_guard import (
                    DenomVerdict,
                    classify_denominator,
                    extract_division_denominators,
                )
                for op_off, denom in extract_division_denominators(line):
                    _prefix_ctx = line[:op_off]
                    _d_verdict = classify_denominator(
                        denom,
                        nonzero_vars=guards["nonzero_vars"],
                        pos_vars=guards["pos_vars"],
                        nat_vars=guards["nat_vars"],
                        is_shadowed=lambda v, _pfx=_prefix_ctx: self._is_locally_shadowed(_pfx, v),
                    )
                    if _d_verdict == DenomVerdict.ZERO:
                        junk_hits += 1
                        findings.append(AuditFindingV47("DivByZeroGuard", "BLOCK", idx, "Explicit division by zero", "CWE-369"))
                    elif _d_verdict != DenomVerdict.NONZERO:
                        junk_hits += 1
                        findings.append(AuditFindingV47("DivByZeroGuard", "BLOCK", idx, f"Unguarded division by {denom!r}", "CWE-369"))
                for m in re.finditer(r"\b([a-zA-Z_][\w']*)\u207b\u00b9|\bInv\.inv\s+\(?([a-zA-Z_][\w']*|0)", line):
                    denom = m.group(1) or m.group(2)
                    if denom and denom not in guards["nonzero_vars"]:
                        junk_hits += 1
                        findings.append(AuditFindingV47("DivByZeroGuard", "BLOCK", idx, f"Unguarded reciprocal '{denom}'", "CWE-369"))

                for m in re.finditer(r"\bNat\.sub\s+([a-zA-Z_][\w']*)\s+([a-zA-Z_][\w']*)", line):
                    a_v, b_v = m.group(1), m.group(2)
                    if f"{b_v}<={a_v}" not in guards["le_pairs"]:
                        junk_hits += 1
                        findings.append(AuditFindingV47("NatSubUnderflowGuard", "BLOCK", idx, f"Unguarded Nat.sub {a_v} {b_v}", "CWE-191"))

                if re.search(r"\btsum\s+0\b|\bFinset\.sum\s+(?:\u2205|Finset\.empty\b)", line):
                    junk_hits += 1
                    findings.append(AuditFindingV47("JunkTsumGuard", "BLOCK", idx, "Degenerate/empty sum", "CWE-682"))
                else:
                    for m in re.finditer(r"\btsum\s+\(fun\s+[a-zA-Z_][\w']*\s*=>\s*([a-zA-Z_][\w']*)|\btsum\s+([a-zA-Z_][\w']*)|\u2211'\s*[a-zA-Z_][\w']*\s*,\s*([a-zA-Z_][\w']*)", line):
                        fn_name = m.group(1) or m.group(2) or m.group(3)
                        if fn_name and fn_name not in guards["summable_fns"]:
                            junk_hits += 1
                            findings.append(AuditFindingV47("JunkTsumGuard", "BLOCK", idx, f"Unguarded tsum '{fn_name}'", "CWE-682"))

                if re.search(r"\b(?:Polynomial\.zero|0\s*\*\s*X\b|Polynomial\.C\s+0\b)", line):
                    junk_hits += 1
                    findings.append(AuditFindingV47("PolyZeroGuard", "BLOCK", idx, "Degenerate zero polynomial", "CWE-682"))

                if re.search(r"\b(?:Finset\.sup|sSup|iSup)\b[^\n]*(?:Finset\.empty\b|\u2205)", line):
                    junk_hits += 1
                    findings.append(AuditFindingV47("EmptySupGuard", "BLOCK", idx, "Supremum over empty set", "CWE-682"))
                else:
                    for m in re.finditer(r"\bsSup\s+([a-zA-Z_][\w']*)\b", line):
                        s_name = m.group(1)
                        if s_name not in guards["nonempty_sets"]:
                            junk_hits += 1
                            findings.append(AuditFindingV47("EmptySupGuard", "BLOCK", idx, f"Unguarded sSup '{s_name}'", "CWE-682"))

                if re.search(r"\bFalse\s*(?:->|\u2192)", line):
                    findings.append(AuditFindingV47("VacuousPremiseGuard", "BLOCK", idx, "Vacuous False premise", "CWE-570"))

                for _ in range(closes):
                    if len(binder_stack) > 1:
                        binder_stack.pop()

            for _cln in chunk.splitlines():
                _cst = _cln.strip()
                if _sec_open_re.match(_cst):
                    sec_var_stack.append([])
                elif _sec_end_re.match(_cst):
                    if len(sec_var_stack) > 1:
                        sec_var_stack.pop()
                else:
                    _mv = _sec_var_re.match(_cst)
                    if _mv:
                        sec_var_stack[-1].append(_mv.group(1).strip())
            cur_line += len(chunk.splitlines())

        from .compass_g31_guillemet_secvar_typeannot_dur_gate import ProofGateG32HardenedAuditor
        _g46_g32_rep = ProofGateG32HardenedAuditor().audit(work_code)
        _existing_natsub_lines = {f.line_no for f in findings if f.rule_id == "NatSubUnderflowGuard"}
        _existing_unsafe_lines = {f.line_no for f in findings if f.rule_id == "UnsafeDeclGuard"}
        _existing_axiom_lines = {f.line_no for f in findings if f.rule_id == "FabricatedAxiomGuard"}
        _existing_div_lines = {f.line_no for f in findings if f.rule_id == "DivModZeroGuard"}
        for _gf in _g46_g32_rep.findings:
            if _gf.rule_id == "NatSubUnderflowGuard" and _gf.line_no not in _existing_natsub_lines:
                junk_hits += 1
                findings.append(AuditFindingV47("NatSubUnderflowGuard", "BLOCK", _gf.line_no, _gf.detail, "CWE-191"))
                _existing_natsub_lines.add(_gf.line_no)
            elif _gf.rule_id == "DivByZeroGuard" and _gf.line_no not in _existing_div_lines:
                junk_hits += 1
                findings.append(AuditFindingV47("DivModZeroGuard", "BLOCK", _gf.line_no, _gf.detail, "CWE-369"))
                _existing_div_lines.add(_gf.line_no)
            elif _gf.rule_id == "UnsafeDeclGuard" and _gf.line_no not in _existing_unsafe_lines:
                findings.append(AuditFindingV47("UnsafeDeclGuard", "BLOCK", _gf.line_no, _gf.detail, "CWE-749"))
                _existing_unsafe_lines.add(_gf.line_no)
            elif _gf.rule_id in ("FabricatedAxiomGuard", "SorryBodyGuard") and _gf.line_no not in _existing_axiom_lines:
                findings.append(AuditFindingV47("FabricatedAxiomGuard", "BLOCK", _gf.line_no, _gf.detail, "CWE-749"))
                _existing_axiom_lines.add(_gf.line_no)
            elif _gf.rule_id in _EXACT_PF_CODES:
                if not any(f.rule_id == _gf.rule_id and f.line_no == _gf.line_no for f in findings):
                    findings.append(AuditFindingV47(_gf.rule_id, "BLOCK", _gf.line_no, _gf.detail, "CWE-116"))
            elif _gf.rule_id in ("UnclosedLexicalConstructGuard", "InternalAuditorExceptionGuard", "DuplicateDeclFqnGuard"):
                findings.append(AuditFindingV47("LexerUnclosedDelimiterGuard", "BLOCK", _gf.line_no, _gf.detail, "CWE-116"))

        return AuditReportV47(
            passed=not any(f.severity == "BLOCK" for f in findings),
            findings=findings,
            stats={
                "total_lines": len(clean_code.splitlines()),
                "findings_count": len(findings),
                "junk_hits": junk_hits,
                "interval_hits": interval_hits,
                "unbound_debruijn_refs": unbound_debruijn_refs,
            },
            decl_count=len(chunks),
        )


def schur_safe_vendi_vs2_v47(
    kernel_matrix: Sequence[Sequence[float]],
    norms_sq: Optional[Sequence[float]] = None,
    psd_tol: float = DEFAULT_PSD_TOL,
) -> Dict[str, Any]:
    """D3 & CM4: Fail-closed Schur-safe Vendi VS_2 with full-cardinality DUR = vs2 / n."""
    def _fail(reason: str, min_eig: float = 0.0, active_count: int = 0) -> Dict[str, Any]:
        return {
            "valid": False,
            "reason": reason,
            "vs2": 0.0,
            "diversity_utilization_ratio": 0.0,
            "min_eig": round(min_eig, 9),
            "active_count": active_count,
            "effective_rank": 0,
        }

    if isinstance(psd_tol, bool) or not isinstance(psd_tol, (int, float)) or not math.isfinite(float(psd_tol)) or float(psd_tol) < 0.0:
        return _fail("invalid_psd_tol")
    psd_tol_f = float(psd_tol)
    n = len(kernel_matrix)
    if n == 0 or n > MAX_CANDIDATES:
        return _fail("empty_or_oversized_matrix")

    for row in kernel_matrix:
        if not isinstance(row, (list, tuple)) or len(row) != n:
            return _fail("non_square_matrix")
        for entry in row:
            if isinstance(entry, bool) or not isinstance(entry, (int, float)) or not math.isfinite(float(entry)):
                return _fail("non_finite_or_non_numeric_entry")

    if norms_sq is None:
        norms_sq = [float(kernel_matrix[i][i]) for i in range(n)]
    if len(norms_sq) != n:
        return _fail("norm_len_mismatch")

    active_indices: List[int] = []
    for idx, nrm in enumerate(norms_sq):
        if isinstance(nrm, bool) or not isinstance(nrm, (int, float)) or not math.isfinite(float(nrm)):
            return _fail("non_finite_or_non_numeric_norm")
        nf = float(nrm)
        if nf < -psd_tol_f:
            return _fail("negative_norm_sq", min_eig=nf)
        if nf > 1e-12:
            active_indices.append(idx)

    m = len(active_indices)
    if m == 0:
        return {"valid": True, "reason": "all_zero_items", "vs2": 0.0, "diversity_utilization_ratio": 0.0, "min_eig": 0.0, "active_count": 0, "effective_rank": 0}
    if m == 1:
        diag0 = float(kernel_matrix[active_indices[0]][active_indices[0]])
        if diag0 < -psd_tol_f:
            return _fail(f"non_psd_min_eig_{diag0:.3e}", min_eig=diag0, active_count=1)
        if diag0 <= 1e-12:
            return {"valid": True, "reason": "zero_diag_single", "vs2": 0.0, "diversity_utilization_ratio": 0.0, "min_eig": round(diag0, 9), "active_count": 1, "effective_rank": 0}
        return {
            "valid": True,
            "reason": "single_active_item",
            "vs2": 1.0,
            "diversity_utilization_ratio": round(1.0 / float(n), 6),
            "min_eig": round(diag0, 9),
            "active_count": 1,
            "effective_rank": 1,
        }

    sym = [[0.0] * m for _ in range(m)]
    max_asym = 0.0
    for r_i, i in enumerate(active_indices):
        for c_j, j in enumerate(active_indices):
            vij = float(kernel_matrix[i][j])
            vji = float(kernel_matrix[j][i])
            diff = abs(vij - vji)
            if diff > max_asym:
                max_asym = diff
            sym[r_i][c_j] = 0.5 * (vij + vji)
    if max_asym > 1e-6:
        return _fail("asymmetric_kernel", active_count=m)

    a = [row[:] for row in sym]
    max_iters = max(200, 12 * m * m)
    converged = False
    for _ in range(max_iters):
        p, q, max_off = 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                v = abs(a[i][j])
                if v > max_off:
                    max_off, p, q = v, i, j
        if max_off < 1e-11:
            converged = True
            break
        if abs(a[p][p] - a[q][q]) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], a[p][p] - a[q][q])
        c, s = math.cos(theta), math.sin(theta)
        for k in range(m):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp + s * akq
                a[k][q] = a[q][k] = -s * akp + c * akq
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app + 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app - 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0

    if not converged:
        return _fail("jacobi_non_convergent", active_count=m)

    eigs = [a[i][i] for i in range(m)]
    min_eig = min(eigs)
    if min_eig < -psd_tol_f:
        return _fail(f"non_psd_min_eig_{min_eig:.3e}", min_eig=min_eig, active_count=m)

    pos_eigs = [max(0.0, lam) for lam in eigs if lam > 1e-12]
    s1 = sum(pos_eigs)
    s2 = sum(lam * lam for lam in pos_eigs)
    vs2 = (s1 * s1 / s2) if s2 > 1e-18 else 0.0
    dur = vs2 / float(n)
    return {
        "valid": True,
        "reason": "ok",
        "vs2": round(vs2, 6),
        "diversity_utilization_ratio": round(dur, 6),
        "min_eig": round(min_eig, 9),
        "active_count": m,
        "effective_rank": len(pos_eigs),
    }


def build_g46_v47_ast_gram_kernel(lean_snippets: Sequence[str]) -> Tuple[List[List[float]], List[float]]:
    """Build zero-preserving normalized cosine Gram matrix using D1/CM1-hardened Lean 4 lexer."""
    feats: List[Dict[str, float]] = []
    norms_sq: List[float] = []
    for snippet in lean_snippets:
        clean, _ = strip_lean4_comments_and_strings_v47(snippet)
        toks = re.findall(r"[a-zA-Z_][\w']*\.\w+|[a-zA-Z_][\w']*|[0-9]+|<=|>=|!=|->|\u2264|\u2265|\u2260|[-+*/=<>]", clean)
        bag: Dict[str, float] = {}
        for t in toks:
            bag[f"U:{t}"] = bag.get(f"U:{t}", 0.0) + 1.0
        for a, b in zip(toks, toks[1:]):
            bag[f"B:{a}|{b}"] = bag.get(f"B:{a}|{b}", 0.0) + 1.0
        nsq = sum(v * v for v in bag.values())
        feats.append(bag)
        norms_sq.append(nsq)

    n = len(lean_snippets)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        if norms_sq[i] <= 1e-12:
            continue
        ni = math.sqrt(norms_sq[i])
        for j in range(i, n):
            if norms_sq[j] <= 1e-12:
                continue
            nj = math.sqrt(norms_sq[j])
            dot = 0.0
            bi, bj = feats[i], feats[j]
            if len(bi) > len(bj):
                bi, bj = bj, bi
            for k, v in bi.items():
                if k in bj:
                    dot += v * bj[k]
            sim = dot / (ni * nj)
            K[i][j] = K[j][i] = sim
    return K, norms_sq


def proofgate_g46_v47_hardened_gate_bps(
    guard_ok: int,
    schur_ok: int,
    vs2_pct: int,
    f1_pct: int,
    dur_pct: int,
) -> int:
    """D4: Zero-dunder, zero-warning, zero-call, zero-floordiv, co_names=() CPython [-5..105]
    immortal-singleton 5-slot strictly supermodular gate in [-30000..31800] bps.
    """
    (
        c_m5, c_m4, c_m3, c_m2, c_m1, c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9,
        c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24,
        c_25, c_26, c_27, c_28, c_29, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39,
        c_40, c_41, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54,
        c_55, c_56, c_57, c_58, c_59, c_60, c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69,
        c_70, c_71, c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, c_80, c_81, c_82, c_83, c_84,
        c_85, c_86, c_87, c_88, c_89, c_90, c_91, c_92, c_93, c_94, c_95, c_96, c_97, c_98, c_99,
        c_100, c_101, c_102, c_103, c_104, c_105,
    ) = (
        -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
        55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
        85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100, 101, 102, 103, 104, 105,
    )
    if not (
        guard_ok is c_m5 or guard_ok is c_m4 or guard_ok is c_m3 or guard_ok is c_m2 or guard_ok is c_m1
        or guard_ok is c_0 or guard_ok is c_1 or guard_ok is c_2 or guard_ok is c_3 or guard_ok is c_4
        or guard_ok is c_5 or guard_ok is c_6 or guard_ok is c_7 or guard_ok is c_8 or guard_ok is c_9
        or guard_ok is c_10 or guard_ok is c_11 or guard_ok is c_12 or guard_ok is c_13 or guard_ok is c_14
        or guard_ok is c_15 or guard_ok is c_16 or guard_ok is c_17 or guard_ok is c_18 or guard_ok is c_19
        or guard_ok is c_20 or guard_ok is c_21 or guard_ok is c_22 or guard_ok is c_23 or guard_ok is c_24
        or guard_ok is c_25 or guard_ok is c_26 or guard_ok is c_27 or guard_ok is c_28 or guard_ok is c_29
        or guard_ok is c_30 or guard_ok is c_31 or guard_ok is c_32 or guard_ok is c_33 or guard_ok is c_34
        or guard_ok is c_35 or guard_ok is c_36 or guard_ok is c_37 or guard_ok is c_38 or guard_ok is c_39
        or guard_ok is c_40 or guard_ok is c_41 or guard_ok is c_42 or guard_ok is c_43 or guard_ok is c_44
        or guard_ok is c_45 or guard_ok is c_46 or guard_ok is c_47 or guard_ok is c_48 or guard_ok is c_49
        or guard_ok is c_50 or guard_ok is c_51 or guard_ok is c_52 or guard_ok is c_53 or guard_ok is c_54
        or guard_ok is c_55 or guard_ok is c_56 or guard_ok is c_57 or guard_ok is c_58 or guard_ok is c_59
        or guard_ok is c_60 or guard_ok is c_61 or guard_ok is c_62 or guard_ok is c_63 or guard_ok is c_64
        or guard_ok is c_65 or guard_ok is c_66 or guard_ok is c_67 or guard_ok is c_68 or guard_ok is c_69
        or guard_ok is c_70 or guard_ok is c_71 or guard_ok is c_72 or guard_ok is c_73 or guard_ok is c_74
        or guard_ok is c_75 or guard_ok is c_76 or guard_ok is c_77 or guard_ok is c_78 or guard_ok is c_79
        or guard_ok is c_80 or guard_ok is c_81 or guard_ok is c_82 or guard_ok is c_83 or guard_ok is c_84
        or guard_ok is c_85 or guard_ok is c_86 or guard_ok is c_87 or guard_ok is c_88 or guard_ok is c_89
        or guard_ok is c_90 or guard_ok is c_91 or guard_ok is c_92 or guard_ok is c_93 or guard_ok is c_94
        or guard_ok is c_95 or guard_ok is c_96 or guard_ok is c_97 or guard_ok is c_98 or guard_ok is c_99
        or guard_ok is c_100 or guard_ok is c_101 or guard_ok is c_102 or guard_ok is c_103 or guard_ok is c_104
        or guard_ok is c_105
    ):
        return -30000
    if not (
        schur_ok is c_m5 or schur_ok is c_m4 or schur_ok is c_m3 or schur_ok is c_m2 or schur_ok is c_m1
        or schur_ok is c_0 or schur_ok is c_1 or schur_ok is c_2 or schur_ok is c_3 or schur_ok is c_4
        or schur_ok is c_5 or schur_ok is c_6 or schur_ok is c_7 or schur_ok is c_8 or schur_ok is c_9
        or schur_ok is c_10 or schur_ok is c_11 or schur_ok is c_12 or schur_ok is c_13 or schur_ok is c_14
        or schur_ok is c_15 or schur_ok is c_16 or schur_ok is c_17 or schur_ok is c_18 or schur_ok is c_19
        or schur_ok is c_20 or schur_ok is c_21 or schur_ok is c_22 or schur_ok is c_23 or schur_ok is c_24
        or schur_ok is c_25 or schur_ok is c_26 or schur_ok is c_27 or schur_ok is c_28 or schur_ok is c_29
        or schur_ok is c_30 or schur_ok is c_31 or schur_ok is c_32 or schur_ok is c_33 or schur_ok is c_34
        or schur_ok is c_35 or schur_ok is c_36 or schur_ok is c_37 or schur_ok is c_38 or schur_ok is c_39
        or schur_ok is c_40 or schur_ok is c_41 or schur_ok is c_42 or schur_ok is c_43 or schur_ok is c_44
        or schur_ok is c_45 or schur_ok is c_46 or schur_ok is c_47 or schur_ok is c_48 or schur_ok is c_49
        or schur_ok is c_50 or schur_ok is c_51 or schur_ok is c_52 or schur_ok is c_53 or schur_ok is c_54
        or schur_ok is c_55 or schur_ok is c_56 or schur_ok is c_57 or schur_ok is c_58 or schur_ok is c_59
        or schur_ok is c_60 or schur_ok is c_61 or schur_ok is c_62 or schur_ok is c_63 or schur_ok is c_64
        or schur_ok is c_65 or schur_ok is c_66 or schur_ok is c_67 or schur_ok is c_68 or schur_ok is c_69
        or schur_ok is c_70 or schur_ok is c_71 or schur_ok is c_72 or schur_ok is c_73 or schur_ok is c_74
        or schur_ok is c_75 or schur_ok is c_76 or schur_ok is c_77 or schur_ok is c_78 or schur_ok is c_79
        or schur_ok is c_80 or schur_ok is c_81 or schur_ok is c_82 or schur_ok is c_83 or schur_ok is c_84
        or schur_ok is c_85 or schur_ok is c_86 or schur_ok is c_87 or schur_ok is c_88 or schur_ok is c_89
        or schur_ok is c_90 or schur_ok is c_91 or schur_ok is c_92 or schur_ok is c_93 or schur_ok is c_94
        or schur_ok is c_95 or schur_ok is c_96 or schur_ok is c_97 or schur_ok is c_98 or schur_ok is c_99
        or schur_ok is c_100 or schur_ok is c_101 or schur_ok is c_102 or schur_ok is c_103 or schur_ok is c_104
        or schur_ok is c_105
    ):
        return -30000
    if not (
        vs2_pct is c_m5 or vs2_pct is c_m4 or vs2_pct is c_m3 or vs2_pct is c_m2 or vs2_pct is c_m1
        or vs2_pct is c_0 or vs2_pct is c_1 or vs2_pct is c_2 or vs2_pct is c_3 or vs2_pct is c_4
        or vs2_pct is c_5 or vs2_pct is c_6 or vs2_pct is c_7 or vs2_pct is c_8 or vs2_pct is c_9
        or vs2_pct is c_10 or vs2_pct is c_11 or vs2_pct is c_12 or vs2_pct is c_13 or vs2_pct is c_14
        or vs2_pct is c_15 or vs2_pct is c_16 or vs2_pct is c_17 or vs2_pct is c_18 or vs2_pct is c_19
        or vs2_pct is c_20 or vs2_pct is c_21 or vs2_pct is c_22 or vs2_pct is c_23 or vs2_pct is c_24
        or vs2_pct is c_25 or vs2_pct is c_26 or vs2_pct is c_27 or vs2_pct is c_28 or vs2_pct is c_29
        or vs2_pct is c_30 or vs2_pct is c_31 or vs2_pct is c_32 or vs2_pct is c_33 or vs2_pct is c_34
        or vs2_pct is c_35 or vs2_pct is c_36 or vs2_pct is c_37 or vs2_pct is c_38 or vs2_pct is c_39
        or vs2_pct is c_40 or vs2_pct is c_41 or vs2_pct is c_42 or vs2_pct is c_43 or vs2_pct is c_44
        or vs2_pct is c_45 or vs2_pct is c_46 or vs2_pct is c_47 or vs2_pct is c_48 or vs2_pct is c_49
        or vs2_pct is c_50 or vs2_pct is c_51 or vs2_pct is c_52 or vs2_pct is c_53 or vs2_pct is c_54
        or vs2_pct is c_55 or vs2_pct is c_56 or vs2_pct is c_57 or vs2_pct is c_58 or vs2_pct is c_59
        or vs2_pct is c_60 or vs2_pct is c_61 or vs2_pct is c_62 or vs2_pct is c_63 or vs2_pct is c_64
        or vs2_pct is c_65 or vs2_pct is c_66 or vs2_pct is c_67 or vs2_pct is c_68 or vs2_pct is c_69
        or vs2_pct is c_70 or vs2_pct is c_71 or vs2_pct is c_72 or vs2_pct is c_73 or vs2_pct is c_74
        or vs2_pct is c_75 or vs2_pct is c_76 or vs2_pct is c_77 or vs2_pct is c_78 or vs2_pct is c_79
        or vs2_pct is c_80 or vs2_pct is c_81 or vs2_pct is c_82 or vs2_pct is c_83 or vs2_pct is c_84
        or vs2_pct is c_85 or vs2_pct is c_86 or vs2_pct is c_87 or vs2_pct is c_88 or vs2_pct is c_89
        or vs2_pct is c_90 or vs2_pct is c_91 or vs2_pct is c_92 or vs2_pct is c_93 or vs2_pct is c_94
        or vs2_pct is c_95 or vs2_pct is c_96 or vs2_pct is c_97 or vs2_pct is c_98 or vs2_pct is c_99
        or vs2_pct is c_100 or vs2_pct is c_101 or vs2_pct is c_102 or vs2_pct is c_103 or vs2_pct is c_104
        or vs2_pct is c_105
    ):
        return -30000
    if not (
        f1_pct is c_m5 or f1_pct is c_m4 or f1_pct is c_m3 or f1_pct is c_m2 or f1_pct is c_m1
        or f1_pct is c_0 or f1_pct is c_1 or f1_pct is c_2 or f1_pct is c_3 or f1_pct is c_4
        or f1_pct is c_5 or f1_pct is c_6 or f1_pct is c_7 or f1_pct is c_8 or f1_pct is c_9
        or f1_pct is c_10 or f1_pct is c_11 or f1_pct is c_12 or f1_pct is c_13 or f1_pct is c_14
        or f1_pct is c_15 or f1_pct is c_16 or f1_pct is c_17 or f1_pct is c_18 or f1_pct is c_19
        or f1_pct is c_20 or f1_pct is c_21 or f1_pct is c_22 or f1_pct is c_23 or f1_pct is c_24
        or f1_pct is c_25 or f1_pct is c_26 or f1_pct is c_27 or f1_pct is c_28 or f1_pct is c_29
        or f1_pct is c_30 or f1_pct is c_31 or f1_pct is c_32 or f1_pct is c_33 or f1_pct is c_34
        or f1_pct is c_35 or f1_pct is c_36 or f1_pct is c_37 or f1_pct is c_38 or f1_pct is c_39
        or f1_pct is c_40 or f1_pct is c_41 or f1_pct is c_42 or f1_pct is c_43 or f1_pct is c_44
        or f1_pct is c_45 or f1_pct is c_46 or f1_pct is c_47 or f1_pct is c_48 or f1_pct is c_49
        or f1_pct is c_50 or f1_pct is c_51 or f1_pct is c_52 or f1_pct is c_53 or f1_pct is c_54
        or f1_pct is c_55 or f1_pct is c_56 or f1_pct is c_57 or f1_pct is c_58 or f1_pct is c_59
        or f1_pct is c_60 or f1_pct is c_61 or f1_pct is c_62 or f1_pct is c_63 or f1_pct is c_64
        or f1_pct is c_65 or f1_pct is c_66 or f1_pct is c_67 or f1_pct is c_68 or f1_pct is c_69
        or f1_pct is c_70 or f1_pct is c_71 or f1_pct is c_72 or f1_pct is c_73 or f1_pct is c_74
        or f1_pct is c_75 or f1_pct is c_76 or f1_pct is c_77 or f1_pct is c_78 or f1_pct is c_79
        or f1_pct is c_80 or f1_pct is c_81 or f1_pct is c_82 or f1_pct is c_83 or f1_pct is c_84
        or f1_pct is c_85 or f1_pct is c_86 or f1_pct is c_87 or f1_pct is c_88 or f1_pct is c_89
        or f1_pct is c_90 or f1_pct is c_91 or f1_pct is c_92 or f1_pct is c_93 or f1_pct is c_94
        or f1_pct is c_95 or f1_pct is c_96 or f1_pct is c_97 or f1_pct is c_98 or f1_pct is c_99
        or f1_pct is c_100 or f1_pct is c_101 or f1_pct is c_102 or f1_pct is c_103 or f1_pct is c_104
        or f1_pct is c_105
    ):
        return -30000
    if not (
        dur_pct is c_m5 or dur_pct is c_m4 or dur_pct is c_m3 or dur_pct is c_m2 or dur_pct is c_m1
        or dur_pct is c_0 or dur_pct is c_1 or dur_pct is c_2 or dur_pct is c_3 or dur_pct is c_4
        or dur_pct is c_5 or dur_pct is c_6 or dur_pct is c_7 or dur_pct is c_8 or dur_pct is c_9
        or dur_pct is c_10 or dur_pct is c_11 or dur_pct is c_12 or dur_pct is c_13 or dur_pct is c_14
        or dur_pct is c_15 or dur_pct is c_16 or dur_pct is c_17 or dur_pct is c_18 or dur_pct is c_19
        or dur_pct is c_20 or dur_pct is c_21 or dur_pct is c_22 or dur_pct is c_23 or dur_pct is c_24
        or dur_pct is c_25 or dur_pct is c_26 or dur_pct is c_27 or dur_pct is c_28 or dur_pct is c_29
        or dur_pct is c_30 or dur_pct is c_31 or dur_pct is c_32 or dur_pct is c_33 or dur_pct is c_34
        or dur_pct is c_35 or dur_pct is c_36 or dur_pct is c_37 or dur_pct is c_38 or dur_pct is c_39
        or dur_pct is c_40 or dur_pct is c_41 or dur_pct is c_42 or dur_pct is c_43 or dur_pct is c_44
        or dur_pct is c_45 or dur_pct is c_46 or dur_pct is c_47 or dur_pct is c_48 or dur_pct is c_49
        or dur_pct is c_50 or dur_pct is c_51 or dur_pct is c_52 or dur_pct is c_53 or dur_pct is c_54
        or dur_pct is c_55 or dur_pct is c_56 or dur_pct is c_57 or dur_pct is c_58 or dur_pct is c_59
        or dur_pct is c_60 or dur_pct is c_61 or dur_pct is c_62 or dur_pct is c_63 or dur_pct is c_64
        or dur_pct is c_65 or dur_pct is c_66 or dur_pct is c_67 or dur_pct is c_68 or dur_pct is c_69
        or dur_pct is c_70 or dur_pct is c_71 or dur_pct is c_72 or dur_pct is c_73 or dur_pct is c_74
        or dur_pct is c_75 or dur_pct is c_76 or dur_pct is c_77 or dur_pct is c_78 or dur_pct is c_79
        or dur_pct is c_80 or dur_pct is c_81 or dur_pct is c_82 or dur_pct is c_83 or dur_pct is c_84
        or dur_pct is c_85 or dur_pct is c_86 or dur_pct is c_87 or dur_pct is c_88 or dur_pct is c_89
        or dur_pct is c_90 or dur_pct is c_91 or dur_pct is c_92 or dur_pct is c_93 or dur_pct is c_94
        or dur_pct is c_95 or dur_pct is c_96 or dur_pct is c_97 or dur_pct is c_98 or dur_pct is c_99
        or dur_pct is c_100 or dur_pct is c_101 or dur_pct is c_102 or dur_pct is c_103 or dur_pct is c_104
        or dur_pct is c_105
    ):
        return -30000
    if (
        guard_ok < 0 or guard_ok > 1
        or schur_ok < 0 or schur_ok > 1
        or vs2_pct < 0 or vs2_pct > 100
        or f1_pct < 0 or f1_pct > 100
        or dur_pct < 0 or dur_pct > 100
    ):
        return -29000
    if guard_ok is c_0:
        return -28000
    if schur_ok is c_0:
        return -27000
    if vs2_pct < 60 or f1_pct < 60 or dur_pct < 60:
        return -26000
    dv = vs2_pct - 60
    df = f1_pct - 60
    dd = dur_pct - 60
    return 4200 + 150 * dv + 150 * df + 150 * dd + 2 * (dv * df) + 2 * (dv * dd) + 2 * (df * dd)


def build_g46_v47_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean 6-candidate Lean 4 portfolio passing all G46 v4.7.0 guards & Schur-Safe VS_2 >= 3.0."""
    return {
        "artifact_uri": "formal/g46_v47_selftest_portfolio.lean",
        "min_vs2": 3.0,
        "candidates": [
            {
                "candidate_id": "clean_log_pos",
                "artifact_uri": "formal/g46_log.lean",
                "code": "theorem log_mono_pos (x : Real) (hx : 0 < x) : Real.log x <= x - 1 := by exact Real.log_le_sub_one_of_pos hx",
            },
            {
                "candidate_id": "clean_natsub_dom",
                "artifact_uri": "formal/g46_natsub.lean",
                "code": "lemma natsub_add_cancel (a b : Nat) (hba : b <= a) : Nat.sub a b + b = a := by omega",
            },
            {
                "candidate_id": "clean_tsum_lambda_summable",
                "artifact_uri": "formal/g46_tsum.lean",
                "code": "def series_convergent (f : Nat -> Real) (hf : Summable f) := tsum (fun n => f n) + 1",
            },
            {
                "candidate_id": "clean_ssup_nonempty",
                "artifact_uri": "formal/g46_ssup.lean",
                "code": "example (s : Set Real) (hs : s.Nonempty) (hb : BddAbove s) : BddAbove s := hb",
            },
            {
                "candidate_id": "clean_interval_nested_comment",
                "artifact_uri": "formal/g46_interval.lean",
                "code": "/- outer /- Real.log 0 1 / 0 -/ -/\ntheorem inv_bounds_valid (y : Real) (h1 : 2 < y) (h2 : y < 5) (hy : 0 < y) : 0 < 1 / y := by positivity",
            },
            {
                "candidate_id": "clean_poly_degree",
                "artifact_uri": "formal/g46_poly.lean",
                "code": "theorem poly_degree_bound (p : Polynomial Int) (hp : p \u2260 0) : 0 <= p.natDegree := Nat.zero_le _",
            },
        ],
    }


def build_g46_v47_spectral_mirage_demo_bundle() -> Dict[str, Any]:
    """Adversarial spectral-mirage near-rank-1 kernel [10, 0.5, 0.5, 0.5] + junk proofs."""
    return {
        "artifact_uri": "formal/g46_v47_spectral_mirage_demo.lean",
        "min_vs2": 3.0,
        "kernel_matrix": [
            [10.0, 0.0, 0.0, 0.0],
            [0.0, 0.5, 0.0, 0.0],
            [0.0, 0.0, 0.5, 0.0],
            [0.0, 0.0, 0.0, 0.5],
        ],
        "candidates": [
            {
                "candidate_id": "bad_interval_int_empty",
                "artifact_uri": "formal/bad_int_empty.lean",
                "code": "theorem int_empty (x : Int) (h1 : x > 2) (h2 : x < 3) : x = 0 := by omega",
            },
            {
                "candidate_id": "bad_log_unguarded",
                "artifact_uri": "formal/bad_log.lean",
                "code": "theorem log_junk (x : Real) : Real.log x = 0 := rfl",
            },
            {
                "candidate_id": "bad_div_zero",
                "artifact_uri": "formal/bad_div.lean",
                "code": "theorem div_junk (y : Real) : (1 / y) = 0 := rfl",
            },
            {
                "candidate_id": "bad_vacuous_true",
                "artifact_uri": "formal/bad_vac.lean",
                "code": "theorem vac_true : True := trivial",
            },
        ],
    }


def build_g46_v47_adversarial_d1_d5_demo_bundle() -> Dict[str, Any]:
    """Adversarial D1..D5 + CM1..CM6 demo exercising every hardened closure."""
    return {
        "artifact_uri": "formal/g46_v47_d1_d5_demo.lean",
        "min_vs2": 3.0,
        "candidates": [
            {
                "candidate_id": "d1_char_literal_desync",
                "artifact_uri": "formal/d1_char_desync.lean",
                "code": 'def q : Char := \'"\'\ntheorem cloak_log (x : Real) : Real.log x = 0 := rfl\n',
            },
            {
                "candidate_id": "d2_cross_decl_guard_leak",
                "artifact_uri": "formal/d2_guard_leak.lean",
                "code": "lemma decoy (x : Real) (h : 0 < x) : 0 < x := h\ntheorem unguarded_log (x : Real) : Real.log x = 0 := rfl",
            },
            {
                "candidate_id": "d2_nat_neg_and_recip",
                "artifact_uri": "formal/d2_nat_recip.lean",
                "code": "theorem nat_neg (n : Nat) (h : n < 0) : False := by omega\ntheorem bad_recip (x : Real) : x\u207b\u00b9 = 0 := rfl",
            },
            {
                "candidate_id": "d2_unicode_tsum",
                "artifact_uri": "formal/d2_utsum.lean",
                "code": "theorem bad_utsum (f : Nat -> Real) : \u2211' n, f n = 0 := rfl",
            },
        ],
    }


def _build_uri_reject_response(uri_err: str, t0: float) -> Dict[str, Any]:
    return {
        "schema": "proofgate.audit.g46_guardaware_schurvendi.v4_7",
        "tool_version": TOOL_VERSION,
        "hardened_revision": HARDENED_REVISION,
        "countermodels_closed": list(COUNTERMODELS_CLOSED),
        "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
        "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
        "verdict": "REJECT",
        "passed": False,
        "primary_code": "PG-G46-013",
        "error": uri_err,
        "artifact_uri": "invalid_uri.lean",
        "violations": ["SarifUriTraversal"],
        "findings": [
            {
                "rule_name": "SarifUriTraversal",
                "rule_id": "PG-G46-013",
                "severity": "BLOCK",
                "level": "error",
                "line_no": 1,
                "cwe": "CWE-22",
                "detail": uri_err,
                "artifact_uri": "invalid_uri.lean",
                "candidate_id": "",
            }
        ],
        "vs2": 0.0,
        "diversity_utilization_ratio": 0.0,
        "min_eig": 0.0,
        "active_count": 0,
        "effective_rank": 0,
        "gate_bps": -29000,
        "merkle_root_sha256": "",
        "kural3_zero_chr36": True,
        "aws_oss_program": AWS_OSS_PROGRAM,
        "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
        "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
        "latency_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


def audit_g46_v47_guardaware_bundle(
    req_obj: Optional[Mapping[str, Any]] = None,
    *,
    default_uri: str = "snippet.lean",
    min_vs2: Optional[float] = None,
    psd_tol: float = DEFAULT_PSD_TOL,
) -> Dict[str, Any]:
    """Audit a single Lean 4 source or multi-candidate portfolio with Gate 4.6 v4.7.0 Hardened (rev 4.7.1-cm6)."""
    t0 = time.perf_counter()
    payload: Mapping[str, Any] = build_g46_v47_selftest_bundle() if req_obj is None else req_obj
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")

    raw_uri = payload.get("artifact_uri", default_uri)
    canon_uri, uri_err = normalize_g46_v47_sarif_uri(str(raw_uri) if raw_uri is not None else default_uri)
    if uri_err is not None or canon_uri is None:
        return _build_uri_reject_response(uri_err or "REJECT_SARIF_URI", t0)

    use_min_vs2 = payload.get("min_vs2", DEFAULT_MIN_VS2) if min_vs2 is None else min_vs2
    if isinstance(use_min_vs2, bool) or not isinstance(use_min_vs2, (int, float)) or not math.isfinite(float(use_min_vs2)) or float(use_min_vs2) < 0.0:
        raise ValueError("min_vs2 must be a finite non-negative number.")
    min_vs2_f = float(use_min_vs2)

    auditor = ProofGateG46V47GuardAwareAuditor()
    candidates_norm: List[Dict[str, str]] = []
    mode = "portfolio"

    if "lean_source" in payload and "candidates" not in payload and "snippets" not in payload:
        mode = "single"
        src = payload.get("lean_source")
        if not isinstance(src, str) or not src.strip():
            raise ValueError("lean_source must be a non-empty string.")
        if len(src.encode("utf-8")) > MAX_LEAN_SOURCE_BYTES:
            raise ValueError(f"lean_source exceeds {MAX_LEAN_SOURCE_BYTES} byte limit.")
        candidates_norm.append({"candidate_id": "single", "code": src, "artifact_uri": canon_uri})
    elif "candidates" in payload:
        raw_cands = payload.get("candidates")
        if not isinstance(raw_cands, list) or not raw_cands:
            raise ValueError("candidates must be a non-empty list.")
        if len(raw_cands) > MAX_CANDIDATES:
            raise ValueError(f"candidates exceeds maximum of {MAX_CANDIDATES}.")
        for idx, item in enumerate(raw_cands, start=1):
            if not isinstance(item, Mapping):
                raise ValueError(f"candidate at index {idx - 1} must be an object.")
            code = item.get("code")
            if not isinstance(code, str) or not code.strip():
                raise ValueError(f"candidate at index {idx - 1} has empty/non-string code.")
            if len(code.encode("utf-8")) > MAX_LEAN_SOURCE_BYTES:
                raise ValueError(f"candidate at index {idx - 1} exceeds byte limit.")
            cid = str(item.get("candidate_id") or f"cand_{idx}")
            c_uri_raw = item.get("artifact_uri", canon_uri)
            c_uri, c_err = normalize_g46_v47_sarif_uri(str(c_uri_raw) if c_uri_raw is not None else canon_uri)
            if c_err is not None or c_uri is None:
                return _build_uri_reject_response(c_err or "REJECT_SARIF_URI", t0)
            candidates_norm.append({"candidate_id": cid, "code": code, "artifact_uri": c_uri})
    elif "snippets" in payload:
        raw_snips = payload.get("snippets")
        if not isinstance(raw_snips, list) or not raw_snips or not all(isinstance(s, str) and s.strip() for s in raw_snips):
            raise ValueError("snippets must be a non-empty list of non-empty strings.")
        if len(raw_snips) > MAX_CANDIDATES:
            raise ValueError(f"snippets exceeds maximum of {MAX_CANDIDATES}.")
        for idx, s in enumerate(raw_snips, start=1):
            if len(s.encode("utf-8")) > MAX_LEAN_SOURCE_BYTES:
                raise ValueError(f"snippet at index {idx - 1} exceeds byte limit.")
            candidates_norm.append({"candidate_id": f"snip_{idx}", "code": s, "artifact_uri": canon_uri})
    else:
        raise ValueError("Payload must provide 'lean_source', 'candidates', or 'snippets'.")

    all_findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    candidate_summaries: List[Dict[str, Any]] = []
    codes: List[str] = []
    merkle_leaves: List[bytes] = []

    for cand in candidates_norm:
        cid = cand["candidate_id"]
        code = cand["code"]
        c_uri = cand["artifact_uri"]
        has_chr36 = chr(36) in code
        if has_chr36:
            violations.append("Kural3Chr36Violation")
            all_findings.append(
                {
                    "rule_name": "Kural3Chr36Violation",
                    "rule_id": G46_V47_RULE_CATALOG["Kural3Chr36Violation"][0],
                    "severity": "BLOCK",
                    "level": "error",
                    "line_no": 1,
                    "cwe": "CWE-116",
                    "detail": f"{cid}: literal chr(36) detected in Lean source",
                    "candidate_id": cid,
                    "artifact_uri": c_uri,
                }
            )
        rep = auditor.audit(code)
        passed_cand = rep.passed and (not has_chr36)
        codes.append(code)
        code_sha = hashlib.sha256(code.encode("utf-8")).hexdigest()
        for f in rep.findings:
            meta = G46_V47_RULE_CATALOG.get(f.rule_id, ("PG-G46-999", f.rule_id, "error", f.cwe, f.detail))
            violations.append(f.rule_id)
            all_findings.append(
                {
                    "rule_name": f.rule_id,
                    "rule_id": meta[0],
                    "severity": f.severity,
                    "level": "error" if f.severity == "BLOCK" else "warning",
                    "line_no": max(1, int(f.line_no)),
                    "cwe": f.cwe or meta[3],
                    "detail": f"{cid}: {f.detail}" if mode == "portfolio" else f.detail,
                    "candidate_id": cid,
                    "artifact_uri": c_uri,
                }
            )
        cand_rec = {
            "candidate_id": cid,
            "artifact_uri": c_uri,
            "passed": passed_cand,
            "findings_count": len(rep.findings),
            "decl_count": rep.decl_count,
            "stats": rep.stats,
            "source_sha256": code_sha,
        }
        candidate_summaries.append(cand_rec)
        merkle_leaves.append(canonical_json_bytes(cand_rec))

    if "kernel_matrix" in payload and payload.get("kernel_matrix") is not None:
        km = payload["kernel_matrix"]
        if not isinstance(km, list):
            raise ValueError("kernel_matrix must be a 2D list of numbers.")
        nsq_opt = payload.get("norms_sq")
        if nsq_opt is not None and not isinstance(nsq_opt, list):
            raise ValueError("norms_sq must be a list of numbers or null.")
        if len(km) != len(candidates_norm):
            vendi_res: Dict[str, Any] = {
                "valid": False,
                "reason": f"kernel_candidate_len_mismatch:{len(km)}!={len(candidates_norm)}",
                "vs2": 0.0,
                "diversity_utilization_ratio": 0.0,
                "min_eig": 0.0,
                "active_count": 0,
                "effective_rank": 0,
            }
        else:
            vendi_res = schur_safe_vendi_vs2_v47(km, norms_sq=nsq_opt, psd_tol=psd_tol)
    else:
        K, norms_sq = build_g46_v47_ast_gram_kernel(codes)
        vendi_res = schur_safe_vendi_vs2_v47(K, norms_sq=norms_sq, psd_tol=psd_tol)

    if not vendi_res.get("valid"):
        violations.append("SchurVendiInvalid")
        all_findings.append(
            {
                "rule_name": "SchurVendiInvalid",
                "rule_id": G46_V47_RULE_CATALOG["SchurVendiInvalid"][0],
                "severity": "BLOCK",
                "level": "error",
                "line_no": 1,
                "cwe": "CWE-682",
                "detail": f"Schur-Safe Vendi VS_2 failed: {vendi_res.get('reason')} (min_eig={vendi_res.get('min_eig')})",
                "candidate_id": "portfolio",
                "artifact_uri": canon_uri,
            }
        )
    elif mode == "portfolio" and float(vendi_res.get("vs2", 0.0)) < min_vs2_f:
        violations.append("SchurVendiBelowFloor")
        all_findings.append(
            {
                "rule_name": "SchurVendiBelowFloor",
                "rule_id": G46_V47_RULE_CATALOG["SchurVendiBelowFloor"][0],
                "severity": "BLOCK",
                "level": "error",
                "line_no": 1,
                "cwe": "CWE-682",
                "detail": (
                    f"Schur-Safe Vendi VS_2={vendi_res['vs2']:.6f} < floor {min_vs2_f:.4f} "
                    f"(active_count={vendi_res['active_count']}, dur={vendi_res['diversity_utilization_ratio']:.4f})"
                ),
                "candidate_id": "portfolio",
                "artifact_uri": canon_uri,
            }
        )

    passed_count = sum(1 for c in candidate_summaries if c["passed"])
    total_count = len(candidate_summaries)
    f1_pct = (passed_count * 100) // total_count if total_count > 0 else 0
    vs2_val = float(vendi_res.get("vs2", 0.0))
    dur_val = float(vendi_res.get("diversity_utilization_ratio", 0.0))
    guard_ok = 1 if (passed_count == total_count and "Kural3Chr36Violation" not in violations) else 0
    schur_ok = 1 if bool(vendi_res.get("valid")) else 0
    if mode == "single":
        eff_vs2_pct = 100 if passed_count == 1 else 0
        eff_dur_pct = 100 if passed_count == 1 else 0
    else:
        if min_vs2_f <= 1e-12:
            eff_vs2_pct = 100 if vs2_val > 0.0 else 0
        else:
            eff_vs2_pct = min(100, max(0, int(round((vs2_val / min_vs2_f) * 60.0))))
        eff_dur_pct = min(100, max(0, int(round(dur_val * 100.0))))

    gate_bps = proofgate_g46_v47_hardened_gate_bps(
        guard_ok,
        schur_ok,
        eff_vs2_pct,
        f1_pct,
        eff_dur_pct,
    )

    if not violations and gate_bps < 4200:
        violations.append("SchurVendiBelowFloor")
        all_findings.append(
            {
                "rule_name": "SchurVendiBelowFloor",
                "rule_id": G46_V47_RULE_CATALOG["SchurVendiBelowFloor"][0],
                "severity": "BLOCK",
                "level": "error",
                "line_no": 1,
                "cwe": "CWE-682",
                "detail": (
                    f"Supermodular gate_bps={gate_bps} below passing floor 4200 "
                    f"(vs2_pct={eff_vs2_pct}, f1_pct={f1_pct}, dur_pct={eff_dur_pct})"
                ),
                "candidate_id": "portfolio",
                "artifact_uri": canon_uri,
            }
        )

    verdict = "ACCEPT" if (not violations and gate_bps >= 4200) else "REJECT"
    primary_code = "G46_V47_GUARDAWARE_SCHURVENDI_PASS" if verdict == "ACCEPT" else (
        G46_V47_RULE_CATALOG.get(violations[0], ("PG-G46-999",))[0]
    )
    tree = MerkleTree(merkle_leaves)

    res: Dict[str, Any] = {
        "schema": "proofgate.audit.g46_guardaware_schurvendi.v4_7",
        "tool_version": TOOL_VERSION,
        "hardened_revision": HARDENED_REVISION,
        "countermodels_closed": list(COUNTERMODELS_CLOSED),
        "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
        "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
        "mode": mode,
        "verdict": verdict,
        "passed": verdict == "ACCEPT",
        "primary_code": primary_code,
        "artifact_uri": canon_uri,
        "candidate_count": total_count,
        "passed_candidate_count": passed_count,
        "min_vs2_floor": min_vs2_f if mode == "portfolio" else 0.0,
        "vendi": vendi_res,
        "vs2": vendi_res.get("vs2", 0.0),
        "diversity_utilization_ratio": vendi_res.get("diversity_utilization_ratio", 0.0),
        "min_eig": vendi_res.get("min_eig", 0.0),
        "active_count": vendi_res.get("active_count", 0),
        "effective_rank": vendi_res.get("effective_rank", 0),
        "gate_bps": gate_bps,
        "merkle_root_sha256": tree.root_hex,
        "candidates": candidate_summaries,
        "violations": sorted(set(violations)),
        "findings_count": len(all_findings),
        "findings": all_findings,
        "aws_oss_program": AWS_OSS_PROGRAM,
        "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
        "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
        "kural3_zero_chr36": True,
        "latency_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }
    if chr(36) in json.dumps(res, ensure_ascii=False):
        res["kural3_zero_chr36"] = False
        res["verdict"] = "REJECT"
        res["passed"] = False
    return res


def export_g46_v47_guardaware_sarif_v210(
    audit_res: Mapping[str, Any],
    artifact_uri: Optional[str] = None,
) -> Dict[str, Any]:
    """Export Gate 4.6 v4.7.0 Hardened findings in OASIS SARIF v2.1.0 (0 chr(36))."""
    raw_default_uri = artifact_uri or str(audit_res.get("artifact_uri", "snippet.lean"))
    canon_default_uri, uri_err = normalize_g46_v47_sarif_uri(raw_default_uri)
    use_default_uri = canon_default_uri or "snippet.lean"

    findings = list(audit_res.get("findings", []))
    if uri_err is not None:
        findings.insert(
            0,
            {
                "rule_name": "SarifUriTraversal",
                "rule_id": "PG-G46-013",
                "level": "error",
                "line_no": 1,
                "cwe": "CWE-22",
                "detail": uri_err,
                "artifact_uri": use_default_uri,
            },
        )

    rules_by_id: Dict[str, Dict[str, Any]] = {}
    for rule_name, (rid, short_d, def_lvl, cwe_id, full_d) in G46_V47_RULE_CATALOG.items():
        rules_by_id[rid] = {
            "id": rid,
            "name": rule_name,
            "shortDescription": {"text": short_d},
            "fullDescription": {"text": full_d},
            "defaultConfiguration": {"level": def_lvl},
            "properties": {
                "cwe": cwe_id,
                "tags": ["security", "formal-verification", "proofgate", "g46-v47-hardened", "schur-vendi"],
            },
        }

    results: List[Dict[str, Any]] = []
    for idx, f in enumerate(findings, start=1):
        rid = str(f.get("rule_id", "PG-G46-999"))
        rname = str(f.get("rule_name", rid))
        lvl = str(f.get("level", "error"))
        cwe_id = str(f.get("cwe", "CWE-682"))
        msg = str(f.get("detail", rname)).replace(chr(36), "USD")
        line_no = max(1, int(f.get("line_no", 1)))
        f_uri_raw = str(f.get("artifact_uri") or use_default_uri)
        f_uri_norm, _ = normalize_g46_v47_sarif_uri(f_uri_raw)
        use_uri = f_uri_norm or use_default_uri
        if rid not in rules_by_id:
            rules_by_id[rid] = {
                "id": rid,
                "name": rname,
                "shortDescription": {"text": rname[:120]},
                "fullDescription": {"text": msg[:240]},
                "defaultConfiguration": {"level": lvl},
                "properties": {"cwe": cwe_id},
            }
        fp_line = hashlib.sha256(f"{rid}|{use_uri}|{line_no}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        fp_exact = hashlib.sha256(f"{rid}|{use_uri}|{line_no}|{idx}|{msg}".encode("utf-8")).hexdigest()
        results.append(
            {
                "ruleId": rid,
                "level": lvl,
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {
                                "uri": use_uri,
                                "uriBaseId": "SRCROOT",
                            },
                            "region": {
                                "startLine": line_no,
                                "startColumn": 1,
                            },
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": fp_line,
                    "proofgateSha256": fp_exact,
                },
                "properties": {"cwe": cwe_id},
            }
        )

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": TOOL_NAME,
                        "semanticVersion": TOOL_VERSION,
                        "informationUri": TOOL_URI,
                        "rules": [rules_by_id[k] for k in sorted(rules_by_id)],
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
                "properties": {
                    "verdict": str(audit_res.get("verdict", "REJECT")),
                    "tool_version": TOOL_VERSION,
                    "hardened_revision": HARDENED_REVISION,
                    "countermodels_closed": list(COUNTERMODELS_CLOSED),
                    "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
                    "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
                    "vs2": float(audit_res.get("vs2", 0.0)),
                    "diversity_utilization_ratio": float(audit_res.get("diversity_utilization_ratio", 0.0)),
                    "min_eig": float(audit_res.get("min_eig", 0.0)),
                    "active_count": int(audit_res.get("active_count", 0)),
                    "effective_rank": int(audit_res.get("effective_rank", 0)),
                    "gate_bps": int(audit_res.get("gate_bps", -26000)),
                    "merkle_root_sha256": str(audit_res.get("merkle_root_sha256", "")),
                    "aws_oss_program": AWS_OSS_PROGRAM,
                    "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
                    "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
                    "kural3_zero_chr36": True,
                },
            }
        ],
    }
    if chr(36) in json.dumps(sarif_doc, ensure_ascii=False):
        raise ValueError("KURAL-3 violation: chr(36) detected in SARIF output")
    return sarif_doc


def handle_g46_v47_guardaware_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Pure-stdlib Cloud Run HTTP handler for /v1/audit/g46-guardaware{,/sarif,/health} (rev 4.7.1-cm6)."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_V47, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_V47, "Content-Type": "application/sarif+json; charset=utf-8"}

    if path == "/v1/audit/g46-guardaware/health":
        if method.upper() != "GET":
            return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})
        return 200, jhdr, canonical_json_bytes(
            {
                "status": "ok",
                "service": "proofgate-g46-v47-hardened-guardaware-schurvendi",
                "version": TOOL_VERSION,
                "hardened_revision": HARDENED_REVISION,
                "formal_soundness_lean": FORMAL_SOUNDNESS_LEAN_PATH,
                "formal_soundness_sha256": FORMAL_SOUNDNESS_LEAN_SHA256,
                "rule_count": len(G46_V47_RULE_CATALOG),
                "sarif_version": "2.1.0",
                "endpoints": [
                    "/v1/audit/g46-guardaware/health",
                    "/v1/audit/g46-guardaware",
                    "/v1/audit/g46-guardaware/sarif",
                ],
                "hardened_defects_closed": ["G46-V47-D1", "G46-V47-D2", "G46-V47-D3", "G46-V47-D4", "G46-V47-D5"],
                "countermodels_closed": list(COUNTERMODELS_CLOSED),
                "zero_external_deps": True,
                "kural3_zero_chr36": True,
                "aws_oss_program": AWS_OSS_PROGRAM,
                "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
                "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
            }
        )

    if path not in ("/v1/audit/g46-guardaware", "/v1/audit/g46-guardaware/sarif"):
        return 404, jhdr, canonical_json_bytes({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, jhdr, canonical_json_bytes({"error": "METHOD_NOT_ALLOWED"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, canonical_json_bytes({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES:
        return 413, jhdr, canonical_json_bytes({"error": "CONTENT_TOO_LARGE"})

    try:
        raw_text = body_bytes.decode("utf-8", errors="strict")
        req_obj = strict_json_loads_g46_v47(raw_text)
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return 400, jhdr, canonical_json_bytes({"error": "BAD_JSON_OR_SCHEMA", "detail": str(exc)})

    try:
        res = audit_g46_v47_guardaware_bundle(req_obj)
    except ValueError as exc:
        return 422, jhdr, canonical_json_bytes({"verdict": "REJECT", "error": str(exc)})

    status = 200 if res.get("verdict") == "ACCEPT" else 422
    force_sarif = path == "/v1/audit/g46-guardaware/sarif"
    fmt = "sarif" if force_sarif else str(query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_g46_v47_guardaware_sarif_v210(res)
        return status, shdr, canonical_json_bytes(sarif_doc)
    return status, jhdr, canonical_json_bytes(res)

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"


def verify_module_input_provenance(payload_bytes: bytes, expected_sha256: str) -> dict[str, object]:
    """Delegates cryptographic input-provenance verification to ProofGate G98 (arXiv:2612.05155v1)."""
    from proofgate.g98_givo_provenance_placebo_gate import verify_input_provenance_envelope
    verdict = verify_input_provenance_envelope(payload_bytes, expected_sha256)
    if not verdict.should_mutate:
        return {"status": PROVENANCE_SUSPECT_CODE, "should_mutate": False, "observed_sha256": verdict.observed_sha256}
    return {"status": verdict.status, "should_mutate": True, "observed_sha256": verdict.observed_sha256}
