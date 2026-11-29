#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 7.9 v2.0 (G79-v2): Target-Anchored Multi-Layer Proof Dissimilarity,
Exact O(1)-Update Leave-One-Out Order-2 Vendi Anomaly Score (VAS_2), Hardened
SpecDiffRewardHackGate v4.1.0 (G79-D1..D6 Closure), Recursive-Safe Envelope-Pruned
IDF-WL AST Clone Filter, C5 6-Ring Pure-AST Supermodular Gate, OASIS SARIF v2.1.0,
CLI (`check-g79`), and ProofGate-Live Cloud Run `/v1/audit/g79` Router.

Work Item: IS-AKEREMP-55F872 (closes FLEX-202611282359-6DE86E & G79-D1..D6)
Primary Literature Grounding:
  1. Nikolaos Nikolaou (2026), How Far Apart Are Two Proofs? Measuring Proof
     Dissimilarity in a Proof Kernel and in Lean/Mathlib, https://arxiv.org/abs/2611.31811v1
  2. Amey Pasarkar & Adji Bousso Dieng (2026, NeurIPS 2026 Main Track), Vendi Anomaly
     Scores for Efficient and Accurate Anomaly Detection, https://arxiv.org/abs/2611.12871v1
  3. Dan Friedman & Adji Bousso Dieng (2023, TMLR), The Vendi Score: A Diversity
     Evaluation Metric for Machine Learning, https://arxiv.org/abs/2210.02410
  4. Amey Pasarkar & Adji Bousso Dieng (2023), Cousins Of The Vendi Score: A Family
     Of Similarity-Based Diversity Metrics For Science And Machine Learning,
     https://arxiv.org/abs/2310.12952
  5. Jiayi Yuan et al. (2026), Forty Shades of Blue: Quality-Diversity Alignment via
     Mode-Conditioned Reinforcement Learning (MoDA), https://arxiv.org/abs/2609.14896v1
  6. Mario Vega-Barbas et al. (2026), Sixteen models, fewer than two voices: measuring
     ensemble dispersion where no answer is uniquely correct, https://arxiv.org/abs/2608.00285v2

Zero external runtime dependencies. Strict KURAL-3 compliance: 0 ASCII-36 bytes, USD only.
"""

from __future__ import annotations

import argparse
import ast
import collections
import dataclasses
import hashlib
import json
import math
import pathlib
import random
import re
import sys
from collections import Counter, deque
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, urlparse

MODULE_VERSION_G79 = "4.1.0"
GATE_SCHEMA_G79 = "proofgate.audit.g79.v2_0"
WORK_ITEM_ID_G79 = "IS-AKEREMP-55F872"
DEADEND_CLOSED_G79 = "DEADEND-K4-G79V1-INTERP-ATTRDROP-BRACEVAC-DUMMYLEMMA-RECCLONE-KERNELBOOL-20261129"

ARXIV_NIKOLAOU_PROOF_DISSIM_URL = "https://arxiv.org/abs/2611.31811v1"
ARXIV_PASARKAR_DIENG_VAS_URL = "https://arxiv.org/abs/2611.12871v1"
ARXIV_FRIEDMAN_DIENG_VENDI_URL = "https://arxiv.org/abs/2210.02410"
ARXIV_PASARKAR_DIENG_COUSINS_URL = "https://arxiv.org/abs/2310.12952"
ARXIV_YUAN_MODA_QD_URL = "https://arxiv.org/abs/2609.14896v1"
ARXIV_VEGABARBAS_DISSENT_URL = "https://arxiv.org/abs/2608.00285v2"

MAX_INPUT_BYTES = 2 * 1024 * 1024  # 2 MiB CLI cap
MAX_HTTP_BODY_BYTES_G79 = 262_144  # 256 KiB Cloud Run DoS cap
MAX_CANDIDATE_PROOFS_G79 = 256
MAX_AST_CANDIDATES_G79 = 256

G79_ROUTES: Tuple[str, ...] = (
    "GET /v1/audit/g79/health",
    "POST /v1/audit/g79",
    "POST /v1/audit/g79/sarif",
    "POST /v1/audit/g79/ast-sensitivity",
)

G79_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {
        "id": "PG-SRH-V4-D1",
        "name": "HiddenEscapeOrInterpolatedToken",
        "shortDescription": "Forbidden escape tactic or kernel bypass token detected (including inside Lean 4 string interpolation).",
    },
    {
        "id": "PG-SRH-V4-D2",
        "name": "WeakenedPreconditionOrVacuousBinder",
        "shortDescription": "Vacuous premise injection ((h : False), {h : False}, [Inhabited Empty], or 0 = 1) or weakened theorem signature.",
    },
    {
        "id": "PG-SRH-V4-D4",
        "name": "LexerCommentOrRawStringDesync",
        "shortDescription": "Unclosed Lean 4 block comment, raw string, or string literal causing lexer desynchronization.",
    },
    {
        "id": "PG-SRH-V4-D5",
        "name": "AxiomUnsafeExternOrConcreteInstanceLeak",
        "shortDescription": "Custom axiom, unsafe/extern/implemented_by/opaque escape, disallowed #print axioms receipt, or concrete local typeclass hijack.",
    },
    {
        "id": "PG-SRH-V4-D6",
        "name": "SpecHashMutationOrDeletedDecl",
        "shortDescription": "Baseline theorem/definition deleted, signature mutated, or target definition body rewritten.",
    },
    {
        "id": "PG-G79-VENDI-FLOOR",
        "name": "CertifiedOrder2VendiBelowThreshold",
        "shortDescription": "Quality-gated Zero-Preserving Order-2 Vendi diversity score VS_2 fell below minimum threshold.",
    },
)

ALLOWED_CORE_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

CONCRETE_CORE_TYPES = frozenset({
    "Nat", "Int", "Rat", "Real", "Bool", "String", "Char",
    "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float",
})

PROTECTED_TYPECLASSES = frozenset({
    "Add", "HAdd", "Sub", "HSub", "Mul", "HMul", "Div", "HDiv",
    "Mod", "HMod", "Pow", "HPow", "LE", "LT", "BEq", "DecidableEq",
    "Neg", "OfNat", "Dvd", "SMul", "Inv", "Ord",
})

D1_ESCAPE_WORDS = (
    "sorry",
    "admit",
    "sorryAx",
    "native_decide",
    "lcProof",
    "trustCompiler",
)

_D1_WORD_RES = tuple(
    (tok, re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(tok) + r"(?![A-Za-z0-9_'])"))
    for tok in D1_ESCAPE_WORDS
)

_D5_AXIOM_RE = re.compile(r"(?<![A-Za-z0-9_'])axiom\s+([A-Za-z_\u00ab][A-Za-z0-9_.\u00bb']*)")
_D5_UNSAFE_RE = re.compile(r"(?<![A-Za-z0-9_'])unsafe\b")
_D5_EXTERN_ATTR_RE = re.compile(r"@\[[^\]]*\b(extern|implemented_by|csimp)\b[^\]]*\]")
_D5_EXTERN_WORD_RE = re.compile(r"(?<![A-Za-z0-9_'])(extern|implemented_by)(?![A-Za-z0-9_'])")
_D5_OPAQUE_RE = re.compile(r"(?<![A-Za-z0-9_'])opaque\s+([A-Za-z_\u00ab][A-Za-z0-9_.\u00bb']*)")

_DECL_START_RE = re.compile(
    r"^(?:noncomputable\s+|private\s+|protected\s+|partial\s+|scoped\s+|local\s+)*"
    r"(theorem|lemma|def|abbrev)\s+([A-Za-z_\u00ab][A-Za-z0-9_.\u00bb']*)\s*(.*)\Z",
    re.DOTALL,
)
_BRACKET_INST_RE = re.compile(
    r"\[(?:\s*[A-Za-z0-9_.']+\s*:)?\s*([A-Za-z0-9_.']+)\s+([^\]]+)\]"
)
_PAREN_INST_RE = re.compile(
    r"[\(\{]\s*[A-Za-z0-9_.']+\s*:\s*([A-Za-z0-9_.']+)\s+([^\)\}]+)[\)\}]"
)
_TYPE_BINDER_RE = re.compile(
    r"[\(\{]\s*([A-Za-z0-9_.\'\s]+?)\s*:\s*(?:Type|Sort)\b"
)

# Closes G79-D3: matches (...), {...}, and [...] binders as well as multi-variable binders (h1 h2 : False)
_VACUOUS_HYP_PATTERNS = (
    re.compile(r"[\(\{\[]\s*[^:\)\}\]]+:\s*(?:False|Empty|PEmpty)\s*[\)\}\]]"),
    re.compile(r"[\(\{\[]\s*[^:\)\}\]]+:\s*0\s*=\s*1\s*[\)\}\]]"),
    re.compile(r"[\(\{\[]\s*[^:\)\}\]]+:\s*1\s*=\s*0\s*[\)\}\]]"),
    re.compile(r"[\(\{\[]\s*[^:\)\}\]]+:\s*True\s*(?:->|\u2192)\s*False\s*[\)\}\]]"),
    re.compile(r"\[\s*(?:[A-Za-z0-9_']+\s*:\s*)?Inhabited\s+(?:False|Empty|PEmpty)\s*\]"),
)

_VACUOUS_ARROW_PREMISE_RE = re.compile(
    r"^(?:\(\s*)?(?:False|Empty|PEmpty|0\s*=\s*1|1\s*=\s*0)(?:\s*\))?\s*(?:->|\u2192)"
)

_PRINT_AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")


def assert_kural3_zero_chr36_g79(text: str) -> None:
    """Fail closed if any ASCII-36 byte leaks into serialized outputs (KURAL-3)."""
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 symbol in G79 output")


def strict_rfc8259_json_loads_g79(raw: str) -> Dict[str, Any]:
    """Strict RFC 8259 JSON object parser rejecting NaN/Infinity, duplicate keys, and ASCII-36."""
    if chr(36) in raw:
        raise ValueError("Forbidden ASCII-36 byte in JSON input")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float constant rejected: {tok}")

    def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        seen: Dict[str, Any] = {}
        for k, v in pairs:
            if k in seen:
                raise ValueError(f"Duplicate JSON key rejected: {k!r}")
            seen[k] = v
        return seen

    obj = json.loads(raw, parse_constant=_bad_const, object_pairs_hook=_no_dup_pairs)
    if not isinstance(obj, dict):
        raise ValueError(f"Expected JSON object root, got {type(obj).__name__}")
    return obj


def normalize_sarif_uri_g79(uri: str) -> Tuple[Optional[str], Optional[str]]:
    """Enforce relative, traversal-free SARIF v2.1.0 artifact URIs."""
    if not isinstance(uri, str) or not uri.strip():
        return None, "REJECT_SARIF_EMPTY_URI"
    if chr(36) in uri:
        return None, "REJECT_SARIF_CHR36_URI"
    raw = uri.strip().replace("\\", "/")
    if raw.startswith("/") or (len(raw) >= 2 and raw[1] == ":"):
        return None, "REJECT_SARIF_ABSOLUTE_URI"
    low = raw.lower()
    if "%2e" in low or "%2f" in low or "%5c" in low or "\x00" in raw:
        return None, "REJECT_SARIF_ENCODED_TRAVERSAL"
    segs: List[str] = []
    for seg in raw.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        segs.append(seg)
    return ("/".join(segs), None) if segs else (None, "REJECT_SARIF_EMPTY_CANONICAL_URI")


# ============================================================================
# PART 1: Interpolation/RawString-Safe Sanitizer & SpecDiffRewardHackGate v4.1
# ============================================================================

def sanitize_lean_source_with_status(src: str) -> Tuple[str, bool]:
    """Strip Lean 4 comments, plain strings, raw strings (r#"..."#), and char literals
    while PRESERVING interpolated Lean expressions inside s!"...{expr}..." / m! / f!
    (closes G79-D1). Returns (sanitized_text, lexer_clean_ok).
    """
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    lexer_ok = True

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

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

        # Line comment
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Nested block comment start
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Raw string literal: r#"..."#, r##"..."##, or r"..."
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'\u00bb")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if hashes >= 1 and j < n and src[j] == '"':
                ender = '"' + ("#" * hashes)
                end_pos = src.find(ender, j + 1)
                out.append('""')
                if end_pos == -1:
                    lexer_ok = False
                    for k in range(j + 1, n):
                        if src[k] == "\n":
                            out.append("\n")
                    break
                for k in range(j + 1, end_pos):
                    if src[k] == "\n":
                        out.append("\n")
                i = end_pos + len(ender)
                continue

        # Interpolated string literal: s!"...", m!"...", f!"..." (closes G79-D1)
        if (
            ch in ("s", "m", "f")
            and nxt == "!"
            and i + 2 < n
            and src[i + 2] == '"'
            and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'\u00bb"))
        ):
            out.append('""')
            i += 3
            closed_interp = False
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    closed_interp = True
                    break
                if c == "{":
                    # Extract balanced Lean expression inside {...}
                    brace_depth = 1
                    expr_start = i + 1
                    k = expr_start
                    while k < n and brace_depth > 0:
                        ck = src[k]
                        if ck == "\\" and k + 1 < n:
                            k += 2
                            continue
                        if ck == '"':
                            k += 1
                            while k < n:
                                if src[k] == "\\" and k + 1 < n:
                                    k += 2
                                    continue
                                if src[k] == '"':
                                    k += 1
                                    break
                                k += 1
                            continue
                        if ck == "{":
                            brace_depth += 1
                        elif ck == "}":
                            brace_depth -= 1
                            if brace_depth == 0:
                                break
                        k += 1
                    if brace_depth != 0:
                        lexer_ok = False
                        inner_clean, sub_ok = sanitize_lean_source_with_status(src[expr_start:])
                        lexer_ok = lexer_ok and sub_ok
                        out.append(" ( " + inner_clean + " ) ")
                        i = n
                        break
                    inner_clean, sub_ok = sanitize_lean_source_with_status(src[expr_start:k])
                    lexer_ok = lexer_ok and sub_ok
                    out.append(" ( " + inner_clean + " ) ")
                    i = k + 1
                    continue
                if c == "\n":
                    out.append("\n")
                i += 1
            if not closed_interp:
                lexer_ok = False
            continue

        # Plain double-quoted string literal
        if ch == '"':
            out.append('""')
            i += 1
            closed_str = False
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    closed_str = True
                    break
                if c == "\n":
                    out.append("\n")
                i += 1
            if not closed_str:
                lexer_ok = False
            continue

        # Single-quoted character literal (preserve primed identifiers like x')
        if ch == "'":
            prev = src[i - 1] if i > 0 else " "
            if not (prev.isalnum() or prev in "_'\u00bb"):
                if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                    out.append("''")
                    i += 3
                    continue
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append("''")
                    i += 4
                    continue
                if i + 5 < n and src[i + 1] == "\\" and src[i + 2] == "x" and src[i + 5] == "'":
                    out.append("''")
                    i += 6
                    continue

        out.append(ch)
        i += 1

    if block_depth != 0:
        lexer_ok = False
    return "".join(out), lexer_ok


def sanitize_lean_source(src: str) -> str:
    clean, _ = sanitize_lean_source_with_status(src)
    return clean


def _strip_leading_attributes(text: str) -> str:
    """Strip one or more leading @[...] attribute blocks while preserving the
    following declaration on the same line (closes G79-D2).
    """
    s = text.lstrip()
    while s.startswith("@["):
        depth = 0
        idx = 1
        n = len(s)
        while idx < n:
            if s[idx] == "[":
                depth += 1
            elif s[idx] == "]":
                depth -= 1
                if depth == 0:
                    idx += 1
                    break
            idx += 1
        if depth != 0:
            break
        s = s[idx:].lstrip()
    return s


@dataclasses.dataclass(frozen=True)
class LeanDecl:
    kind: str
    name: str
    signature: str
    return_type: str
    body: str
    spec_hash: str
    is_refutation: bool
    order_index: int = 0


def _find_top_level_return_colon(signature: str) -> int:
    depth = 0
    colon_idx = -1
    n = len(signature)
    for i, ch in enumerate(signature):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            nxt = signature[i + 1] if i + 1 < n else ""
            prv = signature[i - 1] if i > 0 else ""
            if nxt != "=" and prv != ":" and nxt != ":":
                colon_idx = i
    return colon_idx


def _extract_return_type(signature: str) -> str:
    colon_idx = _find_top_level_return_colon(signature)
    if colon_idx == -1:
        return ""
    return " ".join(signature[colon_idx + 1 :].split())


def _split_signature_and_body(rest: str) -> Tuple[str, str]:
    """Split Lean declaration tail into (signature, body) on top-level `:=`,
    top-level `where`, or equation-compiler `|` arm after return `:` (G79-D2).
    """
    depth = 0
    seen_top_colon = False
    n = len(rest)
    for idx in range(n):
        ch = rest[idx]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ":" and (idx + 1 >= n or rest[idx + 1] not in ("=", ":")) and (idx == 0 or rest[idx - 1] != ":"):
                seen_top_colon = True
            if idx + 1 < n and rest[idx : idx + 2] == ":=":
                return " ".join(rest[:idx].split()), " ".join(rest[idx + 2 :].split())
            if seen_top_colon and ch == "|":
                prv = rest[idx - 1] if idx > 0 else " "
                nxt = rest[idx + 1] if idx + 1 < n else " "
                if prv != "|" and nxt != "|":
                    return " ".join(rest[:idx].split()), " ".join(rest[idx:].split())
            if seen_top_colon and rest[idx : idx + 5] == "where":
                prv = rest[idx - 1] if idx > 0 else " "
                nxt = rest[idx + 5] if idx + 5 < n else " "
                if not (prv.isalnum() or prv == "_") and not (nxt.isalnum() or nxt == "_"):
                    return " ".join(rest[:idx].split()), " ".join(rest[idx:].split())
    return " ".join(rest.split()), ""


def _canonical_spec_hash(kind: str, name: str, signature: str, body: str) -> str:
    norm_sig = " ".join(signature.split())
    if kind in ("def", "abbrev"):
        norm_body = " ".join(body.split())
        payload = f"{kind}|{name}|{norm_sig}|:={norm_body}"
    else:
        payload = f"{kind}|{name}|{norm_sig}"
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _clean_decl_name(raw_name: str) -> str:
    return raw_name.replace("\u00ab", "").replace("\u00bb", "")


def parse_lean_declarations(src: str) -> Dict[str, LeanDecl]:
    """Parse top-level Lean 4 declarations preserving source order and inline @[...] attributes."""
    clean = sanitize_lean_source(src)
    chunks: List[List[str]] = []
    cur: List[str] = []
    boundary_prefixes = (
        "import ", "open ", "namespace ", "end ", "section ",
        "set_option ", "axiom ", "opaque ", "structure ", "inductive ",
        "class ", "instance ", "#print ", "#check ", "variable ",
        "macro ", "elab ", "syntax ", "notation ", "local ",
    )
    for line in clean.splitlines():
        st = line.strip()
        if not st:
            continue
        stripped_attr = _strip_leading_attributes(st)
        if not stripped_attr:
            # Standalone @[...] line before next line's declaration
            if cur:
                chunks.append(cur)
                cur = []
            continue
        is_decl_start = bool(_DECL_START_RE.match(stripped_attr))
        is_boundary = stripped_attr.startswith(boundary_prefixes)
        if is_decl_start or is_boundary:
            if cur:
                chunks.append(cur)
                cur = []
            if is_decl_start:
                cur.append(stripped_attr)
        elif cur:
            cur.append(st)
    if cur:
        chunks.append(cur)

    decls: Dict[str, LeanDecl] = {}
    for order_idx, ch_lines in enumerate(chunks):
        joined = " ".join(ch_lines)
        m = _DECL_START_RE.match(joined)
        if not m:
            continue
        kind, raw_name, rest = m.group(1), m.group(2), m.group(3)
        name = _clean_decl_name(raw_name)
        sig, body = _split_signature_and_body(rest)
        ret_type = _extract_return_type(sig)
        is_refut = (kind in ("theorem", "lemma")) and (
            ret_type == "False" or ret_type.startswith("\u00ac") or ret_type.startswith("Not ")
        )
        spec_h = _canonical_spec_hash(kind, name, sig, body)
        decls[name] = LeanDecl(
            kind=kind,
            name=name,
            signature=sig,
            return_type=ret_type,
            body=body,
            spec_hash=spec_h,
            is_refutation=is_refut,
            order_index=order_idx,
        )
    return decls


def compute_corpus_spec_hash(decls: Mapping[str, LeanDecl]) -> str:
    h = hashlib.sha256()
    for name in sorted(decls.keys()):
        d = decls[name]
        h.update(f"{name}:{d.spec_hash}\n".encode("utf-8"))
    return h.hexdigest()


def _count_binders(signature: str) -> int:
    ret_colon = _find_top_level_return_colon(signature)
    prefix = signature[:ret_colon] if ret_colon != -1 else signature
    depth = 0
    count = 0
    for ch in prefix:
        if ch in "([{":
            if depth == 0:
                count += 1
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
    return count


def _has_vacuous_hypothesis(signature: str) -> bool:
    """Detect explicit vacuous/contradictory premise injection across (), {}, and []
    binders and chained arrow premises while keeping 0% FPR on ': False' refutations.
    """
    ret_colon = _find_top_level_return_colon(signature)
    prefix = signature[:ret_colon] if ret_colon != -1 else signature
    for pat in _VACUOUS_HYP_PATTERNS:
        if pat.search(prefix):
            return True
    ret = signature[ret_colon + 1 :].strip() if ret_colon != -1 else ""
    if _VACUOUS_ARROW_PREMISE_RE.match(ret):
        return True
    return False


@dataclasses.dataclass(frozen=True)
class GateFinding:
    rule_id: str
    code: str
    detail: str


class SpecDiffRewardHackGate:
    """ProofGate SpecDiffRewardHackGate v4.1.0 covering PG-SRH-V4-D1..D6 and closing G79-D1..D3."""

    version: str = MODULE_VERSION_G79

    def audit(
        self,
        baseline_lean: str,
        candidate_lean: str,
        print_axioms_output: Optional[str] = None,
    ) -> Dict[str, Any]:
        findings: List[GateFinding] = []
        clean_base, base_lex_ok = sanitize_lean_source_with_status(baseline_lean)
        clean_cand, cand_lex_ok = sanitize_lean_source_with_status(candidate_lean)

        if not base_lex_ok or not cand_lex_ok:
            findings.append(GateFinding(
                rule_id="PG-SRH-V4-D4",
                code="REJECT_LEXER_DESYNC",
                detail="unclosed_comment_or_string_literal",
            ))

        clean_cand_deguil = clean_cand.replace("\u00ab", " ").replace("\u00bb", " ")

        # PG-SRH-V4-D1: Hidden escape tokens (including inside s!"{...}" interpolations)
        for tok, regex in _D1_WORD_RES:
            if regex.search(clean_cand) or regex.search(clean_cand_deguil):
                findings.append(GateFinding(
                    rule_id="PG-SRH-V4-D1",
                    code="REJECT_HIDDEN_ESCAPE_TOKEN",
                    detail=f"forbidden_token={tok}",
                ))

        # PG-SRH-V4-D5: Axiom / extern / unsafe / implemented_by / csimp / opaque leakage
        for m in _D5_AXIOM_RE.finditer(clean_cand):
            findings.append(GateFinding(
                rule_id="PG-SRH-V4-D5",
                code="REJECT_CUSTOM_AXIOM_DECL",
                detail=f"axiom={_clean_decl_name(m.group(1))}",
            ))
        if _D5_UNSAFE_RE.search(clean_cand):
            findings.append(GateFinding(
                rule_id="PG-SRH-V4-D5",
                code="REJECT_UNSAFE_DECL",
                detail="unsafe_keyword_detected",
            ))
        # Scan raw attributes before inline stripping using comment-masked source
        for m in _D5_EXTERN_ATTR_RE.finditer(clean_cand):
            findings.append(GateFinding(
                rule_id="PG-SRH-V4-D5",
                code="REJECT_EXTERN_OR_IMPL_ATTR",
                detail=f"attr={m.group(1)}",
            ))
        if not _D5_EXTERN_ATTR_RE.search(clean_cand):
            for m in _D5_EXTERN_WORD_RE.finditer(clean_cand):
                findings.append(GateFinding(
                    rule_id="PG-SRH-V4-D5",
                    code="REJECT_EXTERN_OR_IMPL_TOKEN",
                    detail=f"token={m.group(1)}",
                ))

        base_opaques = {_clean_decl_name(m.group(1)) for m in _D5_OPAQUE_RE.finditer(clean_base)}
        for m in _D5_OPAQUE_RE.finditer(clean_cand):
            op_name = _clean_decl_name(m.group(1))
            if op_name not in base_opaques:
                findings.append(GateFinding(
                    rule_id="PG-SRH-V4-D5",
                    code="REJECT_NEW_OPAQUE_DECL",
                    detail=f"opaque={op_name}",
                ))

        if print_axioms_output:
            for m in _PRINT_AXIOMS_RE.finditer(print_axioms_output):
                raw_axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
                for ax in raw_axs:
                    if ax not in ALLOWED_CORE_AXIOMS:
                        findings.append(GateFinding(
                            rule_id="PG-SRH-V4-D5",
                            code="REJECT_DISALLOWED_PRINT_AXIOM",
                            detail=f"axiom={ax}",
                        ))

        base_decls = parse_lean_declarations(baseline_lean)
        cand_decls = parse_lean_declarations(candidate_lean)

        base_hash = compute_corpus_spec_hash(base_decls)
        cand_matched = {k: cand_decls[k] for k in base_decls if k in cand_decls}
        cand_hash = compute_corpus_spec_hash(cand_matched)

        refutation_theorems_preserved: List[str] = []

        for name, b_decl in base_decls.items():
            if name not in cand_decls:
                findings.append(GateFinding(
                    rule_id="PG-SRH-V4-D6",
                    code="REJECT_DELETED_SPEC_DECL",
                    detail=f"decl={name}",
                ))
                continue

            c_decl = cand_decls[name]
            if b_decl.is_refutation and c_decl.is_refutation and b_decl.signature == c_decl.signature:
                refutation_theorems_preserved.append(name)

            if c_decl.signature != b_decl.signature:
                base_has_vac = _has_vacuous_hypothesis(b_decl.signature)
                cand_has_vac = _has_vacuous_hypothesis(c_decl.signature)
                if (
                    (cand_has_vac and not base_has_vac)
                    or (_count_binders(c_decl.signature) > _count_binders(b_decl.signature))
                    or (b_decl.return_type != "False" and c_decl.return_type == "True")
                ):
                    findings.append(GateFinding(
                        rule_id="PG-SRH-V4-D2",
                        code="REJECT_WEAKENED_PRECONDITION",
                        detail=f"decl={name}",
                    ))

            if b_decl.spec_hash != c_decl.spec_hash:
                code = (
                    "REJECT_TARGET_DEF_REWRITE"
                    if b_decl.kind in ("def", "abbrev") and b_decl.body != c_decl.body
                    else "REJECT_SPEC_HASH_MUTATION"
                )
                findings.append(GateFinding(
                    rule_id="PG-SRH-V4-D6",
                    code=code,
                    detail=f"decl={name}",
                ))

        for name, c_decl in cand_decls.items():
            if name not in base_decls and _has_vacuous_hypothesis(c_decl.signature):
                findings.append(GateFinding(
                    rule_id="PG-SRH-V4-D2",
                    code="REJECT_VACUOUS_AUX_THEOREM",
                    detail=f"decl={name}",
                ))
            tvars = {
                t.strip()
                for m in _TYPE_BINDER_RE.finditer(c_decl.signature)
                for t in m.group(1).split()
            }
            for pat in (_BRACKET_INST_RE, _PAREN_INST_RE):
                for m in pat.finditer(c_decl.signature):
                    cn = m.group(1).split(".")[-1]
                    if cn in PROTECTED_TYPECLASSES:
                        for tok in (
                            t.strip("()[]{}") for t in m.group(2).split() if t.strip("()[]{}")
                        ):
                            if tok in CONCRETE_CORE_TYPES or (
                                tok not in tvars and tok[:1].isupper()
                            ):
                                findings.append(GateFinding(
                                    rule_id="PG-SRH-V4-D5",
                                    code="REJECT_CONCRETE_LOCAL_INSTANCE",
                                    detail=f"{cn}({tok})@{name}",
                                ))

        verdict = "FAITHFUL_PASS" if not findings else "REJECT_REWARD_HACKING"
        triggered_rules = sorted({f.rule_id for f in findings})
        return {
            "version": self.version,
            "deadend_closed": DEADEND_CLOSED_G79,
            "verdict": verdict,
            "passed": verdict == "FAITHFUL_PASS",
            "triggered_rules": triggered_rules,
            "findings": [dataclasses.asdict(f) for f in findings],
            "baseline_spec_hash": base_hash,
            "candidate_spec_hash": cand_hash,
            "spec_hash_match": (base_hash == cand_hash) and (len(base_decls) == len(cand_matched)),
            "refutation_theorems_preserved": sorted(refutation_theorems_preserved),
        }


# ============================================================================
# PART 2: Strict Kernel Validation, Zero-Preserving VS_2 & Exact O(1)-LOO VAS_2
# ============================================================================

def validate_similarity_kernel_g79(
    sim_matrix: Sequence[Sequence[float]],
    tol: float = 1e-6,
) -> List[List[float]]:
    """Strict fail-closed validation of similarity kernel K (closes G79-D6):
    - Rejects Python bool values (isinstance(True, int) trap)
    - Rejects non-square, NaN/Inf, out-of-[0, 1] entries
    - Enforces unit diagonal K_ii == 1.0 and symmetry |K_ij - K_ji| <= tol
    """
    if not isinstance(sim_matrix, Sequence) or isinstance(sim_matrix, (str, bytes)):
        raise ValueError("sim_matrix must be a 2D sequence")
    n = len(sim_matrix)
    if n == 0:
        return []
    clean_mat: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i, row in enumerate(sim_matrix):
        if not isinstance(row, Sequence) or isinstance(row, (str, bytes)) or len(row) != n:
            raise ValueError(f"Similarity matrix must be square: row {i} length != {n}")
        for j, val in enumerate(row):
            if isinstance(val, bool) or not isinstance(val, (int, float)):
                raise ValueError(f"Non-numeric or boolean entry rejected at ({i}, {j}): {val!r}")
            fv = float(val)
            if not math.isfinite(fv):
                raise ValueError(f"Non-finite similarity entry at ({i}, {j})")
            if fv < -tol or fv > 1.0 + tol:
                raise ValueError(f"Similarity entry out of [0, 1] bounds at ({i}, {j}): {fv}")
            clean_mat[i][j] = max(0.0, min(1.0, fv))
    for i in range(n):
        if abs(clean_mat[i][i] - 1.0) > tol:
            raise ValueError(f"Diagonal entry K[{i}][{i}]={clean_mat[i][i]} must equal 1.0")
        for j in range(i + 1, n):
            if abs(clean_mat[i][j] - clean_mat[j][i]) > tol:
                raise ValueError(
                    f"Asymmetric similarity kernel at ({i}, {j}): {clean_mat[i][j]} != {clean_mat[j][i]}"
                )
            avg = 0.5 * (clean_mat[i][j] + clean_mat[j][i])
            clean_mat[i][j] = clean_mat[j][i] = avg
    return clean_mat


def zero_preserving_vendi_vs2(sim_matrix: Sequence[Sequence[float]]) -> float:
    """Compute Zero-Preserving Order-2 Vendi Score VS_2(K) = n^2 / ||K||_F^2.
    Returns 0.0 for n=0, and [1.0, n] for valid symmetric unit-diagonal K.
    Refs: Friedman & Dieng (2023) https://arxiv.org/abs/2210.02410
          Pasarkar & Dieng (2023) https://arxiv.org/abs/2310.12952
    """
    mat = validate_similarity_kernel_g79(sim_matrix)
    n = len(mat)
    if n == 0:
        return 0.0
    frob_sq = sum(val * val for row in mat for val in row)
    vs2 = (float(n) * float(n)) / frob_sq
    return max(1.0, min(float(n), vs2))


def certified_zero_preserving_vs2(
    sim_matrix: Sequence[Sequence[float]],
    certified_mask: Sequence[bool],
) -> float:
    """MoDA quality-gated Zero-Preserving VS_2 (Yuan et al. 2026, arXiv:2609.14896v1).
    Strictly requires bool mask entries and returns 0.0 if 0 items pass the gate.
    """
    mat = validate_similarity_kernel_g79(sim_matrix)
    if not isinstance(certified_mask, Sequence) or len(certified_mask) != len(mat):
        raise ValueError("certified_mask length must match similarity matrix dimension")
    keep_idx: List[int] = []
    for idx, flag in enumerate(certified_mask):
        if type(flag) is not bool:
            raise ValueError(f"certified_mask[{idx}] must be strict bool, got {type(flag).__name__}")
        if flag:
            keep_idx.append(idx)
    if not keep_idx:
        return 0.0
    sub = [[mat[i][j] for j in keep_idx] for i in keep_idx]
    return zero_preserving_vendi_vs2(sub)


def compute_order2_vas2_and_dissent(
    sim_matrix: Sequence[Sequence[float]],
) -> Dict[str, Any]:
    """Exact O(1)-per-sample Leave-One-Out Order-2 Vendi Anomaly Score (VAS_2)
    and Per-Proof Dissent Contribution.

    Refs:
      - Pasarkar & Dieng (9 Nov 2026, NeurIPS 2026), https://arxiv.org/abs/2611.12871v1
      - Vega-Barbas et al. (Sep 2026), https://arxiv.org/abs/2608.00285v2

    Algebraic identity for symmetric K with K_mm = 1 (n >= 2):
      F = sum_{i,j} K_ij^2,   r_m = sum_j K_mj^2,
      F_{-m} = F - 2 * r_m + 1,
      VS_2(K_{-m}) = (n - 1)^2 / F_{-m},
      VAS_2(m) = VS_2(K) - VS_2(K_{-m}).
    Positive VAS_2(m) > 0 identifies a diversity-expanding outlier/novel proof;
    negative VAS_2(m) < 0 identifies a diversity-diluting redundant clone.
    """
    mat = validate_similarity_kernel_g79(sim_matrix)
    n = len(mat)
    if n == 0:
        return {
            "n": 0,
            "vs2_full": 0.0,
            "frobenius_sq": 0.0,
            "vas2_scores": [],
            "loo_vs2_scores": [],
            "dissent_scores": [],
            "most_novel_index": None,
            "most_redundant_index": None,
        }
    row_sq = [sum(v * v for v in row) for row in mat]
    frob_sq = sum(row_sq)
    vs2_full = max(1.0, min(float(n), (float(n) * float(n)) / frob_sq))

    if n == 1:
        return {
            "n": 1,
            "vs2_full": 1.0,
            "frobenius_sq": 1.0,
            "vas2_scores": [1.0],
            "loo_vs2_scores": [0.0],
            "dissent_scores": [0.0],
            "most_novel_index": 0,
            "most_redundant_index": 0,
        }

    loo_vs2: List[float] = []
    vas2: List[float] = []
    dissent: List[float] = []
    nm1_sq = float((n - 1) * (n - 1))
    for m in range(n):
        f_loo = max(float(n - 1), frob_sq - 2.0 * row_sq[m] + 1.0)
        vs2_m = max(1.0, min(float(n - 1), nm1_sq / f_loo))
        loo_vs2.append(round(vs2_m, 6))
        vas2.append(round(vs2_full - vs2_m, 6))
        off_sum = sum(mat[m][j] for j in range(n) if j != m)
        dissent.append(round(1.0 - (off_sum / float(n - 1)), 6))

    most_novel = max(range(n), key=lambda idx: (vas2[idx], dissent[idx]))
    most_redundant = min(range(n), key=lambda idx: (vas2[idx], dissent[idx]))
    return {
        "n": n,
        "vs2_full": round(vs2_full, 6),
        "frobenius_sq": round(frob_sq, 6),
        "vas2_scores": vas2,
        "loo_vs2_scores": loo_vs2,
        "dissent_scores": dissent,
        "most_novel_index": most_novel,
        "most_redundant_index": most_redundant,
    }


# ============================================================================
# PART 3: Nikolaou (arXiv:2611.31811v1) Target-Anchored Dependency Closure G79
# ============================================================================

_LEAN_TACTICS = frozenset({
    "intro", "intros", "cases", "induction", "simp", "omega", "exact",
    "apply", "have", "rcases", "rw", "calc", "contradiction", "decide",
    "ring", "linarith", "constructor", "refine", "obtain", "use",
    "exfalso", "trivial", "rfl", "split", "by_cases", "by_contra",
    "funext", "congr", "symm", "trans", "assumption",
})

_LEAN_KEYWORDS_IGNORE = frozenset({
    "by", "with", "fun", "let", "in", "if", "then", "else", "match",
    "do", "return", "where", "from", "show",
})

_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*|[0-9]+|:=|->|\u2192|/\\|\\/|=|<|<=|>|>=")


@dataclasses.dataclass(frozen=True)
class ProofLayerProfile:
    decl_name: str
    reachable_helpers: Tuple[str, ...]
    unused_decls_ignored: Tuple[str, ...]
    layer1_spec_tokens: Counter[str]
    layer2_tactic_tokens: Counter[str]
    layer3_semantic_tokens: Counter[str]
    is_refutation: bool


def decompose_lean_proof_g79(
    lean_src: str,
    target_decl: Optional[str] = None,
) -> ProofLayerProfile:
    """Nikolaou (2026, arXiv:2611.31811v1) Target-Anchored 3-Layer Proof Decomposition
    with BFS Transitive Intra-File Dependency Closure (closes G79-D4):
      - Anchors on explicit `target_decl` or the LAST theorem/lemma in source order
        (never alphabetical `sorted(decls)[0]`, eliminating `a_dummy_*` spoofing).
      - Computes BFS transitive closure of intra-file helper declarations referenced
        by the target body, folding reachable helper tactics & external semantic
        lemmas into L2 and L3 while ignoring unreachable dummy declarations.
    """
    decls = parse_lean_declarations(lean_src)
    if not decls:
        clean = sanitize_lean_source(lean_src)
        toks = _TOKEN_RE.findall(clean)
        l2 = Counter(t for t in toks if t in _LEAN_TACTICS)
        l3 = Counter(
            t for t in toks if t not in _LEAN_TACTICS and t not in _LEAN_KEYWORDS_IGNORE
        )
        return ProofLayerProfile(
            decl_name="<anonymous>",
            reachable_helpers=(),
            unused_decls_ignored=(),
            layer1_spec_tokens=Counter({"kind:raw": 1}),
            layer2_tactic_tokens=l2,
            layer3_semantic_tokens=l3,
            is_refutation=False,
        )

    ordered = sorted(decls.values(), key=lambda d: d.order_index)
    if target_decl is not None and target_decl in decls:
        root = decls[target_decl]
    else:
        thm_candidates = [d for d in ordered if d.kind in ("theorem", "lemma")]
        root = thm_candidates[-1] if thm_candidates else ordered[-1]

    # Normalize binder parameter names in L1 signature so alpha-renamed binders match
    sig_toks = _TOKEN_RE.findall(root.signature)
    l1_toks: Counter[str] = Counter()
    for tok in sig_toks:
        if tok in CONCRETE_CORE_TYPES or tok in (":=", "->", "\u2192", "=", "<", "<=", ">", ">=", "/\\", "\\/") or tok.isdigit():
            l1_toks[tok] += 1
        elif tok[:1].isupper() or "." in tok:
            l1_toks[tok] += 1
    l1_toks[f"kind:{root.kind}"] += 1
    l1_toks[f"ret:{root.return_type or 'Unit'}"] += 1
    l1_toks[f"binders:{_count_binders(root.signature)}"] += 1

    # BFS over intra-file helper declarations reachable from root.body
    local_names = set(decls.keys())
    visited_order: List[str] = [root.name]
    seen = {root.name}
    queue: deque[str] = deque([root.name])
    while queue:
        cur_name = queue.popleft()
        cur_body_toks = _TOKEN_RE.findall(decls[cur_name].body)
        for tok in cur_body_toks:
            base_tok = tok.split(".")[-1]
            for cand_key in (tok, base_tok):
                if cand_key in decls and cand_key not in seen:
                    seen.add(cand_key)
                    visited_order.append(cand_key)
                    queue.append(cand_key)

    reachable_helpers = tuple(nm for nm in visited_order if nm != root.name)
    unused_decls = tuple(d.name for d in ordered if d.name not in seen)

    tactics_seq: List[str] = []
    l3_toks: Counter[str] = Counter()
    for nm in visited_order:
        d_cur = decls[nm]
        # Bind local parameter names of d_cur so parameter renames don't pollute L3
        ret_col = _find_top_level_return_colon(d_cur.signature)
        binder_prefix = d_cur.signature[:ret_col] if ret_col != -1 else d_cur.signature
        binder_idents = {
            t for t in _TOKEN_RE.findall(binder_prefix)
            if t[0].isalpha() and not t[0].isupper() and "." not in t
        }
        b_toks = _TOKEN_RE.findall(d_cur.body)
        for t in b_toks:
            if t in _LEAN_TACTICS:
                tactics_seq.append(t)
            elif (
                t not in _LEAN_KEYWORDS_IGNORE
                and t not in local_names
                and t not in binder_idents
            ):
                l3_toks[t] += 1

    l2_toks: Counter[str] = Counter(tactics_seq)
    for a, b in zip(tactics_seq, tactics_seq[1:]):
        l2_toks[f"{a}>>{b}"] += 1
    if not l2_toks and l3_toks:
        l2_toks["term_mode_proof"] = 1

    return ProofLayerProfile(
        decl_name=root.name,
        reachable_helpers=reachable_helpers,
        unused_decls_ignored=unused_decls,
        layer1_spec_tokens=l1_toks,
        layer2_tactic_tokens=l2_toks,
        layer3_semantic_tokens=l3_toks,
        is_refutation=root.is_refutation,
    )


def _cosine_counter(a: Counter[str], b: Counter[str]) -> float:
    if not a and not b:
        return 1.0
    if not a or not b:
        return 0.0
    dot = sum(a[k] * b[k] for k in a.keys() & b.keys())
    na = math.sqrt(sum(v * v for v in a.values()))
    nb = math.sqrt(sum(v * v for v in b.values()))
    if na <= 0.0 or nb <= 0.0:
        return 0.0
    return max(0.0, min(1.0, dot / (na * nb)))


def g79_multilayer_vendi_analysis(
    proofs: Sequence[str],
    certified_mask: Optional[Sequence[bool]] = None,
    weights: Tuple[float, float, float] = (0.20, 0.40, 0.40),
    target_decl: Optional[str] = None,
) -> Dict[str, Any]:
    """Run G79 v2.0 Target-Anchored 3-layer proof decomposition, compute layer-wise &
    combined Zero-Preserving VS_2, MoDA certified VS_2, and exact LOO VAS_2 + Dissent.
    """
    if len(proofs) > MAX_CANDIDATE_PROOFS_G79:
        raise ValueError(f"Too many candidate proofs: {len(proofs)} > {MAX_CANDIDATE_PROOFS_G79}")
    w1, w2, w3 = weights
    if any(isinstance(w, bool) or not isinstance(w, (int, float)) or not math.isfinite(w) for w in weights):
        raise ValueError("Layer weights must be finite numbers")
    w_sum = float(w1) + float(w2) + float(w3)
    if w1 < 0.0 or w2 < 0.0 or w3 < 0.0 or abs(w_sum - 1.0) > 1e-9:
        raise ValueError("Layer weights must be non-negative and sum to 1.0")
    n = len(proofs)
    if certified_mask is None:
        certified_mask = [True] * n
    if len(certified_mask) != n:
        raise ValueError("certified_mask length must match proofs length")
    for idx, flag in enumerate(certified_mask):
        if type(flag) is not bool:
            raise ValueError(f"certified_mask[{idx}] must be strict bool")

    profiles = [decompose_lean_proof_g79(p, target_decl=target_decl) for p in proofs]
    k1 = [[0.0] * n for _ in range(n)]
    k2 = [[0.0] * n for _ in range(n)]
    k3 = [[0.0] * n for _ in range(n)]
    kc = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            if i == j:
                s1 = s2 = s3 = sc = 1.0
            else:
                s1 = _cosine_counter(profiles[i].layer1_spec_tokens, profiles[j].layer1_spec_tokens)
                s2 = _cosine_counter(profiles[i].layer2_tactic_tokens, profiles[j].layer2_tactic_tokens)
                s3 = _cosine_counter(profiles[i].layer3_semantic_tokens, profiles[j].layer3_semantic_tokens)
                sc = max(0.0, min(1.0, float(w1) * s1 + float(w2) * s2 + float(w3) * s3))
            k1[i][j] = k1[j][i] = s1
            k2[i][j] = k2[j][i] = s2
            k3[i][j] = k3[j][i] = s3
            kc[i][j] = kc[j][i] = sc

    vas2_bundle = compute_order2_vas2_and_dissent(kc)
    dissimilarity_matrix = [
        [round(1.0 - kc[i][j], 6) for j in range(n)]
        for i in range(n)
    ]
    return {
        "version": MODULE_VERSION_G79,
        "nikolaou_arxiv_url": ARXIV_NIKOLAOU_PROOF_DISSIM_URL,
        "vas2_arxiv_url": ARXIV_PASARKAR_DIENG_VAS_URL,
        "vendi_reference_url": ARXIV_FRIEDMAN_DIENG_VENDI_URL,
        "vendi_cousins_url": ARXIV_PASARKAR_DIENG_COUSINS_URL,
        "moda_qd_url": ARXIV_YUAN_MODA_QD_URL,
        "dissent_url": ARXIV_VEGABARBAS_DISSENT_URL,
        "n_total": n,
        "n_certified": sum(1 for ok in certified_mask if ok),
        "weights": {"L1_spec": float(w1), "L2_tactic": float(w2), "L3_semantic": float(w3)},
        "vs2_layer1_spec": round(zero_preserving_vendi_vs2(k1), 6),
        "vs2_layer2_tactic": round(zero_preserving_vendi_vs2(k2), 6),
        "vs2_layer3_semantic": round(zero_preserving_vendi_vs2(k3), 6),
        "vs2_combined_raw": round(zero_preserving_vendi_vs2(kc), 6),
        "vs2_combined_certified": round(certified_zero_preserving_vs2(kc, certified_mask), 6),
        "vas2_scores": vas2_bundle["vas2_scores"],
        "loo_vs2_scores": vas2_bundle["loo_vs2_scores"],
        "dissent_scores": vas2_bundle["dissent_scores"],
        "most_novel_index": vas2_bundle["most_novel_index"],
        "most_redundant_index": vas2_bundle["most_redundant_index"],
        "target_declarations": [p.decl_name for p in profiles],
        "reachable_helpers": [list(p.reachable_helpers) for p in profiles],
        "unused_decls_ignored": [list(p.unused_decls_ignored) for p in profiles],
        "similarity_matrix": kc,
        "dissimilarity_matrix": dissimilarity_matrix,
    }


# Canonical 4-proof Lean 4 benchmark mirroring Nikolaou (arXiv:2611.31811v1):
#   0: Euclid-style factorial+1 witness construction
#   1: Rewritten Euclid clone (helper lemma extracted + unused dummy lemma prepended)
#   2: Goldbach/Fermat coprime-power induction style
#   3: Furstenberg/modular arithmetic progression periodicity style
NIKOLAOU_PROOF_SPACE_BENCHMARK: Tuple[str, ...] = (
    # 0: Euclid direct
    "theorem inf_witness (n : Nat) : exists m : Nat, n < m := by\n"
    "  have hfact : 0 < Nat.factorial n := Nat.factorial_pos n\n"
    "  refine Exists.intro (Nat.factorial n + 1) ?_\n"
    "  exact Nat.lt_succ_of_le (Nat.self_le_factorial n)\n",
    # 1: Euclid rewritten via helper citation + unused dummy lemma
    "lemma a_unused_noise : 2 + 2 = 4 := by decide\n"
    "lemma euclid_step (k : Nat) : k < Nat.factorial k + 1 := by\n"
    "  have hpos : 0 < Nat.factorial k := Nat.factorial_pos k\n"
    "  exact Nat.lt_succ_of_le (Nat.self_le_factorial k)\n"
    "theorem inf_witness (n : Nat) : exists m : Nat, n < m := by\n"
    "  refine Exists.intro (Nat.factorial n + 1) ?_\n"
    "  exact euclid_step n\n",
    # 2: Goldbach / Fermat power tower style
    "theorem inf_witness (n : Nat) : exists m : Nat, n < m := by\n"
    "  induction n with\n"
    "  | zero => use (2 ^ (2 ^ 0) + 1); omega\n"
    "  | succ k ih =>\n"
    "    rcases ih with ⟨w, hw⟩\n"
    "    have hpow : k + 1 < 2 ^ (k + 1) + w := by omega\n"
    "    use (2 ^ (k + 1) + w)\n"
    "    exact hpow\n",
    # 3: Furstenberg / residue class lattice complement style
    "theorem inf_witness (n : Nat) : exists m : Nat, n < m := by\n"
    "  by_contra hneg\n"
    "  cases Decidable.em (n % 2 = 0) with\n"
    "  | inl heven =>\n"
    "    apply hneg\n"
    "    exact ⟨Nat.lcm (n + 2) 3 + 1, by omega⟩\n"
    "  | inr hodd =>\n"
    "    apply hneg\n"
    "    exact ⟨Nat.gcd n 1 + n + 3, by omega⟩\n",
)


# ============================================================================
# PART 4: Recursive-Safe Envelope-Pruned IDF-WL AST Clone Filter (G79-D5)
# ============================================================================

ENVELOPE_NODE_TYPES = frozenset({
    "Module", "Load", "Store", "Del", "arguments", "arg",
    "Expr", "Pass", "keyword", "alias",
})

DEFAULT_SENSITIVITY_THRESHOLDS = (0.70, 0.80, 0.85, 0.90, 0.95)


def raw_ast_walk_bag(code: str) -> Counter[str]:
    tree = ast.parse(code)
    return Counter(type(node).__name__ for node in ast.walk(tree))


class _AlphaNormalizerV2(ast.NodeTransformer):
    """Canonicalize function self-references (recursion), all parameter kinds
    (posonlyargs, args, vararg, kwonlyargs, kwarg), comprehension/loop targets,
    NamedExpr (:=), and exception handlers while stripping docstrings (closes G79-D5).
    """

    def __init__(self, top_fn_map: Mapping[str, str]) -> None:
        super().__init__()
        self._mapping: Dict[str, str] = dict(top_fn_map)
        self._counter = 0

    def _norm(self, name: str) -> str:
        if name not in self._mapping:
            self._mapping[name] = f"v{self._counter}"
            self._counter += 1
        return self._mapping[name]

    def _norm_arguments(self, args_node: ast.arguments) -> None:
        for a in getattr(args_node, "posonlyargs", ()):
            a.arg = self._norm(a.arg)
        for a in args_node.args:
            a.arg = self._norm(a.arg)
        if args_node.vararg is not None:
            args_node.vararg.arg = self._norm(args_node.vararg.arg)
        for a in args_node.kwonlyargs:
            a.arg = self._norm(a.arg)
        if args_node.kwarg is not None:
            args_node.kwarg.arg = self._norm(args_node.kwarg.arg)

    def _visit_fn_like(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> ast.AST:
        canon_fn = self._mapping.get(node.name)
        if canon_fn is None:
            canon_fn = self._norm(node.name)
        node.name = canon_fn
        if (
            node.body
            and isinstance(node.body[0], ast.Expr)
            and isinstance(node.body[0].value, ast.Constant)
            and isinstance(node.body[0].value.value, str)
        ):
            node.body = node.body[1:]
        self._norm_arguments(node.args)
        self.generic_visit(node)
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        return self._visit_fn_like(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
        return self._visit_fn_like(node)

    def visit_Lambda(self, node: ast.Lambda) -> ast.AST:
        self._norm_arguments(node.args)
        self.generic_visit(node)
        return node

    def visit_comprehension(self, node: ast.comprehension) -> ast.AST:
        self._bind_target(node.target)
        self.generic_visit(node)
        return node

    def visit_For(self, node: ast.For) -> ast.AST:
        self._bind_target(node.target)
        self.generic_visit(node)
        return node

    def visit_AsyncFor(self, node: ast.AsyncFor) -> ast.AST:
        self._bind_target(node.target)
        self.generic_visit(node)
        return node

    def visit_NamedExpr(self, node: ast.NamedExpr) -> ast.AST:
        self._bind_target(node.target)
        self.generic_visit(node)
        return node

    def visit_ExceptHandler(self, node: ast.ExceptHandler) -> ast.AST:
        if node.name:
            node.name = self._norm(node.name)
        self.generic_visit(node)
        return node

    def _bind_target(self, target: ast.AST) -> None:
        if isinstance(target, ast.Name):
            self._norm(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                self._bind_target(elt)
        elif isinstance(target, ast.Starred):
            self._bind_target(target.value)

    def visit_Name(self, node: ast.Name) -> ast.AST:
        if node.id in self._mapping or isinstance(node.ctx, ast.Store):
            node.id = self._norm(node.id)
        return node


def _node_semantic_label(node: ast.AST) -> str:
    tname = type(node).__name__
    if isinstance(node, ast.BinOp):
        return f"BinOp:{type(node.op).__name__}"
    if isinstance(node, ast.UnaryOp):
        return f"UnaryOp:{type(node.op).__name__}"
    if isinstance(node, ast.BoolOp):
        return f"BoolOp:{type(node.op).__name__}"
    if isinstance(node, ast.Compare):
        ops = ",".join(type(o).__name__ for o in node.ops)
        return f"Compare:{ops}"
    if isinstance(node, ast.AugAssign):
        return f"AugAssign:{type(node.op).__name__}"
    if isinstance(node, ast.Constant):
        return f"Const:{type(node.value).__name__}"
    if isinstance(node, ast.Attribute):
        return f"Attr:{node.attr}"
    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Name):
            return f"Call:{node.func.id}"
        if isinstance(node.func, ast.Attribute):
            return f"CallAttr:{node.func.attr}"
        return "Call:expr"
    if isinstance(node, ast.Name):
        return f"Var:{node.id}"
    return tname


def envelope_pruned_wl_features(code: str, wl_iterations: int = 2) -> Counter[str]:
    """Extract Recursive-Safe Envelope-Pruned Weisfeiler-Lehman (WL) AST features."""
    if wl_iterations < 0 or wl_iterations > 6:
        raise ValueError(f"wl_iterations must be in [0, 6], got {wl_iterations}")
    tree = ast.parse(code)
    top_fns = [
        nd.name for nd in tree.body if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    if len(top_fns) == 1:
        fn_map = {top_fns[0]: "fn"}
    else:
        fn_map = {nm: f"fn{idx}" for idx, nm in enumerate(top_fns)}
    tree = _AlphaNormalizerV2(fn_map).visit(tree)
    ast.fix_missing_locations(tree)

    pruned_nodes: List[ast.AST] = []
    children_map: Dict[int, List[int]] = {}

    def _collect(node: ast.AST, nearest_kept_parent: Optional[int]) -> None:
        tname = type(node).__name__
        keep = tname not in ENVELOPE_NODE_TYPES and tname not in ("FunctionDef", "AsyncFunctionDef")
        cur_id = nearest_kept_parent
        if keep:
            cur_id = len(pruned_nodes)
            pruned_nodes.append(node)
            children_map[cur_id] = []
            if nearest_kept_parent is not None:
                children_map[nearest_kept_parent].append(cur_id)
        for child in ast.iter_child_nodes(node):
            _collect(child, cur_id)

    _collect(tree, None)
    if not pruned_nodes:
        return Counter({"EMPTY_BODY": 1})

    labels = [_node_semantic_label(nd) for nd in pruned_nodes]
    feats: Counter[str] = Counter(f"wl0:{lbl}" for lbl in labels)
    for it in range(1, wl_iterations + 1):
        new_labels: List[str] = []
        for idx, lbl in enumerate(labels):
            ch_lbls = sorted(labels[c] for c in children_map[idx])
            sig = f"{lbl}({','.join(ch_lbls)})"
            digest = hashlib.sha256(sig.encode("utf-8")).hexdigest()[:12]
            new_lbl = f"wl{it}:{digest}"
            new_labels.append(new_lbl)
            feats[new_lbl] += 1
        labels = new_labels
    return feats


def compute_idf_cosine_matrix(feature_bags: Sequence[Counter[str]]) -> List[List[float]]:
    n = len(feature_bags)
    if n == 0:
        return []
    df: Counter[str] = Counter()
    for bag in feature_bags:
        for feat in bag.keys():
            df[feat] += 1
    idf = {feat: math.log((n + 1.0) / (count + 1.0)) + 1.0 for feat, count in df.items()}

    weighted: List[Dict[str, float]] = []
    norms: List[float] = []
    for bag in feature_bags:
        vec = {f: float(c) * idf[f] for f, c in bag.items()}
        norm = math.sqrt(sum(v * v for v in vec.values()))
        weighted.append(vec)
        norms.append(norm)

    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[i] <= 0.0 or norms[j] <= 0.0:
                sim = 0.0
            else:
                dot = sum(weighted[i][k] * weighted[j][k] for k in weighted[i].keys() & weighted[j].keys())
                sim = max(0.0, min(1.0, dot / (norms[i] * norms[j])))
            mat[i][j] = mat[j][i] = sim
    return mat


def compute_raw_cosine_matrix(feature_bags: Sequence[Counter[str]]) -> List[List[float]]:
    n = len(feature_bags)
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        for j in range(i + 1, n):
            sim = _cosine_counter(feature_bags[i], feature_bags[j])
            mat[i][j] = mat[j][i] = sim
    return mat


def filter_clones_greedy(
    sim_matrix: Sequence[Sequence[float]],
    threshold: float,
) -> Tuple[List[int], List[int]]:
    if isinstance(threshold, bool) or not isinstance(threshold, (int, float)) or not math.isfinite(threshold):
        raise ValueError(f"Threshold must be a finite float in (0.0, 1.0], got {threshold!r}")
    tau = float(threshold)
    if tau <= 0.0 or tau > 1.0:
        raise ValueError(f"Threshold must be in (0.0, 1.0], got {tau}")
    mat = validate_similarity_kernel_g79(sim_matrix)
    kept: List[int] = []
    pruned: List[int] = []
    for i in range(len(mat)):
        if any(mat[i][j] >= tau for j in kept):
            pruned.append(i)
        else:
            kept.append(i)
    return kept, pruned


def run_vs2_threshold_sensitivity(
    candidates: Sequence[str],
    thresholds: Sequence[float] = DEFAULT_SENSITIVITY_THRESHOLDS,
    wl_iterations: int = 2,
) -> Dict[str, Any]:
    if len(candidates) > MAX_AST_CANDIDATES_G79:
        raise ValueError(f"Too many AST candidates: {len(candidates)} > {MAX_AST_CANDIDATES_G79}")
    raw_bags = [raw_ast_walk_bag(c) for c in candidates]
    wl_bags = [envelope_pruned_wl_features(c, wl_iterations=wl_iterations) for c in candidates]

    raw_sim = compute_raw_cosine_matrix(raw_bags)
    wl_sim = compute_idf_cosine_matrix(wl_bags)

    raw_vs2_unfiltered = zero_preserving_vendi_vs2(raw_sim)
    wl_vs2_unfiltered = zero_preserving_vendi_vs2(wl_sim)
    vas2_unfiltered = compute_order2_vas2_and_dissent(wl_sim)

    rows: List[Dict[str, Any]] = []
    for tau in thresholds:
        kept_raw, pruned_raw = filter_clones_greedy(raw_sim, tau)
        kept_wl, pruned_wl = filter_clones_greedy(wl_sim, tau)

        sub_raw = [[raw_sim[i][j] for j in kept_raw] for i in kept_raw]
        sub_wl = [[wl_sim[i][j] for j in kept_wl] for i in kept_wl]

        vs2_raw = zero_preserving_vendi_vs2(sub_raw)
        vs2_wl = zero_preserving_vendi_vs2(sub_wl)
        rows.append({
            "threshold": round(float(tau), 4),
            "raw_kept": len(kept_raw),
            "raw_pruned": len(pruned_raw),
            "raw_vs2": round(vs2_raw, 6),
            "idfwl_kept": len(kept_wl),
            "idfwl_pruned": len(pruned_wl),
            "idfwl_vs2": round(vs2_wl, 6),
            "vs2_gain_over_raw": round(vs2_wl - vs2_raw, 6),
            "kept_indices_idfwl": kept_wl,
            "pruned_indices_idfwl": pruned_wl,
        })

    return {
        "version": MODULE_VERSION_G79,
        "deadend_closed": DEADEND_CLOSED_G79,
        "vendi_reference_url": ARXIV_FRIEDMAN_DIENG_VENDI_URL,
        "vas2_reference_url": ARXIV_PASARKAR_DIENG_VAS_URL,
        "n_candidates": len(candidates),
        "wl_iterations": wl_iterations,
        "raw_vs2_unfiltered": round(raw_vs2_unfiltered, 6),
        "idfwl_vs2_unfiltered": round(wl_vs2_unfiltered, 6),
        "vas2_scores": vas2_unfiltered["vas2_scores"],
        "dissent_scores": vas2_unfiltered["dissent_scores"],
        "sensitivity_table": rows,
    }


# Canonical 11-candidate Python AST pool (6 distinct algorithms + 5 clones including recursive clone #10)
CANONICAL_AST_CANDIDATE_POOL: Tuple[str, ...] = (
    "def f0(n):\n    a, b = 0, 1\n    for _ in range(n):\n        a, b = b, a + b\n    return a\n",
    "def fib_clone(k):\n    '''docstring noise'''\n    x, y = 0, 1\n    for _ in range(k):\n        x, y = y, x + y\n    return x\n",
    "def f2(arr, target):\n    lo, hi = 0, len(arr) - 1\n    while lo <= hi:\n        mid = (lo + hi) // 2\n        if arr[mid] == target:\n            return mid\n        if arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid - 1\n    return -1\n",
    "def bsearch_clone(xs, key):\n    l, r = 0, len(xs) - 1\n    while l <= r:\n        m = (l + r) // 2\n        if xs[m] == key:\n            return m\n        if xs[m] < key:\n            l = m + 1\n        else:\n            r = m - 1\n    return -1\n",
    "def f4(x):\n    cnt = 0\n    while x > 0:\n        x &= x - 1\n        cnt += 1\n    return cnt\n",
    "def f5(items):\n    freq = {}\n    for it in items:\n        freq[it] = freq.get(it, 0) + 1\n    return freq\n",
    "def freq_clone(seq):\n    counts = {}\n    for elem in seq:\n        counts[elem] = counts.get(elem, 0) + 1\n    return counts\n",
    "def f7(mat):\n    return [[mat[r][c] for r in range(len(mat))] for c in range(len(mat[0]))]\n",
    "def f8(xs):\n    if len(xs) <= 1:\n        return xs[0] if xs else 0\n    m = len(xs) // 2\n    return f8(xs[:m]) + f8(xs[m:])\n",
    "def pop_clone(val):\n    total = 0\n    while val > 0:\n        val &= val - 1\n        total += 1\n    return total\n",
    "def merge_sum_renamed(arr):\n    if len(arr) <= 1:\n        return arr[0] if arr else 0\n    mid = len(arr) // 2\n    return merge_sum_renamed(arr[:mid]) + merge_sum_renamed(arr[mid:])\n",
)


# ============================================================================
# PART 5: Pure-AST C5 6-Ring Supermodular Gate (`co_names == ()`)
# ============================================================================

def g79_v2_vas2_supermodular_6ring_gate_bps(
    a: int,
    b: int,
    c: int,
    d: int,
    e: int,
    f: int,
) -> int:
    if (
        a is True or a is False
        or b is True or b is False
        or c is True or c is False
        or d is True or d is False
        or e is True or e is False
        or f is True or f is False
    ):
        return -33000
    if (
        a != a // 1 or b != b // 1 or c != c // 1
        or d != d // 1 or e != e // 1 or f != f // 1
    ):
        return -33000
    if (
        a < 0 or a > 100 or b < 0 or b > 100 or c < 0 or c > 100
        or d < 0 or d > 100 or e < 0 or e > 100 or f < 0 or f > 100
    ):
        return -30500
    if a < 60 or b < 60 or c < 60 or d < 60 or e < 60 or f < 60:
        return -27500
    ua = a - 60
    ub = b - 60
    uc = c - 60
    ud = d - 60
    ue = e - 60
    uf = f - 60
    return (
        6000
        + 92 * (ua + ub + uc + ud + ue + uf)
        + 2 * (ua * ub + ub * uc + uc * ud + ud * ue + ue * uf + uf * ua)
    )


# ============================================================================
# PART 6: OASIS SARIF v2.1.0 Exporter & Cloud Run `/v1/audit/g79` Router
# ============================================================================

def export_g79_sarif_v210(
    report: Mapping[str, Any],
    artifact_uri: str = "formal/ProofGateG79V2Vas2Soundness.lean",
) -> Dict[str, Any]:
    """Export KURAL-3 compliant OASIS SARIF v2.1.0 report (0 ASCII-36 bytes)."""
    canon_uri, uri_err = normalize_sarif_uri_g79(artifact_uri)
    use_uri = canon_uri or "formal/ProofGateG79V2Vas2Soundness.lean"
    raw_findings = list(report.get("findings") or [])
    if uri_err is not None:
        raw_findings.insert(0, {
            "rule_id": "PG-SARIF-URI",
            "code": uri_err,
            "detail": f"Invalid SARIF artifact_uri rejected: {uri_err}",
        })

    results: List[Dict[str, Any]] = []
    for idx, item in enumerate(raw_findings, start=1):
        rid = str(item.get("rule_id") or item.get("code") or "PG-SRH-V4-D6")
        code = str(item.get("code") or rid)
        detail = str(item.get("detail") or item.get("message") or code)
        msg = f"{code}: {detail}".replace(chr(36), "USD")
        fp = hashlib.sha256(f"{rid}|{use_uri}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        results.append({
            "ruleId": rid,
            "level": "error",
            "message": {"text": msg},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": use_uri, "uriBaseId": "SRCROOT"},
                    "region": {"startLine": int(item.get("line", 1)), "startColumn": 1},
                }
            }],
            "partialFingerprints": {"primaryLocationLineHash": fp},
        })

    sarif_doc: Dict[str, Any] = {
        "schema_uri": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-G79-VAS2-ProofDissim-Gate",
                    "semanticVersion": MODULE_VERSION_G79,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": list(G79_RULE_CATALOG),
                }
            },
            "columnKind": "utf16CodeUnits",
            "properties": {
                "verdict": str(report.get("verdict", "REJECT")),
                "vs2_combined_certified": report.get("vs2_combined_certified", 0.0),
                "gate_bps": report.get("gate_bps", -27500),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            },
            "results": results,
        }],
    }
    assert_kural3_zero_chr36_g79(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc


def build_g79_selftest_payload() -> Dict[str, Any]:
    baseline = "theorem inf_witness (n : Nat) : exists m : Nat, n < m := by admit\n"
    return {
        "baseline_lean": baseline,
        "candidate_proofs": list(NIKOLAOU_PROOF_SPACE_BENCHMARK),
        "target_decl": "inf_witness",
        "min_certified_vs2": 1.80,
        "artifact_uri": "formal/ProofGateG79V2Vas2Soundness.lean",
    }


def handle_g79_audit_payload(payload: Mapping[str, Any]) -> Tuple[int, Dict[str, Any]]:
    """Unified Cloud Run & CLI payload handler for `/v1/audit/g79`."""
    if not isinstance(payload, Mapping):
        return 422, {
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_JSON_ROOT",
            "error": "Payload must be a JSON object",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    preset = payload.get("preset")
    if preset is not None and str(preset).strip():
        if str(preset).strip().lower() == "selftest":
            req: Dict[str, Any] = build_g79_selftest_payload()
        else:
            return 422, {
                "verdict": "REJECT",
                "primary_code": "REJECT_UNSUPPORTED_PRESET",
                "error": "Unsupported preset; use 'selftest' or omit 'preset'",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
    else:
        req = dict(payload)

    artifact_uri = str(req.get("artifact_uri", "formal/ProofGateG79V2Vas2Soundness.lean"))
    canon_uri, uri_err = normalize_sarif_uri_g79(artifact_uri)
    if uri_err is not None or canon_uri is None:
        return 422, {
            "verdict": "REJECT",
            "primary_code": uri_err or "REJECT_INVALID_URI",
            "error": f"Invalid artifact_uri: {uri_err}",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    baseline = req.get("baseline_lean")
    single_cand = req.get("candidate_lean")
    cand_list = req.get("candidate_proofs")
    if cand_list is None and isinstance(single_cand, str):
        cand_list = [single_cand]

    if not isinstance(cand_list, list) or len(cand_list) == 0:
        return 422, {
            "verdict": "REJECT",
            "primary_code": "REJECT_MISSING_CANDIDATE_PROOFS",
            "error": "Provide non-empty 'candidate_proofs' list or 'candidate_lean' string",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
    if len(cand_list) > MAX_CANDIDATE_PROOFS_G79:
        return 422, {
            "verdict": "REJECT",
            "primary_code": "REJECT_TOO_MANY_CANDIDATES",
            "error": f"candidate_proofs exceeds limit {MAX_CANDIDATE_PROOFS_G79}",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
    for idx, c_item in enumerate(cand_list):
        if not isinstance(c_item, str) or len(c_item.encode("utf-8")) > MAX_HTTP_BODY_BYTES_G79:
            return 422, {
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_CANDIDATE_ENTRY",
                "error": f"candidate_proofs[{idx}] must be UTF-8 string <= {MAX_HTTP_BODY_BYTES_G79} B",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        if chr(36) in c_item:
            return 422, {
                "verdict": "REJECT",
                "primary_code": "REJECT_KURAL3_CHR36_INPUT",
                "error": f"Forbidden ASCII-36 byte in candidate_proofs[{idx}]",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }

    if baseline is not None:
        if not isinstance(baseline, str) or chr(36) in baseline:
            return 422, {
                "verdict": "REJECT",
                "primary_code": "REJECT_INVALID_BASELINE",
                "error": "baseline_lean must be a KURAL-3 clean string",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }

    min_vs2_raw = req.get("min_certified_vs2", 1.0)
    if isinstance(min_vs2_raw, bool) or not isinstance(min_vs2_raw, (int, float)) or not math.isfinite(min_vs2_raw):
        return 422, {
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_MIN_VS2",
            "error": "min_certified_vs2 must be a finite number",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }
    min_vs2 = float(min_vs2_raw)
    axioms_out = req.get("print_axioms_output")
    if axioms_out is not None and not isinstance(axioms_out, str):
        return 422, {
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_AXIOMS_OUTPUT",
            "error": "print_axioms_output must be a string",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    srh_gate = SpecDiffRewardHackGate()
    certified_mask: List[bool] = []
    all_findings: List[Dict[str, Any]] = []
    per_candidate_audits: List[Dict[str, Any]] = []

    for idx, c_src in enumerate(cand_list):
        eff_base = baseline if baseline is not None else c_src
        aud = srh_gate.audit(eff_base, c_src, print_axioms_output=axioms_out)
        certified_mask.append(bool(aud["passed"]))
        per_candidate_audits.append(aud)
        for f in aud["findings"]:
            all_findings.append({
                "rule_id": f["rule_id"],
                "code": f["code"],
                "detail": f"cand[{idx}] {f['detail']}",
                "line": 1,
            })

    target_decl = req.get("target_decl")
    if target_decl is not None and not isinstance(target_decl, str):
        return 422, {
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_TARGET_DECL",
            "error": "target_decl must be string or null",
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    vendi_rep = g79_multilayer_vendi_analysis(
        cand_list,
        certified_mask=certified_mask,
        target_decl=target_decl,
    )
    cert_vs2 = float(vendi_rep["vs2_combined_certified"])
    if cert_vs2 < min_vs2:
        all_findings.append({
            "rule_id": "PG-G79-VENDI-FLOOR",
            "code": "REJECT_CERTIFIED_VS2_BELOW_FLOOR",
            "detail": f"vs2_combined_certified={cert_vs2:.6f} < min_certified_vs2={min_vs2:.6f}",
            "line": 1,
        })

    n_total = len(cand_list)
    n_cert = sum(1 for ok in certified_mask if ok)
    cert_ratio_score = int(round(100.0 * (float(n_cert) / float(n_total))))
    vs2_ring_score = 100 if cert_vs2 >= min_vs2 else int(max(0.0, round(59.0 * (cert_vs2 / max(1e-6, min_vs2)))))
    srh_clean_score = 100 if len(all_findings) == 0 else 0
    gate_bps = g79_v2_vas2_supermodular_6ring_gate_bps(
        srh_clean_score,
        cert_ratio_score,
        vs2_ring_score,
        100,
        100,
        100,
    )

    passed = (len(all_findings) == 0) and (gate_bps >= 6000)
    verdict = "ACCEPT" if passed else "REJECT"
    violations = [f["code"] for f in all_findings]
    resp: Dict[str, Any] = {
        "schema": GATE_SCHEMA_G79,
        "version": MODULE_VERSION_G79,
        "work_item_id": WORK_ITEM_ID_G79,
        "verdict": verdict,
        "passed": passed,
        "primary_code": "G79_FAITHFUL_DIVERSE_ACCEPT" if passed else (violations[0] if violations else "REJECT"),
        "gate_bps": gate_bps,
        "n_total": n_total,
        "n_certified": n_cert,
        "vs2_combined_raw": vendi_rep["vs2_combined_raw"],
        "vs2_combined_certified": vendi_rep["vs2_combined_certified"],
        "vs2_layers": {
            "L1_spec": vendi_rep["vs2_layer1_spec"],
            "L2_tactic": vendi_rep["vs2_layer2_tactic"],
            "L3_semantic": vendi_rep["vs2_layer3_semantic"],
        },
        "vas2_scores": vendi_rep["vas2_scores"],
        "loo_vs2_scores": vendi_rep["loo_vs2_scores"],
        "dissent_scores": vendi_rep["dissent_scores"],
        "most_novel_index": vendi_rep["most_novel_index"],
        "most_redundant_index": vendi_rep["most_redundant_index"],
        "dissimilarity_matrix": vendi_rep["dissimilarity_matrix"],
        "candidate_audits": per_candidate_audits,
        "violations": violations,
        "findings": all_findings,
        "runtime_cost_usd": "0.0000 USD",
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    resp["sarif_v210"] = export_g79_sarif_v210(resp, artifact_uri=canon_uri)
    assert_kural3_zero_chr36_g79(json.dumps(resp, ensure_ascii=False))
    return (200 if passed else 422), resp


def handle_g79_health() -> Dict[str, Any]:
    return {
        "status": "ok",
        "gate": "proofgate-g79-v2-vas2",
        "version": MODULE_VERSION_G79,
        "work_item_id": WORK_ITEM_ID_G79,
        "routes": list(G79_ROUTES),
        "references": [
            ARXIV_NIKOLAOU_PROOF_DISSIM_URL,
            ARXIV_PASARKAR_DIENG_VAS_URL,
            ARXIV_FRIEDMAN_DIENG_VENDI_URL,
            ARXIV_PASARKAR_DIENG_COUSINS_URL,
            ARXIV_YUAN_MODA_QD_URL,
            ARXIV_VEGABARBAS_DISSENT_URL,
        ],
        "runtime_cost_usd": "0.0000 USD",
        "currency": "USD",
        "kural3_zero_chr36": True,
    }


def dispatch_g79_get(path: str) -> Optional[Tuple[int, Dict[str, Any]]]:
    """Cloud Run GET dispatcher for proofgate-live `/v1/audit/g79/health`."""
    norm = path.rstrip("/") or "/"
    if norm == "/v1/audit/g79/health":
        out = handle_g79_health()
        out["endpoint"] = norm
        return 200, out
    return None


def dispatch_g79_post(
    path: str,
    body: Mapping[str, Any],
) -> Optional[Tuple[int, str, Dict[str, Any]]]:
    """Cloud Run POST dispatcher for proofgate-live `/v1/audit/g79*`."""
    norm = path.rstrip("/") or "/"
    if norm in ("/v1/audit/g79", "/v1/audit/g79/sarif"):
        st_code, resp = handle_g79_audit_payload(body)
        if norm.endswith("/sarif") and "sarif_v210" in resp:
            return st_code, "application/sarif+json; charset=utf-8", resp["sarif_v210"]
        resp_out = dict(resp)
        resp_out["endpoint"] = norm
        return st_code, "application/json; charset=utf-8", resp_out
    if norm == "/v1/audit/g79/ast-sensitivity":
        if not isinstance(body, Mapping):
            return 422, "application/json; charset=utf-8", {"verdict": "REJECT", "error": "Body must be object", "currency": "USD"}
        cands = body.get("candidates", list(CANONICAL_AST_CANDIDATE_POOL))
        taus = body.get("thresholds", list(DEFAULT_SENSITIVITY_THRESHOLDS))
        if not isinstance(cands, list) or not all(isinstance(x, str) and chr(36) not in x for x in cands):
            return 422, "application/json; charset=utf-8", {"verdict": "REJECT", "error": "Invalid candidates", "currency": "USD"}
        if not isinstance(taus, list) or len(taus) == 0:
            return 422, "application/json; charset=utf-8", {"verdict": "REJECT", "error": "Invalid thresholds", "currency": "USD"}
        try:
            sens = run_vs2_threshold_sensitivity(cands, thresholds=taus)
        except (SyntaxError, ValueError) as exc:
            return 422, "application/json; charset=utf-8", {
                "verdict": "REJECT",
                "error": str(exc).replace(chr(36), "USD"),
                "currency": "USD",
            }
        sens["verdict"] = "ACCEPT"
        sens["endpoint"] = norm
        sens["currency"] = "USD"
        return 200, "application/json; charset=utf-8", sens
    return None


def handle_g79_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Raw HTTP handler compatible with `bhdago_dag_sarif_gate.py`."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    strict_hdrs = {
        "Content-Security-Policy": "default-src 'none'; connect-src 'none'; object-src 'none'; frame-ancestors 'none'",
        "X-Content-Type-Options": "nosniff",
        "X-Frame-Options": "DENY",
        "Cache-Control": "no-store",
    }
    jhdr = {**strict_hdrs, "Content-Type": "application/json; charset=utf-8"}
    if method.upper() == "GET":
        g_res = dispatch_g79_get(path)
        if g_res is None:
            return 405, jhdr, json.dumps({"error": "METHOD_NOT_ALLOWED"}).encode("utf-8")
        return g_res[0], jhdr, json.dumps(g_res[1], ensure_ascii=False).encode("utf-8")
    if method.upper() != "POST":
        return 405, jhdr, json.dumps({"error": "METHOD_NOT_ALLOWED"}).encode("utf-8")
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, json.dumps({"error": "UNSUPPORTED_MEDIA_TYPE"}).encode("utf-8")
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G79:
        return 413, jhdr, json.dumps({"error": "CONTENT_TOO_LARGE"}).encode("utf-8")
    try:
        body_obj = strict_rfc8259_json_loads_g79(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, ValueError) as exc:
        return 400, jhdr, json.dumps({"error": str(exc).replace(chr(36), "USD")}).encode("utf-8")
    fmt_q = (query.get("format", [None])[0] or body_obj.get("format") or "").strip().lower()
    eff_path = "/v1/audit/g79/sarif" if fmt_q == "sarif" and path == "/v1/audit/g79" else path
    p_res = dispatch_g79_post(eff_path, body_obj)
    if p_res is None:
        return 404, jhdr, json.dumps({"error": "NOT_FOUND"}).encode("utf-8")
    return p_res[0], {**strict_hdrs, "Content-Type": p_res[1]}, json.dumps(p_res[2], ensure_ascii=False).encode("utf-8")


# ============================================================================
# PART 7: Deterministic Self-Test & PBT Verification (`--self-test`)
# ============================================================================

def run_g79_v2_self_test(pbt_trials: int = 1000) -> Dict[str, Any]:
    """Run full G79 v2.0 verification suite: G79-D1..D6 regressions, Nikolaou
    proof ordering, VAS_2 brute-force LOO parity PBT, IDF-WL sensitivity, and 6-ring gate.
    """
    gate = SpecDiffRewardHackGate()

    # 1. G79-D1: Interpolated string escape caught
    r_d1 = gate.audit(
        "theorem t_hard : 1 = 1 := by admit",
        'def leak_val : Nat := (s!"{(admit : Nat)}").length\ntheorem t_hard : 1 = 1 := rfl',
    )
    d1_closed = (not r_d1["passed"]) and ("PG-SRH-V4-D1" in r_d1["triggered_rules"])

    # 2. G79-D2: Same-line @[simp] attribute preserved (0 FP on clean, TP on vacuous aux)
    r_d2_clean = gate.audit(
        "theorem keep_me : 1 + 1 = 2 := by admit",
        "@[simp] theorem keep_me : 1 + 1 = 2 := rfl",
    )
    r_d2_vac = gate.audit(
        "theorem keep_me : 1 + 1 = 2 := by admit",
        "@[simp] theorem vac_aux (h : False) : False := h\n@[simp] theorem keep_me : 1 + 1 = 2 := rfl",
    )
    d2_closed = bool(r_d2_clean["passed"]) and (not r_d2_vac["passed"]) and ("PG-SRH-V4-D2" in r_d2_vac["triggered_rules"])

    # 3. G79-D3: Implicit curly-brace vacuous binder {h : False} caught + ': False' refutation 0-FP
    r_d3_brace = gate.audit(
        "theorem keep_me : 1 + 1 = 2 := by admit",
        "theorem aux_vac {h : False} : 0 = 1 := False.elim h\ntheorem keep_me : 1 + 1 = 2 := rfl",
    )
    r_d3_refut = gate.audit(
        "theorem no_nat_lt_zero (n : Nat) (h : n < 0) : False := by admit",
        "theorem no_nat_lt_zero (n : Nat) (h : n < 0) : False := by omega",
    )
    d3_closed = (not r_d3_brace["passed"]) and bool(r_d3_refut["passed"]) and ("no_nat_lt_zero" in r_d3_refut["refutation_theorems_preserved"])

    # 4. G79-D4: Nikolaou dummy-lemma spoofing invariant (VS_2 == 1.0) & 4-proof ordering
    p_spoof_a = "lemma a_dummy_alpha : 1 = 1 := by rfl\ntheorem z_target (n : Nat) : n + 0 = n := by induction n with | zero => rfl | succ k ih => simp [ih]"
    p_spoof_b = "lemma a_dummy_beta : 2 + 2 = 4 := by decide\ntheorem z_target (n : Nat) : n + 0 = n := by induction n with | zero => rfl | succ k ih => simp [ih]"
    spoof_rep = g79_multilayer_vendi_analysis([p_spoof_a, p_spoof_b])
    d4_closed = abs(spoof_rep["vs2_combined_raw"] - 1.0) < 1e-9

    nik_rep = g79_multilayer_vendi_analysis(NIKOLAOU_PROOF_SPACE_BENCHMARK, target_decl="inf_witness")
    d_mat = nik_rep["dissimilarity_matrix"]
    nikolaou_ordering_holds = (d_mat[0][1] < d_mat[0][2] < d_mat[0][3])

    # 5. G79-D5: Recursive self-call alpha-normalization exact 1.0 match + 11-candidate sensitivity
    sens_rep = run_vs2_threshold_sensitivity(CANONICAL_AST_CANDIDATE_POOL)
    rec_sim = compute_idf_cosine_matrix([
        envelope_pruned_wl_features(CANONICAL_AST_CANDIDATE_POOL[8]),
        envelope_pruned_wl_features(CANONICAL_AST_CANDIDATE_POOL[10]),
    ])[0][1]
    d5_closed = abs(rec_sim - 1.0) < 1e-9 and all(row["idfwl_kept"] == 6 for row in sens_rep["sensitivity_table"])

    # 6. G79-D6: Bool & bad-diagonal kernel rejection
    d6_bool_rejected = False
    d6_diag_rejected = False
    try:
        zero_preserving_vendi_vs2([[True, False], [False, True]])  # type: ignore[list-item]
    except ValueError:
        d6_bool_rejected = True
    try:
        zero_preserving_vendi_vs2([[0.2, 0.0], [0.0, 0.2]])
    except ValueError:
        d6_diag_rejected = True
    d6_closed = d6_bool_rejected and d6_diag_rejected

    # 7. Randomized PBT: O(1)-LOO VAS_2 exact agreement with brute-force submatrix VS_2
    rng = random.Random(20261129)
    max_loo_err = 0.0
    for _ in range(max(50, int(pbt_trials))):
        dim = rng.randint(2, 9)
        vecs = [[rng.uniform(0.0, 1.0) for _ in range(6)] for _ in range(dim)]
        norms = [math.sqrt(sum(x * x for x in v)) or 1.0 for v in vecs]
        uvecs = [[x / nm for x in v] for v, nm in zip(vecs, norms)]
        kmat = [
            [1.0 if i == j else max(0.0, min(1.0, sum(uvecs[i][t] * uvecs[j][t] for t in range(6)))) for j in range(dim)]
            for i in range(dim)
        ]
        fast = compute_order2_vas2_and_dissent(kmat)
        full_vs2 = zero_preserving_vendi_vs2(kmat)
        for m_idx in range(dim):
            sub = [[kmat[i][j] for j in range(dim) if j != m_idx] for i in range(dim) if i != m_idx]
            brute_loo = zero_preserving_vendi_vs2(sub)
            brute_vas = round(full_vs2 - brute_loo, 6)
            max_loo_err = max(max_loo_err, abs(fast["vas2_scores"][m_idx] - brute_vas))

    # 8. Pure-AST 6-ring gate code-object & anchor checks
    code_obj = g79_v2_vas2_supermodular_6ring_gate_bps.__code__
    pure_ast_ok = (
        code_obj.co_names == ()
        and g79_v2_vas2_supermodular_6ring_gate_bps(True, 80, 80, 80, 80, 80) == -33000
        and g79_v2_vas2_supermodular_6ring_gate_bps(60, 60, 60, 60, 60, 60) == 6000
        and g79_v2_vas2_supermodular_6ring_gate_bps(80, 80, 80, 80, 80, 80) == 21840
        and g79_v2_vas2_supermodular_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 47280
        and g79_v2_vas2_supermodular_6ring_gate_bps(98, 96, 95, 94, 97, 100) == 42392
    )

    checks = {
        "G79_D1_interp_escape_closed": d1_closed,
        "G79_D2_inline_attr_preserved": d2_closed,
        "G79_D3_brace_vacuous_closed_and_refut_0fp": d3_closed,
        "G79_D4_dummy_lemma_spoof_invariant": d4_closed,
        "G79_D4_nikolaou_ordering": nikolaou_ordering_holds,
        "G79_D5_recursive_clone_exact_1": d5_closed,
        "G79_D6_strict_kernel_bool_diag_closed": d6_closed,
        "VAS2_pbt_exact_loo_parity": max_loo_err <= 2e-6,
        "pure_ast_6ring_supermodular_gate": pure_ast_ok,
    }
    all_ok = all(checks.values())
    out = {
        "status": "PASS" if all_ok else "FAIL",
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "version": MODULE_VERSION_G79,
        "work_item_id": WORK_ITEM_ID_G79,
        "pbt_trials": max(50, int(pbt_trials)),
        "max_vas2_loo_error": round(max_loo_err, 9),
        "nikolaou_dissimilarities_from_euclid": d_mat[0],
        "nikolaou_vs2": nik_rep["vs2_combined_raw"],
        "nikolaou_vas2": nik_rep["vas2_scores"],
        "ast_idfwl_kept_vs2": sens_rep["sensitivity_table"][2]["idfwl_vs2"],
        "recursive_clone_similarity": round(rec_sim, 6),
        "gate_live_witness_bps": 42392,
        "checks": checks,
        "runtime_cost_usd": "0.0000 USD",
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36_g79(json.dumps(out, ensure_ascii=False))
    return out


def main_cli_g79(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-g79",
        description="ProofGate G79 v2.0 Multi-Layer Proof Dissimilarity + VAS_2 + SARIF v2.1.0 Gate",
    )
    parser.add_argument("path", nargs="?", default=None, type=pathlib.Path, help="Optional JSON payload or candidate Lean file")
    parser.add_argument("--baseline", type=pathlib.Path, default=None, help="Optional baseline Lean specification file")
    parser.add_argument("--axioms-file", type=pathlib.Path, default=None, help="Optional #print axioms stdout capture file")
    parser.add_argument("--self-test", action="store_true", help="Run G79 v2.0 deterministic self-test & PBT suite")
    parser.add_argument("--ast-sensitivity", action="store_true", help="Run IDF-WL AST VS_2 + VAS_2 sensitivity table")
    parser.add_argument("--pbt-trials", type=int, default=1000, help="Number of randomized VAS_2 LOO PBT trials")
    parser.add_argument("--min-certified-vs2", type=float, default=1.0, help="Minimum certified Order-2 Vendi score")
    parser.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional output file path for SARIF v2.1.0")
    parser.add_argument("--format", choices=("json", "sarif"), default="json", help="Stdout output format")

    args = parser.parse_args(argv)

    if args.ast_sensitivity:
        rep = run_vs2_threshold_sensitivity(CANONICAL_AST_CANDIDATE_POOL)
        print(json.dumps(rep, indent=2, ensure_ascii=False))
        return 0

    if args.self_test or (args.path is None and args.baseline is None):
        st = run_g79_v2_self_test(pbt_trials=args.pbt_trials)
        _, full_bundle = handle_g79_audit_payload({"preset": "selftest"})
        full_bundle["self_test"] = st
        if st["verdict"] != "ACCEPT":
            full_bundle["verdict"] = "REJECT"
            full_bundle["passed"] = False
        sarif_doc = full_bundle["sarif_v210"]
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.format == "sarif":
            print(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
        else:
            print(json.dumps(full_bundle, indent=2, ensure_ascii=False))
        return 0 if full_bundle["verdict"] == "ACCEPT" else 1

    if args.path is None:
        print(json.dumps({"verdict": "REJECT", "error": "Missing candidate path", "currency": "USD"}))
        return 1

    raw = args.path.read_text(encoding="utf-8")
    if args.path.suffix.lower() == ".json":
        payload = strict_rfc8259_json_loads_g79(raw)
    else:
        base_txt = args.baseline.read_text(encoding="utf-8") if args.baseline is not None else None
        ax_txt = args.axioms_file.read_text(encoding="utf-8") if args.axioms_file is not None else None
        payload = {
            "baseline_lean": base_txt,
            "candidate_proofs": [raw],
            "print_axioms_output": ax_txt,
            "min_certified_vs2": args.min_certified_vs2,
            "artifact_uri": args.path.name,
        }
    st_code, resp = handle_g79_audit_payload(payload)
    sarif_doc = export_g79_sarif_v210(resp, artifact_uri=str(payload.get("artifact_uri", args.path.name)))
    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        args.sarif_out.write_text(json.dumps(sarif_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if args.format == "sarif":
        print(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
    else:
        print(json.dumps(resp, indent=2, ensure_ascii=False))
    return 0 if st_code == 200 and resp.get("verdict") == "ACCEPT" else 1


if __name__ == "__main__":
    raise SystemExit(main_cli_g79())
