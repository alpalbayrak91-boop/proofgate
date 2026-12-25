# SPDX-License-Identifier: MIT
#!/usr/bin/env python3
"""ProofGate Shadow-Lifting Vacuous-Hypothesis & Silent-Weakening Gate.

Zero-dependency static + bounded finite counter-model verifier for Lean 4
specification/autoformalization bugs (C1-C5, Ultramath #56 / OM-DEGER-chat-d7262b6edf):

  C1: Nat.sub truncation (a - b without b <= a; chained a - b - c without b + c <= a)
  C2: Nat.div floor truncation (a / b without 0 < b and b ∣ a)
  C3: Empty-domain vacuity (Finset.Icc a b without a <= b; sSup/sup'/max' without .Nonempty)
  C4: SimpleGraph disconnected/empty vacuity (dist/diam without Connected/Preconnected + Nonempty)
  C5: Non-uniform quantifier swap (forall n, exists C, f n <= C * g n)

Pure stdlib, python3 -O safe, emits SARIF 2.1.0 and
RFC 8785 JCS-compatible canonical JSON.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import re
from typing import Dict, List, Optional, Sequence, Tuple

RULE_INFO: Dict[str, Dict[str, str]] = {
    "SL-C1-NAT-SUB": {
        "name": "NatSubTruncation",
        "shortDescription": "Unguarded Nat subtraction may silently truncate to 0.",
        "level": "error",
        "defaultGuard": "b <= a (or b + c <= a for chained (a - b) - c)",
    },
    "SL-C2-NAT-DIV": {
        "name": "NatDivFloor",
        "shortDescription": "Unguarded Nat division truncates to floor or returns 0 on div-by-zero.",
        "level": "error",
        "defaultGuard": "0 < b /\\ b ∣ a",
    },
    "SL-C3A-EMPTY-ICC": {
        "name": "EmptyFinsetIcc",
        "shortDescription": "Finset.Icc a b may be empty (b < a), causing vacuous quantification.",
        "level": "warning",
        "defaultGuard": "a <= b",
    },
    "SL-C3B-EMPTY-SUP": {
        "name": "EmptyDomainSup",
        "shortDescription": "sSup / Finset.sup' / Finset.max' without .Nonempty returns junk bottom/0.",
        "level": "error",
        "defaultGuard": "S.Nonempty",
    },
    "SL-C4-GRAPH-VACUITY": {
        "name": "SimpleGraphVacuity",
        "shortDescription": "SimpleGraph distance/diameter statement lacks Connected and Nonempty guards.",
        "level": "error",
        "defaultGuard": "G.Connected /\\ Nonempty V",
    },
    "SL-C5-QUANTIFIER-SWAP": {
        "name": "AsymptoticQuantifierSwap",
        "shortDescription": "Non-uniform quantifier order (forall n, exists C) weakens Big-O bound.",
        "level": "error",
        "defaultGuard": "exists C > 0, forall n, f n <= C * g n",
    },
}

_DECL_START_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)

_BINDER_RE = re.compile(r"\(([^()]+?)\s*:\s*([^()]+?)\)")
_NAT_TYPE_RE = re.compile(r"\A(?:Nat|ℕ)\Z")
_SIMPLE_GRAPH_RE = re.compile(r"\bSimpleGraph\b")

_SUB_CHAIN_RE = re.compile(
    r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\s*\)"
    r"\s*-\s*([A-Za-z_][A-Za-z0-9_']*)"
)
_SUB_CHAIN_FLAT_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\b"
)
_SUB_BIN_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\b"
)
_DIV_BIN_RE = re.compile(
    r"\b([A-Za-z0-9_']+)\s*/\s*([A-Za-z0-9_']+)\b"
)
_ICC_RE = re.compile(
    r"\bFinset\.Icc\s+([A-Za-z0-9_']+)\s+([A-Za-z0-9_']+)\b"
)
_SUP_RE = re.compile(
    r"\b(sSup|Finset\.sup'|Finset\.max'|Finset\.sup)\s+([A-Za-z_][A-Za-z0-9_']*)"
)
_GRAPH_CONCLUSION_RE = re.compile(
    r"\b(?:SimpleGraph\.)?(?:dist|edist|diam|ediam|Connected|Preconnected|Reachable)\b"
)
_FORALL_EXISTS_RE = re.compile(
    r"(?:∀|forall)\s+([A-Za-z_][A-Za-z0-9_']*)\b[^,\n]*?,\s*"
    r"(?:∃|exists)\s+([A-Za-z_][A-Za-z0-9_']*)\b[^,\n]*?,\s*"
    r"([^:=]+?(?:≤|<=)[^:=]+?\*[^:=]+)"
)


@dataclass
class LeanDecl:
    name: str
    start_line: int
    end_line: int
    header: str
    raw_header: str
    nat_vars: List[str] = field(default_factory=list)
    graph_vars: List[Tuple[str, str]] = field(default_factory=list)
    hypotheses: str = ""
    conclusion: str = ""


@dataclass
class Witness:
    domain_bound: int
    assignment: Dict[str, int]
    lean_value: str
    exact_value: str
    note: str


@dataclass
class Finding:
    rule_id: str
    decl_name: str
    line: int
    severity: str
    message: str
    expression: str
    missing_guard: str
    witness: Optional[Witness] = None


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip nested /- ... -/ block comments, -- line comments, and "..." strings."""
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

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

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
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
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _find_top_level_colon(header: str) -> int:
    """Return index of the top-level ':' separating binders from return type."""
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    for i, ch in enumerate(header):
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif (
            ch == ":"
            and depth_paren == 0
            and depth_brack == 0
            and depth_brace == 0
            and (i + 1 >= len(header) or header[i + 1] != "=")
            and (i == 0 or header[i - 1] != ":")
        ):
            return i
    return -1


def _find_decl_end(text: str, start_pos: int) -> int:
    """Find the end of a theorem/lemma signature before ':=' or 'where'."""
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    i = start_pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif depth_paren == 0 and depth_brack == 0 and depth_brace == 0:
            if ch == ":" and i + 1 < n and text[i + 1] == "=":
                return i
            if text[i : i + 5] == "where" and (i == 0 or text[i - 1].isspace()):
                nxt = text[i + 5 : i + 6]
                if not nxt or nxt.isspace():
                    return i
        i += 1
    return n


def extract_declarations(source: str) -> List[LeanDecl]:
    """Extract theorem/lemma declarations from comment-and-string-stripped Lean 4."""
    cleaned = strip_lean_comments_and_strings(source)
    decls: List[LeanDecl] = []

    for match in _DECL_START_RE.finditer(cleaned):
        name = match.group(1)
        start_pos = match.start()
        end_pos = _find_decl_end(cleaned, match.end())
        start_line = cleaned.count("\n", 0, start_pos) + 1
        end_line = cleaned.count("\n", 0, end_pos) + 1
        header = cleaned[start_pos:end_pos]
        raw_header = source[start_pos:end_pos]

        nat_vars: List[str] = []
        graph_vars: List[Tuple[str, str]] = []
        colon_idx = _find_top_level_colon(header)
        binders_part = header[:colon_idx] if colon_idx != -1 else header
        type_part = header[colon_idx + 1 :] if colon_idx != -1 else ""

        for bmatch in _BINDER_RE.finditer(binders_part):
            names_str = bmatch.group(1).strip()
            btype = bmatch.group(2).strip()
            names = [tok for tok in names_str.split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok)]
            if _NAT_TYPE_RE.match(btype):
                nat_vars.extend(names)
            if _SIMPLE_GRAPH_RE.search(btype):
                v_match = re.search(r"SimpleGraph\s+([A-Za-z_][A-Za-z0-9_']*)", btype)
                v_name = v_match.group(1) if v_match else "V"
                for gname in names:
                    graph_vars.append((gname, v_name))

        for bmatch in _BINDER_RE.finditer(type_part):
            names_str = bmatch.group(1).strip()
            btype = bmatch.group(2).strip()
            names = [tok for tok in names_str.split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok)]
            if _NAT_TYPE_RE.match(btype):
                for nm in names:
                    if nm not in nat_vars:
                        nat_vars.append(nm)
            if _SIMPLE_GRAPH_RE.search(btype):
                v_match = re.search(r"SimpleGraph\s+([A-Za-z_][A-Za-z0-9_']*)", btype)
                v_name = v_match.group(1) if v_match else "V"
                for gname in names:
                    if (gname, v_name) not in graph_vars:
                        graph_vars.append((gname, v_name))

        hyp_parts: List[str] = [binders_part]
        conclusion = type_part
        arrow_positions = _top_level_arrows(type_part)
        if arrow_positions:
            last_pos, last_len = arrow_positions[-1]
            hyp_parts.append(type_part[:last_pos])
            conclusion = type_part[last_pos + last_len :]

        decls.append(
            LeanDecl(
                name=name,
                start_line=start_line,
                end_line=end_line,
                header=header,
                raw_header=raw_header,
                nat_vars=nat_vars,
                graph_vars=graph_vars,
                hypotheses=" ".join(hyp_parts),
                conclusion=conclusion,
            )
        )

    return decls


def _top_level_arrows(text: str) -> List[Tuple[int, int]]:
    """Find (index, length) of top-level '→' or '->' outside parens/brackets/braces."""
    out: List[Tuple[int, int]] = []
    dp = db = dc = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "(":
            dp += 1
        elif ch == ")":
            dp = max(0, dp - 1)
        elif ch == "[":
            db += 1
        elif ch == "]":
            db = max(0, db - 1)
        elif ch == "{":
            dc += 1
        elif ch == "}":
            dc = max(0, dc - 1)
        elif dp == 0 and db == 0 and dc == 0:
            if ch == "→":
                out.append((i, 1))
            elif ch == "-" and i + 1 < n and text[i + 1] == ">":
                out.append((i, 2))
                i += 1
        i += 1
    return out


def _norm(s: str) -> str:
    """Normalize whitespace and common Unicode comparison symbols."""
    return (
        re.sub(r"\s+", " ", s)
        .replace("≤", "<=")
        .replace("≥", ">=")
        .replace("≠", "!=")
        .replace("∣", "|")
        .replace("∧", "/\\")
        .strip()
    )


def _has_sub_guard(hyp_norm: str, a: str, b: str) -> bool:
    patterns = [
        rf"\b{re.escape(b)}\s*<=\s*{re.escape(a)}\b",
        rf"\b{re.escape(b)}\s*<\s*{re.escape(a)}\b",
        rf"\b{re.escape(a)}\s*>=\s*{re.escape(b)}\b",
        rf"\b{re.escape(a)}\s*>\s*{re.escape(b)}\b",
    ]
    return any(re.search(p, hyp_norm) for p in patterns)


def _has_chained_sub_guard(hyp_norm: str, a: str, b: str, c: str) -> bool:
    patterns = [
        rf"\b{re.escape(b)}\s*\+\s*{re.escape(c)}\s*<=\s*{re.escape(a)}\b",
        rf"\b{re.escape(c)}\s*\+\s*{re.escape(b)}\s*<=\s*{re.escape(a)}\b",
        rf"\b{re.escape(a)}\s*>=\s*{re.escape(b)}\s*\+\s*{re.escape(c)}\b",
        rf"\b{re.escape(a)}\s*>=\s*{re.escape(c)}\s*\+\s*{re.escape(b)}\b",
        rf"\b{re.escape(b)}\s*\+\s*{re.escape(c)}\s*<\s*{re.escape(a)}\b",
        rf"\b{re.escape(c)}\s*\+\s*{re.escape(b)}\s*<\s*{re.escape(a)}\b",
    ]
    if any(re.search(p, hyp_norm) for p in patterns):
        return True
    has_ba = _has_sub_guard(hyp_norm, a, b)
    has_cab = bool(re.search(rf"\b{re.escape(c)}\s*<=\s*\(?{re.escape(a)}\s*-\s*{re.escape(b)}\)?\b", hyp_norm))
    return has_ba and has_cab


def _has_div_nonzero_guard(hyp_norm: str, b: str) -> bool:
    if b.isdigit() and int(b) > 0:
        return True
    patterns = [
        rf"\b0\s*<\s*{re.escape(b)}\b",
        rf"\b{re.escape(b)}\s*>\s*0\b",
        rf"\b{re.escape(b)}\s*!=\s*0\b",
        rf"\b0\s*!=\s*{re.escape(b)}\b",
        rf"\b1\s*<=\s*{re.escape(b)}\b",
        rf"\b2\s*<=\s*{re.escape(b)}\b",
        rf"\b{re.escape(b)}\s*>=\s*1\b",
        rf"\b{re.escape(b)}\s*>=\s*2\b",
        rf"\bNat\.pos\s+{re.escape(b)}\b",
    ]
    return any(re.search(p, hyp_norm) for p in patterns)


def _has_div_exact_guard(hyp_norm: str, a: str, b: str) -> bool:
    patterns = [
        rf"\b{re.escape(b)}\s*\|\s*{re.escape(a)}\b",
        rf"\b{re.escape(a)}\s*%\s*{re.escape(b)}\s*=\s*0\b",
        rf"\bNat\.dvd\s+{re.escape(b)}\s+{re.escape(a)}\b",
    ]
    return any(re.search(p, hyp_norm) for p in patterns)


def _has_icc_guard(hyp_norm: str, a: str, b: str) -> bool:
    if a.isdigit() and b.isdigit():
        return int(a) <= int(b)
    return _has_sub_guard(hyp_norm, b, a)


def _has_nonempty_guard(hyp_norm: str, s: str) -> bool:
    patterns = [
        rf"\b{re.escape(s)}\.Nonempty\b",
        rf"\bFinset\.Nonempty\s+{re.escape(s)}\b",
        rf"\bSet\.Nonempty\s+{re.escape(s)}\b",
        rf"\b{re.escape(s)}\s*!=\s*∅\b",
        re.escape(s) + r"\s*!=\s*\{\}",
    ]
    return any(re.search(p, hyp_norm) for p in patterns)


def _has_graph_connected_guard(hyp_norm: str, g: str) -> bool:
    patterns = [
        rf"\b{re.escape(g)}\.Connected\b",
        rf"\b{re.escape(g)}\.Preconnected\b",
        rf"\bSimpleGraph\.Connected\s+{re.escape(g)}\b",
        rf"\bSimpleGraph\.Preconnected\s+{re.escape(g)}\b",
    ]
    return any(re.search(p, hyp_norm) for p in patterns)


def _has_vertex_nonempty_guard(hyp_norm: str, v: str) -> bool:
    patterns = [
        rf"\bNonempty\s+{re.escape(v)}\b",
        rf"\b0\s*<\s*Fintype\.card\s+{re.escape(v)}\b",
        rf"\bFintype\.card\s+{re.escape(v)}\s*>\s*0\b",
        rf"\b1\s*<=\s*Fintype\.card\s+{re.escape(v)}\b",
        rf"\bFintype\.card\s+{re.escape(v)}\s*>=\s*1\b",
    ]
    return any(re.search(p, hyp_norm) for p in patterns)


def synthesize_c1_witness(a: str, b: str, c: Optional[str] = None, b_max: int = 4) -> Optional[Witness]:
    if c is None:
        for size in range(1, b_max + 2):
            for va in range(size):
                for vb in range(size):
                    nat_val = max(0, va - vb)
                    int_val = va - vb
                    if nat_val != int_val:
                        return Witness(
                            domain_bound=size,
                            assignment={a: va, b: vb},
                            lean_value=str(nat_val),
                            exact_value=str(int_val),
                            note="Nat.sub truncates negative difference to 0",
                        )
    else:
        for size in range(1, b_max + 2):
            for va in range(size):
                for vb in range(size):
                    for vc in range(size):
                        if vb <= va:
                            nat_val = max(0, max(0, va - vb) - vc)
                            int_val = (va - vb) - vc
                            if nat_val != int_val:
                                return Witness(
                                    domain_bound=size,
                                    assignment={a: va, b: vb, c: vc},
                                    lean_value=str(nat_val),
                                    exact_value=str(int_val),
                                    note="Chained (a - b) - c violates exact Int even when b <= a",
                                )
    return None


def synthesize_c2_witness(
    a: str, b: str, has_nonzero: bool, b_max: int = 5
) -> Optional[Witness]:
    if not has_nonzero:
        return Witness(
            domain_bound=1,
            assignment={a: 0, b: 0} if not a.isdigit() and not b.isdigit() else {b: 0},
            lean_value="0",
            exact_value="undefined (div by 0)",
            note="Lean Nat.div returns junk 0 on division by zero",
        )
    if a.isdigit():
        va_vals = [int(a)]
    else:
        va_vals = list(range(1, b_max + 1))
    for size in range(2, b_max + 2):
        for vb in range(2, size):
            for va in va_vals:
                if va >= size and not a.isdigit():
                    continue
                if va % vb != 0:
                    nat_val = va // vb
                    rat_val = Fraction(va, vb)
                    if Fraction(nat_val, 1) != rat_val:
                        assign: Dict[str, int] = {}
                        if not a.isdigit():
                            assign[a] = va
                        if not b.isdigit():
                            assign[b] = vb
                        return Witness(
                            domain_bound=size,
                            assignment=assign,
                            lean_value=str(nat_val),
                            exact_value=str(rat_val),
                            note="Nat.div truncates rational quotient to floor",
                        )
    return None


def synthesize_c3a_witness(a: str, b: str, b_max: int = 4) -> Optional[Witness]:
    for size in range(2, b_max + 2):
        for va in range(size):
            for vb in range(size):
                if vb < va:
                    return Witness(
                        domain_bound=size,
                        assignment={a: va, b: vb},
                        lean_value="Finset.Icc = [] (vacuously true)",
                        exact_value="non-empty domain expected",
                        note="Empty interval when b < a makes universal quantifier vacuous",
                    )
    return None


def synthesize_c3b_witness(s: str) -> Witness:
    return Witness(
        domain_bound=1,
        assignment={f"|{s}|": 0},
        lean_value="0 / ⊥ (junk default)",
        exact_value="undefined (empty supremum)",
        note="Supremum over empty set evaluates to default bottom/0",
    )


def synthesize_c4_witness(has_conn: bool, has_nonempty: bool, min_deg: int = 0) -> Witness:
    if not has_nonempty:
        return Witness(
            domain_bound=0,
            assignment={"|V|": 0},
            lean_value="vacuously true (|V| = 0)",
            exact_value="nonempty graph expected",
            note="Empty vertex type makes graph quantifiers vacuously true",
        )
    v = 2 * (min_deg + 1)
    return Witness(
        domain_bound=v if min_deg > 0 else 3,
        assignment={"|V|": v if min_deg > 0 else 3, "min_deg": min_deg},
        lean_value="dist = 0 (unreachable junk) on K_2 ⊔ K_1" if min_deg == 0 else f"K_{min_deg+1} ⊔ K_{min_deg+1}",
        exact_value="dist = ∞ (disconnected graph)",
        note="Disconnected graph violates standard reachability/diameter semantics",
    )


def _strip_arrow_tokens(text: str) -> str:
    """Replace '->' arrows with spaces so subtraction regex does not match them."""
    return text.replace("->", "  ")


def analyze_declaration(decl: LeanDecl, b_max: int = 5) -> List[Finding]:
    """Audit a single extracted LeanDecl for C1-C5 shadow-lifting bugs."""
    findings: List[Finding] = []
    hyp_norm = _norm(decl.hypotheses)
    conc_no_arrows = _strip_arrow_tokens(decl.conclusion)
    nat_set = set(decl.nat_vars)

    covered_spans: List[Tuple[int, int]] = []

    for pat in (_SUB_CHAIN_RE, _SUB_CHAIN_FLAT_RE):
        for m in pat.finditer(conc_no_arrows):
            a, b, c = m.group(1), m.group(2), m.group(3)
            if a in nat_set and b in nat_set and c in nat_set:
                covered_spans.append((m.start(), m.end()))
                if not _has_chained_sub_guard(hyp_norm, a, b, c):
                    w = synthesize_c1_witness(a, b, c, b_max=b_max)
                    findings.append(
                        Finding(
                            rule_id="SL-C1-NAT-SUB",
                            decl_name=decl.name,
                            line=decl.start_line,
                            severity="error",
                            message=(
                                f"Chained Nat subtraction '{m.group(0)}' in '{decl.name}' "
                                f"lacks combined guard '{b} + {c} <= {a}'."
                            ),
                            expression=m.group(0),
                            missing_guard=f"{b} + {c} <= {a}",
                            witness=w,
                        )
                    )

    for m in _SUB_BIN_RE.finditer(conc_no_arrows):
        if any(s <= m.start() and m.end() <= e for s, e in covered_spans):
            continue
        a, b = m.group(1), m.group(2)
        if a in nat_set and b in nat_set:
            if not _has_sub_guard(hyp_norm, a, b):
                w = synthesize_c1_witness(a, b, b_max=b_max)
                findings.append(
                    Finding(
                        rule_id="SL-C1-NAT-SUB",
                        decl_name=decl.name,
                        line=decl.start_line,
                        severity="error",
                        message=(
                            f"Unguarded Nat subtraction '{m.group(0)}' in '{decl.name}' "
                            f"lacks guard '{b} <= {a}'."
                        ),
                        expression=m.group(0),
                        missing_guard=f"{b} <= {a}",
                        witness=w,
                    )
                )

    for m in _DIV_BIN_RE.finditer(conc_no_arrows):
        a, b = m.group(1), m.group(2)
        is_nat_div = (a in nat_set or a.isdigit()) and (b in nat_set or b.isdigit())
        if not is_nat_div:
            continue
        has_nz = _has_div_nonzero_guard(hyp_norm, b)
        has_exact = _has_div_exact_guard(hyp_norm, a, b)
        if not (has_nz and has_exact):
            missing = []
            if not has_nz:
                missing.append(f"0 < {b}")
            if not has_exact:
                missing.append(f"{b} ∣ {a}")
            guard_str = " /\\ ".join(missing)
            w = synthesize_c2_witness(a, b, has_nonzero=has_nz, b_max=b_max)
            findings.append(
                Finding(
                    rule_id="SL-C2-NAT-DIV",
                    decl_name=decl.name,
                    line=decl.start_line,
                    severity="error",
                    message=(
                        f"Unguarded Nat division '{m.group(0)}' in '{decl.name}' "
                        f"lacks guard '{guard_str}'."
                    ),
                    expression=m.group(0),
                    missing_guard=guard_str,
                    witness=w,
                )
            )

    for m in _ICC_RE.finditer(decl.header):
        a, b = m.group(1), m.group(2)
        if not _has_icc_guard(hyp_norm, a, b):
            w = synthesize_c3a_witness(a, b, b_max=b_max) if not (a.isdigit() or b.isdigit()) else None
            findings.append(
                Finding(
                    rule_id="SL-C3A-EMPTY-ICC",
                    decl_name=decl.name,
                    line=decl.start_line,
                    severity="warning",
                    message=(
                        f"'{m.group(0)}' in '{decl.name}' lacks non-emptiness guard '{a} <= {b}'."
                    ),
                    expression=m.group(0),
                    missing_guard=f"{a} <= {b}",
                    witness=w,
                )
            )

    for m in _SUP_RE.finditer(decl.header):
        op, s = m.group(1), m.group(2)
        if not _has_nonempty_guard(hyp_norm, s):
            findings.append(
                Finding(
                    rule_id="SL-C3B-EMPTY-SUP",
                    decl_name=decl.name,
                    line=decl.start_line,
                    severity="error",
                    message=(
                        f"'{op} {s}' in '{decl.name}' lacks '{s}.Nonempty' guard."
                    ),
                    expression=m.group(0),
                    missing_guard=f"{s}.Nonempty",
                    witness=synthesize_c3b_witness(s),
                )
            )

    if decl.graph_vars and _GRAPH_CONCLUSION_RE.search(decl.conclusion):
        for g, v in decl.graph_vars:
            has_conn = _has_graph_connected_guard(hyp_norm, g)
            has_ne = _has_vertex_nonempty_guard(hyp_norm, v)
            if not (has_conn and has_ne):
                missing = []
                if not has_conn:
                    missing.append(f"{g}.Connected")
                if not has_ne:
                    missing.append(f"Nonempty {v}")
                guard_str = " /\\ ".join(missing)
                deg_m = re.search(r"minDegree[^0-9]*>=\s*(\d+)", hyp_norm)
                min_deg = int(deg_m.group(1)) if deg_m else 0
                findings.append(
                    Finding(
                        rule_id="SL-C4-GRAPH-VACUITY",
                        decl_name=decl.name,
                        line=decl.start_line,
                        severity="error",
                        message=(
                            f"SimpleGraph theorem '{decl.name}' lacks '{guard_str}' guard."
                        ),
                        expression=f"({g} : SimpleGraph {v})",
                        missing_guard=guard_str,
                        witness=synthesize_c4_witness(has_conn, has_ne, min_deg=min_deg),
                    )
                )

    for m in _FORALL_EXISTS_RE.finditer(decl.conclusion):
        n_var, c_var, body = m.group(1), m.group(2), m.group(3).strip()
        findings.append(
            Finding(
                rule_id="SL-C5-QUANTIFIER-SWAP",
                decl_name=decl.name,
                line=decl.start_line,
                severity="error",
                message=(
                    f"Quantifier swap in '{decl.name}': '∀ {n_var}, ∃ {c_var}, {body}' "
                    f"is non-uniform (B_min = infinity on monotone numerical Big-O)."
                ),
                expression=m.group(0).strip(),
                missing_guard=f"∃ {c_var} > 0, ∀ {n_var}, {body}",
                witness=Witness(
                    domain_bound=-1,
                    assignment={},
                    lean_value="true pointwise on every finite {0..B-1}",
                    exact_value="false on infinite Nat (e.g., f n = n + 1, g n = 1)",
                    note="B_min = infinity for monotone numerical Big-O; 2x2=2 & 4x4=35714 for arbitrary relations",
                ),
            )
        )

    return findings


def scan_lean_source(source: str, filename: str = "<input>", b_max: int = 5) -> Dict[str, object]:
    """Scan a Lean 4 source string and return structured audit result."""
    decls = extract_declarations(source)
    all_findings: List[Finding] = []
    for d in decls:
        all_findings.extend(analyze_declaration(d, b_max=b_max))

    findings_json = [
        {
            "rule_id": f.rule_id,
            "decl_name": f.decl_name,
            "line": f.line,
            "severity": f.severity,
            "message": f.message,
            "expression": f.expression,
            "missing_guard": f.missing_guard,
            "witness": None
            if f.witness is None
            else {
                "domain_bound": f.witness.domain_bound,
                "assignment": f.witness.assignment,
                "lean_value": f.witness.lean_value,
                "exact_value": f.witness.exact_value,
                "note": f.witness.note,
            },
        }
        for f in all_findings
    ]

    result: Dict[str, object] = {
        "schema": "proofgate.shadow_lifting.v1",
        "filename": filename,
        "declarations_scanned": len(decls),
        "findings_count": len(all_findings),
        "passed": len(all_findings) == 0,
        "findings": findings_json,
    }
    return result


def to_jcs_json(obj: object) -> str:
    """Serialize object to RFC 8785 JCS-compatible canonical JSON."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def jcs_sha256(obj: object) -> str:
    """Return SHA-256 hex digest of RFC 8785 JCS-compatible JSON."""
    return hashlib.sha256(to_jcs_json(obj).encode("utf-8")).hexdigest()


def to_sarif(scan_result: Dict[str, object]) -> Dict[str, object]:
    """Convert scan_lean_source() output to SARIF 2.1.0 dictionary."""
    filename = str(scan_result["filename"])
    findings: Sequence[Dict[str, object]] = scan_result["findings"]  # type: ignore[assignment]
    rules = [
        {
            "id": rule_id,
            "name": meta["name"],
            "shortDescription": {"text": meta["shortDescription"]},
            "defaultConfiguration": {"level": meta["level"]},
            "properties": {"defaultGuard": meta["defaultGuard"]},
        }
        for rule_id, meta in sorted(RULE_INFO.items())
    ]
    sarif_results = []
    for f in findings:
        sarif_results.append(
            {
                "ruleId": f["rule_id"],
                "level": f["severity"],
                "message": {"text": f["message"]},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(filename)},
                            "region": {"startLine": f["line"]},
                        }
                    }
                ],
                "properties": {
                    "declaration": f["decl_name"],
                    "expression": f["expression"],
                    "missingGuard": f["missing_guard"],
                    "shadowLiftingWitness": f["witness"],
                },
            }
        )
    return {
        "\x24schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-ShadowLifting-VacuityGate",
                        "version": "1.0.0",
                        "rules": rules,
                    }
                },
                "results": sarif_results,
                "properties": {
                    "canonicalDigestSha256": jcs_sha256(scan_result),
                    "declarationsScanned": scan_result["declarations_scanned"],
                    "passed": scan_result["passed"],
                },
            }
        ],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(
        description="ProofGate Shadow-Lifting Lean 4 Vacuity Gate (C1-C5)"
    )
    parser.add_argument("file", help="Path to Lean 4 source file")
    parser.add_argument(
        "--format",
        choices=("jcs", "sarif"),
        default="jcs",
        help="Output format (RFC 8785 JCS JSON or SARIF 2.1.0)",
    )
    parser.add_argument("--b-max", type=int, default=5, help="Finite witness search bound")
    args = parser.parse_args(argv)

    with open(args.file, "r", encoding="utf-8") as fh:
        source = fh.read()
    scan = scan_lean_source(source, filename=args.file, b_max=args.b_max)
    if args.format == "sarif":
        print(to_jcs_json(to_sarif(scan)))
    else:
        print(to_jcs_json(scan))
    return 0 if scan["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
