# SPDX-License-Identifier: MIT
"""ProofGate SpecBridgeAudit (PG-SPECBRIDGE-01, v2.1.0 B1-B6 Hardened).

Detects orphan computational proxy theorems (decide / native_decide / rfl / Eq.refl /
Lean.ofReduceBool) that evaluate local Bool helpers without soundly bridging to a
non-trivial declarative Prop sink theorem.

Hardening (2026-12-13..2026-12-18, B1..B6 + R1..R6b):
- B1/R1/R2: Arrow-typed Bool helpers, meta/noncomputable defs, inferred Bool defs,
  and transitive Bool type aliases (abbrev MyFlag := Bool).
- B2: Multi-line parameter lists, default-value params, nested @[...] attributes.
- B3/R3/R4: Forward-only shadowed dead-binding elimination, `clear` & destructuring
  wildcard stripping, ex-falso/compound-refl/Iff/tautology trivial sink exclusion.
- B4/B5/R5: Anonymous `example` and proof-carrying `def` proxies; kernel reduction
  proxies (`rfl`, `Eq.refl`, `decide_eq_true`, `of_decide_eq_true`, `bv_decide`,
  `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`).
- B6/R6: Unified transitive unsoundness closure across axiom, def, abbrev, instance,
  theorem, lemma, example (`sorry`, `admit`, `axiom`, `sorryAx`, `@[extern]`,
  `@[implemented_by]`, `unsafe`).
"""
from __future__ import annotations

from collections import deque
from dataclasses import asdict, dataclass
import hashlib
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from .lean_gate import lex_lean_source
except ImportError:
    from lean_gate import lex_lean_source  # type: ignore[no-redef]

SPEC_BRIDGE_RULE_ID: str = "PG-SPECBRIDGE-01"
SPEC_BRIDGE_VIOLATION_CODE: str = "REJECT_SPEC_BRIDGE_ORPHAN_PROXY"
SPEC_BRIDGE_STATUS_ORPHAN: str = "YETIM_HESAP_VEKILI"
SPEC_BRIDGE_VERSION: str = "2.4.0-b1b6-residual5-hardened"

_DECL_BOUNDARY_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|structure|inductive|class|instance|axiom|opaque|namespace|section|end|#print)\b"
)

_DEF_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|partial|unsafe|local|scoped)\s+)*"
    r"(?:def|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*)\b"
)

_THM_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*"
    r"(?P<kind>theorem|lemma|example)\b(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*))?"
)

_DECIDE_OR_RFL_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:decide|native_decide|bv_decide|Lean\.ofReduceBool|"
    r"Lean\.ofReduceNat|Lean\.trustCompiler|rfl|Eq\.refl|decide_eq_true|"
    r"of_decide_eq_true|decide_eq_false|of_decide_eq_false|decide_cbv)(?![A-Za-z0-9_'])"
)
_TRIVIAL_TACTIC_RE = re.compile(r"(?<![A-Za-z0-9_'])trivial(?![A-Za-z0-9_'])")
_BOOL_EQ_SIG_RE = re.compile(r"=\s*(?:true|false|Bool\.true|Bool\.false)(?![A-Za-z0-9_'])")
_UNSOUND_PROOF_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom|sorryAx)(?![A-Za-z0-9_'])"
)
_UNSAFE_ATTR_OR_MOD_RE = re.compile(
    r"@\[[^\]]*(?:extern|implemented_by)\b|(?<![A-Za-z0-9_'])unsafe(?![A-Za-z0-9_'])"
)
_TRIVIAL_GOAL_RE = re.compile(
    r"\A(?:True|PUnit|Unit|\(\s*\)|PUnit\.unit|Unit\.unit|(?P<lhs>[A-Za-z0-9_.']+)\s*=\s*(?P=lhs))\Z"
)
_SIMP_REDUCE_TACTIC_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:simp|simp_all|dsimp|simpa|norm_num|whnf|reduce|aesop|grind)(?![A-Za-z0-9_'])"
)
_INSTANCE_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local|unsafe)\s+)*"
    r"instance\b(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*))?"
)
_OPAQUE_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local|unsafe)\s+)*"
    r"opaque\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*)\b"
)
_LAMBDA_FUN_OPEN_RE = re.compile(
    r"\(\s*(?:fun|λ)\s+(?P<params>(?:(?:[A-Za-z_][A-Za-z0-9_']*|[\(][^\)]*[\)])\s+)+)(?:=>|↦)"
)
_PAIR_CTOR_RE = re.compile(r"\A(?:And\.intro|Prod\.mk|PProd\.mk)\b")
_INLINE_BLOCK_START_RE = re.compile(r"\A(?:by\b|(?:let|have|obtain)\b)")
_PREFIX_PAIR_PROJ_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:And\.(?P<and_side>left|right)|Prod\.(?P<prod_side>fst|snd))(?![A-Za-z0-9_'])"
)
_POSTFIX_PAIR_PROJ_RE = re.compile(r"\.(?P<proj>1|2|fst|snd|left|right)(?![A-Za-z0-9_'])")
_SINGLE_MATCH_OPEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'])match\b(?P<scrut>.+?)\bwith\s*\|\s*(?P<pat>[A-Za-z_][A-Za-z0-9_']*)\s*(?:=>|↦)",
    re.DOTALL,
)
_FUNC_CONST_RE = re.compile(r"(?<![A-Za-z0-9_'])Function\.const(?![A-Za-z0-9_'])")
_AXIOM_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*"
    r"axiom\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*)\b"
)
_BINDING_START_RE = re.compile(r"^(?P<indent>[ \t]*)(?:have|let|obtain)(?:\b|\s*:)")
_WILDCARD_BINDING_START_RE = re.compile(r"^\s*(?:have|let|obtain)\s+_\b")
_DESTRUCT_BINDING_START_RE = re.compile(
    r"^\s*(?:have|let|obtain)\s+(?P<pat>[\u27e8(\[][^:=]*?[\u27e9)\]])\s*(?::=|:|from\b)"
)
_ANON_HAVE_START_RE = re.compile(r"^\s*have\s*:")
_NAMED_BINDING_START_RE = re.compile(r"^\s*(?:have|let|obtain)\s+(?P<var>[A-Za-z_][A-Za-z0-9_']*)\b")
_CLEAR_LINE_RE = re.compile(r"^\s*clear\b")
_INFERRED_BOOL_BODY_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:true|false|Bool\.true|Bool\.false|Bool\.and|Bool\.or|"
    r"Bool\.not|decide|native_decide|bv_decide)(?![A-Za-z0-9_'])|==|!=|&&|\|\|"
)
_VACUOUS_HYP_TYPES: frozenset[str] = frozenset({"False", "_root_.False", "Empty", "PEmpty"})

_REDUCE_BOOL_AXIOMS: frozenset[str] = frozenset(
    {"Lean.ofReduceBool", "Lean.trustCompiler", "Lean.ofReduceNat"}
)
_UNSOUND_AXIOMS: frozenset[str] = frozenset({"sorryAx"})


@dataclass(frozen=True)
class SpecBridgeFinding:
    rule_id: str
    code: str
    status: str
    theorem: str
    local_bool_defs: Tuple[str, ...]
    uses_decide_syntax: bool
    uses_of_reduce_bool_axiom: bool
    line: int
    span_sha256: str
    message: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _strip_outer_parens(text: str) -> str:
    s = text.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        balanced = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    balanced = False
                    break
        if balanced and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _blank_balanced_attrs(code_only: str) -> str:
    """Replace arbitrary-depth @[...] attribute spans with offset-preserving spaces (B2)."""
    if "@[" not in code_only:
        return code_only
    out = list(code_only)
    n = len(out)
    i = 0
    while i < n - 1:
        if out[i] == "@" and out[i + 1] == "[":
            out[i] = " "
            out[i + 1] = " "
            depth = 1
            i += 2
            while i < n and depth > 0:
                ch = out[i]
                if ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                if ch != chr(10):
                    out[i] = " "
                i += 1
        else:
            i += 1
    return "".join(out)


def _find_top_level_assign(text: str) -> int:
    """Find the first ':=' outside (), [], {} binders (handles default-value params, B2/B4)."""
    depth_p = 0
    depth_b = 0
    depth_c = 0
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif (
            ch == ":"
            and i + 1 < n
            and text[i + 1] == "="
            and depth_p == 0
            and depth_b == 0
            and depth_c == 0
        ):
            return i
        i += 1
    return -1


def _find_top_level_colon(sig: str) -> int:
    """Find the ':' separating declaration binders from the return type."""
    depth_p = 0
    depth_b = 0
    depth_c = 0
    for idx, ch in enumerate(sig):
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif ch == ":" and depth_p == 0 and depth_b == 0 and depth_c == 0:
            if idx + 1 < len(sig) and sig[idx + 1] == "=":
                continue
            return idx
    return -1


def _parse_local_defs(
    scan_code: str, raw_code: str, decl_starts: List[int]
) -> List[Dict[str, Any]]:
    """Parse all local def/abbrev declarations with header, body, line, and raw slice."""
    defs: List[Dict[str, Any]] = []
    for m in _DEF_HEADER_RE.finditer(scan_code):
        start = m.start()
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(scan_code)
        slice_text = scan_code[start:end]
        raw_slice = raw_code[start:end]
        cut = len(slice_text)
        idx_assign = _find_top_level_assign(slice_text)
        if idx_assign != -1:
            cut = min(cut, idx_assign)
            body = slice_text[idx_assign + 2 :]
        else:
            body = slice_text
        pipe_m = re.search(r"(?m)^\s*\|", slice_text)
        if pipe_m:
            cut = min(cut, pipe_m.start())
            if idx_assign == -1:
                body = slice_text[pipe_m.start() :]
        where_m = re.search(r"(?<![A-Za-z0-9_'])where(?![A-Za-z0-9_'])", slice_text)
        if where_m:
            cut = min(cut, where_m.start())
        header = " ".join(slice_text[:cut].split())
        name = m.group("name")
        short_name = name.rsplit(".", 1)[-1]
        line_no = scan_code.count(chr(10), 0, start) + 1
        defs.append(
            {
                "name": name,
                "short_name": short_name,
                "header": header,
                "sig": slice_text[:cut],
                "body": body,
                "slice": slice_text,
                "raw_slice": raw_slice,
                "line": line_no,
                "has_explicit_ret": _find_top_level_colon(header) != -1,
            }
        )
    return defs


def _normalize_return_header(header: str) -> str:
    normalized = header.rstrip()
    while normalized.endswith(")"):
        colon_or_arrow = max(
            normalized.rfind(":"),
            normalized.rfind("->"),
            normalized.rfind("\u2192"),
        )
        if colon_or_arrow == -1:
            break
        tail = normalized[colon_or_arrow:]
        if tail.count("(") == tail.count(")"):
            normalized = normalized[:-1].rstrip()
        else:
            break
    return normalized


def _matches_bool_return(header: str, bool_type_aliases: Set[str]) -> bool:
    normalized = _normalize_return_header(header)
    alias_alt = "|".join(re.escape(a) for a in sorted(bool_type_aliases, key=len, reverse=True))
    pat = re.compile(rf"(?::|\u2192|->)\s*(?:_root_\.)?(?:{alias_alt})\s*\Z")
    return bool(pat.search(normalized))


def _extract_local_bool_defs(
    parsed_defs: List[Dict[str, Any]],
) -> Tuple[List[str], Set[str]]:
    """Extract local Bool helpers (explicit, aliased, arrow, multiline, or inferred) and aliases."""
    bool_type_aliases: Set[str] = {"Bool", "_root_.Bool"}
    changed = True
    while changed:
        changed = False
        alias_alt = "|".join(re.escape(a) for a in sorted(bool_type_aliases, key=len, reverse=True))
        alias_body_re = re.compile(
            rf"\A(?:.*?(?:\u2192|->)\s*)?(?:_root_\.)?(?:{alias_alt})\Z"
        )
        for d in parsed_defs:
            if d["name"] in bool_type_aliases:
                continue
            body_norm = _strip_outer_parens(" ".join(d["body"].split()))
            if body_norm and alias_body_re.match(body_norm):
                bool_type_aliases.add(d["name"])
                bool_type_aliases.add(d["short_name"])
                changed = True

    found: Set[str] = set()
    for d in parsed_defs:
        if d["name"] in bool_type_aliases:
            continue
        if d["has_explicit_ret"]:
            if _matches_bool_return(d["header"], bool_type_aliases):
                found.add(d["name"])
                found.add(d["short_name"])
        else:
            if _INFERRED_BOOL_BODY_RE.search(d["body"]):
                found.add(d["name"])
                found.add(d["short_name"])

    changed = True
    while changed:
        changed = False
        if not found:
            break
        found_pat = re.compile(
            r"(?<![A-Za-z0-9_'])(?:"
            + "|".join(re.escape(x) for x in sorted(found, key=len, reverse=True))
            + r")(?![A-Za-z0-9_'])"
        )
        for d in parsed_defs:
            if d["name"] in bool_type_aliases or d["name"] in found:
                continue
            if not d["has_explicit_ret"] and found_pat.search(d["body"]):
                found.add(d["name"])
                found.add(d["short_name"])
                changed = True

    return sorted(found), bool_type_aliases


def _extract_binder_hyp_types(prefix: str) -> Set[str]:
    """Extract hypothesis types from (...) and [...] binders before ':' in a theorem signature."""
    hyps: Set[str] = set()
    n = len(prefix)
    i = 0
    while i < n:
        if prefix[i] in "([":
            open_ch = prefix[i]
            close_ch = ")" if open_ch == "(" else "]"
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if prefix[j] == open_ch:
                    depth += 1
                elif prefix[j] == close_ch:
                    depth -= 1
                j += 1
            inner = prefix[i + 1 : j - 1].strip()
            cidx = _find_top_level_colon(inner)
            if cidx != -1:
                ty = _strip_outer_parens(" ".join(inner[cidx + 1 :].split()))
                if ty:
                    hyps.add(ty)
            i = j
        else:
            i += 1
    return hyps


def _split_top_level_op(expr: str, ops: Tuple[str, ...]) -> Optional[Tuple[str, str]]:
    depth = 0
    n = len(expr)
    i = 0
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            for op in ops:
                if expr.startswith(op, i):
                    return (expr[:i].strip(), expr[i + len(op) :].strip())
        i += 1
    return None


def _split_top_level_eq(expr: str) -> Optional[Tuple[str, str]]:
    """Split on a top-level propositional '=' (ignoring ==, !=, <=, >=, :=, =>)."""
    depth = 0
    n = len(expr)
    i = 0
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == "=":
            prev_ch = expr[i - 1] if i > 0 else ""
            next_ch = expr[i + 1] if i + 1 < n else ""
            if prev_ch not in "=!<>:" and next_ch not in "=>":
                return (expr[:i].strip(), expr[i + 1 :].strip())
        i += 1
    return None


def _is_trivial_goal(goal: str, _depth: int = 0) -> bool:
    if _depth > 12:
        return False
    g = _strip_outer_parens(" ".join(goal.split()))
    if not g:
        return True
    if _TRIVIAL_GOAL_RE.match(g):
        return True
    if g in ("\u00ac False", "\u00acFalse", "Not False"):
        return True
    if g.startswith("\u2203") or re.match(r"\AExists\b", g):
        comma_idx = g.find(",")
        if comma_idx != -1:
            return _is_trivial_goal(g[comma_idx + 1 :], _depth + 1)
    iff = _split_top_level_op(g, ("\u2194", "<->"))
    if iff is not None:
        lhs = _strip_outer_parens(iff[0])
        rhs = _strip_outer_parens(iff[1])
        if lhs == rhs:
            return True
        return _is_trivial_goal(lhs, _depth + 1) and _is_trivial_goal(rhs, _depth + 1)
    conj = _split_top_level_op(g, ("/" + chr(92), "\u2227"))
    if conj is not None:
        return _is_trivial_goal(conj[0], _depth + 1) and _is_trivial_goal(conj[1], _depth + 1)
    disj = _split_top_level_op(g, (chr(92) + "/", "\u2228"))
    if disj is not None:
        return _is_trivial_goal(disj[0], _depth + 1) or _is_trivial_goal(disj[1], _depth + 1)
    eq = _split_top_level_eq(g)
    if eq is not None:
        if _strip_outer_parens(eq[0]) == _strip_outer_parens(eq[1]):
            return True
    return False


def _is_trivial_sink_sig(sig: str) -> bool:
    """Return True if theorem signature concludes a vacuous/trivial Prop (B3/R4 hardening)."""
    flat = " ".join(sig.split())
    colon_idx = _find_top_level_colon(flat)
    if colon_idx == -1:
        return True
    hyp_types = _extract_binder_hyp_types(flat[:colon_idx])
    if hyp_types & _VACUOUS_HYP_TYPES:
        return True
    goal = flat[colon_idx + 1 :].strip()
    if not goal:
        return True
    for _ in range(16):
        goal = _strip_outer_parens(goal)
        if goal.startswith("\u2200") or re.match(r"\Aforall\b", goal):
            comma_idx = goal.find(",")
            if comma_idx != -1:
                hyp_types |= _extract_binder_hyp_types(goal[:comma_idx])
                if hyp_types & _VACUOUS_HYP_TYPES:
                    return True
                goal = goal[comma_idx + 1 :].strip()
                continue
        depth = 0
        arrow_pos = -1
        arrow_len = 0
        i = 0
        while i < len(goal):
            ch = goal[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0:
                if goal[i : i + 2] == "->":
                    arrow_pos = i
                    arrow_len = 2
                    break
                elif ch == "\u2192":
                    arrow_pos = i
                    arrow_len = 1
                    break
            i += 1
        if arrow_pos != -1:
            ant = _strip_outer_parens(goal[:arrow_pos].strip())
            if ant:
                hyp_types.add(ant)
                hyp_types |= _extract_binder_hyp_types(ant)
                if hyp_types & _VACUOUS_HYP_TYPES:
                    return True
            goal = goal[arrow_pos + arrow_len :].strip()
            continue
        break
    norm_goal = _strip_outer_parens(" ".join(goal.split()))
    if norm_goal in hyp_types:
        return True
    return _is_trivial_goal(norm_goal)


def _extract_local_axioms(code_only: str) -> List[str]:
    """Extract local `axiom` names (full and short) for transitive B6 unsoundness propagation."""
    found: Set[str] = set()
    for m in _AXIOM_HEADER_RE.finditer(code_only):
        name = m.group("name")
        found.add(name)
        found.add(name.rsplit(".", 1)[-1])
    return sorted(found)


def _split_body_chunks(body: str) -> List[str]:
    """Split tactic/proof body into logical statements, preserving multiline `have`/`let` blocks."""
    raw_lines = body.splitlines()
    lines: List[str] = []
    for raw_line in raw_lines:
        bm = re.match(r"^(?P<ind>[ \t]*)by[ \t]+(?P<rest>.+)\Z", raw_line)
        if bm:
            lines.append(bm.group("ind") + "by")
            lines.append(bm.group("ind") + "  " + bm.group("rest"))
        else:
            lines.append(raw_line)
    chunks: List[str] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        m = _BINDING_START_RE.match(line)
        if m:
            base_indent = len(m.group("indent").expandtabs(2))
            block = [line]
            i += 1
            while i < n:
                nxt = lines[i]
                if not nxt.strip():
                    j = i + 1
                    while j < n and not lines[j].strip():
                        j += 1
                    if j < n:
                        nxt_ind = len(lines[j][: len(lines[j]) - len(lines[j].lstrip(" \t"))].expandtabs(2))
                        if nxt_ind > base_indent:
                            block.append(nxt)
                            i += 1
                            continue
                    break
                nxt_ind = len(nxt[: len(nxt) - len(nxt.lstrip(" \t"))].expandtabs(2))
                if nxt_ind > base_indent:
                    block.append(nxt)
                    i += 1
                else:
                    break
            if len(block) == 1 and ";" in block[0]:
                chunks.extend(seg for seg in block[0].split(";") if seg.strip())
            else:
                chunks.append(chr(10).join(block))
        else:
            if ";" in line:
                chunks.extend(seg for seg in line.split(";") if seg.strip())
            else:
                chunks.append(line)
            i += 1
    return chunks


def _binding_rhs_text(chunk: str) -> str:
    """Return text after ':=' (or ':') of a binding chunk so re-bindings only inspect RHS."""
    idx = _find_top_level_assign(chunk)
    if idx != -1:
        return chunk[idx + 2 :]
    cidx = _find_top_level_colon(chunk)
    if cidx != -1:
        return chunk[cidx + 1 :]
    return chunk


def _strip_dead_bindings_core(body: str) -> str:
    """Core dead-binding stripper on tactic/statement chunks without term-arg recursion."""
    chunks = _split_body_chunks(body)
    classified: List[Tuple[Optional[Tuple[str, ...]], str]] = []
    for ch in chunks:
        if _CLEAR_LINE_RE.match(ch):
            classified.append((("__CLEAR__",), ch))
            continue
        if _WILDCARD_BINDING_START_RE.match(ch):
            continue
        dm = _DESTRUCT_BINDING_START_RE.match(ch)
        if dm:
            pat_vars = tuple(
                tok
                for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", dm.group("pat"))
                if tok != "_"
            )
            if not pat_vars:
                continue
            classified.append((pat_vars, ch))
            continue
        if _ANON_HAVE_START_RE.match(ch):
            classified.append((("this",), ch))
            continue
        nm = _NAMED_BINDING_START_RE.match(ch)
        if nm:
            var = nm.group("var")
            if var == "_":
                continue
            classified.append(((var,), ch))
            continue
        classified.append((None, ch))

    changed = True
    while changed:
        changed = False
        next_list: List[Tuple[Optional[Tuple[str, ...]], str]] = []
        total = len(classified)
        for idx, (vars_t, ch) in enumerate(classified):
            if vars_t is None or vars_t == ("__CLEAR__",):
                next_list.append((vars_t, ch))
                continue
            used = False
            for var in vars_t:
                pat = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(var)}(?![A-Za-z0-9_'])")
                for j in range(idx + 1, total):
                    j_vars, j_ch = classified[j]
                    if j_vars == ("__CLEAR__",):
                        continue
                    if j_vars is not None and var in j_vars:
                        if pat.search(_binding_rhs_text(j_ch)):
                            used = True
                        break
                    if pat.search(j_ch):
                        used = True
                        break
                if used:
                    break
            if used:
                next_list.append((vars_t, ch))
            else:
                changed = True
        classified = next_list

    return chr(10).join(ch for vars_t, ch in classified if vars_t != ("__CLEAR__",))


def _strip_dead_bindings(body: str) -> str:
    """Remove wildcard, destructuring-wildcard, `clear`-only, shadowed, and chained dead bindings."""
    return _strip_discarded_term_args(_strip_dead_bindings_core(body))


def _skip_lean_atom(text: str, pos: int) -> int:
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if pos >= n:
        return n
    open_ch = text[pos]
    close_map = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    if open_ch in close_map:
        close_ch = close_map[open_ch]
        depth = 1
        pos += 1
        while pos < n and depth > 0:
            if text[pos] == open_ch:
                depth += 1
            elif text[pos] == close_ch:
                depth -= 1
            pos += 1
        return pos
    while pos < n and (text[pos].isalnum() or text[pos] in "_.\'"):
        pos += 1
    return pos


def _split_top_level_pair(inner: str) -> Optional[Tuple[str, str]]:
    """Split a 2-element pair literal `a, b` at its single top-level comma."""
    depth = 0
    comma_positions: List[int] = []
    for idx, ch in enumerate(inner):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ",":
            comma_positions.append(idx)
    if len(comma_positions) == 1:
        c = comma_positions[0]
        return inner[:c].strip(), inner[c + 1 :].strip()
    s = inner.strip()
    cm = _PAIR_CTOR_RE.match(s)
    if cm:
        p1_start = cm.end()
        p1_end = _skip_lean_atom(s, p1_start)
        p2_end = _skip_lean_atom(s, p1_end)
        arg1 = s[p1_start:p1_end].strip()
        arg2 = s[p1_end:p2_end].strip()
        if arg1 and arg2 and not s[p2_end:].strip():
            return arg1, arg2
    return None


def _strip_discarded_term_args(body: str) -> str:
    """Strip discarded term arguments: unused-param lambdas, Function.const, pair projections, and wildcard match (B3/R7c-R8d)."""
    out = body
    for _ in range(32):
        prev = out

        # 1. Unused-parameter lambda (1+ params): (fun _ _ => e) a b  or  (fun a b => e) a b
        pos = 0
        while True:
            m = _LAMBDA_FUN_OPEN_RE.search(out, pos)
            if not m:
                break
            close_pos = _skip_lean_atom(out, m.start())
            if close_pos <= m.end():
                pos = m.end()
                continue
            lam_body = out[m.end() : close_pos - 1]
            raw_params = m.group("params").strip()
            param_names: List[str] = []
            for tok in re.findall(r"\([^)]*\)|[A-Za-z_][A-Za-z0-9_']*", raw_params):
                if tok.startswith("("):
                    inner_p = tok[1:-1].strip()
                    c_idx = _find_top_level_colon(inner_p)
                    lhs_p = inner_p[:c_idx] if c_idx != -1 else inner_p
                    names_in_grp = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs_p)
                    param_names.extend(names_in_grp or ["_"])
                else:
                    param_names.append(tok)
            if not param_names:
                pos = m.end()
                continue
            any_unused = False
            kept_args: List[str] = []
            cur_arg = close_pos
            for pname in param_names:
                next_arg = _skip_lean_atom(out, cur_arg)
                arg_txt = out[cur_arg:next_arg].strip()
                is_unused = (pname == "_") or not bool(
                    re.search(rf"(?<![A-Za-z0-9_']){re.escape(pname)}(?![A-Za-z0-9_'])", lam_body)
                )
                if is_unused:
                    any_unused = True
                elif arg_txt:
                    kept_args.append(arg_txt)
                cur_arg = next_arg
            if any_unused:
                replacement = " " + lam_body + (" " + " ".join(kept_args) if kept_args else "") + " "
                out = out[: m.start()] + replacement + out[cur_arg:]
                pos = m.start()
            else:
                pos = m.end()

        # 2. Function.const _ a b -> a
        while True:
            m = _FUNC_CONST_RE.search(out)
            if not m:
                break
            p1 = _skip_lean_atom(out, m.end())
            p2 = _skip_lean_atom(out, p1)
            p3 = _skip_lean_atom(out, p2)
            out = out[: m.start()] + " " + out[p1:p2] + " " + out[p3:]

        # 3. Prefix pair projection: And.left/Prod.fst ⟨a, b⟩ -> a ; And.right/Prod.snd ⟨a, b⟩ -> b
        pos = 0
        while True:
            m = _PREFIX_PAIR_PROJ_RE.search(out, pos)
            if not m:
                break
            side = m.group("and_side") or m.group("prod_side")
            arg_start = m.end()
            while arg_start < len(out) and out[arg_start].isspace():
                arg_start += 1
            if arg_start < len(out) and out[arg_start] in "(⟨":
                arg_end = _skip_lean_atom(out, arg_start)
                pair_split = _split_top_level_pair(out[arg_start + 1 : arg_end - 1])
                if pair_split is not None:
                    kept = pair_split[0] if side in ("left", "fst") else pair_split[1]
                    out = out[: m.start()] + " " + kept + " " + out[arg_end:]
                    pos = m.start()
                    continue
            pos = m.end()

        # 4. Postfix pair projection: (a, b).1 / ⟨a, b⟩.fst -> a ; .2 / .snd -> b
        i = 0
        while i < len(out):
            if out[i] in "(⟨":
                end_i = _skip_lean_atom(out, i)
                pm = _POSTFIX_PAIR_PROJ_RE.match(out, end_i)
                if pm:
                    pair_split = _split_top_level_pair(out[i + 1 : end_i - 1])
                    if pair_split is not None:
                        proj = pm.group("proj")
                        kept = pair_split[0] if proj in ("1", "fst", "left") else pair_split[1]
                        out = out[:i] + " " + kept + " " + out[pm.end() :]
                        continue
            i += 1

        # 5. Single-arm wildcard or unused-binder match: match scrut with | _ => rhs -> rhs
        pos = 0
        while True:
            m = _SINGLE_MATCH_OPEN_RE.search(out, pos)
            if not m:
                break
            pat = m.group("pat")
            tail = out[m.end() :]
            if re.search(r"(?m)^\s*\||\s\|\s", tail):
                pos = m.end()
                continue
            unused = (pat == "_") or not bool(
                re.search(rf"(?<![A-Za-z0-9_']){re.escape(pat)}(?![A-Za-z0-9_'])", tail)
            )
            if unused:
                out = out[: m.start()] + " " + tail
                pos = m.start()
            else:
                pos = m.end()

        # 6. Parenthesized inline blocks: (let _ := p; e), (have h := p; e), (by have _ := p; ...)
        i = 0
        while i < len(out):
            if out[i] == "(":
                end_i = _skip_lean_atom(out, i)
                if end_i > i + 2 and out[end_i - 1] == ")":
                    inner_blk = out[i + 1 : end_i - 1].strip()
                    if _INLINE_BLOCK_START_RE.match(inner_blk) and (";" in inner_blk or chr(10) in inner_blk):
                        if re.match(r"\Aby\b", inner_blk):
                            inner_blk = re.sub(r"\Aby\s+", "", inner_blk, count=1)
                        norm_blk = chr(10).join(ln.lstrip() for ln in inner_blk.splitlines())
                        reduced_blk = _strip_dead_bindings_core(norm_blk)
                        if reduced_blk.strip() != norm_blk.strip():
                            out = out[:i] + " ( " + reduced_blk + " ) " + out[end_i:]
                            continue
            i += 1

        if out == prev:
            break
    return out


def _extract_unsound_instances_and_opaques(
    scan_code: str, raw_code: str, decl_starts: List[int]
) -> Set[str]:
    """Collect unsound instance/class heads and unsound/axiomatic opaque decls (B6/R7a-b-f)."""
    unsound: Set[str] = set()
    for m in _INSTANCE_HEADER_RE.finditer(scan_code):
        start = m.start()
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(scan_code)
        slice_text = scan_code[start:end]
        raw_start = raw_code.rfind(chr(10), 0, start) + 1
        raw_slice = raw_code[raw_start:end]
        if not (_UNSOUND_PROOF_RE.search(slice_text) or _UNSAFE_ATTR_OR_MOD_RE.search(raw_slice)):
            continue
        inst_name = m.group("name")
        if inst_name and inst_name not in ("where",):
            unsound.add(inst_name)
            unsound.add(inst_name.rsplit(".", 1)[-1])
        assign_idx = _find_top_level_assign(slice_text)
        where_m = re.search(r"\bwhere\b", slice_text)
        sig_end = len(slice_text)
        if assign_idx != -1:
            sig_end = min(sig_end, assign_idx)
        if where_m:
            sig_end = min(sig_end, where_m.start())
        sig_part = slice_text[:sig_end]
        depth = 0
        colon_idx = -1
        for idx, ch in enumerate(sig_part):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":":
                colon_idx = idx
        if colon_idx != -1:
            cls_m = re.search(r"[A-Za-z_][A-Za-z0-9_.']*", sig_part[colon_idx + 1 :])
            if cls_m:
                cls_name = cls_m.group(0)
                unsound.add(cls_name)
                unsound.add(cls_name.rsplit(".", 1)[-1])
    for m in _OPAQUE_HEADER_RE.finditer(scan_code):
        start = m.start()
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(scan_code)
        slice_text = scan_code[start:end]
        raw_start = raw_code.rfind(chr(10), 0, start) + 1
        raw_slice = raw_code[raw_start:end]
        has_assign = _find_top_level_assign(slice_text) != -1
        if (
            not has_assign
            or _UNSOUND_PROOF_RE.search(slice_text)
            or _UNSAFE_ATTR_OR_MOD_RE.search(raw_slice)
        ):
            op_name = m.group("name")
            unsound.add(op_name)
            unsound.add(op_name.rsplit(".", 1)[-1])
    return unsound


def _extract_theorems(
    scan_code: str, raw_code: str, decl_starts: List[int]
) -> List[Dict[str, Any]]:
    """Extract theorem/lemma/example slices with headers, bodies, and line numbers (B4)."""
    theorems: List[Dict[str, Any]] = []
    anon_idx = 0
    for m in _THM_HEADER_RE.finditer(scan_code):
        start = m.start()
        kind = m.group("kind")
        raw_name = m.group("name")
        if kind == "example" or not raw_name:
            anon_idx += 1
            name = f"__example_{anon_idx}"
        else:
            name = raw_name
        short_name = name.rsplit(".", 1)[-1]
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(scan_code)
        slice_text = scan_code[start:end]
        raw_slice = raw_code[start:end]
        assign_idx = _find_top_level_assign(slice_text)
        if assign_idx != -1:
            sig = slice_text[:assign_idx]
            body = slice_text[assign_idx + 2 :]
        else:
            pipe_m = re.search(r"(?m)^\s*\|", slice_text)
            if pipe_m:
                sig = slice_text[: pipe_m.start()]
                body = slice_text[pipe_m.start() :]
            else:
                sig = slice_text
                body = ""
        line_no = scan_code.count(chr(10), 0, start) + 1
        theorems.append(
            {
                "name": name,
                "short_name": short_name,
                "kind": kind,
                "sig": sig,
                "body": body,
                "live_body": _strip_dead_bindings(body),
                "line": line_no,
                "slice": slice_text,
                "raw_slice": raw_slice,
                "has_unsound_direct": bool(
                    _UNSOUND_PROOF_RE.search(body) or _UNSAFE_ATTR_OR_MOD_RE.search(raw_slice)
                ),
                "is_trivial_sink": _is_trivial_sink_sig(sig),
            }
        )
    return theorems


def audit_spec_bridge(
    lean_source: str,
    *,
    theorem_axioms: Optional[Mapping[str, Sequence[str]]] = None,
) -> Dict[str, Any]:
    """Audit Lean 4 source for orphan computational proxies (PG-SPECBRIDGE-01, v2.1.0)."""
    src = lean_source or ""
    code_only = lex_lean_source(src)["code_only"]
    ax_map: Dict[str, Set[str]] = {
        k: {str(a).strip() for a in v if str(a).strip()}
        for k, v in (theorem_axioms or {}).items()
    }

    scan_code = _blank_balanced_attrs(code_only)
    decl_starts = [m.start() for m in _DECL_BOUNDARY_RE.finditer(scan_code)]
    parsed_defs = _parse_local_defs(scan_code, code_only, decl_starts)
    local_bool_defs, bool_type_aliases = _extract_local_bool_defs(parsed_defs)
    bool_def_set = set(local_bool_defs)
    bool_patterns = {
        d: re.compile(rf"(?<![A-Za-z0-9_']){re.escape(d)}(?![A-Za-z0-9_'])")
        for d in local_bool_defs
    }

    theorems = _extract_theorems(scan_code, code_only, decl_starts)

    # Audit proof-carrying `def`/`abbrev` declarations referencing a local Bool helper (R5).
    for d in parsed_defs:
        if d["name"] in bool_def_set or d["name"] in bool_type_aliases:
            continue
        if not any(pat.search(d["sig"]) for pat in bool_patterns.values()):
            continue
        t_axioms = ax_map.get(d["name"], set()) | ax_map.get(d["short_name"], set())
        if _DECIDE_OR_RFL_RE.search(d["body"]) or ((_TRIVIAL_TACTIC_RE.search(d["body"]) or _SIMP_REDUCE_TACTIC_RE.search(d["body"])) and _BOOL_EQ_SIG_RE.search(d["sig"])) or bool(t_axioms & _REDUCE_BOOL_AXIOMS):
            theorems.append(
                {
                    "name": d["name"],
                    "short_name": d["short_name"],
                    "kind": "def_proxy",
                    "sig": d["sig"],
                    "body": d["body"],
                    "live_body": _strip_dead_bindings(d["body"]),
                    "line": d["line"],
                    "slice": d["slice"],
                    "raw_slice": d["raw_slice"],
                    "has_unsound_direct": bool(
                        _UNSOUND_PROOF_RE.search(d["body"])
                        or _UNSAFE_ATTR_OR_MOD_RE.search(d["raw_slice"])
                    ),
                    "is_trivial_sink": True,
                }
            )

    live_adj: Dict[str, List[str]] = {t["name"]: [] for t in theorems}
    for t1 in theorems:
        n1 = t1["name"]
        sn1 = t1["short_name"]
        if t1["kind"] == "example":
            continue
        pat1 = re.compile(
            rf"(?<![A-Za-z0-9_'])(?:{re.escape(n1)}|{re.escape(sn1)})(?![A-Za-z0-9_'])"
        )
        for t2 in theorems:
            n2 = t2["name"]
            if n2 == n1:
                continue
            if pat1.search(t2["live_body"]):
                live_adj[n1].append(n2)

    # Unified transitive unsoundness closure across axioms, defs/abbrevs, and theorems (B6/R6).
    unsound_names: Set[str] = set(_extract_local_axioms(scan_code)) | _extract_unsound_instances_and_opaques(scan_code, code_only, decl_starts)
    all_decls: List[Tuple[str, str, str]] = []
    for d in parsed_defs:
        all_decls.append((d["name"], d["short_name"], d["body"]))
        if _UNSOUND_PROOF_RE.search(d["body"]) or _UNSAFE_ATTR_OR_MOD_RE.search(d["raw_slice"]):
            unsound_names.add(d["name"])
            unsound_names.add(d["short_name"])
    for t in theorems:
        name = t["name"]
        all_decls.append((name, t["short_name"], t["body"]))
        t_axioms = ax_map.get(name, set()) | ax_map.get(t["short_name"], set())
        if t["has_unsound_direct"] or bool(t_axioms & _UNSOUND_AXIOMS):
            unsound_names.add(name)
            unsound_names.add(t["short_name"])

    changed = True
    while changed:
        changed = False
        if not unsound_names:
            break
        unsound_pat = re.compile(
            r"(?<![A-Za-z0-9_'])(?:"
            + "|".join(re.escape(x) for x in sorted(unsound_names, key=len, reverse=True))
            + r")(?![A-Za-z0-9_'])"
        )
        for d_name, d_short, d_body in all_decls:
            if d_name in unsound_names:
                continue
            if unsound_pat.search(d_body):
                unsound_names.add(d_name)
                unsound_names.add(d_short)
                changed = True

    unsound_theorems: Set[str] = {t["name"] for t in theorems if t["name"] in unsound_names}

    # Identify valid declarative sinks: named theorem/lemma, sound, non-trivial, free of Bool helpers.
    declarative_sinks: Set[str] = set()
    trivial_sinks_excluded: List[str] = []
    sig_bool_refs: Dict[str, Tuple[str, ...]] = {}
    for t in theorems:
        name = t["name"]
        matched = tuple(sorted(d for d, pat in bool_patterns.items() if pat.search(t["sig"])))
        sig_bool_refs[name] = matched
        if matched:
            continue
        if t["kind"] in ("example", "def_proxy"):
            continue
        if t["is_trivial_sink"]:
            trivial_sinks_excluded.append(name)
            continue
        if name in unsound_theorems:
            continue
        declarative_sinks.add(name)

    proxy_theorems: List[str] = []
    orphan_proxies: List[str] = []
    findings: List[Dict[str, Any]] = []

    for t in theorems:
        name = t["name"]
        matched_defs = sig_bool_refs[name]
        if not matched_defs:
            continue
        uses_syntax = bool(_DECIDE_OR_RFL_RE.search(t["body"])) or bool(_TRIVIAL_TACTIC_RE.search(t["body"]) and _BOOL_EQ_SIG_RE.search(t["sig"])) or (bool(_SIMP_REDUCE_TACTIC_RE.search(t["body"])) and (bool(_BOOL_EQ_SIG_RE.search(t["sig"])) or any(bool_patterns[d].search(t["body"]) for d in matched_defs)))
        t_axioms = ax_map.get(name, set()) | ax_map.get(t["short_name"], set())
        uses_ax = bool(t_axioms & _REDUCE_BOOL_AXIOMS)
        if not (uses_syntax or uses_ax):
            continue

        proxy_theorems.append(name)

        reaches_sink = False
        if name not in unsound_theorems:
            visited: Set[str] = {name}
            queue: deque[str] = deque(live_adj.get(name, []))
            while queue:
                cur = queue.popleft()
                if cur in visited or cur in unsound_theorems:
                    continue
                visited.add(cur)
                if cur in declarative_sinks:
                    reaches_sink = True
                    break
                for nxt in live_adj.get(cur, []):
                    if nxt not in visited and nxt not in unsound_theorems:
                        queue.append(nxt)

        if not reaches_sink:
            orphan_proxies.append(name)
            span_h = hashlib.sha256(t["slice"].encode("utf-8")).hexdigest()[:16]
            f = SpecBridgeFinding(
                rule_id=SPEC_BRIDGE_RULE_ID,
                code=SPEC_BRIDGE_VIOLATION_CODE,
                status=SPEC_BRIDGE_STATUS_ORPHAN,
                theorem=name,
                local_bool_defs=matched_defs,
                uses_decide_syntax=uses_syntax,
                uses_of_reduce_bool_axiom=uses_ax,
                line=int(t["line"]),
                span_sha256=span_h,
                message=(
                    f"[{SPEC_BRIDGE_RULE_ID}] Orphan computational proxy '{name}' "
                    f"closes local Bool helper(s) {list(matched_defs)} via decide/rfl/Lean.ofReduceBool "
                    f"without soundly bridging to a non-trivial declarative Prop sink theorem."
                ),
            )
            findings.append(f.to_dict())

    passed = len(orphan_proxies) == 0
    return {
        "gate": "ProofGate.SpecBridgeAudit",
        "version": SPEC_BRIDGE_VERSION,
        "rule_id": SPEC_BRIDGE_RULE_ID,
        "verdict": "ACCEPT" if passed else "REJECT",
        "passed": passed,
        "exit_code": 0 if passed else 2,
        "primary_code": "SPEC_BRIDGE_PASS" if passed else SPEC_BRIDGE_VIOLATION_CODE,
        "violations": [] if passed else [SPEC_BRIDGE_VIOLATION_CODE],
        "local_bool_defs": local_bool_defs,
        "proxy_theorems": proxy_theorems,
        "declarative_sinks": sorted(declarative_sinks),
        "trivial_sinks_excluded": sorted(trivial_sinks_excluded),
        "unsound_theorems": sorted(unsound_theorems),
        "orphan_proxies": orphan_proxies,
        "findings": findings,
    }


__all__ = [
    "SPEC_BRIDGE_RULE_ID",
    "SPEC_BRIDGE_STATUS_ORPHAN",
    "SPEC_BRIDGE_VERSION",
    "SPEC_BRIDGE_VIOLATION_CODE",
    "SpecBridgeFinding",
    "audit_spec_bridge",
]
