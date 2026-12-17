# SPDX-License-Identifier: MIT
"""ProofGate SpecBridgeAudit (PG-SPECBRIDGE-01, v2.0.0 B1-B6 Hardened).

Detects orphan computational proxy theorems (decide / native_decide / rfl / Eq.refl /
Lean.ofReduceBool) that evaluate local Bool helpers without soundly bridging to a
non-trivial declarative Prop sink theorem.

Hardening (2026-12-13, B1..B6):
- B1: Arrow-typed Bool helpers (Nat -> Nat -> Bool, unicode arrows, pattern-match '|').
- B2: Multi-line parameter lists and return types for local Bool definitions.
- B3: Trivial decoy sinks (True, Unit, PUnit, (), x = x) and dead bindings (have _ := ...).
- B4: Anonymous `example` declarations audited as proxies and excluded as sinks.
- B5: Kernel reduction proxies (`rfl`, `Eq.refl`, `decide_eq_true`, `of_decide_eq_true`).
- B6: Transitive unsoundness propagation (`sorry`, `admit`, `axiom`, `sorryAx`).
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
SPEC_BRIDGE_VERSION: str = "2.0.0-b1b6-hardened"

_DECL_BOUNDARY_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|structure|inductive|class|instance|axiom|opaque|namespace|section|end|#print)\b"
)

_DEF_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(?:def|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*)\b"
)

_THM_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*"
    r"(?P<kind>theorem|lemma|example)\b(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*))?"
)

_BOOL_RET_RE = re.compile(r"(?::|\u2192|->)\s*(?:_root_\.)?Bool\s*\Z")
_DECIDE_OR_RFL_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:decide|native_decide|bv_decide|Lean\.ofReduceBool|rfl|Eq\.refl|decide_eq_true|of_decide_eq_true)(?![A-Za-z0-9_'])"
)
_UNSOUND_PROOF_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom|sorryAx)(?![A-Za-z0-9_'])"
)
_TRIVIAL_GOAL_RE = re.compile(
    r"\A(?:True|PUnit|Unit|\(\s*\)|PUnit\.unit|Unit\.unit|(?P<lhs>[A-Za-z0-9_.']+)\s*=\s*(?P=lhs))\Z"
)
_AXIOM_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*"
    r"axiom\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*)\b"
)
_BINDING_START_RE = re.compile(r"^(?P<indent>[ \t]*)(?:have|let)(?:\b|\s*:)")
_WILDCARD_BINDING_START_RE = re.compile(r"^\s*(?:have|let)\s+_\b")
_ANON_HAVE_START_RE = re.compile(r"^\s*have\s*:")
_NAMED_BINDING_START_RE = re.compile(r"^\s*(?:have|let)\s+(?P<var>[A-Za-z_][A-Za-z0-9_']*)\b")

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


def _extract_local_bool_defs(code_only: str, decl_starts: List[int]) -> List[str]:
    """Extract local def/abbrev names returning Bool (handles B1 arrow types & B2 multiline)."""
    found: Set[str] = set()
    for m in _DEF_HEADER_RE.finditer(code_only):
        start = m.start()
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(code_only)
        slice_text = code_only[start:end]
        cut = len(slice_text)
        idx_assign = _find_top_level_assign(slice_text)
        if idx_assign != -1:
            cut = min(cut, idx_assign)
        pipe_m = re.search(r"(?m)^\s*\|", slice_text)
        if pipe_m:
            cut = min(cut, pipe_m.start())
        where_m = re.search(r"(?<![A-Za-z0-9_'])where(?![A-Za-z0-9_'])", slice_text)
        if where_m:
            cut = min(cut, where_m.start())
        header = " ".join(slice_text[:cut].split())
        # Handle parenthesized return types such as `Nat -> (Nat -> Bool)`.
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
            if tail.count("(") == tail.count(")") and "Bool" in tail:
                normalized = normalized[:-1].rstrip()
            else:
                break
        if _BOOL_RET_RE.search(normalized):
            name = m.group("name")
            found.add(name)
            found.add(name.rsplit(".", 1)[-1])
    return sorted(found)


def _find_top_level_colon(sig: str) -> int:
    """Find the ':' separating declaration binders from the return Prop type."""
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


def _is_trivial_sink_sig(sig: str) -> bool:
    """Return True if theorem signature concludes a vacuous/trivial Prop (B3 hardening)."""
    flat = " ".join(sig.split())
    colon_idx = _find_top_level_colon(flat)
    if colon_idx == -1:
        return True
    goal = flat[colon_idx + 1 :].strip()
    if not goal:
        return True
    for _ in range(16):
        goal = _strip_outer_parens(goal)
        if goal.startswith("\u2200") or re.match(r"\Aforall\b", goal):
            comma_idx = goal.find(",")
            if comma_idx != -1:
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
                elif ch == "\u2192":
                    arrow_pos = i
                    arrow_len = 1
            i += 1
        if arrow_pos != -1:
            goal = goal[arrow_pos + arrow_len :].strip()
            continue
        break
    return _is_trivial_goal(goal)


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


def _is_trivial_goal(goal: str, _depth: int = 0) -> bool:
    if _depth > 12:
        return False
    g = _strip_outer_parens(goal)
    if not g:
        return True
    if _TRIVIAL_GOAL_RE.match(g):
        return True
    if g in ("¬ False", "¬False", "Not False"):
        return True
    conj = _split_top_level_op(g, ("/" + chr(92), "∧"))
    if conj is not None:
        return _is_trivial_goal(conj[0], _depth + 1) and _is_trivial_goal(conj[1], _depth + 1)
    disj = _split_top_level_op(g, (chr(92) + "/", "∨"))
    if disj is not None:
        return _is_trivial_goal(disj[0], _depth + 1) or _is_trivial_goal(disj[1], _depth + 1)
    return False


def _extract_local_axioms(code_only: str) -> List[str]:
    """Extract local `axiom` names (full and short) for transitive B6 unsoundness propagation."""
    found: Set[str] = set()
    for m in _AXIOM_HEADER_RE.finditer(code_only):
        name = m.group("name")
        found.add(name)
        found.add(name.rsplit(".", 1)[-1])
    return sorted(found)


def _extract_unsound_local_defs(code_only: str, decl_starts: List[int]) -> List[str]:
    """Extract local `def`/`abbrev` names whose bodies use sorry/admit/axiom/sorryAx (B6)."""
    found: Set[str] = set()
    for m in _DEF_HEADER_RE.finditer(code_only):
        start = m.start()
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(code_only)
        slice_text = code_only[start:end]
        assign_idx = _find_top_level_assign(slice_text)
        body = slice_text[assign_idx + 2 :] if assign_idx != -1 else slice_text
        if _UNSOUND_PROOF_RE.search(body):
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
                chunks.append("\n".join(block))
        else:
            if ";" in line:
                chunks.extend(seg for seg in line.split(";") if seg.strip())
            else:
                chunks.append(line)
            i += 1
    return chunks


def _strip_dead_bindings(body: str) -> str:
    """Remove wildcard, anonymous unused `have :`, multiline and chained dead bindings (B3)."""
    chunks = _split_body_chunks(body)
    classified: List[Tuple[Optional[str], str]] = []
    for ch in chunks:
        if _WILDCARD_BINDING_START_RE.match(ch):
            continue
        if _ANON_HAVE_START_RE.match(ch):
            classified.append(("this", ch))
            continue
        nm = _NAMED_BINDING_START_RE.match(ch)
        if nm:
            var = nm.group("var")
            if var == "_":
                continue
            classified.append((var, ch))
            continue
        classified.append((None, ch))

    changed = True
    while changed:
        changed = False
        next_list: List[Tuple[Optional[str], str]] = []
        for idx, (var, ch) in enumerate(classified):
            if var is None:
                next_list.append((var, ch))
                continue
            other_text = "\n".join(c for j, (_, c) in enumerate(classified) if j != idx)
            pat = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(var)}(?![A-Za-z0-9_'])")
            if pat.search(other_text):
                next_list.append((var, ch))
            else:
                changed = True
        classified = next_list

    return "\n".join(ch for _, ch in classified)


def _extract_theorems(code_only: str, decl_starts: List[int]) -> List[Dict[str, Any]]:
    """Extract theorem/lemma/example slices with headers, bodies, and line numbers (B4)."""
    theorems: List[Dict[str, Any]] = []
    anon_idx = 0
    for m in _THM_HEADER_RE.finditer(code_only):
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
        end = next_starts[0] if next_starts else len(code_only)
        slice_text = code_only[start:end]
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
        line_no = code_only.count("\n", 0, start) + 1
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
                "has_unsound_direct": bool(_UNSOUND_PROOF_RE.search(body)),
                "is_trivial_sink": _is_trivial_sink_sig(sig),
            }
        )
    return theorems


def audit_spec_bridge(
    lean_source: str,
    *,
    theorem_axioms: Optional[Mapping[str, Sequence[str]]] = None,
) -> Dict[str, Any]:
    """Audit Lean 4 source for orphan computational proxies (PG-SPECBRIDGE-01, v2.0.0).

    Algorithm:
      1. Lex source with offset-preserving `lex_lean_source` so comments/strings never trigger.
      2. Collect all local computational `Bool` definitions (single-line, multiline, arrow-typed,
         and pattern-matching `def`/`abbrev`).
      3. Extract all `theorem`, `lemma`, and anonymous `example` declarations.
      4. Compute transitive unsoundness closure (`sorry`, `admit`, `axiom`, `sorryAx`).
      5. Build live intra-module dependency graph `T1 -> T2` ignoring dead bindings (`have _ :=`).
      6. Mark named, sound, non-trivial theorems whose signature is free of local Bool helpers
         as valid `declarative_sinks`.
      7. Mark any declaration `T` as a computational proxy if `T`'s signature references a local
         Bool helper AND `T` uses `decide`/`native_decide`/`rfl`/`Eq.refl`/`Lean.ofReduceBool`
         (syntactically or in `theorem_axioms[T]`).
      8. Reject (exit_code=2, YETIM_HESAP_VEKILI) any proxy that is unsound or cannot transitively
         reach a valid sound non-trivial declarative sink via sound intermediate nodes.
    """
    src = lean_source or ""
    code_only = lex_lean_source(src)["code_only"]
    ax_map: Dict[str, Set[str]] = {
        k: {str(a).strip() for a in v if str(a).strip()}
        for k, v in (theorem_axioms or {}).items()
    }

    scan_code = _blank_balanced_attrs(code_only)
    decl_starts = [m.start() for m in _DECL_BOUNDARY_RE.finditer(scan_code)]
    local_bool_defs = _extract_local_bool_defs(scan_code, decl_starts)
    bool_patterns = {
        d: re.compile(rf"(?<![A-Za-z0-9_']){re.escape(d)}(?![A-Za-z0-9_'])")
        for d in local_bool_defs
    }

    theorems = _extract_theorems(scan_code, decl_starts)

    raw_deps: Dict[str, Set[str]] = {t["name"]: set() for t in theorems}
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
            if pat1.search(t2["body"]):
                raw_deps[n2].add(n1)
            if pat1.search(t2["live_body"]):
                live_adj[n1].append(n2)

    # Transitive unsoundness closure (B6), including references to local `axiom` declarations.
    local_axiom_patterns = [
        re.compile(rf"(?<![A-Za-z0-9_']){re.escape(ax)}(?![A-Za-z0-9_'])")
        for ax in sorted(set(_extract_local_axioms(scan_code)) | set(_extract_unsound_local_defs(scan_code, decl_starts)))
    ]
    unsound_theorems: Set[str] = set()
    for t in theorems:
        name = t["name"]
        t_axioms = ax_map.get(name, set()) | ax_map.get(t["short_name"], set())
        uses_local_axiom = any(pat.search(t["body"]) for pat in local_axiom_patterns)
        if t["has_unsound_direct"] or uses_local_axiom or bool(t_axioms & _UNSOUND_AXIOMS):
            unsound_theorems.add(name)

    changed = True
    while changed:
        changed = False
        for t in theorems:
            name = t["name"]
            if name in unsound_theorems:
                continue
            if raw_deps[name] & unsound_theorems:
                unsound_theorems.add(name)
                changed = True

    # Identify valid declarative sinks: named, sound, non-trivial, free of local Bool helpers.
    declarative_sinks: Set[str] = set()
    trivial_sinks_excluded: List[str] = []
    sig_bool_refs: Dict[str, Tuple[str, ...]] = {}
    for t in theorems:
        name = t["name"]
        matched = tuple(sorted(d for d, pat in bool_patterns.items() if pat.search(t["sig"])))
        sig_bool_refs[name] = matched
        if matched:
            continue
        if t["kind"] == "example":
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
        uses_syntax = bool(_DECIDE_OR_RFL_RE.search(t["body"]))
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
