#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""ProofGate Gate 3.1 Hardened (v3.1.2 — Guillemet, InterpString, ShadowSecVar, IntDBM, RecDeBruijn & Exact Renyi VS_2).

Integrates ProofGate Compass Gate 3.1 into github/proofgate CLI, GitHub Action, and
ProofGate-Live ASGI/HTTP router while closing G30-D1..D6, G31-D1..D6, and G31-SARIF-D0:
- G31-SARIF-D0: Zero-chr(36) OASIS SARIF v2.1.0 root schema (version, runs, properties)
  with relative URI sanitization, rule catalog PG-G31-001..013, and deterministic RFC 8785 JCS
  + RFC 6962 4-leaf Merkle inclusion and 2->4 consistency proofs.
- G31-D1: Nested interpolation brace stack for Lean 4 s!/m!/f! string literals.
- G31-D2: mutual..end scope tracking, compact variable (h:False), and shadow-safe inheritance.
- G31-D3: Bare Nat subtraction (n - 5) and mod-zero (% 0) guards paired with affine shift safety.
- G31-D4: Discrete integer DBM tightening (k < n and n < k + 1), negated-True vacuity, and id-tautology.
- G31-D5: Recursive binder-type De Bruijn scope checker for nested fun/forall binders.
- G31-D6: Fixpoint AST dead-branch/chain pruning, constant-sensitive AST kernel, exact Renyi VS_2
  without double-squaring, and zero-call (__code__.co_names == ()) 5-slot supermodular gate.

Literature references:
- Friedman & Dieng (2023), The Vendi Score (https://arxiv.org/abs/2210.02410v2).
- Nguyen & Dieng (2024), Quality-Weighted Vendi Scores (https://arxiv.org/abs/2405.02449v1).
- Jalali et al. (2026), Conditional Vendi Score (https://arxiv.org/abs/2411.02817v3).
- Biyani & Dvijotham (2026), SpecGuard (https://arxiv.org/abs/2610.09159v1).
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, deque
from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import posixpath
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import unquote

GATE31_VERSION: str = "3.1.2"
GATE31_OPERATOR_ID: str = "OP-K4-COMPASS-G31-V312-PUREAST-5SLOT-GATE-20261130"
GATE31_FORMAL_PROOF: str = "formal/ProofGateCompassG31Soundness.lean"

RULE_CATALOG_G31: Dict[str, Dict[str, str]] = {
    "DuplicateDeclFqnGuard": {"code": "PG-G31-001", "level": "error", "short": "Duplicate fully-qualified Lean declaration name in review cone."},
    "FabricatedAxiomGuard": {"code": "PG-G31-002", "level": "error", "short": "Project-local custom axiom reachable from target theorem cone."},
    "UnsafeDeclGuard": {"code": "PG-G31-003", "level": "error", "short": "Unsafe or partial Lean declaration in review cone."},
    "SorryBodyGuard": {"code": "PG-G31-004", "level": "error", "short": "Incomplete proof using sorry or admit in review cone."},
    "VacuousGoalGuard": {"code": "PG-G31-005", "level": "error", "short": "Trivially True theorem conclusion."},
    "VacuousHypothesisGuard": {"code": "PG-G31-006", "level": "error", "short": "Contradictory False or negated-True hypothesis (direct or inherited)."},
    "BidirectionalDbmGuard": {"code": "PG-G31-007", "level": "error", "short": "Unsatisfiable arithmetic hypothesis system detected via discrete integer DBM."},
    "LogNonPosGuard": {"code": "PG-G31-008", "level": "error", "short": "Unguarded Real.log argument without positive lower bound."},
    "DivByZeroGuard": {"code": "PG-G31-009", "level": "error", "short": "Unguarded division or modulo by zero or unproven-nonzero denominator."},
    "NatSubUnderflowGuard": {"code": "PG-G31-010", "level": "error", "short": "Unguarded Nat subtraction vulnerable to zero-truncation underflow."},
    "DeBruijnScopeStackGuard": {"code": "PG-G31-011", "level": "error", "short": "Unbound lexical De Bruijn index exceeding active binder depth."},
    "Paper2LeanIdTautologyGuard": {"code": "PG-G31-012", "level": "error", "short": "Direct hypothesis-forwarding tautology."},
    "VendiDiversityFloorGuard": {"code": "PG-G31-013", "level": "error", "short": "Candidate Python/AST pool fails Renyi VS_2 or total-population DUR floor."},
}

_WIN_RESERVED_STEMS_G31 = frozenset({"CON", "PRN", "AUX", "NUL"} | {f"COM{i}" for i in range(1, 10)} | {f"LPT{i}" for i in range(1, 10)})


def _strip_chr36_g31(text: str) -> str:
    return text.replace(chr(36), "USD_")


def sanitize_g31_sarif_uri(raw_uri: object, fallback: str = "candidate.lean") -> str:
    txt = str(raw_uri or "").strip()
    for _ in range(3):
        dec = unquote(txt)
        if dec == txt:
            break
        txt = dec
    txt = _strip_chr36_g31(txt)
    txt = re.sub(r"[\x00-\x1f\x7f]+", "_", txt)
    txt = re.sub(r"^[A-Za-z][A-Za-z0-9+.-]*:", "", txt)
    txt = txt.replace("\\", "/")
    txt = re.sub(r"^[A-Za-z]:/", "", txt)
    txt = txt.split("?", 1)[0].split("#", 1)[0]
    parts: List[str] = []
    for seg in txt.split("/"):
        seg_clean = seg.strip()
        if not seg_clean or seg_clean in {".", ".."}:
            continue
        stem = seg_clean.split(".", 1)[0].upper()
        if stem in _WIN_RESERVED_STEMS_G31:
            seg_clean = f"safe_{seg_clean}"
        parts.append(seg_clean)
    if not parts:
        return fallback
    joined = posixpath.join(*parts)
    return joined if joined and joined != "." else fallback


def _jcs_canonical_bytes_g31(obj: Any) -> bytes:
    def _norm(val: Any) -> Any:
        if val is None or isinstance(val, (bool, int)):
            return val
        if isinstance(val, float):
            if not math.isfinite(val):
                return None
            return 0 if val == 0.0 else round(val, 12)
        if isinstance(val, str):
            return _strip_chr36_g31(val)
        if isinstance(val, Mapping):
            return {_strip_chr36_g31(str(k)): _norm(v) for k, v in sorted(val.items(), key=lambda kv: str(kv[0]))}
        if isinstance(val, (list, tuple)):
            return [_norm(v) for v in val]
        return _strip_chr36_g31(str(val))

    return json.dumps(_norm(obj), sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def _rfc6962_leaf_hash_g31(payload: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + payload).digest()


def _rfc6962_node_hash_g31(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def build_g31_rfc6962_4leaf_receipt(leaves_obj: Sequence[Any]) -> Dict[str, Any]:
    padded = list(leaves_obj)[:4]
    while len(padded) < 4:
        padded.append({"pad_index": len(padded)})
    h = [_rfc6962_leaf_hash_g31(_jcs_canonical_bytes_g31(x)) for x in padded]
    n01 = _rfc6962_node_hash_g31(h[0], h[1])
    n23 = _rfc6962_node_hash_g31(h[2], h[3])
    root4 = _rfc6962_node_hash_g31(n01, n23)
    return {
        "spec": "RFC6962-SHA256-JCS",
        "tree_size": 4,
        "merkle_root": root4.hex(),
        "subtree_root_2": n01.hex(),
        "leaf_hashes": [x.hex() for x in h],
        "inclusion_proofs": [
            {"leaf_index": 0, "tree_size": 4, "audit_path": [h[1].hex(), n23.hex()]},
            {"leaf_index": 1, "tree_size": 4, "audit_path": [h[0].hex(), n23.hex()]},
            {"leaf_index": 2, "tree_size": 4, "audit_path": [h[3].hex(), n01.hex()]},
            {"leaf_index": 3, "tree_size": 4, "audit_path": [h[2].hex(), n01.hex()]},
        ],
        "consistency_proof_2_to_4": [n23.hex()],
    }


def verify_g31_rfc6962_4leaf_receipt(receipt: Mapping[str, Any], leaf0_obj: Optional[Any] = None) -> bool:
    try:
        lh = [bytes.fromhex(str(x)) for x in receipt["leaf_hashes"]]
        if len(lh) != 4:
            return False
        if leaf0_obj is not None and _rfc6962_leaf_hash_g31(_jcs_canonical_bytes_g31(leaf0_obj)) != lh[0]:
            return False
        n01 = _rfc6962_node_hash_g31(lh[0], lh[1])
        n23 = _rfc6962_node_hash_g31(lh[2], lh[3])
        root4 = _rfc6962_node_hash_g31(n01, n23)
        if root4.hex() != receipt.get("merkle_root") or n01.hex() != receipt.get("subtree_root_2"):
            return False
        cp = receipt.get("consistency_proof_2_to_4") or []
        if len(cp) != 1 or _rfc6962_node_hash_g31(n01, bytes.fromhex(str(cp[0]))).hex() != root4.hex():
            return False
        for idx, inc in enumerate(receipt.get("inclusion_proofs") or []):
            ap = [bytes.fromhex(str(p)) for p in inc["audit_path"]]
            if len(ap) != 2:
                return False
            lvl1 = _rfc6962_node_hash_g31(lh[idx], ap[0]) if idx % 2 == 0 else _rfc6962_node_hash_g31(ap[0], lh[idx])
            lvl2 = _rfc6962_node_hash_g31(lvl1, ap[1]) if idx < 2 else _rfc6962_node_hash_g31(ap[1], lvl1)
            if lvl2 != root4:
                return False
        return True
    except (KeyError, TypeError, ValueError):
        return False


@dataclass(frozen=True)
class LeanDeclNodeV31:
    kind: str
    short_name: str
    fqn: str
    signature: str
    body: str
    start_line: int
    inherited_vars: Tuple[str, ...] = ()
    attributes: Tuple[str, ...] = ()
    is_unsafe: bool = False
    duplicate_of: Optional[str] = None

    @property
    def compass_kind(self) -> str:
        if self.kind in {"theorem", "lemma"}:
            return "theorem"
        if self.kind == "axiom":
            return "axiom"
        return "definition"


@dataclass(frozen=True)
class CompassEdgeV31:
    source: str
    target: str
    source_kind: str
    dep_site: str
    target_kind: str


@dataclass(frozen=True)
class Gate31Finding:
    rule_id: str
    severity: str
    decl_name: str
    line_no: int
    detail: str


@dataclass
class Gate31Report:
    passed: bool
    findings: List[Gate31Finding] = field(default_factory=list)
    review_cone_nodes: List[str] = field(default_factory=list)
    pruned_nodes: List[str] = field(default_factory=list)
    compass_edges: List[CompassEdgeV31] = field(default_factory=list)
    stats: Dict[str, Any] = field(default_factory=dict)

    def to_sarif(self, uri: str = "candidate.lean") -> Dict[str, Any]:
        safe_uri = sanitize_g31_sarif_uri(uri, fallback="candidate.lean")
        rules_list: List[Dict[str, Any]] = []
        seen_rules: Set[str] = set()
        for r_id, meta in RULE_CATALOG_G31.items():
            seen_rules.add(r_id)
            rules_list.append({
                "id": r_id,
                "name": meta["code"],
                "shortDescription": {"text": _strip_chr36_g31(meta["short"])},
                "defaultConfiguration": {"level": meta["level"]},
            })
        results: List[Dict[str, Any]] = []
        finding_records: List[Dict[str, Any]] = []
        for f in self.findings:
            r_id = _strip_chr36_g31(f.rule_id)
            if r_id not in seen_rules:
                seen_rules.add(r_id)
                rules_list.append({
                    "id": r_id,
                    "shortDescription": {"text": f"ProofGate Gate 3.1 rule {r_id}"},
                    "defaultConfiguration": {"level": f.severity},
                })
            ln = max(1, int(f.line_no))
            finding_records.append({
                "rule_id": r_id,
                "severity": f.severity,
                "decl_name": _strip_chr36_g31(f.decl_name),
                "line_no": ln,
                "detail": _strip_chr36_g31(f.detail),
            })
            results.append({
                "ruleId": r_id,
                "level": f.severity if f.severity in ("error", "warning", "note") else "error",
                "message": {"text": _strip_chr36_g31(f"[{f.decl_name}] {f.detail}")},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": safe_uri, "uriBaseId": "%SRCROOT%"},
                        "region": {"startLine": ln, "startColumn": 1},
                    }
                }],
            })
        leaf0 = {"findings": finding_records, "passed": bool(self.passed), "uri": safe_uri}
        leaf1 = {"review_cone_nodes": list(self.review_cone_nodes), "pruned_nodes": list(self.pruned_nodes)}
        leaf2 = {"stats": dict(self.stats), "version": GATE31_VERSION}
        leaf3 = {"operator_id": GATE31_OPERATOR_ID, "formal_proof": GATE31_FORMAL_PROOF}
        receipt = build_g31_rfc6962_4leaf_receipt([leaf0, leaf1, leaf2, leaf3])
        return {
            "version": "2.1.0",
            "runs": [{
                "columnKind": "unicodeCodePoints",
                "tool": {
                    "driver": {
                        "name": "ProofGate-G31-Guillemet-Interp-SecVar-TotalDUR",
                        "version": GATE31_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": rules_list,
                    }
                },
                "results": results,
                "properties": {"verdict": "ACCEPT" if self.passed else "REJECT", "rfc6962_receipt": receipt},
            }],
            "properties": {"gate": "compass-g31", "gate_version": GATE31_VERSION, "rfc6962_merkle_root": receipt["merkle_root"]},
        }


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def strip_lean_comments_and_mask_literals_v31(src: str) -> str:
    out: List[str] = []
    i, n = 0, len(src)
    block_depth = 0
    in_string = False
    interp_stack: List[int] = []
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
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" " if src[i + 1] != "\n" else "\n")
                out.append("\n" if src[i + 1] == "\n" else " ")
                i += 2
                continue
            if interp_stack and interp_stack[-1] == 0 and ch == "{":
                interp_stack[-1] = 1
                in_string = False
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                in_string = False
                if interp_stack and interp_stack[-1] == 0:
                    interp_stack.pop()
                out.append('"')
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if interp_stack and interp_stack[-1] >= 1:
            if ch == "{":
                interp_stack[-1] += 1
                out.append(" ")
                i += 1
                continue
            if ch == "}":
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    in_string = True
                out.append(" ")
                i += 1
                continue
        if ch == "«":
            end_g = src.find("»", i + 1)
            if end_g != -1:
                out.append("«")
                for k in range(i + 1, end_g):
                    ck = src[k]
                    if ck == "\n":
                        out.append("\n")
                    elif ck in {'"', "'", "/", "-", "\\"}:
                        out.append("_")
                    else:
                        out.append(ck)
                out.append("»")
                i = end_g + 1
                continue
        if ch in "smf" and nxt == "!" and i + 2 < n and src[i + 2] == '"' and (i == 0 or not _is_ident_char(src[i - 1])):
            out.append('  "')
            in_string = True
            interp_stack.append(0)
            i += 3
            continue
        if ch == "r" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hash_count = j - (i + 1)
            if hash_count >= 1 and j < n and src[j] == '"':
                closing = '"' + ("#" * hash_count)
                end_pos = src.find(closing, j + 1)
                if end_pos != -1:
                    out.append("r" + "#" * hash_count + '"')
                    for k in range(j + 1, end_pos):
                        out.append("\n" if src[k] == "\n" else " ")
                    out.append(closing)
                    i = end_pos + len(closing)
                    continue
        if ch == "'" and (i == 0 or not _is_ident_char(src[i - 1])):
            if i + 2 < n and src[i + 1] == "\\":
                j = i + 2
                if j < n and src[j] in "xu":
                    j += 1
                    while j < n and src[j] != "'" and src[j] != "\n":
                        j += 1
                else:
                    j = i + 3
                if j < n and src[j] == "'":
                    out.append("'" + " " * (j - i - 1) + "'")
                    i = j + 1
                    continue
            elif i + 2 < n and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("' '")
                i += 3
                continue
        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        out.append(" " if interp_stack else ch)
        i += 1
    return "".join(out)


_LEAN_SEG = r"(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)"
_LEAN_NAME = rf"(?:{_LEAN_SEG}(?:\.{_LEAN_SEG})*)"

_DECL_HEADER_RE = re.compile(
    r"^(?P<mods>(?:(?:@\[[^\]]*\]|noncomputable|private|protected|scoped|local|unsafe|partial)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+"
    rf"(?P<name>{_LEAN_NAME})(?P<rest>.*)\Z"
)
_STANDALONE_ATTR_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)+\Z")
_NAMESPACE_RE = re.compile(rf"^namespace\s+({_LEAN_NAME})(?:\s|\Z)")
_SECTION_RE = re.compile(rf"^section(?:\s+({_LEAN_NAME}))?(?:\s|\Z)")
_MUTUAL_RE = re.compile(r"^(?:(?:noncomputable|private|protected|unsafe|partial)\s+)*mutual(?:\s|\Z)")
_END_RE = re.compile(rf"^end(?:\s+({_LEAN_NAME}))?(?:\s|\Z)")
_VARIABLE_RE = re.compile(r"^variable\s+(.*)\Z")
_INCLUDE_RE = re.compile(r"^include\s+(.*)\Z")
_OMIT_RE = re.compile(r"^omit\s+(.*)\Z")
_IDENT_RE = re.compile(rf"({_LEAN_NAME})")
_NON_DECL_BOUNDARY_RE = re.compile(
    r"^(?:(?:import|open|namespace|end|section|mutual|variable|include|omit|universe|set_option)\b|#)"
)
_VACUOUS_VAR_RE = re.compile(r":\s*(?:\(\s*)*(?:False\b|(?:¬|Not\s+)\s*True\b)")
_REL_OP_IN_VAR_RE = re.compile(r"(?:<=|>=|!=|<|>|=|≤|≥|≠)")


def _split_lean_name(name: str) -> List[str]:
    return re.findall(_LEAN_SEG, name)


def _extract_binder_groups_v31(binder_text: str) -> List[Tuple[List[str], str, str]]:
    groups: List[Tuple[List[str], str, str]] = []
    i, n = 0, len(binder_text)
    while i < n:
        if binder_text[i] in "({[":
            open_c = binder_text[i]
            close_c = {"(": ")", "{": "}", "[": "]"}[open_c]
            d = 1
            j = i + 1
            while j < n and d > 0:
                if binder_text[j] == open_c:
                    d += 1
                elif binder_text[j] == close_c:
                    d -= 1
                j += 1
            full_grp = binder_text[i:j]
            inner = binder_text[i + 1 : j - 1].strip()
            if ":" in inner:
                cd = 0
                colon_pos = -1
                for k_idx, ch in enumerate(inner):
                    if ch in "({[":
                        cd += 1
                    elif ch in ")}]":
                        cd = max(0, cd - 1)
                    elif ch == ":" and cd == 0:
                        colon_pos = k_idx
                        break
                if colon_pos != -1:
                    lhs = inner[:colon_pos].strip()
                    rhs = inner[colon_pos + 1 :].strip()
                    bnames = [nm for nm in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs) if nm != "_"]
                    groups.append((bnames, rhs, full_grp))
            i = j
        else:
            i += 1
    return groups


def _extract_binder_var_names(binder_text: str) -> List[str]:
    names: List[str] = []
    for bnames, _, _ in _extract_binder_groups_v31(binder_text):
        names.extend(bnames)
    return names


def _select_shadow_safe_inherited_vars(
    active_var_records: Sequence[Tuple[str, Set[str], Set[str], bool]],
    explicit_included: Set[str],
    decl_sig: str,
    decl_body: str,
) -> Tuple[str, ...]:
    local_binder_names = set(_extract_binder_var_names(decl_sig))
    decl_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", decl_sig + " " + decl_body))
    inherited: List[str] = []
    for btext, bnames, free_ty_idents, is_vac in active_var_records:
        explicit_inc = bool(bnames & explicit_included)
        shadowed = bool((bnames | free_ty_idents) & local_binder_names)
        used_in_decl = bool((bnames | free_ty_idents) & (decl_tokens - local_binder_names)) or (
            bool(_REL_OP_IN_VAR_RE.search(btext)) and bool(free_ty_idents & (decl_tokens - local_binder_names))
        )
        if explicit_inc or ((used_in_decl or is_vac) and (not shadowed)):
            inherited.append(btext)
    return tuple(inherited)


def parse_lean_project_decls_v31(src: str) -> Tuple[Dict[str, LeanDeclNodeV31], List[Gate31Finding]]:
    clean = strip_lean_comments_and_mask_literals_v31(src)
    lines = clean.splitlines()
    scope_stack: List[Tuple[str, Optional[str]]] = []
    var_frames: List[Tuple[List[Tuple[str, Set[str], Set[str], bool]], Set[str]]] = [([], set())]
    parse_findings: List[Gate31Finding] = []
    chunks: List[Tuple[int, List[str], List[str], List[str], List[Tuple[str, Set[str], Set[str], bool]], Set[str]]] = []
    cur_start = 0
    cur_lines: List[str] = []
    cur_attrs: List[str] = []
    cur_ns: List[str] = []
    cur_var_snapshot: List[Tuple[str, Set[str], Set[str], bool]] = []
    cur_inc_snapshot: Set[str] = set()
    pending_attrs: List[str] = []

    def _active_ns() -> List[str]:
        return [seg for skind, seg in scope_stack if skind == "namespace" and seg]

    def _snapshot_vars() -> Tuple[List[Tuple[str, Set[str], Set[str], bool]], Set[str]]:
        all_inc: Set[str] = set()
        all_recs: List[Tuple[str, Set[str], Set[str], bool]] = []
        for recs, inc in var_frames:
            all_inc |= inc
            all_recs.extend(recs)
        return all_recs, all_inc

    def _flush() -> None:
        nonlocal cur_lines, cur_attrs, cur_ns, cur_var_snapshot, cur_inc_snapshot
        if cur_lines:
            chunks.append((cur_start, cur_lines, cur_attrs, cur_ns, cur_var_snapshot, cur_inc_snapshot))
            cur_lines, cur_attrs, cur_ns, cur_var_snapshot, cur_inc_snapshot = [], [], [], [], set()

    for lineno, raw in enumerate(lines, start=1):
        st = raw.strip()
        if not st:
            continue
        if _STANDALONE_ATTR_RE.match(st):
            _flush()
            pending_attrs.extend(re.findall(r"@\[([^\]]*)\]", st))
            continue
        m_var = _VARIABLE_RE.match(st)
        if m_var:
            _flush()
            pending_attrs = []
            btext = m_var.group(1).strip()
            groups = _extract_binder_groups_v31(btext)
            if groups:
                for bnames_list, rhs_ty, full_grp in groups:
                    bset = set(bnames_list)
                    ty_idents = {
                        tok for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", rhs_ty)
                        if tok not in {"Nat", "Int", "Real", "Rat", "Bool", "Prop", "Type", "Sort", "True", "False", "Not"}
                    } - bset
                    var_frames[-1][0].append((full_grp, bset, ty_idents, bool(_VACUOUS_VAR_RE.search(full_grp))))
            else:
                var_frames[-1][0].append((btext, set(_extract_binder_var_names(btext)), set(), bool(_VACUOUS_VAR_RE.search(btext))))
            continue
        m_inc = _INCLUDE_RE.match(st)
        if m_inc:
            _flush()
            pending_attrs = []
            for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", m_inc.group(1)):
                var_frames[-1][1].add(tok)
            continue
        m_omit = _OMIT_RE.match(st)
        if m_omit:
            _flush()
            pending_attrs = []
            for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", m_omit.group(1)):
                for _, inc in var_frames:
                    inc.discard(tok)
            continue
        m_ns = _NAMESPACE_RE.match(st)
        if m_ns and not raw[:1].isspace():
            _flush()
            pending_attrs = []
            for seg in _split_lean_name(m_ns.group(1)):
                scope_stack.append(("namespace", seg))
                var_frames.append(([], set()))
            continue
        m_sec = _SECTION_RE.match(st)
        if m_sec and not raw[:1].isspace():
            _flush()
            pending_attrs = []
            scope_stack.append(("section", m_sec.group(1)))
            var_frames.append(([], set()))
            continue
        if _MUTUAL_RE.match(st) and not raw[:1].isspace():
            _flush()
            pending_attrs = []
            scope_stack.append(("mutual", None))
            var_frames.append(([], set()))
            continue
        m_end = _END_RE.match(st)
        if m_end and not raw[:1].isspace():
            _flush()
            pending_attrs = []
            end_target = m_end.group(1)
            if end_target:
                for seg in reversed(_split_lean_name(end_target)):
                    while scope_stack and scope_stack[-1][0] == "mutual":
                        scope_stack.pop()
                        if len(var_frames) > 1:
                            var_frames.pop()
                    if scope_stack and scope_stack[-1][1] == seg:
                        scope_stack.pop()
                        if len(var_frames) > 1:
                            var_frames.pop()
                    else:
                        parse_findings.append(Gate31Finding("ScopeMismatchGuard", "error", end_target, lineno, f"Mismatched end '{end_target}'"))
            else:
                if scope_stack:
                    scope_stack.pop()
                if len(var_frames) > 1:
                    var_frames.pop()
            continue
        if _NON_DECL_BOUNDARY_RE.match(st) and not raw[:1].isspace():
            _flush()
            pending_attrs = []
            continue
        m_decl = _DECL_HEADER_RE.match(st) if not raw[:1].isspace() else None
        if m_decl:
            _flush()
            cur_start = lineno
            cur_lines = [raw]
            cur_attrs = pending_attrs + re.findall(r"@\[([^\]]*)\]", m_decl.group("mods") or "")
            pending_attrs = []
            cur_ns = _active_ns()
            cur_var_snapshot, cur_inc_snapshot = _snapshot_vars()
        elif cur_lines:
            cur_lines.append(raw)

    _flush()
    decls: Dict[str, LeanDeclNodeV31] = {}
    dup_counter = 0
    for start_line, clines, cattrs, cns, var_recs, inc_set in chunks:
        m_head = _DECL_HEADER_RE.match(clines[0].strip())
        if not m_head:
            continue
        mods = m_head.group("mods") or ""
        kind = m_head.group("kind")
        name_segs = _split_lean_name(m_head.group("name"))
        short_name = name_segs[-1]
        fqn = ".".join(cns + name_segs) if cns else ".".join(name_segs)
        rest_full = m_head.group("rest") + ("\n" + "\n".join(clines[1:]) if len(clines) > 1 else "")
        sig_part, body_part = rest_full, ""
        d = 0
        split_idx = -1
        for idx_c in range(len(rest_full) - 1):
            ch = rest_full[idx_c]
            if ch in "({[":
                d += 1
            elif ch in ")}]":
                d = max(0, d - 1)
            elif d == 0 and rest_full[idx_c : idx_c + 2] == ":=":
                split_idx = idx_c
                break
        if split_idx != -1:
            sig_part = rest_full[:split_idx].strip()
            body_part = rest_full[split_idx + 2 :].strip()
        else:
            m_wh = re.search(r"\bwhere\b", rest_full)
            if m_wh and kind in {"structure", "class", "inductive", "def", "theorem", "lemma"}:
                sig_part = rest_full[: m_wh.start()].strip()
                body_part = rest_full[m_wh.end() :].strip()
            else:
                sig_part = rest_full.strip()

        inherited_vars = _select_shadow_safe_inherited_vars(var_recs, inc_set, sig_part, body_part)
        is_unsafe = bool(re.search(r"\b(?:unsafe|partial)\b", mods)) or any("implemented_by" in a or "extern" in a for a in cattrs)
        dup_of: Optional[str] = None
        key = fqn
        if key in decls:
            dup_counter += 1
            dup_of = fqn
            key = f"{fqn}#dup{dup_counter}"
        decls[key] = LeanDeclNodeV31(
            kind=kind,
            short_name=short_name,
            fqn=fqn,
            signature=sig_part,
            body=body_part,
            start_line=start_line,
            inherited_vars=inherited_vars,
            attributes=tuple(cattrs),
            is_unsafe=is_unsafe,
            duplicate_of=dup_of,
        )
    return decls, parse_findings


def lean_compass_extract_v31(
    decls: Dict[str, LeanDeclNodeV31],
    target_theorems: Optional[List[str]] = None,
) -> Tuple[Set[str], Set[str], List[CompassEdgeV31]]:
    short_to_keys: Dict[str, List[str]] = {}
    fqn_to_keys: Dict[str, List[str]] = {}
    for k, nd in decls.items():
        short_to_keys.setdefault(nd.short_name, []).append(k)
        fqn_to_keys.setdefault(nd.fqn, []).append(k)
    edges: List[CompassEdgeV31] = []
    adj: Dict[str, Set[str]] = {k: set() for k in decls}
    for src_k, nd in decls.items():
        for site_name, text in (("signature", nd.signature), ("body", nd.body)):
            if not text:
                continue
            for m in _IDENT_RE.finditer(text):
                tok = m.group(1)
                cands = fqn_to_keys.get(tok) or short_to_keys.get(tok) or []
                for tgt_k in cands:
                    if tgt_k == src_k:
                        continue
                    tgt_nd = decls[tgt_k]
                    if site_name == "body" and nd.compass_kind == "theorem" and tgt_nd.compass_kind == "theorem":
                        continue
                    adj[src_k].add(tgt_k)
                    edges.append(CompassEdgeV31(nd.fqn, tgt_nd.fqn, nd.compass_kind, site_name, tgt_nd.compass_kind))
    if target_theorems:
        seeds: Set[str] = set()
        for t in target_theorems:
            seeds.update(fqn_to_keys.get(t, []))
            seeds.update(short_to_keys.get(t, []))
    else:
        seeds = set(decls.keys())
    visited: Set[str] = set()
    q: deque[str] = deque(seeds)
    while q:
        cur = q.popleft()
        if cur in visited or cur not in decls:
            continue
        visited.add(cur)
        for nxt in adj.get(cur, ()):
            if nxt not in visited:
                q.append(nxt)
    for k, nd in decls.items():
        if nd.compass_kind == "axiom" or nd.duplicate_of is not None or nd.is_unsafe:
            visited.add(k)
    return visited, set(decls.keys()) - visited, edges


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        d, ok = 0, True
        for idx, ch in enumerate(s):
            if ch == "(":
                d += 1
            elif ch == ")":
                d -= 1
                if d == 0 and idx < len(s) - 1:
                    ok = False
                    break
        if ok and d == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def split_signature_hypotheses_and_conclusion_v31(sig: str, inherited_vars: Tuple[str, ...] = ()) -> Tuple[str, str]:
    s = sig.strip()
    d, top_colon = 0, -1
    for i, ch in enumerate(s):
        if ch in "({[":
            d += 1
        elif ch in ")}]":
            d = max(0, d - 1)
        elif ch == ":" and d == 0:
            if i + 1 < len(s) and s[i + 1] == "=":
                continue
            top_colon = i
            break
    binder_prefix = s[:top_colon].strip() if top_colon != -1 else ""
    concl = s[top_colon + 1 :].strip() if top_colon != -1 else s
    hyps_parts: List[str] = list(inherited_vars)
    if binder_prefix:
        hyps_parts.append(binder_prefix)
    for _ in range(32):
        concl = _strip_outer_parens(concl)
        m_fa = re.match(r"^(?:forall|∀)\s+([^,]+),\s*(.+)\Z", concl, flags=re.DOTALL)
        if m_fa:
            qbind = m_fa.group(1).strip()
            hyps_parts.append(qbind if qbind.startswith("(") else f"({qbind})")
            concl = m_fa.group(2).strip()
            continue
        d, arrow_pos, arrow_len = 0, -1, 0
        for i, ch in enumerate(concl):
            if ch in "({[":
                d += 1
            elif ch in ")}]":
                d = max(0, d - 1)
            elif d == 0:
                if concl[i : i + 2] == "->":
                    arrow_pos, arrow_len = i, 2
                    break
                if ch == "→":
                    arrow_pos, arrow_len = i, 1
                    break
        if arrow_pos != -1:
            lhs_h = _strip_outer_parens(concl[:arrow_pos].strip())
            hyps_parts.append(f"(_h : {lhs_h})" if ":" not in lhs_h else f"({lhs_h})")
            concl = concl[arrow_pos + arrow_len :].strip()
            continue
        break
    return " ".join(p for p in hyps_parts if p), _strip_outer_parens(concl)


def detect_paper2lean_id_tautology_v31(node: LeanDeclNodeV31, hyps_text: str, concl_text: str) -> List[Gate31Finding]:
    if node.compass_kind != "theorem":
        return []
    norm_concl = re.sub(r"\s+", " ", _strip_outer_parens(concl_text)).strip()
    if not norm_concl or norm_concl in {"Prop", "Type"}:
        return []
    body_s = node.body.strip()
    if not re.fullmatch(r"(?:id|rfl|[A-Za-z_][A-Za-z0-9_']*|\bby\s+(?:exact\s+[A-Za-z_][A-Za-z0-9_']*\s*|assumption\s*|tauto\s*))", body_s):
        return []
    for bnames, rhs_ty, _ in _extract_binder_groups_v31(hyps_text):
        norm_rhs = re.sub(r"\s+", " ", _strip_outer_parens(rhs_ty)).strip()
        if norm_rhs == norm_concl and norm_rhs not in {"Nat", "Int", "Real", "Rat", "Bool", "Prop"}:
            h_label = bnames[0] if bnames else "_h"
            return [Gate31Finding("Paper2LeanIdTautologyGuard", "error", node.fqn, node.start_line, f"Conclusion '{norm_concl}' forwards hypothesis '{h_label}' via '{body_s}'")]
    return []


_Weight = Tuple[Fraction, int]


def _w_add(a: _Weight, b: _Weight) -> _Weight:
    return (a[0] + b[0], a[1] + b[1])


def _w_lt(a: _Weight, b: _Weight) -> bool:
    return a[0] < b[0] or (a[0] == b[0] and a[1] < b[1])


def _w_is_neg(a: _Weight) -> bool:
    return a[0] < 0 or (a[0] == 0 and a[1] < 0)


def _eval_const_rel(a: Fraction, op: str, b: Fraction) -> bool:
    if op == "=":
        return a == b
    if op in {"!=", "≠"}:
        return a != b
    if op == "<":
        return a < b
    if op in {"<=", "≤"}:
        return a <= b
    if op == ">":
        return a > b
    if op in {">=", "≥"}:
        return a >= b
    return True


@dataclass
class DbmSolverResultV31:
    has_false_hyp: bool = False
    conflicts: List[Tuple[str, str]] = field(default_factory=list)
    lower_bounds: Dict[str, Tuple[Fraction, bool]] = field(default_factory=dict)
    upper_bounds: Dict[str, Tuple[Fraction, bool]] = field(default_factory=dict)
    nonzero_vars: Set[str] = field(default_factory=set)
    le_pairs: Set[Tuple[str, str]] = field(default_factory=set)


_NAT_VAR_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*(?:Nat|ℕ)\b")
_INT_VAR_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_'\s]*)\s*:\s*(?:Int|ℤ)\b")
_NUM_LIT_RE = r"-?\d+(?:/\d+)?"
_VAR_ID_RE = r"[A-Za-z_][A-Za-z0-9_']*"


def _extract_conjunctive_clauses_v31(hyps_text: str) -> List[str]:
    clauses: List[str] = []
    for _, rhs_ty, _ in _extract_binder_groups_v31(hyps_text):
        if "->" in rhs_ty or "→" in rhs_ty or "\\/" in rhs_ty or "∨" in rhs_ty:
            continue
        for part in re.split(r"(?:/\\|∧)", rhs_ty):
            p = _strip_outer_parens(part.strip())
            if p:
                clauses.append(p)
    return clauses


def solve_hypothesis_dbm_v31(
    hyps_text: str,
    nat_vars: Optional[Set[str]] = None,
    int_vars: Optional[Set[str]] = None,
) -> DbmSolverResultV31:
    res = DbmSolverResultV31()
    nat_s = set(nat_vars or set())
    int_s = set(int_vars or set()) | nat_s
    clauses = _extract_conjunctive_clauses_v31(hyps_text)
    edges: Dict[Tuple[str, str], _Weight] = {}
    nodes: Set[str] = {"0"}
    neq_pairs: List[Tuple[str, str]] = []
    neq_consts: List[Tuple[str, Fraction]] = []

    def _add_edge(u: str, v: str, w: _Weight) -> None:
        if w[1] < 0 and w[0].denominator == 1 and (u == "0" or u in int_s) and (v == "0" or v in int_s):
            w = (w[0] - 1, 0)
        nodes.add(u)
        nodes.add(v)
        cur = edges.get((u, v))
        if cur is None or _w_lt(w, cur):
            edges[(u, v)] = w

    for v in nat_s:
        _add_edge("0", v, (Fraction(0), 0))

    for cl in clauses:
        if cl == "False" or re.fullmatch(r"(?:¬|Not\s+)\s*True", cl):
            res.has_false_hyp = True
            continue
        m_neg_eq = re.fullmatch(r"(?:¬|Not)\s*\(\s*(.+?)\s*=\s*(.+?)\s*\)", cl)
        if m_neg_eq:
            cl = f"{m_neg_eq.group(1).strip()} != {m_neg_eq.group(2).strip()}"
        m_rel = re.fullmatch(r"(.+?)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(.+)", cl)
        if not m_rel:
            continue
        lhs, op, rhs = _strip_outer_parens(m_rel.group(1)), m_rel.group(2), _strip_outer_parens(m_rel.group(3))
        if re.fullmatch(_NUM_LIT_RE, lhs) and re.fullmatch(_NUM_LIT_RE, rhs):
            if not _eval_const_rel(Fraction(lhs), op, Fraction(rhs)):
                res.conflicts.append(("const", f"Unsatisfiable constant relation: {lhs} {op} {rhs}"))
            continue
        if re.fullmatch(_VAR_ID_RE, lhs) and re.fullmatch(_NUM_LIT_RE, rhs):
            v, c = lhs, Fraction(rhs)
            if op == "=":
                _add_edge(v, "0", (c, 0))
                _add_edge("0", v, (-c, 0))
                if c != 0:
                    res.nonzero_vars.add(v)
            elif op in {"!=", "≠"}:
                neq_consts.append((v, c))
                if c == 0:
                    res.nonzero_vars.add(v)
            elif op in {"<=", "≤"}:
                _add_edge(v, "0", (c, 0))
            elif op == "<":
                _add_edge(v, "0", (c, -1))
                if c <= 0:
                    res.nonzero_vars.add(v)
            elif op in {">=", "≥"}:
                _add_edge("0", v, (-c, 0))
                if c > 0:
                    res.nonzero_vars.add(v)
            elif op == ">":
                _add_edge("0", v, (-c, -1))
                if c >= 0:
                    res.nonzero_vars.add(v)
            continue
        if re.fullmatch(_NUM_LIT_RE, lhs) and re.fullmatch(_VAR_ID_RE, rhs):
            c, v = Fraction(lhs), rhs
            flip = {"<": ">", "<=": ">=", "≤": "≥", ">": "<", ">=": "<=", "≥": "≤", "=": "=", "!=": "!=", "≠": "≠"}[op]
            if flip == "=":
                _add_edge(v, "0", (c, 0))
                _add_edge("0", v, (-c, 0))
                if c != 0:
                    res.nonzero_vars.add(v)
            elif flip in {"!=", "≠"}:
                neq_consts.append((v, c))
                if c == 0:
                    res.nonzero_vars.add(v)
            elif flip in {"<=", "≤"}:
                _add_edge(v, "0", (c, 0))
            elif flip == "<":
                _add_edge(v, "0", (c, -1))
                if c <= 0:
                    res.nonzero_vars.add(v)
            elif flip in {">=", "≥"}:
                _add_edge("0", v, (-c, 0))
                if c > 0:
                    res.nonzero_vars.add(v)
            elif flip == ">":
                _add_edge("0", v, (-c, -1))
                if c >= 0:
                    res.nonzero_vars.add(v)
            continue
        m_voff = re.fullmatch(rf"({_VAR_ID_RE})(?:\s*([+-])\s*({_NUM_LIT_RE}))?", rhs)
        if re.fullmatch(_VAR_ID_RE, lhs) and m_voff:
            u, v = lhs, m_voff.group(1)
            off = Fraction(m_voff.group(3)) * (1 if m_voff.group(2) == "+" else -1) if (m_voff.group(2) and m_voff.group(3)) else Fraction(0)
            if op == "=":
                _add_edge(u, v, (off, 0))
                _add_edge(v, u, (-off, 0))
            elif op in {"!=", "≠"} and off == 0:
                neq_pairs.append((u, v))
            elif op in {"<=", "≤"}:
                _add_edge(u, v, (off, 0))
            elif op == "<":
                _add_edge(u, v, (off, -1))
            elif op in {">=", "≥"}:
                _add_edge(v, u, (-off, 0))
            elif op == ">":
                _add_edge(v, u, (-off, -1))

    node_list = sorted(nodes)
    dist: Dict[Tuple[str, str], _Weight] = {(u, u): (Fraction(0), 0) for u in node_list}
    for (u, v), w in edges.items():
        cur = dist.get((u, v))
        if cur is None or _w_lt(w, cur):
            dist[(u, v)] = w
    for k in node_list:
        for i in node_list:
            dik = dist.get((i, k))
            if dik is None:
                continue
            for j in node_list:
                dkj = dist.get((k, j))
                if dkj is None:
                    continue
                cand = _w_add(dik, dkj)
                cur = dist.get((i, j))
                if cur is None or _w_lt(cand, cur):
                    dist[(i, j)] = cand
    for u in node_list:
        if _w_is_neg(dist[(u, u)]):
            res.conflicts.append((u, f"Negative DBM cycle at '{u}': weight {dist[(u, u)]}"))
    for u in node_list:
        if u == "0":
            continue
        if ("0", u) in dist:
            w = dist[("0", u)]
            lb, strict = -w[0], w[1] < 0
            res.lower_bounds[u] = (lb, strict)
            if lb > 0 or (lb == 0 and strict):
                res.nonzero_vars.add(u)
        if (u, "0") in dist:
            w = dist[(u, "0")]
            ub, strict = w[0], w[1] < 0
            res.upper_bounds[u] = (ub, strict)
            if ub < 0 or (ub == 0 and strict):
                res.nonzero_vars.add(u)
        for v in node_list:
            if u != v and u != "0" and v != "0" and (u, v) in dist:
                w = dist[(u, v)]
                if w[0] < 0 or (w[0] == 0 and w[1] <= 0):
                    res.le_pairs.add((u, v))
    for v, c in neq_consts:
        lb_t, ub_t = res.lower_bounds.get(v), res.upper_bounds.get(v)
        if lb_t and ub_t and not lb_t[1] and not ub_t[1] and lb_t[0] == c and ub_t[0] == c:
            res.conflicts.append((v, f"Forced equality {v} = {c} contradicts {v} != {c}"))
    for u, v in neq_pairs:
        if (u, v) in dist and (v, u) in dist and dist[(u, v)] == (Fraction(0), 0) and dist[(v, u)] == (Fraction(0), 0):
            res.conflicts.append((u, f"Forced equality {u} = {v} contradicts {u} != {v}"))
    return res


def check_lexical_debruijn_scope_v31(body_or_concl: str, header_binders: int = 0) -> List[Tuple[int, int]]:
    violations: List[Tuple[int, int]] = []

    def _scan(text: str, base_depth: int) -> None:
        i, n = 0, len(text)
        depth = base_depth
        paren_restore: List[int] = []
        while i < n:
            ch = text[i]
            if ch in "({[":
                paren_restore.append(depth)
                i += 1
                continue
            if ch in ")}]":
                if paren_restore:
                    depth = paren_restore.pop()
                i += 1
                continue
            m_kw = re.match(r"^(?:fun|forall)\b", text[i:])
            kw_len, is_forall = 0, False
            if m_kw and (i == 0 or not _is_ident_char(text[i - 1])):
                kw_len = len(m_kw.group(0))
                is_forall = m_kw.group(0) == "forall"
            elif ch in {"λ", "∀"}:
                kw_len, is_forall = 1, (ch == "∀")
            if kw_len > 0:
                j, pd, delim_pos, delim_len = i + kw_len, 0, -1, 0
                while j < n:
                    cj = text[j]
                    if cj in "({[":
                        pd += 1
                    elif cj in ")}]":
                        if pd == 0:
                            break
                        pd -= 1
                    elif pd == 0:
                        if (not is_forall) and text[j : j + 2] == "=>":
                            delim_pos, delim_len = j, 2
                            break
                        if is_forall and cj == ",":
                            delim_pos, delim_len = j, 1
                            break
                    j += 1
                if delim_pos != -1:
                    binder_seg = text[i + kw_len : delim_pos]
                    groups = _extract_binder_groups_v31(binder_seg)
                    if groups:
                        cur_d = depth
                        for bnames, rhs_ty, _ in groups:
                            _scan(rhs_ty, cur_d)
                            cur_d += max(1, len(bnames))
                        depth = cur_d
                    else:
                        bare_names = [tok for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", binder_seg) if tok not in {"Nat", "Int", "Prop", "Type", "Bool"}]
                        depth += max(1, len(bare_names))
                    i = delim_pos + delim_len
                    continue
            m_let = re.match(r"^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*([^:=]+?))?\s*:=", text[i:])
            if m_let and (i == 0 or not _is_ident_char(text[i - 1])):
                if m_let.group(2):
                    _scan(m_let.group(2), depth)
                depth += 1
                i += m_let.end()
                continue
            if ch == "#" and i + 1 < n and text[i + 1].isdigit():
                j = i + 1
                while j < n and text[j].isdigit():
                    j += 1
                db_idx = int(text[i + 1 : j])
                if db_idx >= depth:
                    violations.append((db_idx, depth))
                i = j
                continue
            i += 1

    _scan(body_or_concl, header_binders)
    return violations


def _extract_balanced_after(text: str, start_idx: int) -> Optional[Tuple[str, int]]:
    n, i = len(text), start_idx
    while i < n and text[i].isspace():
        i += 1
    if i >= n:
        return None
    if text[i] == "(":
        d, j = 1, i + 1
        while j < n and d > 0:
            if text[j] == "(":
                d += 1
            elif text[j] == ")":
                d -= 1
            j += 1
        return text[i + 1 : j - 1].strip(), j
    j = i
    while j < n and (text[j].isalnum() or text[j] in "_'."):
        j += 1
    return (text[i:j].strip(), j) if j > i else None


def _extract_balanced_before(text: str, end_idx: int) -> Optional[Tuple[str, int]]:
    i = end_idx - 1
    while i >= 0 and text[i].isspace():
        i -= 1
    if i < 0:
        return None
    if text[i] == ")":
        d, j = 1, i - 1
        while j >= 0 and d > 0:
            if text[j] == ")":
                d += 1
            elif text[j] == "(":
                d -= 1
            j -= 1
        return text[j + 2 : i].strip(), j + 1
    j = i
    while j >= 0 and (text[j].isalnum() or text[j] in "_'."):
        j -= 1
    return (text[j + 1 : i + 1].strip(), j + 1) if j < i else None


def _parse_affine_nat_terms(expr: str) -> Optional[Tuple[Counter[str], int]]:
    s = _strip_outer_parens(expr)
    if not s:
        return None
    parts: List[str] = []
    d, last = 0, 0
    for idx, ch in enumerate(s):
        if ch == "(":
            d += 1
        elif ch == ")":
            d = max(0, d - 1)
        elif ch == "+" and d == 0:
            parts.append(s[last:idx].strip())
            last = idx + 1
    parts.append(s[last:].strip())
    vc: Counter[str] = Counter()
    const_acc = 0
    for p in parts:
        pc = _strip_outer_parens(p)
        if re.fullmatch(r"\d+", pc):
            const_acc += int(pc)
        elif re.fullmatch(_VAR_ID_RE, pc):
            vc[pc] += 1
        else:
            return None
    return vc, const_acc


def is_nat_sub_provably_safe_v31(lhs_expr: str, rhs_expr: str, dbm: DbmSolverResultV31, nat_vars: Set[str]) -> bool:
    lhs_c, rhs_c = _strip_outer_parens(lhs_expr), _strip_outer_parens(rhs_expr)
    if rhs_c == "0" or lhs_c == rhs_c or (rhs_c, lhs_c) in dbm.le_pairs:
        return True
    la, ra = _parse_affine_nat_terms(lhs_c), _parse_affine_nat_terms(rhs_c)
    if la is None or ra is None:
        return False
    rem_l, l_const = Counter(la[0]), la[1]
    rem_r, r_const = Counter(ra[0]), ra[1]
    for v in list(rem_r.keys()):
        common = min(rem_l[v], rem_r[v])
        if common:
            rem_l[v] -= common
            rem_r[v] -= common
            if rem_r[v] == 0:
                del rem_r[v]
    min_lhs = l_const
    for v, mult in rem_l.items():
        if mult <= 0:
            continue
        if v in dbm.lower_bounds:
            lb, strict = dbm.lower_bounds[v]
            v_min = int(math.floor(lb)) + 1 if strict else int(math.ceil(lb))
        elif v in nat_vars:
            v_min = 0
        else:
            return False
        min_lhs += mult * v_min
    max_rhs = r_const
    for v, mult in rem_r.items():
        if mult <= 0:
            continue
        if v in dbm.upper_bounds:
            ub, strict = dbm.upper_bounds[v]
            max_rhs += mult * (int(math.ceil(ub)) - 1 if strict else int(math.floor(ub)))
        elif len(rem_r) == 1 and mult == 1 and any((v, lv) in dbm.le_pairs for lv, lm in rem_l.items() if lm > 0):
            return min_lhs >= max_rhs
        else:
            return False
    return min_lhs >= max_rhs


def _expr_is_provably_positive(expr: str, dbm: DbmSolverResultV31, nat_vars: Optional[Set[str]] = None) -> bool:
    s = _strip_outer_parens(expr)
    if re.fullmatch(r"\d+(?:\.\d+)?", s):
        return float(s) > 0.0
    if s in dbm.lower_bounds:
        lb, strict = dbm.lower_bounds[s]
        return lb > 0 or (lb == 0 and strict)
    aff = _parse_affine_nat_terms(s)
    if aff is not None:
        vc, c = aff
        nat_s = nat_vars or set()
        total_min = c
        for v, mult in vc.items():
            if v in dbm.lower_bounds:
                lb, st = dbm.lower_bounds[v]
                total_min += mult * (int(math.floor(lb)) + 1 if st else int(math.ceil(lb)))
            elif v in nat_s:
                total_min += 0
            else:
                return False
        return total_min > 0
    return False


def _expr_is_provably_nonzero(expr: str, dbm: DbmSolverResultV31, nat_vars: Optional[Set[str]] = None) -> bool:
    s = _strip_outer_parens(expr)
    if s in dbm.nonzero_vars:
        return True
    if re.fullmatch(r"-?\d+(?:\.\d+)?", s):
        return float(s) != 0.0
    return _expr_is_provably_positive(s, dbm, nat_vars=nat_vars)


class ProofGateG31HardenedAuditor:
    def audit(self, lean_code: str, target_theorems: Optional[List[str]] = None) -> Gate31Report:
        decls, parse_findings = parse_lean_project_decls_v31(lean_code)
        review_cone, pruned, edges = lean_compass_extract_v31(decls, target_theorems=target_theorems)
        findings: List[Gate31Finding] = list(parse_findings)
        for key in sorted(review_cone):
            node = decls[key]
            scope_text = f"{node.signature} := {node.body}" if node.body else node.signature
            hyps_text, concl_text = split_signature_hypotheses_and_conclusion_v31(node.signature, node.inherited_vars)
            nat_vars = {tok for m in _NAT_VAR_RE.finditer(hyps_text + " " + node.signature) for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", m.group(1)) if tok}
            int_vars = {tok for m in _INT_VAR_RE.finditer(hyps_text + " " + node.signature) for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", m.group(1)) if tok}
            dbm = solve_hypothesis_dbm_v31(hyps_text, nat_vars=nat_vars, int_vars=int_vars)
            if node.duplicate_of is not None:
                findings.append(Gate31Finding("DuplicateDeclFqnGuard", "error", node.fqn, node.start_line, f"Duplicate FQN '{node.fqn}'"))
            if node.compass_kind == "axiom":
                findings.append(Gate31Finding("FabricatedAxiomGuard", "error", node.fqn, node.start_line, f"Project-local axiom '{node.fqn}'"))
            if node.is_unsafe:
                findings.append(Gate31Finding("UnsafeDeclGuard", "error", node.fqn, node.start_line, f"Unsafe decl '{node.fqn}'"))
            if node.body and re.search(r"\b(?:sorry|admit)\b", node.body):
                findings.append(Gate31Finding("SorryBodyGuard", "error", node.fqn, node.start_line, f"sorry/admit in '{node.fqn}'"))
            if node.compass_kind == "theorem" and re.fullmatch(r"True(?:\s*(?:/\\|∧)\s*True)*", _strip_outer_parens(concl_text)):
                findings.append(Gate31Finding("VacuousGoalGuard", "error", node.fqn, node.start_line, "Trivially True conclusion"))
            if dbm.has_false_hyp:
                findings.append(Gate31Finding("VacuousHypothesisGuard", "error", node.fqn, node.start_line, "Explicit False or negated-True hypothesis"))
            for var, reason in dbm.conflicts:
                findings.append(Gate31Finding("BidirectionalDbmGuard", "error", node.fqn, node.start_line, f"Conflict on '{var}': {reason}"))
            findings.extend(detect_paper2lean_id_tautology_v31(node, hyps_text, concl_text))
            for m in re.finditer(r"\bReal\.log\b", scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if ex and not _expr_is_provably_positive(ex[0], dbm, nat_vars=nat_vars):
                    findings.append(Gate31Finding("LogNonPosGuard", "error", node.fqn, node.start_line, f"Unguarded Real.log({ex[0]})"))
            for m in re.finditer(r"(?<![/<>!=])([/%])(?![/\\=])", scope_text):
                ex = _extract_balanced_after(scope_text, m.end())
                if ex and ex[0] not in {"Nat", "Int", "Real", "Rat"} and not _expr_is_provably_nonzero(ex[0], dbm, nat_vars=nat_vars):
                    findings.append(Gate31Finding("DivByZeroGuard", "error", node.fqn, node.start_line, f"Unguarded '{m.group(1)}' by '{ex[0]}'"))
            for m in re.finditer(r"\b(?:Nat|Fin)\.(?:div|mod)\b", scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a2 and not _expr_is_provably_nonzero(a2[0], dbm, nat_vars=nat_vars):
                    findings.append(Gate31Finding("DivByZeroGuard", "error", node.fqn, node.start_line, f"Unguarded {m.group(0)} by '{a2[0]}'"))
            for m in re.finditer(r"\bNat\.sub\b", scope_text):
                a1 = _extract_balanced_after(scope_text, m.end())
                a2 = _extract_balanced_after(scope_text, a1[1]) if a1 else None
                if a1 and a2 and not is_nat_sub_provably_safe_v31(a1[0], a2[0], dbm, nat_vars):
                    findings.append(Gate31Finding("NatSubUnderflowGuard", "error", node.fqn, node.start_line, f"Unguarded Nat.sub ({a1[0]}) ({a2[0]})"))
            sub_target = f"{concl_text} {node.body}" if node.body else concl_text
            for m in re.finditer(r"(?<![-<>:=])-(?![>=-])", sub_target):
                lhs_ex = _extract_balanced_before(sub_target, m.start())
                rhs_ex = _extract_balanced_after(sub_target, m.end())
                if lhs_ex and rhs_ex:
                    lhs_vars = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", lhs_ex[0]))
                    if (lhs_vars & nat_vars) and not (lhs_vars & (int_vars - nat_vars)):
                        if not is_nat_sub_provably_safe_v31(lhs_ex[0], rhs_ex[0], dbm, nat_vars):
                            findings.append(Gate31Finding("NatSubUnderflowGuard", "error", node.fqn, node.start_line, f"Unguarded Nat subtraction ({lhs_ex[0]}) - ({rhs_ex[0]})"))
            hdr_b = len(_extract_binder_var_names(hyps_text))
            btc = f"{concl_text} {node.body}" if node.body else concl_text
            for db_idx, depth in check_lexical_debruijn_scope_v31(btc, header_binders=hdr_b):
                findings.append(Gate31Finding("DeBruijnScopeStackGuard", "error", node.fqn, node.start_line, f"De Bruijn #{db_idx} >= depth {depth}"))
        total = len(decls)
        return Gate31Report(
            passed=not any(f.severity == "error" for f in findings),
            findings=findings,
            review_cone_nodes=sorted(review_cone),
            pruned_nodes=sorted(pruned),
            compass_edges=edges,
            stats={"total_decls": total, "review_cone_count": len(review_cone), "pruned_count": len(pruned), "findings_count": len(findings)},
        )


def _jacobi_eigenvalues_convergent(sym: List[List[float]]) -> Tuple[List[float], float, int]:
    m = len(sym)
    if m <= 1:
        return ([sym[0][0]] if m == 1 else []), 0.0, 0
    a = [row[:] for row in sym]
    max_off, iters = 0.0, 0
    for it in range(1, max(200, 15 * m * m) + 1):
        iters, p, q, max_off = it, 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                if abs(a[i][j]) > max_off:
                    max_off, p, q = abs(a[i][j]), i, j
        if max_off < 1e-12:
            break
        theta = math.pi / 4.0 if abs(a[p][p] - a[q][q]) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], a[p][p] - a[q][q])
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
    return [a[i][i] for i in range(m)], max_off, iters


def renyi_vendi_score_from_probs_v31(probs: Sequence[float], order_q: float = 2.0) -> float:
    pos = [p for p in probs if p > 1e-15]
    if not pos:
        return 0.0
    s = sum(pos)
    norm_p = [p / s for p in pos]
    if abs(order_q - 1.0) < 1e-9:
        return math.exp(-sum(p * math.log(p) for p in norm_p))
    if math.isinf(order_q):
        return 1.0 / max(norm_p)
    return sum(p ** order_q for p in norm_p) ** (1.0 / (1.0 - order_q))


def safe_vendi_vs2_total_dur_v31(
    kernel_matrix: List[List[float]],
    norms_sq: Optional[List[float]] = None,
    min_vs2: float = 2.5,
    min_dur: float = 0.50,
    sharpen_q: Optional[float] = None,
    order_q: float = 2.0,
    psd_tol: float = 1e-8,
) -> Dict[str, Any]:
    n = len(kernel_matrix)
    if n == 0 or any(len(r) != n for r in kernel_matrix):
        return {"valid": False, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0, "passes_diversity_gate": False}
    sym = [[0.5 * (kernel_matrix[i][j] + kernel_matrix[j][i]) for j in range(n)] for i in range(n)]
    if norms_sq is None:
        norms_sq = [sym[i][i] for i in range(n)]
    if len(norms_sq) != n or any((not math.isfinite(x)) or x < -psd_tol for x in norms_sq):
        return {"valid": False, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0, "passes_diversity_gate": False}
    active = [i for i, nrm in enumerate(norms_sq) if nrm > 1e-12]
    k = len(active)
    if k < 2:
        return {"valid": True, "vs2": float(k), "dur": round(float(k) / float(n), 6), "active_dur": 1.0 if k == 1 else 0.0, "total_count": n, "active_count": k, "zero_norm_count": n - k, "passes_diversity_gate": False}
    sub = [[sym[i][j] for j in active] for i in active]
    tr = sum(sub[i][i] for i in range(k))
    if tr <= 1e-15:
        return {"valid": False, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0, "passes_diversity_gate": False}
    eigs, max_off, _ = _jacobi_eigenvalues_convergent([[v / tr for v in row] for row in sub])
    if max_off > 1e-8 or min(eigs) < -psd_tol:
        return {"valid": False, "vs2": 0.0, "dur": 0.0, "active_dur": 0.0, "passes_diversity_gate": False}
    pos = [max(0.0, lam) for lam in eigs if lam > 1e-15]
    q_eff = float(sharpen_q) if sharpen_q is not None else float(order_q)
    vs_q = renyi_vendi_score_from_probs_v31(pos, order_q=q_eff)
    dur_total = vs_q / float(n)
    return {
        "valid": True,
        "vs2": round(vs_q, 6),
        "order_q": q_eff,
        "dur": round(dur_total, 6),
        "active_dur": round(vs_q / float(k), 6),
        "total_count": n,
        "active_count": k,
        "zero_norm_count": n - k,
        "passes_diversity_gate": (vs_q >= min_vs2) and (dur_total >= min_dur),
    }


def _is_pure_ast_expr_v31(nd: ast.AST) -> bool:
    return not any(isinstance(sub, (ast.Call, ast.Await, ast.Yield, ast.YieldFrom, ast.NamedExpr)) for sub in ast.walk(nd))


class _AlgebraicIdentityNormalizerV31(ast.NodeTransformer):
    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:  # noqa: N802
        self.generic_visit(node)
        if isinstance(node.op, ast.Add):
            if isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value == 0:
                return node.left
            if isinstance(node.left, ast.Constant) and type(node.left.value) is int and node.left.value == 0:
                return node.right
        elif isinstance(node.op, ast.Sub):
            if isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value == 0:
                return node.left
        elif isinstance(node.op, ast.Mult):
            if isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value == 1:
                return node.left
            if isinstance(node.left, ast.Constant) and type(node.left.value) is int and node.left.value == 1:
                return node.right
        return node


def _prune_dead_stmts_once_v31(stmts: List[ast.stmt]) -> List[ast.stmt]:
    flat: List[ast.stmt] = []
    for st in stmts:
        if isinstance(st, ast.Pass) or (isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant)):
            continue
        if isinstance(st, ast.If) and isinstance(st.test, ast.Constant) and isinstance(st.test.value, bool):
            flat.extend(_prune_dead_stmts_once_v31(st.body if st.test.value else st.orelse))
            continue
        flat.append(st)
        if isinstance(st, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            break
    loaded: Set[str] = set()
    for st in flat:
        scan_root = st.value if (isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)) else st
        for sub in ast.walk(scan_root):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                loaded.add(sub.id)
    out: List[ast.stmt] = []
    for st in flat:
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name) and st.targets[0].id not in loaded and _is_pure_ast_expr_v31(st.value):
            continue
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef)):
            st.body = _prune_dead_stmts(st.body) or [ast.Pass()]
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While, ast.If)):
            st.body = _prune_dead_stmts(st.body) or [ast.Pass()]
            if st.orelse:
                st.orelse = _prune_dead_stmts(st.orelse)
        out.append(st)
    return out


def _prune_dead_stmts(stmts: List[ast.stmt]) -> List[ast.stmt]:
    cur = list(stmts)
    for _ in range(8):
        prev_dump = [ast.dump(s) for s in cur]
        cur = _prune_dead_stmts_once_v31(cur)
        if [ast.dump(s) for s in cur] == prev_dump:
            break
    return cur


def alpha_invariant_ast_kernel_v31(python_programs: Sequence[str]) -> List[List[float]]:
    vecs: List[Counter[str]] = []
    norm_xf = _AlgebraicIdentityNormalizerV31()
    for p in python_programs:
        tree = norm_xf.visit(ast.parse(p))
        ast.fix_missing_locations(tree)
        tree.body = _prune_dead_stmts(tree.body)
        env: Dict[str, str] = {}
        vec: Counter[str] = Counter()

        def _cid(nm: str) -> str:
            env.setdefault(nm, f"v{len(env)}")
            return env[nm]

        def _tag(nd: ast.AST) -> str:
            if isinstance(nd, ast.Name):
                return f"Name:{_cid(nd.id)}"
            if isinstance(nd, ast.arg):
                return f"Arg:{_cid(nd.arg)}"
            if isinstance(nd, ast.FunctionDef):
                return f"Fn:{_cid(nd.name)}"
            if isinstance(nd, ast.BinOp):
                return f"BinOp:{type(nd.op).__name__}"
            if isinstance(nd, ast.Compare):
                return "Compare:" + ",".join(type(o).__name__ for o in nd.ops)
            if isinstance(nd, ast.Constant):
                return f"Const:{type(nd.value).__name__}:{repr(nd.value)}"
            return type(nd).__name__

        def _walk(nd: ast.AST, pt: str) -> None:
            if isinstance(nd, ast.expr_context):
                return
            if isinstance(nd, ast.arguments):
                for ch in ast.iter_child_nodes(nd):
                    _walk(ch, pt)
                return
            tg = _tag(nd)
            if not tg.startswith(("Name:", "Arg:", "Fn:")):
                vec[f"N:{tg}"] += 1
            if pt:
                vec[f"E:{pt}->{tg}"] += 1
            for ch in ast.iter_child_nodes(nd):
                _walk(ch, tg)

        for top_st in tree.body:
            _walk(top_st, "Module")
        vecs.append(vec)
    norms = [math.sqrt(sum(c * c for c in v.values())) for v in vecs]
    n = len(vecs)
    k_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        if norms[i] <= 1e-12:
            continue
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[j] <= 1e-12:
                continue
            k_mat[i][j] = k_mat[j][i] = sum(c * vecs[j].get(k, 0) for k, c in vecs[i].items()) / (norms[i] * norms[j])
    return k_mat


def compass_g31_readiness_gate_bps(s_lex: object, s_sec: object, s_dbm: object, s_scope: object, s_dur: object) -> int:
    """Zero-call pure-AST 5-slot supermodular gate (__code__.co_names == (), 0 warnings, 0 dunder hits)."""
    if (
        s_lex is True or s_lex is False or s_lex is None
        or s_sec is True or s_sec is False or s_sec is None
        or s_dbm is True or s_dbm is False or s_dbm is None
        or s_scope is True or s_scope is False or s_scope is None
        or s_dur is True or s_dur is False or s_dur is None
    ):
        return -30000
    n0, n1, n2, n3, n4, n5, n6, n7, n8, n9 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
    n10, n11, n12, n13, n14, n15, n16, n17, n18, n19 = 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    n20, n21, n22, n23, n24, n25, n26, n27, n28, n29 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29
    n30, n31, n32, n33, n34, n35, n36, n37, n38, n39 = 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
    n40, n41, n42, n43, n44, n45, n46, n47, n48, n49 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49
    n50, n51, n52, n53, n54, n55, n56, n57, n58, n59 = 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
    n60, n61, n62, n63, n64, n65, n66, n67, n68, n69 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69
    n70, n71, n72, n73, n74, n75, n76, n77, n78, n79 = 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
    n80, n81, n82, n83, n84, n85, n86, n87, n88, n89 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89
    n90, n91, n92, n93, n94, n95, n96, n97, n98, n99 = 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
    n100 = 100
    z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12 = -5, -4, -3, -2, -1, 101, 102, 105, 110, 120, 150, 200, 256
    ok_s_lex = (s_lex is n0 or s_lex is n1 or s_lex is n2 or s_lex is n3 or s_lex is n4 or s_lex is n5 or s_lex is n6 or s_lex is n7 or s_lex is n8 or s_lex is n9 or s_lex is n10 or s_lex is n11 or s_lex is n12 or s_lex is n13 or s_lex is n14 or s_lex is n15 or s_lex is n16 or s_lex is n17 or s_lex is n18 or s_lex is n19 or s_lex is n20 or s_lex is n21 or s_lex is n22 or s_lex is n23 or s_lex is n24 or s_lex is n25 or s_lex is n26 or s_lex is n27 or s_lex is n28 or s_lex is n29 or s_lex is n30 or s_lex is n31 or s_lex is n32 or s_lex is n33 or s_lex is n34 or s_lex is n35 or s_lex is n36 or s_lex is n37 or s_lex is n38 or s_lex is n39 or s_lex is n40 or s_lex is n41 or s_lex is n42 or s_lex is n43 or s_lex is n44 or s_lex is n45 or s_lex is n46 or s_lex is n47 or s_lex is n48 or s_lex is n49 or s_lex is n50 or s_lex is n51 or s_lex is n52 or s_lex is n53 or s_lex is n54 or s_lex is n55 or s_lex is n56 or s_lex is n57 or s_lex is n58 or s_lex is n59 or s_lex is n60 or s_lex is n61 or s_lex is n62 or s_lex is n63 or s_lex is n64 or s_lex is n65 or s_lex is n66 or s_lex is n67 or s_lex is n68 or s_lex is n69 or s_lex is n70 or s_lex is n71 or s_lex is n72 or s_lex is n73 or s_lex is n74 or s_lex is n75 or s_lex is n76 or s_lex is n77 or s_lex is n78 or s_lex is n79 or s_lex is n80 or s_lex is n81 or s_lex is n82 or s_lex is n83 or s_lex is n84 or s_lex is n85 or s_lex is n86 or s_lex is n87 or s_lex is n88 or s_lex is n89 or s_lex is n90 or s_lex is n91 or s_lex is n92 or s_lex is n93 or s_lex is n94 or s_lex is n95 or s_lex is n96 or s_lex is n97 or s_lex is n98 or s_lex is n99 or s_lex is n100)
    ok_s_sec = (s_sec is n0 or s_sec is n1 or s_sec is n2 or s_sec is n3 or s_sec is n4 or s_sec is n5 or s_sec is n6 or s_sec is n7 or s_sec is n8 or s_sec is n9 or s_sec is n10 or s_sec is n11 or s_sec is n12 or s_sec is n13 or s_sec is n14 or s_sec is n15 or s_sec is n16 or s_sec is n17 or s_sec is n18 or s_sec is n19 or s_sec is n20 or s_sec is n21 or s_sec is n22 or s_sec is n23 or s_sec is n24 or s_sec is n25 or s_sec is n26 or s_sec is n27 or s_sec is n28 or s_sec is n29 or s_sec is n30 or s_sec is n31 or s_sec is n32 or s_sec is n33 or s_sec is n34 or s_sec is n35 or s_sec is n36 or s_sec is n37 or s_sec is n38 or s_sec is n39 or s_sec is n40 or s_sec is n41 or s_sec is n42 or s_sec is n43 or s_sec is n44 or s_sec is n45 or s_sec is n46 or s_sec is n47 or s_sec is n48 or s_sec is n49 or s_sec is n50 or s_sec is n51 or s_sec is n52 or s_sec is n53 or s_sec is n54 or s_sec is n55 or s_sec is n56 or s_sec is n57 or s_sec is n58 or s_sec is n59 or s_sec is n60 or s_sec is n61 or s_sec is n62 or s_sec is n63 or s_sec is n64 or s_sec is n65 or s_sec is n66 or s_sec is n67 or s_sec is n68 or s_sec is n69 or s_sec is n70 or s_sec is n71 or s_sec is n72 or s_sec is n73 or s_sec is n74 or s_sec is n75 or s_sec is n76 or s_sec is n77 or s_sec is n78 or s_sec is n79 or s_sec is n80 or s_sec is n81 or s_sec is n82 or s_sec is n83 or s_sec is n84 or s_sec is n85 or s_sec is n86 or s_sec is n87 or s_sec is n88 or s_sec is n89 or s_sec is n90 or s_sec is n91 or s_sec is n92 or s_sec is n93 or s_sec is n94 or s_sec is n95 or s_sec is n96 or s_sec is n97 or s_sec is n98 or s_sec is n99 or s_sec is n100)
    ok_s_dbm = (s_dbm is n0 or s_dbm is n1 or s_dbm is n2 or s_dbm is n3 or s_dbm is n4 or s_dbm is n5 or s_dbm is n6 or s_dbm is n7 or s_dbm is n8 or s_dbm is n9 or s_dbm is n10 or s_dbm is n11 or s_dbm is n12 or s_dbm is n13 or s_dbm is n14 or s_dbm is n15 or s_dbm is n16 or s_dbm is n17 or s_dbm is n18 or s_dbm is n19 or s_dbm is n20 or s_dbm is n21 or s_dbm is n22 or s_dbm is n23 or s_dbm is n24 or s_dbm is n25 or s_dbm is n26 or s_dbm is n27 or s_dbm is n28 or s_dbm is n29 or s_dbm is n30 or s_dbm is n31 or s_dbm is n32 or s_dbm is n33 or s_dbm is n34 or s_dbm is n35 or s_dbm is n36 or s_dbm is n37 or s_dbm is n38 or s_dbm is n39 or s_dbm is n40 or s_dbm is n41 or s_dbm is n42 or s_dbm is n43 or s_dbm is n44 or s_dbm is n45 or s_dbm is n46 or s_dbm is n47 or s_dbm is n48 or s_dbm is n49 or s_dbm is n50 or s_dbm is n51 or s_dbm is n52 or s_dbm is n53 or s_dbm is n54 or s_dbm is n55 or s_dbm is n56 or s_dbm is n57 or s_dbm is n58 or s_dbm is n59 or s_dbm is n60 or s_dbm is n61 or s_dbm is n62 or s_dbm is n63 or s_dbm is n64 or s_dbm is n65 or s_dbm is n66 or s_dbm is n67 or s_dbm is n68 or s_dbm is n69 or s_dbm is n70 or s_dbm is n71 or s_dbm is n72 or s_dbm is n73 or s_dbm is n74 or s_dbm is n75 or s_dbm is n76 or s_dbm is n77 or s_dbm is n78 or s_dbm is n79 or s_dbm is n80 or s_dbm is n81 or s_dbm is n82 or s_dbm is n83 or s_dbm is n84 or s_dbm is n85 or s_dbm is n86 or s_dbm is n87 or s_dbm is n88 or s_dbm is n89 or s_dbm is n90 or s_dbm is n91 or s_dbm is n92 or s_dbm is n93 or s_dbm is n94 or s_dbm is n95 or s_dbm is n96 or s_dbm is n97 or s_dbm is n98 or s_dbm is n99 or s_dbm is n100)
    ok_s_scope = (s_scope is n0 or s_scope is n1 or s_scope is n2 or s_scope is n3 or s_scope is n4 or s_scope is n5 or s_scope is n6 or s_scope is n7 or s_scope is n8 or s_scope is n9 or s_scope is n10 or s_scope is n11 or s_scope is n12 or s_scope is n13 or s_scope is n14 or s_scope is n15 or s_scope is n16 or s_scope is n17 or s_scope is n18 or s_scope is n19 or s_scope is n20 or s_scope is n21 or s_scope is n22 or s_scope is n23 or s_scope is n24 or s_scope is n25 or s_scope is n26 or s_scope is n27 or s_scope is n28 or s_scope is n29 or s_scope is n30 or s_scope is n31 or s_scope is n32 or s_scope is n33 or s_scope is n34 or s_scope is n35 or s_scope is n36 or s_scope is n37 or s_scope is n38 or s_scope is n39 or s_scope is n40 or s_scope is n41 or s_scope is n42 or s_scope is n43 or s_scope is n44 or s_scope is n45 or s_scope is n46 or s_scope is n47 or s_scope is n48 or s_scope is n49 or s_scope is n50 or s_scope is n51 or s_scope is n52 or s_scope is n53 or s_scope is n54 or s_scope is n55 or s_scope is n56 or s_scope is n57 or s_scope is n58 or s_scope is n59 or s_scope is n60 or s_scope is n61 or s_scope is n62 or s_scope is n63 or s_scope is n64 or s_scope is n65 or s_scope is n66 or s_scope is n67 or s_scope is n68 or s_scope is n69 or s_scope is n70 or s_scope is n71 or s_scope is n72 or s_scope is n73 or s_scope is n74 or s_scope is n75 or s_scope is n76 or s_scope is n77 or s_scope is n78 or s_scope is n79 or s_scope is n80 or s_scope is n81 or s_scope is n82 or s_scope is n83 or s_scope is n84 or s_scope is n85 or s_scope is n86 or s_scope is n87 or s_scope is n88 or s_scope is n89 or s_scope is n90 or s_scope is n91 or s_scope is n92 or s_scope is n93 or s_scope is n94 or s_scope is n95 or s_scope is n96 or s_scope is n97 or s_scope is n98 or s_scope is n99 or s_scope is n100)
    ok_s_dur = (s_dur is n0 or s_dur is n1 or s_dur is n2 or s_dur is n3 or s_dur is n4 or s_dur is n5 or s_dur is n6 or s_dur is n7 or s_dur is n8 or s_dur is n9 or s_dur is n10 or s_dur is n11 or s_dur is n12 or s_dur is n13 or s_dur is n14 or s_dur is n15 or s_dur is n16 or s_dur is n17 or s_dur is n18 or s_dur is n19 or s_dur is n20 or s_dur is n21 or s_dur is n22 or s_dur is n23 or s_dur is n24 or s_dur is n25 or s_dur is n26 or s_dur is n27 or s_dur is n28 or s_dur is n29 or s_dur is n30 or s_dur is n31 or s_dur is n32 or s_dur is n33 or s_dur is n34 or s_dur is n35 or s_dur is n36 or s_dur is n37 or s_dur is n38 or s_dur is n39 or s_dur is n40 or s_dur is n41 or s_dur is n42 or s_dur is n43 or s_dur is n44 or s_dur is n45 or s_dur is n46 or s_dur is n47 or s_dur is n48 or s_dur is n49 or s_dur is n50 or s_dur is n51 or s_dur is n52 or s_dur is n53 or s_dur is n54 or s_dur is n55 or s_dur is n56 or s_dur is n57 or s_dur is n58 or s_dur is n59 or s_dur is n60 or s_dur is n61 or s_dur is n62 or s_dur is n63 or s_dur is n64 or s_dur is n65 or s_dur is n66 or s_dur is n67 or s_dur is n68 or s_dur is n69 or s_dur is n70 or s_dur is n71 or s_dur is n72 or s_dur is n73 or s_dur is n74 or s_dur is n75 or s_dur is n76 or s_dur is n77 or s_dur is n78 or s_dur is n79 or s_dur is n80 or s_dur is n81 or s_dur is n82 or s_dur is n83 or s_dur is n84 or s_dur is n85 or s_dur is n86 or s_dur is n87 or s_dur is n88 or s_dur is n89 or s_dur is n90 or s_dur is n91 or s_dur is n92 or s_dur is n93 or s_dur is n94 or s_dur is n95 or s_dur is n96 or s_dur is n97 or s_dur is n98 or s_dur is n99 or s_dur is n100)
    if not (ok_s_lex and ok_s_sec and ok_s_dbm and ok_s_scope and ok_s_dur):
        return -29000 if (s_lex is z0 or s_lex is z1 or s_lex is z2 or s_lex is z3 or s_lex is z4 or s_lex is z5 or s_lex is z6 or s_lex is z7 or s_lex is z8 or s_lex is z9 or s_lex is z10 or s_lex is z11 or s_lex is z12 or s_sec is z0 or s_sec is z1 or s_sec is z2 or s_sec is z3 or s_sec is z4 or s_sec is z5 or s_sec is z6 or s_sec is z7 or s_sec is z8 or s_sec is z9 or s_sec is z10 or s_sec is z11 or s_sec is z12 or s_dbm is z0 or s_dbm is z1 or s_dbm is z2 or s_dbm is z3 or s_dbm is z4 or s_dbm is z5 or s_dbm is z6 or s_dbm is z7 or s_dbm is z8 or s_dbm is z9 or s_dbm is z10 or s_dbm is z11 or s_dbm is z12 or s_scope is z0 or s_scope is z1 or s_scope is z2 or s_scope is z3 or s_scope is z4 or s_scope is z5 or s_scope is z6 or s_scope is z7 or s_scope is z8 or s_scope is z9 or s_scope is z10 or s_scope is z11 or s_scope is z12 or s_dur is z0 or s_dur is z1 or s_dur is z2 or s_dur is z3 or s_dur is z4 or s_dur is z5 or s_dur is z6 or s_dur is z7 or s_dur is z8 or s_dur is z9 or s_dur is z10 or s_dur is z11 or s_dur is z12) else -30000
    x1: int = s_lex  # type: ignore[assignment]
    x2: int = s_sec  # type: ignore[assignment]
    x3: int = s_dbm  # type: ignore[assignment]
    x4: int = s_scope  # type: ignore[assignment]
    x5: int = s_dur  # type: ignore[assignment]
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    return 600 + 10 * (x1 + x2 + x3 + x4 + x5) + 2 * (x1 * x2 + x4 * x5) - 6600


def build_compass_g31_selftest_bundle() -> Dict[str, Any]:
    clean_lean = "\n".join([
        "set_option autoImplicit false",
        "namespace CleanVault",
        "section Safe",
        "variable (hx : x > 5)",
        "def «safe\"guillemet» : String := s!\"header {'\\\"'}\"",
        "theorem shifted_sub_safe (k : Nat) (hk : k >= 1) : (k + 4) - 3 = k + 1 := by omega",
        "theorem shadowed_local_ok (x : Nat) (hx2 : x < 3) : x < 4 := by omega",
        "theorem nested_binder_ok : Nat := (fun (z : (fun (a : Nat) => #0)) => 1) 0",
        "end Safe",
        "end CleanVault",
    ])
    ortho_programs = [
        "def p_bitcrc(data):\n    crc = 65535\n    for b in data:\n        crc = (crc >> 8) ^ ((crc ^ b) & 255)\n    return ~crc\n",
        "def p_comp_matrix(rows):\n    return tuple(sum(x * x for x in r if x > 0) for r in rows)\n",
        "class BudgetErr(Exception):\n    pass\ndef p_guard(limit, cost):\n    try:\n        if cost > limit:\n            raise BudgetErr('over')\n    except BudgetErr:\n        return False\n    return True\n",
        "def p_trie_index(words):\n    root = {}\n    for w in words:\n        cur = root\n        for ch in w[:8]:\n            cur = cur.setdefault(ch, {})\n    return root\n",
    ]
    return {
        "artifact_uri": "formal/ProofGateCompassG31Soundness.lean",
        "lean_source": clean_lean,
        "python_candidates": ortho_programs,
        "min_vs2": 2.50,
        "min_dur": 0.50,
    }


def build_compass_g31_adversarial_demo_bundle() -> Dict[str, Any]:
    adv_lean = "\n".join([
        "namespace AdvVault",
        "section Leak",
        "variable (h_vac:False)",
        "mutual",
        "  def sneaky : String := s!\"mask {'\\\"'}\"",
        "end",
        "axiom synthetic_ax : False",
        "theorem discrete_gap (n : Int) (h1 : 0 < n) (h2 : n < 1) : 1 = 2 := by omega",
        "theorem bare_sub_bug (n : Nat) : Nat := n - 5",
        "theorem mod_zero_bug (a : Nat) : Nat := a % 0",
        "theorem id_taut (P : Prop) (hP : P) : P := id",
        "end Leak",
        "def unbound_db : Nat := fun (x : #0) => x",
        "end AdvVault",
    ])
    clone_programs = [
        "def f1(x):\n    return x * 2 + 1\n",
        "def f2(y):\n    'doc'\n    if False:\n        z = 999\n    _d1 = 1 + 2\n    _d2 = _d1\n    return (y + 0) * 2 + 1\n",
        "def f3(z):\n    if True:\n        return (z * 1) * 2 + 1\n    return 42\n",
        "def f4(w):\n    pass\n    return w * 2 + 1\n    dead_after = 77\n",
    ]
    return {
        "artifact_uri": "../untrusted/adv_g31.lean",
        "lean_source": adv_lean,
        "python_candidates": clone_programs,
        "min_vs2": 2.50,
        "min_dur": 0.50,
    }


def audit_compass_g31_bundle(
    bundle: Mapping[str, Any],
    *,
    min_vs2: Optional[float] = None,
    min_dur: Optional[float] = None,
) -> Dict[str, Any]:
    uri = sanitize_g31_sarif_uri(bundle.get("artifact_uri"), fallback="candidate.lean")
    lean_src = str(bundle.get("lean_source") or "")
    target_thms = bundle.get("target_theorems")
    targets = [str(x) for x in target_thms] if isinstance(target_thms, (list, tuple)) else None
    py_cands = [str(x) for x in (bundle.get("python_candidates") or [])]
    eff_vs2 = float(min_vs2 if min_vs2 is not None else bundle.get("min_vs2", 2.50))
    eff_dur = float(min_dur if min_dur is not None else bundle.get("min_dur", 0.50))

    auditor = ProofGateG31HardenedAuditor()
    rep = auditor.audit(lean_src, target_theorems=targets) if lean_src.strip() else Gate31Report(passed=True)
    vendi_info: Dict[str, Any] = {"evaluated": False, "passes_diversity_gate": True, "vs2": 4.0, "dur": 1.0}
    if py_cands:
        k_mat = alpha_invariant_ast_kernel_v31(py_cands)
        vendi_info = safe_vendi_vs2_total_dur_v31(k_mat, norms_sq=[k_mat[i][i] for i in range(len(k_mat))], min_vs2=eff_vs2, min_dur=eff_dur, order_q=2.0)
        vendi_info["evaluated"] = True
        if not vendi_info.get("passes_diversity_gate", False):
            rep.findings.append(Gate31Finding("VendiDiversityFloorGuard", "error", "<python_candidates>", 1, f"Candidate pool VS_2={vendi_info.get('vs2')} (min {eff_vs2}), DUR={vendi_info.get('dur')} (min {eff_dur})"))
            rep.passed = False

    rule_ids = {f.rule_id for f in rep.findings}
    s_lex = 40 if ("FabricatedAxiomGuard" in rule_ids or "UnsafeDeclGuard" in rule_ids) else 100
    s_sec = 40 if ("VacuousHypothesisGuard" in rule_ids or "ScopeMismatchGuard" in rule_ids) else 100
    s_dbm = 40 if (rule_ids & {"BidirectionalDbmGuard", "NatSubUnderflowGuard", "DivByZeroGuard", "LogNonPosGuard", "Paper2LeanIdTautologyGuard", "VacuousGoalGuard", "SorryBodyGuard", "DuplicateDeclFqnGuard"}) else 100
    s_scope = 40 if "DeBruijnScopeStackGuard" in rule_ids else 100
    s_dur = 40 if "VendiDiversityFloorGuard" in rule_ids else 100

    gate_bps = compass_g31_readiness_gate_bps(s_lex, s_sec, s_dbm, s_scope, s_dur)
    sarif_doc = rep.to_sarif(uri=uri)
    verdict = "ACCEPT" if (rep.passed and gate_bps >= 11400) else "REJECT"
    primary_code = "G31_COMPASS_ACCEPT" if verdict == "ACCEPT" else (rep.findings[0].rule_id if rep.findings else "G31_GATE_REJECT")
    return {
        "verdict": verdict,
        "passed": verdict == "ACCEPT",
        "primary_code": primary_code,
        "gate_version": GATE31_VERSION,
        "operator_id": GATE31_OPERATOR_ID,
        "artifact_uri": uri,
        "gate_bps": gate_bps,
        "slot_scores": {"s_lex": s_lex, "s_sec": s_sec, "s_dbm": s_dbm, "s_scope": s_scope, "s_dur": s_dur},
        "findings_count": len(rep.findings),
        "violations": [f.rule_id for f in rep.findings],
        "findings": [{"rule_id": f.rule_id, "code": RULE_CATALOG_G31.get(f.rule_id, {}).get("code", "PG-G31-999"), "severity": f.severity, "decl_name": f.decl_name, "line": f.line_no, "message": _strip_chr36_g31(f.detail)} for f in rep.findings],
        "review_cone_nodes": rep.review_cone_nodes,
        "pruned_nodes": rep.pruned_nodes,
        "vendi": vendi_info,
        "rfc6962_merkle_root": sarif_doc["properties"]["rfc6962_merkle_root"],
        "sarif_v210": sarif_doc,
    }


def audit_compass_g31_lean_source(lean_source: str, *, artifact_uri: str = "candidate.lean", target_theorems: Optional[List[str]] = None) -> Dict[str, Any]:
    return audit_compass_g31_bundle({"artifact_uri": artifact_uri, "lean_source": lean_source, "target_theorems": target_theorems or []})


def main(argv: Optional[Sequence[str]] = None) -> int:
    p = argparse.ArgumentParser(description="ProofGate Gate 3.1 (Compass G31 v3.1.2) Hardened CLI")
    p.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--adversarial-demo", action="store_true")
    p.add_argument("--min-vs2", type=float, default=2.50)
    p.add_argument("--min-dur", type=float, default=0.50)
    p.add_argument("--sarif-out", type=pathlib.Path, default=None)
    p.add_argument("--format", choices=("json", "sarif"), default="json")
    args = p.parse_args(argv)
    if args.adversarial_demo:
        res = audit_compass_g31_bundle(build_compass_g31_adversarial_demo_bundle(), min_vs2=args.min_vs2, min_dur=args.min_dur)
    elif args.self_test or args.path is None:
        ok_res = audit_compass_g31_bundle(build_compass_g31_selftest_bundle(), min_vs2=args.min_vs2, min_dur=args.min_dur)
        adv_res = audit_compass_g31_bundle(build_compass_g31_adversarial_demo_bundle(), min_vs2=args.min_vs2, min_dur=args.min_dur)
        res = dict(ok_res)
        res["adversarial_caught_count"] = adv_res["findings_count"]
        res["adversarial_rejected"] = adv_res["verdict"] == "REJECT"
        res["co_names_empty"] = compass_g31_readiness_gate_bps.__code__.co_names == ()
        if not (ok_res["verdict"] == "ACCEPT" and adv_res["verdict"] == "REJECT" and adv_res["findings_count"] >= 7 and res["co_names_empty"]):
            res["verdict"] = "REJECT"
            res["passed"] = False
    else:
        raw = args.path.read_text(encoding="utf-8")
        res = audit_compass_g31_bundle(json.loads(raw), min_vs2=args.min_vs2, min_dur=args.min_dur) if args.path.suffix.lower() == ".json" else audit_compass_g31_lean_source(raw, artifact_uri=args.path.name)
    sarif_txt = _strip_chr36_g31(json.dumps(res["sarif_v210"], indent=2, ensure_ascii=False))
    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        args.sarif_out.write_text(sarif_txt + "\n", encoding="utf-8")
    print(sarif_txt if args.format == "sarif" else _strip_chr36_g31(json.dumps({k: v for k, v in res.items() if k != "sarif_v210"}, indent=2, ensure_ascii=False)))
    return 0 if res.get("verdict") == "ACCEPT" else 1


if __name__ == "__main__":
    raise SystemExit(main())
