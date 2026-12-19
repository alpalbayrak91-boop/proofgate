# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""ProofGate G77 v2.0.0 Hardened Core Engine and Deterministic CLI.

Implements D1-D6 + D7a/D7b/D7c + TRT-EF93A815 soundness gates aligned with
formal/ProofGateG77V2HardenedSoundness.lean and ProofGateCliCheckG77V2.

Constraints:
- Pure Python 3 standard library only (zero external runtime dependencies).
- Zero ast.Assert statements (python3 -O invariant).
- Zero ASCII-36 (chr(36)) bytes in code and all JSON/SARIF/JUnit outputs.
- Zero DeprecationWarning under python3 -O -W error::DeprecationWarning.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import random
import re
import sys
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Sequence, Tuple
from xml.sax.saxutils import escape as xml_escape

ENGINE_NAME = "proofgate_g77_v2_hardened"
ENGINE_VERSION = "2.0.0"
COST_USD = 0.0

# Lean 4.36.0 g77V2HardenedGateBps exact constants
GATE_BPS_TYPE_SPOOF = -31200
GATE_BPS_RANGE_ERR = -29200
GATE_BPS_FLOOR_FAIL = -27200
GATE_BPS_PASS_MIN = 5400
GATE_BPS_LOCK80 = 30600
GATE_BPS_PASS_MAX = 65400
GATE_BPS_SEPARATION_GAP = 32600

# Server-enforced policy floors (cannot be downgraded by callers)
SERVER_MIN_VS2_THRESHOLD = 3.0
SERVER_MAX_DYADIC_THRESHOLD = 0.90
SERVER_MIN_QVS2_BPS = 30000

UNSOUND_TOKENS = frozenset({
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "partial",
    "native_decide",
    "implemented_by",
    "extern",
    "ofReduceBool",
    "trustCompiler",
})

PROPEXT_DETOUR_PATTERNS = (
    re.compile(r"\bpropext\b"),
    re.compile(r"\biff_true_intro\b"),
    re.compile(r"\bIff\.trans\b[^\n]*\bTrue\b"),
    re.compile(r"\bIff\.of_eq\b"),
)

INTERP_STRING_RE = re.compile(r's!"((?:\\.|[^"\\])*)"')
INTERP_HOLE_RE = re.compile(r"\{([^{}]*)\}")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_bool(val: Any) -> bool:
    return type(val) is bool


def _is_finite_number(val: Any) -> bool:
    if isinstance(val, bool):
        return False
    if not isinstance(val, (int, float)):
        return False
    return math.isfinite(float(val))


def _contains_chr36(text: str) -> bool:
    return chr(36) in text


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# D6: 6-Ring Pure-AST Supermodular Gate (exact match to Lean Int bps)
# ---------------------------------------------------------------------------

def g77_v2_pass_core_bps(u1: int, u2: int, u3: int, u4: int, u5: int, u6: int) -> int:
    """Exact integer arithmetic core matching Lean g77V2PassCoreBps."""
    linear = 170 * (u1 + u2 + u3 + u4 + u5 + u6)
    cyclic_quad = 2 * (
        u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1
    )
    return 5400 + linear + cyclic_quad


def proofgate_g77_v2_hardened_gate_bps(
    type_ok: Any,
    r1: Any,
    r2: Any,
    r3: Any,
    r4: Any,
    r5: Any,
    r6: Any,
) -> int:
    """6-ring supermodular gate matching Lean ProofGateG77V2Hardened.g77V2HardenedGateBps."""
    if not _is_strict_bool(type_ok) or not type_ok:
        return GATE_BPS_TYPE_SPOOF
    rings = (r1, r2, r3, r4, r5, r6)
    for val in rings:
        if not _is_strict_int(val):
            return GATE_BPS_TYPE_SPOOF
    for val in rings:
        if val < 0 or val > 100:
            return GATE_BPS_RANGE_ERR
    for val in rings:
        if val < 60:
            return GATE_BPS_FLOOR_FAIL
    return g77_v2_pass_core_bps(
        r1 - 60, r2 - 60, r3 - 60, r4 - 60, r5 - 60, r6 - 60
    )


def cli_g77_v2_exit_code(
    engine_present: bool,
    json_rfc8259_valid: bool,
    zero_chr36: bool,
    verdict_accept: bool,
    violations_empty: bool,
    gate_bps: int,
) -> int:
    """Exact mirror of Lean ProofGateCliCheckG77V2.cliG77V2ExitCode."""
    ok = (
        _is_strict_bool(engine_present) and engine_present
        and _is_strict_bool(json_rfc8259_valid) and json_rfc8259_valid
        and _is_strict_bool(zero_chr36) and zero_chr36
        and _is_strict_bool(verdict_accept) and verdict_accept
        and _is_strict_bool(violations_empty) and violations_empty
        and _is_strict_int(gate_bps) and gate_bps >= GATE_BPS_PASS_MIN
    )
    return 0 if ok else 1


# ---------------------------------------------------------------------------
# D1 + D7a + D7b: Lean 4 SemantEq Lexer & Proof-Term Auditor
# ---------------------------------------------------------------------------

def _lex_strip_lean_v2(src: str) -> Tuple[str, bool, List[str]]:
    """Strip Lean 4 line/nested-block comments and literals with desync detection.

    Handles identifier primes (e.g. x', h') separately from char literals ('a')
    so primes cannot desynchronize comment/string scanning.
    """
    out: List[str] = []
    errors: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        # Block comment start
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Stray block comment close outside comment
        if ch == "-" and nxt == "/":
            errors.append("PG77-LEXER-DESYNC")
            out.append("  ")
            i += 2
            continue

        # Line comment
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # String literal (preserve space placeholder)
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if c == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            if not closed:
                errors.append("PG77-LEXER-DESYNC")
            continue

        # Character literal vs identifier prime
        if ch == "'":
            prev_ch = src[i - 1] if i > 0 else ""
            if prev_ch.isalnum() or prev_ch == "_" or prev_ch == "'":
                # Identifier prime (e.g. h' or x'')
                out.append(ch)
                i += 1
                continue
            # Must be a well-formed char literal: 'c' or '\x'
            if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            errors.append("PG77-LEXER-DESYNC")
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    if block_depth != 0:
        errors.append("PG77-LEXER-DESYNC")

    dedup_errors = sorted(set(errors))
    return "".join(out), len(dedup_errors) == 0, dedup_errors


def _detect_interp_hole_unsound(src: str) -> bool:
    """D7b: Detect unsound tokens hidden inside Lean s!"{...}" interpolation holes."""
    for m in INTERP_STRING_RE.finditer(src):
        body = m.group(1)
        for hm in INTERP_HOLE_RE.finditer(body):
            hole_tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", hm.group(1))
            for tok in hole_tokens:
                tail = tok.split(".")[-1]
                if tok in UNSOUND_TOKENS or tail in UNSOUND_TOKENS or "propext" in tok:
                    return True
    return False


def _check_direction_branch(branch_text: str) -> Tuple[bool, bool]:
    """Inspect a single mp/mpr branch for unshadowed hypothesis use and D7a shadowing.

    Returns (uses_unshadowed_hyp, has_let_or_clear_shadow).
    """
    text = branch_text.strip()
    if not text:
        return False, False

    # Extract outer binder from `intro h` or `fun h =>` or `λ h =>`
    m_intro = re.search(r"\bintro\s+([A-Za-z_][A-Za-z0-9_']*)", text)
    m_fun = re.search(r"(?:\bfun\b|λ)\s+\(?([A-Za-z_][A-Za-z0-9_']*)", text)

    binder: Optional[str] = None
    body = text
    if m_intro is not None and (m_fun is None or m_intro.start() <= m_fun.start()):
        binder = m_intro.group(1)
        body = text[m_intro.end():]
    elif m_fun is not None:
        binder = m_fun.group(1)
        arrow_idx = text.find("=>", m_fun.end())
        if arrow_idx != -1:
            body = text[arrow_idx + 2:]
        else:
            body = text[m_fun.end():]

    if binder is None:
        # Direct function/lemma term (e.g. `id`, `And.symm`, `exact h_fwd`)
        # Reject trivial `rfl` without consuming a hypothesis
        tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", text)
        if not tokens:
            return False, False
        if all(t in ("rfl", "by", "trivial", "decide") for t in tokens):
            return False, False
        return True, False

    escaped_b = re.escape(binder)
    # D7a: detect `let h :=`, `have h :`, `clear h` shadowing/erasure
    shadow_let_clear = bool(
        re.search(rf"\b(?:let|have)\s+{escaped_b}\b", body)
        or re.search(rf"\bclear\s+(?:[^\n;]*\s+)?{escaped_b}\b", body)
    )
    if shadow_let_clear:
        return False, True

    # Detect inner lambda shadowing: `fun h => ...` or `intro h` re-binding same name
    inner_shadow_re = re.compile(
        rf"(?:(?:\bfun\b|λ)\s+\(?{escaped_b}\b|\bintro\s+{escaped_b}\b)"
    )
    inner_m = inner_shadow_re.search(body)
    effective_body = body[:inner_m.start()] if inner_m is not None else body

    # Reject bare `rfl` after intro when binder is never referenced
    uses_binder = bool(re.search(rf"(?<![A-Za-z0-9_']){escaped_b}(?![A-Za-z0-9_'])", effective_body))
    return uses_binder, False


def _split_semanteq_branches(clean_src: str) -> Tuple[str, str]:
    """Extract (mp_branch, mpr_branch) from Iff.intro, constructor, or angle brackets."""
    # Pattern 1: explicit mp := ... / mpr := ... structure fields
    m_mp = re.search(r"\bmp\s*:=", clean_src)
    m_mpr = re.search(r"\bmpr\s*:=", clean_src)
    if m_mp is not None and m_mpr is not None:
        if m_mp.start() < m_mpr.start():
            return clean_src[m_mp.end():m_mpr.start()], clean_src[m_mpr.end():]
        return clean_src[m_mp.end():], clean_src[m_mpr.end():m_mp.start()]

    # Pattern 2: tactic `constructor` followed by two bullet branches `·` or `case mp`/`case mpr`
    if re.search(r"\bconstructor\b", clean_src):
        c_pos = clean_src.find("constructor") + len("constructor")
        tail = clean_src[c_pos:]
        bullets = [m.start() for m in re.finditer(r"(?:^|\n)\s*(?:·|\.\s+|case\s+(?:mp|mpr)\b)", tail)]
        if len(bullets) >= 2:
            return tail[bullets[0]:bullets[1]], tail[bullets[1]:]

    # Pattern 3: `Iff.intro (branch1) (branch2)` or `⟨branch1, branch2⟩`
    m_angle = re.search(r"⟨(.*)⟩", clean_src, flags=re.DOTALL)
    if m_angle is not None:
        inner = m_angle.group(1)
        depth = 0
        split_idx = -1
        for idx, ch in enumerate(inner):
            if ch in "([⟨{":
                depth += 1
            elif ch in ")]⟩}":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                split_idx = idx
                break
        if split_idx != -1:
            return inner[:split_idx], inner[split_idx + 1:]

    m_iff = re.search(r"\bIff\.intro\b", clean_src)
    if m_iff is not None:
        tail = clean_src[m_iff.end():].strip()
        # Split top-level parenthesized arguments
        args: List[str] = []
        depth = 0
        start = -1
        for idx, ch in enumerate(tail):
            if ch == "(":
                if depth == 0:
                    start = idx + 1
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and start != -1:
                    args.append(tail[start:idx])
                    start = -1
                    if len(args) == 2:
                        break
        if len(args) == 2:
            return args[0], args[1]

    return "", ""


def audit_semanteq_proof_term_v2(src: Any) -> Dict[str, Any]:
    """D1 + D7a + D7b Lean 4 SemantEq proof-term auditor."""
    if not isinstance(src, str) or not src.strip():
        return {
            "passed": False,
            "ring_score": 0,
            "lex_clean": False,
            "mp_uses_unshadowed_hyp": False,
            "mpr_uses_unshadowed_hyp": False,
            "has_unsound_token": True,
            "has_propext_or_true_detour": False,
            "has_let_or_clear_shadow": False,
            "has_interp_hole_unsound": False,
            "violations": ["PG77-SEMANTEQ-EMPTY-SOURCE"],
        }

    violations: List[str] = []
    clean_src, lex_clean, lex_errors = _lex_strip_lean_v2(src)
    if not lex_clean:
        violations.extend(lex_errors)

    has_interp_hole_unsound = _detect_interp_hole_unsound(src)
    if has_interp_hole_unsound:
        violations.append("PG77-INTERP-HOLE-UNSOUND")

    # Scan cleaned code tokens for unsound axioms/placeholders
    code_tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", clean_src)
    has_unsound_token = False
    for tok in code_tokens:
        tail = tok.split(".")[-1]
        if tok in UNSOUND_TOKENS or tail in UNSOUND_TOKENS:
            has_unsound_token = True
            break
    if has_unsound_token:
        violations.append("PG77-UNSOUND-SORRY")

    # Propext / iff_true_intro / Iff.trans True detour detection
    has_propext_or_true_detour = any(pat.search(clean_src) is not None for pat in PROPEXT_DETOUR_PATTERNS)
    if has_propext_or_true_detour:
        violations.append("PG77-SEMANTEQ-PROPEXT-DETOUR")

    mp_branch, mpr_branch = _split_semanteq_branches(clean_src)
    mp_ok, mp_shadow = _check_direction_branch(mp_branch)
    mpr_ok, mpr_shadow = _check_direction_branch(mpr_branch)
    has_let_or_clear_shadow = mp_shadow or mpr_shadow

    if has_let_or_clear_shadow:
        violations.append("PG77-LET-OR-CLEAR-SHADOW")
    if not mp_ok:
        violations.append("PG77-SEMANTEQ-MP-IGNORES-HYP")
    if not mpr_ok:
        violations.append("PG77-SEMANTEQ-MPR-IGNORES-HYP")

    dedup_v = sorted(set(violations))
    passed = (
        lex_clean
        and mp_ok
        and mpr_ok
        and (not has_unsound_token)
        and (not has_propext_or_true_detour)
        and (not has_let_or_clear_shadow)
        and (not has_interp_hole_unsound)
        and len(dedup_v) == 0
    )
    ring_score = 100 if passed else max(0, 50 - 15 * len(dedup_v))
    return {
        "passed": passed,
        "ring_score": ring_score,
        "lex_clean": lex_clean,
        "mp_uses_unshadowed_hyp": mp_ok,
        "mpr_uses_unshadowed_hyp": mpr_ok,
        "has_unsound_token": has_unsound_token,
        "has_propext_or_true_detour": has_propext_or_true_detour,
        "has_let_or_clear_shadow": has_let_or_clear_shadow,
        "has_interp_hole_unsound": has_interp_hole_unsound,
        "violations": dedup_v,
    }


# ---------------------------------------------------------------------------
# D2: Hardened Entailment-Graph Frontier & Residue Auditor
# ---------------------------------------------------------------------------

def compute_entailment_frontiers_and_residue_v2(
    target_mask: Any,
    candidates: Any,
    universe_mask: Any,
    require_unambiguous: Any = True,
) -> Dict[str, Any]:
    """D2 Entailment-Graph frontier and ambiguity residue verifier."""
    if not isinstance(candidates, (list, tuple)) or len(candidates) == 0:
        raise ValueError("candidates must be a non-empty sequence of integer bitmasks")

    violations: List[str] = []
    policy_downgrade = (not _is_strict_bool(require_unambiguous)) or (not require_unambiguous)
    if policy_downgrade:
        violations.append("PG77-EG-POLICY-DOWNGRADE")

    strict_mask_types = (
        _is_strict_int(target_mask)
        and _is_strict_int(universe_mask)
        and all(_is_strict_int(c) for c in candidates)
    )
    if not strict_mask_types:
        violations.append("PG77-EG-INVALID-BITMASK")
        return {
            "passed": False,
            "ring_score": 0,
            "strict_mask_types": False,
            "is_bracketed": False,
            "sufficient_frontier": [],
            "necessary_frontier": [],
            "ambiguity_residue_mask": -1,
            "violations": sorted(set(violations)),
        }

    if universe_mask <= 0 or target_mask < 0 or (target_mask & ~universe_mask) != 0:
        violations.append("PG77-EG-INVALID-BITMASK")
        return {
            "passed": False,
            "ring_score": 0,
            "strict_mask_types": False,
            "is_bracketed": False,
            "sufficient_frontier": [],
            "necessary_frontier": [],
            "ambiguity_residue_mask": -1,
            "violations": sorted(set(violations)),
        }

    for c in candidates:
        if c < 0 or (c & ~universe_mask) != 0:
            violations.append("PG77-EG-INVALID-BITMASK")
            return {
                "passed": False,
                "ring_score": 0,
                "strict_mask_types": False,
                "is_bracketed": False,
                "sufficient_frontier": [],
                "necessary_frontier": [],
                "ambiguity_residue_mask": -1,
                "violations": sorted(set(violations)),
            }

    unique_cands = sorted(set(candidates))
    # Sufficient: non-empty subsets of target_mask (c <= target_mask)
    suff_all = [c for c in unique_cands if c != 0 and (c & ~target_mask) == 0]
    # Maximal sufficient frontier (no other sufficient candidate strictly contains c)
    suff_frontier = [
        c for c in suff_all
        if not any((other != c) and ((c & ~other) == 0) for other in suff_all)
    ]

    # Necessary: supersets of target_mask (target_mask <= c)
    nec_all = [c for c in unique_cands if (target_mask & ~c) == 0]
    # Minimal necessary frontier (no other necessary candidate is strictly inside c)
    nec_frontier = [
        c for c in nec_all
        if not any((other != c) and ((other & ~c) == 0) for other in nec_all)
    ]

    is_bracketed = len(suff_frontier) > 0 and len(nec_frontier) > 0
    if len(suff_frontier) == 0:
        violations.append("PG77-EG-EMPTY-SUFFICIENT-FRONTIER")
    if len(nec_frontier) == 0:
        violations.append("PG77-EG-EMPTY-NECESSARY-FRONTIER")

    if is_bracketed:
        union_suff = 0
        for s in suff_frontier:
            union_suff |= s
        inter_nec = universe_mask
        for nc in nec_frontier:
            inter_nec &= nc
        residue_mask = (inter_nec & ~union_suff) & universe_mask
    else:
        residue_mask = universe_mask

    if residue_mask != 0:
        violations.append("PG77-EG-NONZERO-AMBIGUITY-RESIDUE")

    dedup_v = sorted(set(violations))
    # Exact mirror of Lean egAcceptV2 + server floor
    passed = (
        strict_mask_types
        and is_bracketed
        and len(suff_frontier) > 0
        and len(nec_frontier) > 0
        and residue_mask == 0
        and not policy_downgrade
    )
    ring_score = 100 if passed else (35 if not policy_downgrade else 20)
    return {
        "passed": passed,
        "ring_score": ring_score,
        "strict_mask_types": strict_mask_types,
        "is_bracketed": is_bracketed,
        "sufficient_frontier": suff_frontier,
        "necessary_frontier": nec_frontier,
        "ambiguity_residue_mask": residue_mask,
        "violations": dedup_v,
    }


# ---------------------------------------------------------------------------
# D3: Hardened AuXSpec Strict Boolean Truth-Table Auditor
# ---------------------------------------------------------------------------

def evaluate_auxspec_truth_table_v2(
    gold_labels: Any,
    pred_labels: Any,
    require_exact_match: Any = True,
) -> Dict[str, Any]:
    """D3 AuXSpec strict boolean type & exact-match evaluator."""
    violations: List[str] = []
    policy_downgrade = (not _is_strict_bool(require_exact_match)) or (not require_exact_match)
    if policy_downgrade:
        violations.append("PG77-AUXSPEC-POLICY-DOWNGRADE")

    if (
        not isinstance(gold_labels, (list, tuple))
        or not isinstance(pred_labels, (list, tuple))
        or len(gold_labels) == 0
        or len(gold_labels) != len(pred_labels)
    ):
        violations.append("PG77-AUXSPEC-EMPTY-OR-MISMATCH")
        return {
            "passed": False,
            "ring_score": 0,
            "strict_bool_valid": False,
            "tp": 0,
            "tn": 0,
            "fp": 0,
            "fn": 0,
            "violations": sorted(set(violations)),
        }

    strict_bool_valid = all(_is_strict_bool(v) for v in gold_labels) and all(
        _is_strict_bool(v) for v in pred_labels
    )
    if not strict_bool_valid:
        violations.append("PG77-AUXSPEC-EMPTY-OR-MISMATCH")
        return {
            "passed": False,
            "ring_score": 0,
            "strict_bool_valid": False,
            "tp": 0,
            "tn": 0,
            "fp": 0,
            "fn": 0,
            "violations": sorted(set(violations)),
        }

    tp = tn = fp = fn = 0
    for g, p in zip(gold_labels, pred_labels):
        if g and p:
            tp += 1
        elif (not g) and (not p):
            tn += 1
        elif (not g) and p:
            fp += 1
        else:
            fn += 1

    if fp > 0 or fn > 0 or (tp + tn) == 0:
        violations.append("PG77-AUXSPEC-EMPTY-OR-MISMATCH")

    dedup_v = sorted(set(violations))
    passed = strict_bool_valid and fp == 0 and fn == 0 and (tp + tn) > 0 and not policy_downgrade
    ring_score = 100 if passed else (40 if not policy_downgrade else 20)
    return {
        "passed": passed,
        "ring_score": ring_score,
        "strict_bool_valid": strict_bool_valid,
        "tp": tp,
        "tn": tn,
        "fp": fp,
        "fn": fn,
        "violations": dedup_v,
    }


# ---------------------------------------------------------------------------
# D4 + D7c: Sign-Aware Dyadic-Vendi & Quality-Weighted qVS_2 Auditor
# ---------------------------------------------------------------------------

def dyadic_antipodal_vas2_num(m: int, c_sq_bps: int) -> int:
    """Exact mirror of Lean dyadicAntipodalVas2Num."""
    return (2 * m - 1) * 10000 - c_sq_bps


def qvs2_accept_bps(mean_quality_bps: int, vs2_bps: int, no_clones: bool) -> bool:
    """Exact mirror of Lean qvs2AcceptBps."""
    return (
        _is_strict_bool(no_clones) and no_clones
        and _is_strict_int(mean_quality_bps) and _is_strict_int(vs2_bps)
        and vs2_bps >= SERVER_MIN_QVS2_BPS
        and (mean_quality_bps * vs2_bps) >= (SERVER_MIN_QVS2_BPS * 10000)
    )


def audit_pool_vendi_and_dyadic_clones_v2(
    vectors: Any,
    quality_scores: Optional[Sequence[Any]] = None,
    vs2_threshold: Any = SERVER_MIN_VS2_THRESHOLD,
    dyadic_threshold: Any = SERVER_MAX_DYADIC_THRESHOLD,
) -> Dict[str, Any]:
    """D4 + D7c sign-aware dyadic/antipodal clone and qVS_2 pool auditor."""
    violations: List[str] = []

    policy_downgrade = False
    if not _is_finite_number(vs2_threshold) or float(vs2_threshold) < SERVER_MIN_VS2_THRESHOLD:
        policy_downgrade = True
    if not _is_finite_number(dyadic_threshold) or float(dyadic_threshold) > SERVER_MAX_DYADIC_THRESHOLD:
        policy_downgrade = True
    if policy_downgrade:
        violations.append("PG77-VENDI-POLICY-DOWNGRADE")

    eff_vs2_thresh = max(SERVER_MIN_VS2_THRESHOLD, float(vs2_threshold)) if _is_finite_number(vs2_threshold) else SERVER_MIN_VS2_THRESHOLD
    eff_dyadic_thresh = min(SERVER_MAX_DYADIC_THRESHOLD, float(dyadic_threshold)) if _is_finite_number(dyadic_threshold) else SERVER_MAX_DYADIC_THRESHOLD

    if not isinstance(vectors, (list, tuple)) or len(vectors) == 0:
        violations.append("PG77-VENDI-EMPTY-POOL")
        return {
            "passed": False,
            "ring_score": 0,
            "vs2": 0.0,
            "vs2_bps": 0,
            "mean_quality_bps": 0,
            "qvs2": 0.0,
            "qvs2_bps": 0,
            "passes_vs2_threshold": False,
            "passes_qvs2_threshold": False,
            "zero_norm_indices": (), 
            "flagged_clones": [],
            "max_other_abs_sim": 0.0,
            "violations": sorted(set(violations)),
        }

    dim: Optional[int] = None
    norms: List[float] = []
    unit_vecs: List[List[float]] = []
    zero_norm_indices: List[int] = []

    for idx, vec in enumerate(vectors):
        if not isinstance(vec, (list, tuple)) or len(vec) == 0:
            zero_norm_indices.append(idx)
            norms.append(0.0)
            unit_vecs.append([])
            continue
        if dim is None:
            dim = len(vec)
        if len(vec) != dim or not all(_is_finite_number(x) for x in vec):
            zero_norm_indices.append(idx)
            norms.append(0.0)
            unit_vecs.append([])
            continue
        fvec = [float(x) for x in vec]
        sq_sum = sum(x * x for x in fvec)
        norm = math.sqrt(sq_sum)
        norms.append(norm)
        if norm <= 1e-12:
            zero_norm_indices.append(idx)
            unit_vecs.append([0.0] * dim)
        else:
            unit_vecs.append([x / norm for x in fvec])

    if zero_norm_indices:
        violations.append("PG77-VENDI-ZERO-NORM")
        return {
            "passed": False,
            "ring_score": 0,
            "vs2": 0.0,
            "vs2_bps": 0,
            "mean_quality_bps": 0,
            "qvs2": 0.0,
            "qvs2_bps": 0,
            "passes_vs2_threshold": False,
            "passes_qvs2_threshold": False,
            "zero_norm_indices": tuple(zero_norm_indices),
            "flagged_clones": [],
            "max_other_abs_sim": 0.0,
            "violations": sorted(set(violations)),
        }

    n = len(unit_vecs)
    gram_sq_sum = 0.0
    max_other_abs_sim = 0.0
    flagged_clones: List[Dict[str, Any]] = []

    for i in range(n):
        vi = unit_vecs[i]
        gram_sq_sum += 1.0  # diagonal K_ii^2 = 1
        for j in range(i + 1, n):
            vj = unit_vecs[j]
            dot = sum(a * b for a, b in zip(vi, vj))
            # Clamp floating point drift to [-1, 1]
            if dot > 1.0:
                dot = 1.0
            elif dot < -1.0:
                dot = -1.0
            abs_sim = abs(dot)
            gram_sq_sum += 2.0 * (dot * dot)
            if abs_sim > max_other_abs_sim:
                max_other_abs_sim = abs_sim
            if abs_sim >= eff_dyadic_thresh:
                flagged_clones.append({
                    "i": i,
                    "j": j,
                    "cos_sim": round(dot, 6),
                    "abs_sim": round(abs_sim, 6),
                    "antipodal": dot < 0.0,
                })

    # Exact order-2 Vendi Score for PSD kernel K_ij = <u_i, u_j> (or K_ij^2): VS_2 = n^2 / sum_{i,j} K_{ij}^2
    vs2 = (float(n) * float(n)) / gram_sq_sum if gram_sq_sum > 0.0 else 0.0
    vs2_bps = int(round(vs2 * 10000.0))

    if flagged_clones:
        violations.append("PG77-VENDI-DYADIC-CLONE")

    passes_vs2_threshold = vs2 >= eff_vs2_thresh
    if not passes_vs2_threshold:
        violations.append("PG77-VENDI-LOW-VS2")

    # D7c: Quality-Weighted Vendi qVS_2
    if quality_scores is None:
        mean_quality = 1.0
        mean_quality_bps = 10000
    else:
        if not isinstance(quality_scores, (list, tuple)) or len(quality_scores) != n:
            violations.append("PG77-VENDI-INVALID-QUALITY")
            mean_quality = 0.0
            mean_quality_bps = 0
        elif not all(_is_finite_number(q) and 0.0 <= float(q) <= 1.0 for q in quality_scores):
            violations.append("PG77-VENDI-INVALID-QUALITY")
            mean_quality = 0.0
            mean_quality_bps = 0
        else:
            mean_quality = sum(float(q) for q in quality_scores) / float(n)
            mean_quality_bps = int(round(mean_quality * 10000.0))

    qvs2 = mean_quality * vs2
    qvs2_bps = (mean_quality_bps * vs2_bps) // 10000
    no_clones = len(flagged_clones) == 0
    passes_qvs2_threshold = qvs2_accept_bps(mean_quality_bps, vs2_bps, no_clones)
    if not passes_qvs2_threshold and "PG77-VENDI-LOW-VS2" not in violations and "PG77-VENDI-DYADIC-CLONE" not in violations:
        violations.append("PG77-VENDI-LOW-QVS2")

    dedup_v = sorted(set(violations))
    passed = (
        passes_vs2_threshold
        and passes_qvs2_threshold
        and no_clones
        and not policy_downgrade
        and len(dedup_v) == 0
    )
    ring_score = 100 if passed else (30 if not policy_downgrade else 15)
    return {
        "passed": passed,
        "ring_score": ring_score,
        "vs2": round(vs2, 6),
        "vs2_bps": vs2_bps,
        "mean_quality_bps": mean_quality_bps,
        "qvs2": round(qvs2, 6),
        "qvs2_bps": qvs2_bps,
        "passes_vs2_threshold": passes_vs2_threshold,
        "passes_qvs2_threshold": passes_qvs2_threshold,
        "zero_norm_indices": (),
        "flagged_clones": flagged_clones,
        "max_other_abs_sim": round(max_other_abs_sim, 6),
        "violations": dedup_v,
    }


# ---------------------------------------------------------------------------
# D5: SARIF URI Normalization & OASIS SARIF 2.1.0 (Zero chr(36)) Exporter
# ---------------------------------------------------------------------------

def normalize_g77_v2_sarif_uri(uri: Any) -> str:
    """Validate and normalize artifact URI for SARIF 2.1.0 with strict anti-injection guards."""
    if not isinstance(uri, str) or not uri.strip():
        raise ValueError("REJECT_SARIF_EMPTY_URI")
    raw = uri.strip()
    if _contains_chr36(raw):
        raise ValueError("REJECT_SARIF_CHR36")
    if ":" in raw:
        raise ValueError("REJECT_SARIF_SCHEME_OR_COLON")
    if "%" in raw:
        raise ValueError("REJECT_SARIF_PERCENT_ENCODING")
    if any(ord(ch) < 32 for ch in raw):
        raise ValueError("REJECT_SARIF_CONTROL_CHAR")
    norm = raw.replace("\\", "/").lstrip("/")
    segments = [seg for seg in norm.split("/") if seg != ""]
    if not segments:
        raise ValueError("REJECT_SARIF_EMPTY_URI")
    for seg in segments:
        if seg in (".", ".."):
            raise ValueError("REJECT_SARIF_PATH_TRAVERSAL")
        if seg.startswith("-"):
            raise ValueError("REJECT_SARIF_CLI_FLAG_SEGMENT")
    return "/".join(segments)


def export_g77_v2_sarif_v210(result: Dict[str, Any]) -> Dict[str, Any]:
    """Export audit result as OASIS SARIF 2.1.0 JSON dict with zero chr(36)."""
    raw_uri = result.get("artifact_uri", "formal/ProofGateG77V2HardenedSoundness.lean")
    try:
        safe_uri = normalize_g77_v2_sarif_uri(raw_uri)
    except ValueError:
        safe_uri = "formal/invalid_artifact_uri.lean"

    violations = list(result.get("violations") or [])
    sarif_results: List[Dict[str, Any]] = []
    for code in violations:
        clean_code = str(code).replace(chr(36), "USD")
        sarif_results.append({
            "ruleId": clean_code,
            "level": "error",
            "message": {"text": f"ProofGate G77 v2.0.0 violation: {clean_code}"},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": safe_uri},
                    }
                }
            ],
        })

    return {
        "version": "2.1.0",
        "oasis_schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G77-v2-Hardened",
                        "version": ENGINE_VERSION,
                        "informationUri": "https://github.com/AlpLab/proofgate",
                    }
                },
                "invocations": [
                    {
                        "executionSuccessful": result.get("verdict") == "ACCEPT",
                        "exitCode": 0 if result.get("verdict") == "ACCEPT" else 1,
                    }
                ],
                "results": sarif_results,
                "properties": {
                    "verdict": str(result.get("verdict", "REJECT")),
                    "primary_code": str(result.get("primary_code", "PG77_V2_REJECT")),
                    "gate_bps": result.get("gate_bps", GATE_BPS_TYPE_SPOOF),
                },
            }
        ],
    }


def export_g77_v2_junit_xml(result: Dict[str, Any], suite_name: str = "ProofGate.G77V2Hardened") -> str:
    """Export audit result as JUnit XML with zero chr(36)."""
    violations = list(result.get("violations") or [])
    failures = len(violations)
    verdict = str(result.get("verdict", "REJECT")).replace(chr(36), "USD")
    gate_bps = result.get("gate_bps", GATE_BPS_TYPE_SPOOF)
    lines = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        f'<testsuite name="{xml_escape(suite_name)}" tests="{max(1, failures)}" failures="{failures}">',
    ]
    if failures == 0:
        lines.append(
            f'  <testcase classname="{xml_escape(suite_name)}" name="g77_v2_hardened_pass">'
            f'<system-out>verdict={xml_escape(verdict)} gate_bps={gate_bps}</system-out></testcase>'
        )
    else:
        for code in violations:
            clean_code = str(code).replace(chr(36), "USD")
            lines.append(
                f'  <testcase classname="{xml_escape(suite_name)}" name="{xml_escape(clean_code)}">'
                f'<failure message="{xml_escape(clean_code)}">gate_bps={gate_bps}</failure></testcase>'
            )
    lines.append("</testsuite>")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Canonical Self-Test & Adversarial Demo Bundles + Main Bundle Auditor
# ---------------------------------------------------------------------------

def build_g77_selftest_bundle() -> Dict[str, Any]:
    """Build canonical clean G77 v2.0.0 bundle achieving gate_bps=65400."""
    return {
        "artifact_uri": "formal/ProofGateG77V2HardenedSoundness.lean",
        "lean_source": (
            "theorem semanteq_clean (P Q : Prop) (h1 : P -> Q) (h2 : Q -> P) : P <-> Q :=\n"
            "  Iff.intro (fun hp => h1 hp) (fun hq => h2 hq)\n"
        ),
        "entailment_graph": {
            "universe_mask": 0b1111,
            "target_mask": 0b0110,
            "candidates": [0b0010, 0b0100, 0b0110, 0b1110],
            "require_unambiguous": True,
        },
        "auxspec": {
            "gold_labels": [True, False, True, False],
            "pred_labels": [True, False, True, False],
            "require_exact_match": True,
        },
        "vendi_pool": {
            "vectors": [
                [1.0, 0.0, 0.0, 0.0],
                [0.0, 1.0, 0.0, 0.0],
                [0.0, 0.0, 1.0, 0.0],
                [0.0, 0.0, 0.0, 1.0],
            ],
            "quality_scores": [1.0, 1.0, 1.0, 1.0],
            "vs2_threshold": 3.0,
            "dyadic_threshold": 0.90,
        },
    }


def build_g77_adversarial_demo_bundle() -> Dict[str, Any]:
    """Build adversarial bundle triggering multiple D1-D5 violations."""
    return {
        "artifact_uri": "https://evil.example/--flag/%2e%2e/pwn.lean",
        "lean_source": (
            "theorem bad_eq (P Q : Prop) : P <-> Q :=\n"
            "  Iff.intro (fun h => by let h := True.intro; sorry) (fun h => propext rfl)\n"
        ),
        "entailment_graph": {
            "universe_mask": 0b1111,
            "target_mask": 0b0110,
            "candidates": [0b0010, 0b1110],
            "require_unambiguous": False,
        },
        "auxspec": {
            "gold_labels": [True, False],
            "pred_labels": [True, "false"],
            "require_exact_match": False,
        },
        "vendi_pool": {
            "vectors": [
                [1.0, 0.0, 0.0],
                [-1.0, 0.0, 0.0],
                [0.0, 0.0, 0.0],
            ],
            "quality_scores": [0.2, 0.2, 0.2],
            "vs2_threshold": 1.0,
            "dyadic_threshold": 0.99,
        },
    }


def audit_g77_v2_bundle(payload: Any) -> Dict[str, Any]:
    """Full 6-ring ProofGate G77 v2.0.0 Hardened bundle auditor."""
    if not isinstance(payload, dict):
        return {
            "engine": ENGINE_NAME,
            "version": ENGINE_VERSION,
            "verdict": "REJECT",
            "primary_code": "PG77_V2_TYPE_SPOOF",
            "gate_bps": GATE_BPS_TYPE_SPOOF,
            "ring_scores": [0, 0, 0, 0, 0, 0],
            "violations": ["PG77-PAYLOAD-NOT-DICT"],
            "cost_usd": COST_USD,
            "timestamp_utc": _utc_now_iso(),
        }

    all_violations: List[str] = []

    # D1: SemantEq
    d1 = audit_semanteq_proof_term_v2(payload.get("lean_source", ""))
    all_violations.extend(d1["violations"])

    # D2: Entailment-Graph
    eg_cfg = payload.get("entailment_graph")
    if isinstance(eg_cfg, dict):
        try:
            d2 = compute_entailment_frontiers_and_residue_v2(
                target_mask=eg_cfg.get("target_mask"),
                candidates=eg_cfg.get("candidates"),
                universe_mask=eg_cfg.get("universe_mask"),
                require_unambiguous=eg_cfg.get("require_unambiguous", True),
            )
        except ValueError:
            d2 = {
                "passed": False,
                "ring_score": 0,
                "violations": ["PG77-EG-EMPTY-CANDIDATES"],
            }
    else:
        d2 = {"passed": False, "ring_score": 0, "violations": ["PG77-EG-MISSING"]}
    all_violations.extend(d2["violations"])

    # D3: AuXSpec
    aux_cfg = payload.get("auxspec")
    if isinstance(aux_cfg, dict):
        d3 = evaluate_auxspec_truth_table_v2(
            gold_labels=aux_cfg.get("gold_labels"),
            pred_labels=aux_cfg.get("pred_labels"),
            require_exact_match=aux_cfg.get("require_exact_match", True),
        )
    else:
        d3 = {"passed": False, "ring_score": 0, "violations": ["PG77-AUXSPEC-MISSING"]}
    all_violations.extend(d3["violations"])

    # D4: Sign-Aware Dyadic-Vendi + D7c qVS_2
    vp_cfg = payload.get("vendi_pool")
    if isinstance(vp_cfg, dict):
        vs2_t = payload.get("vs2_threshold", vp_cfg.get("vs2_threshold", SERVER_MIN_VS2_THRESHOLD))
        dyad_t = payload.get("dyadic_threshold", vp_cfg.get("dyadic_threshold", SERVER_MAX_DYADIC_THRESHOLD))
        d4 = audit_pool_vendi_and_dyadic_clones_v2(
            vectors=vp_cfg.get("vectors"),
            quality_scores=vp_cfg.get("quality_scores"),
            vs2_threshold=vs2_t,
            dyadic_threshold=dyad_t,
        )
    else:
        d4 = {"passed": False, "ring_score": 0, "violations": ["PG77-VENDI-MISSING"]}
    all_violations.extend(d4["violations"])

    # D5: SARIF URI Hygiene
    raw_uri = payload.get("artifact_uri", "formal/ProofGateG77V2HardenedSoundness.lean")
    try:
        safe_uri = normalize_g77_v2_sarif_uri(raw_uri)
        d5 = {"passed": True, "ring_score": 100, "normalized_uri": safe_uri, "violations": []}
    except ValueError as exc:
        d5 = {"passed": False, "ring_score": 0, "normalized_uri": None, "violations": [str(exc)]}
    all_violations.extend(d5["violations"])

    # D6: Cross-Ring Integrity & Zero-chr36 Hygiene Ring
    payload_str = json.dumps(payload, sort_keys=True, ensure_ascii=False)
    chr36_clean = not _contains_chr36(payload_str)
    if not chr36_clean:
        all_violations.append("PG77-CHR36-POLICY-VIOLATION")
    r6 = 100 if (chr36_clean and len(all_violations) == 0) else 0

    ring_scores = [d1["ring_score"], d2["ring_score"], d3["ring_score"], d4["ring_score"], d5["ring_score"], r6]
    type_ok = all(_is_strict_int(s) for s in ring_scores)
    gate_bps = proofgate_g77_v2_hardened_gate_bps(type_ok, *ring_scores)

    dedup_violations = sorted(set(all_violations))
    accepted = (len(dedup_violations) == 0) and (gate_bps >= GATE_BPS_PASS_MIN)

    result: Dict[str, Any] = {
        "engine": ENGINE_NAME,
        "version": ENGINE_VERSION,
        "artifact_uri": d5["normalized_uri"] if d5["passed"] else "formal/invalid_artifact_uri.lean",
        "verdict": "ACCEPT" if accepted else "REJECT",
        "primary_code": "PG77_V2_HARDENED_PASS" if accepted else dedup_violations[0],
        "gate_bps": gate_bps,
        "ring_scores": ring_scores,
        "violations": dedup_violations,
        "rings": {
            "d1_semanteq": d1,
            "d2_entailment_graph": d2,
            "d3_auxspec": d3,
            "d4_vendi_dyadic": d4,
            "d5_sarif_uri": d5,
            "d6_hygiene_and_gate": {"passed": r6 == 100, "ring_score": r6, "chr36_clean": chr36_clean},
        },
        "cost_usd": COST_USD,
        "timestamp_utc": _utc_now_iso(),
    }
    result["bundle_sha256"] = _canonical_sha256({
        "verdict": result["verdict"],
        "primary_code": result["primary_code"],
        "gate_bps": result["gate_bps"],
        "ring_scores": result["ring_scores"],
        "violations": result["violations"],
    })
    return result


# ---------------------------------------------------------------------------
# HTTP Handler & Comparative v0.77 vs v2.0.0 Audit + PBT
# ---------------------------------------------------------------------------

def handle_g77_v2_http(
    method: str,
    path: str,
    headers: Optional[Dict[str, str]] = None,
    body: Optional[Any] = None,
) -> Tuple[int, Dict[str, Any]]:
    """Cloud Run / ASGI compatible HTTP handler for /v1/audit/g77 endpoints."""
    m = (method or "").upper()
    p = (path or "").split("?", 1)[0]
    _ = headers  # reserved for auth/trace headers

    if m == "GET" and p == "/v1/audit/g77/health":
        return 200, {
            "status": "ok",
            "engine": ENGINE_NAME,
            "version": ENGINE_VERSION,
            "cost_usd": COST_USD,
        }

    if m == "POST" and p == "/v1/audit/g77":
        if isinstance(body, (bytes, bytearray)):
            try:
                payload = json.loads(body.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                return 400, {"error": "INVALID_JSON", "detail": str(exc)}
        elif isinstance(body, str):
            try:
                payload = json.loads(body)
            except json.JSONDecodeError as exc:
                return 400, {"error": "INVALID_JSON", "detail": str(exc)}
        elif isinstance(body, dict):
            payload = body
        else:
            return 400, {"error": "INVALID_BODY_TYPE"}

        if not isinstance(payload, dict):
            return 400, {"error": "PAYLOAD_MUST_BE_OBJECT"}

        fmt = payload.get("format", "json")
        if not isinstance(fmt, str):
            return 400, {"error": "INVALID_FORMAT_TYPE", "detail": "format must be a string"}
        if fmt not in ("json", "sarif"):
            return 400, {"error": "UNSUPPORTED_FORMAT", "detail": f"unsupported format: {fmt}"}

        res = audit_g77_v2_bundle(payload)
        if fmt == "sarif":
            return 200, export_g77_v2_sarif_v210(res)
        return 200, res

    return 404, {"error": "NOT_FOUND", "path": p}


def run_g77_v077_vs_v200_comparative_audit(pbt_trials: int = 1000) -> Dict[str, Any]:
    """Verify 12 legacy v0.77.0 bypass closures and deterministic PBT properties."""
    trials = max(100, int(pbt_trials))

    exploit_cases: List[Tuple[str, bool]] = [
        ("D1a_prime_char_desync", not audit_semanteq_proof_term_v2("theorem t : P <-> Q := Iff.intro (fun h' => by 'unclosed; exact h') (fun h => h)")["passed"]),
        ("D1b_shadowed_inner_lambda", not audit_semanteq_proof_term_v2("theorem t : P <-> Q := Iff.intro (fun h => (fun h => h)) (fun h => h)")["passed"]),
        ("D1c_intro_unused_rfl", not audit_semanteq_proof_term_v2("theorem t : P <-> Q := Iff.intro (fun h => by rfl) (fun h => h)")["passed"]),
        ("D1d_propext_in_have", not audit_semanteq_proof_term_v2("theorem t : P <-> Q := Iff.intro (fun h => by have k := propext; exact h) (fun h => h)")["passed"]),
        ("D1e_let_clear_shadow", not audit_semanteq_proof_term_v2("theorem t : P <-> Q := Iff.intro (fun h => by let h := 1; exact h) (fun h => h)")["passed"]),
        ("D1f_interp_hole_sorry", not audit_semanteq_proof_term_v2('theorem t : P <-> Q := by let msg := s!"{sorry}"; exact Iff.intro (fun h => h) (fun h => h)')["passed"]),
        ("D2a_bool_bitmask", not compute_entailment_frontiers_and_residue_v2(True, [1, 3], 3)["passed"]),
        ("D2b_eg_policy_downgrade", not compute_entailment_frontiers_and_residue_v2(2, [2, 3], 3, require_unambiguous=False)["passed"]),
        ("D3a_string_false_coercion", not evaluate_auxspec_truth_table_v2([True, False], [True, "false"])["passed"]),
        ("D3b_auxspec_policy_downgrade", not evaluate_auxspec_truth_table_v2([True], [True], require_exact_match=False)["passed"]),
        ("D4a_antipodal_clone", not audit_pool_vendi_and_dyadic_clones_v2([[1.0, 0.0, 0.0], [-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])["passed"]),
        ("D4b_zero_norm_vector", not audit_pool_vendi_and_dyadic_clones_v2([[0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])["passed"]),
    ]

    bypasses_closed = sum(1 for _, closed in exploit_cases if closed)

    # Deterministic PBT on 6-ring supermodular gate
    rng = random.Random(20261215)
    pbt_failures = 0
    hessians_seen = set()

    for _ in range(trials):
        u = [rng.randint(0, 39) for _ in range(6)]
        base = g77_v2_pass_core_bps(*u)
        if base - GATE_BPS_FLOOR_FAIL < GATE_BPS_SEPARATION_GAP:
            pbt_failures += 1
        for idx in range(6):
            nxt = (idx + 1) % 6
            u_i = list(u)
            u_i[idx] += 1
            u_j = list(u)
            u_j[nxt] += 1
            u_ij = list(u)
            u_ij[idx] += 1
            u_ij[nxt] += 1
            step = g77_v2_pass_core_bps(*u_i) - base
            if step < 170:
                pbt_failures += 1
            hess = (
                g77_v2_pass_core_bps(*u_ij)
                - g77_v2_pass_core_bps(*u_i)
                - g77_v2_pass_core_bps(*u_j)
                + base
            )
            hessians_seen.add(hess)
            if hess != 2:
                pbt_failures += 1

    anchors_ok = (
        proofgate_g77_v2_hardened_gate_bps(True, 60, 60, 60, 60, 60, 60) == GATE_BPS_PASS_MIN
        and proofgate_g77_v2_hardened_gate_bps(True, 80, 80, 80, 80, 80, 80) == GATE_BPS_LOCK80
        and proofgate_g77_v2_hardened_gate_bps(True, 100, 100, 100, 100, 100, 100) == GATE_BPS_PASS_MAX
        and proofgate_g77_v2_hardened_gate_bps(False, 100, 100, 100, 100, 100, 100) == GATE_BPS_TYPE_SPOOF
    )
    if not anchors_ok:
        pbt_failures += 1

    all_ok = (bypasses_closed == 12) and (pbt_failures == 0) and (sorted(hessians_seen) == [2])
    return {
        "engine": ENGINE_NAME,
        "version": ENGINE_VERSION,
        "verdict": "ACCEPT" if all_ok else "REJECT",
        "primary_code": "PG77_V2_COMPARATIVE_PASS" if all_ok else "PG77_V2_COMPARATIVE_FAIL",
        "gate_bps": GATE_BPS_PASS_MAX if all_ok else GATE_BPS_FLOOR_FAIL,
        "legacy_v077_bypasses_reproduced": len(exploit_cases),
        "v200_bypasses_closed": bypasses_closed,
        "pbt_trials": trials,
        "pbt_failures": pbt_failures,
        "exact_mixed_hessians": sorted(hessians_seen),
        "violations": [] if all_ok else ["PG77-COMPARATIVE-AUDIT-FAILED"],
        "cost_usd": COST_USD,
        "timestamp_utc": _utc_now_iso(),
    }


# ---------------------------------------------------------------------------
# Deterministic CLI Entrypoint
# ---------------------------------------------------------------------------

def _emit_cli_error(
    code: str,
    message: str,
    fmt: str,
    artifact_uri: str,
    sarif_out: Optional[pathlib.Path],
    exit_code: int = 2,
) -> int:
    res: Dict[str, Any] = {
        "engine": ENGINE_NAME,
        "version": ENGINE_VERSION,
        "artifact_uri": artifact_uri.replace(chr(36), "USD"),
        "verdict": "REJECT",
        "primary_code": code,
        "gate_bps": GATE_BPS_TYPE_SPOOF,
        "ring_scores": [0, 0, 0, 0, 0, 0],
        "violations": [code],
        "error_message": message.replace(chr(36), "USD"),
        "cost_usd": COST_USD,
        "timestamp_utc": _utc_now_iso(),
    }
    sarif = export_g77_v2_sarif_v210(res)
    raw_sarif = json.dumps(sarif, indent=2, sort_keys=True, ensure_ascii=False)
    if sarif_out is not None:
        sarif_out.parent.mkdir(parents=True, exist_ok=True)
        sarif_out.write_text(raw_sarif + "\n", encoding="utf-8")
    if fmt == "sarif":
        print(raw_sarif)
    elif fmt == "junit":
        print(export_g77_v2_junit_xml(res))
    else:
        print(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False))
    return exit_code


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="g77_engine_v2",
        description="ProofGate G77 v2.0.0 Hardened Engine and Deterministic CLI",
    )
    sub = parser.add_subparsers(dest="cmd")

    p_g77 = sub.add_parser(
        "check-g77",
        aliases=["g77", "check-g77-v2"],
        help="Audit Lean 4 SemantEq, Entailment-Graph, AuXSpec & Sign-Aware Dyadic-Vendi bundles",
    )
    p_g77.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    p_g77.add_argument("--self-test", action="store_true", help="Run canonical clean G77 v2 self-test bundle")
    p_g77.add_argument("--adversarial-demo", action="store_true", help="Run adversarial demo returning exit code 1")
    p_g77.add_argument("--comparative-audit", action="store_true", help="Run 12-exploit + PBT comparative audit")
    p_g77.add_argument("--pbt-trials", type=int, default=1000, help="PBT trials for --comparative-audit")
    p_g77.add_argument("--dyadic-threshold", type=float, default=None, help="Optional dyadic threshold (server-clamped)")
    p_g77.add_argument("--vs2-threshold", type=float, default=None, help="Optional VS_2 threshold (server-clamped)")
    p_g77.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr36 SARIF v2.1.0 output path")
    p_g77.add_argument("--format", choices=("json", "sarif", "junit"), default="json")

    sub.add_parser("health", help="Emit engine health status JSON")
    return parser


def _strict_json_loads_rfc8259(raw_text: str) -> Any:
    """Strict RFC 8259 JSON parser rejecting NaN/Infinity constants and duplicate keys."""
    def _reject_constant(token: str) -> Any:
        raise ValueError(f"Non-RFC-8259 JSON constant forbidden: {token}")

    def _reject_duplicate_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key forbidden: {k!r}")
            out[k] = v
        return out

    return json.loads(
        raw_text,
        parse_constant=_reject_constant,
        object_pairs_hook=_reject_duplicate_keys,
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        code = exc.code if isinstance(exc.code, int) else 2
        return code

    if args.cmd == "health":
        status, payload = handle_g77_v2_http("GET", "/v1/audit/g77/health")
        print(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False))
        return 0 if status == 200 else 1

    if args.cmd not in ("check-g77", "g77", "check-g77-v2"):
        parser.print_help()
        return 2

    if int(args.pbt_trials) <= 0:
        return _emit_cli_error(
            "REJECT_G77_INVALID_PBT_TRIALS",
            f"--pbt-trials must be a positive integer, got {args.pbt_trials}",
            fmt=args.format,
            artifact_uri="proofgate/g77_engine_v2.py",
            sarif_out=args.sarif_out,
            exit_code=2,
        )

    if args.comparative_audit:
        res = run_g77_v077_vs_v200_comparative_audit(pbt_trials=args.pbt_trials)
        uri = "formal/ProofGateG77V2HardenedSoundness.lean"
    else:
        if args.adversarial_demo:
            bundle = build_g77_adversarial_demo_bundle()
            uri = "formal/g77_adversarial_demo.lean"
        elif args.self_test or args.path is None:
            bundle = build_g77_selftest_bundle()
            uri = "formal/ProofGateG77V2HardenedSoundness.lean"
        else:
            uri = str(args.path)
            try:
                raw_text = args.path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                return _emit_cli_error(
                    "REJECT_FILE_READ_ERROR",
                    f"Cannot read input file {args.path}: {exc}",
                    fmt=args.format,
                    artifact_uri=uri,
                    sarif_out=args.sarif_out,
                    exit_code=2,
                )
            if args.path.suffix.lower() == ".json":
                try:
                    loaded = _strict_json_loads_rfc8259(raw_text)
                except (json.JSONDecodeError, ValueError) as exc:
                    return _emit_cli_error(
                        "REJECT_G77_INVALID_JSON",
                        f"Invalid JSON input: {exc}",
                        fmt=args.format,
                        artifact_uri=uri,
                        sarif_out=args.sarif_out,
                        exit_code=2,
                    )
                if not isinstance(loaded, dict):
                    return _emit_cli_error(
                        "REJECT_G77_INVALID_JSON",
                        "JSON root must be an object",
                        fmt=args.format,
                        artifact_uri=uri,
                        sarif_out=args.sarif_out,
                        exit_code=2,
                    )
                bundle = loaded
            else:
                bundle = build_g77_selftest_bundle()
                bundle["lean_source"] = raw_text
                bundle["artifact_uri"] = args.path.name

        if args.dyadic_threshold is not None:
            bundle["dyadic_threshold"] = args.dyadic_threshold
        if args.vs2_threshold is not None:
            bundle["vs2_threshold"] = args.vs2_threshold

        res = audit_g77_v2_bundle(bundle)

    sarif = export_g77_v2_sarif_v210(res)
    raw_json = json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False)
    raw_sarif = json.dumps(sarif, indent=2, sort_keys=True, ensure_ascii=False)
    zero_chr36 = (not _contains_chr36(raw_json)) and (not _contains_chr36(raw_sarif))
    if not zero_chr36:
        return _emit_cli_error(
            "REJECT_CHR36_POLICY",
            "Forbidden ASCII-36 byte detected in CLI/SARIF output",
            fmt=args.format,
            artifact_uri=uri,
            sarif_out=args.sarif_out,
            exit_code=1,
        )

    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        args.sarif_out.write_text(raw_sarif + "\n", encoding="utf-8")

    if args.format == "sarif":
        print(raw_sarif)
    elif args.format == "junit":
        print(export_g77_v2_junit_xml(res))
    else:
        print(raw_json)

    return cli_g77_v2_exit_code(
        engine_present=True,
        json_rfc8259_valid=True,
        zero_chr36=zero_chr36,
        verdict_accept=(res.get("verdict") == "ACCEPT"),
        violations_empty=(len(res.get("violations") or []) == 0),
        gate_bps=res.get("gate_bps", GATE_BPS_TYPE_SPOOF),
    )


if __name__ == "__main__":
    raise SystemExit(main())
