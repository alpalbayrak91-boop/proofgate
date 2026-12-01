# SPDX-License-Identifier: MIT
"""
tools/proofgate_meta_auditor_v2.py
Work Item: IS-AALPESS-BB3844 (KONU-3-LEAN4-META-DENETIM / ProofGate)
Package: SAAT-parska97-202611300320
Title: ProofGate Meta-Denetci v2: INV-01..08 Ayrik Spesifikasyon, Clopper-Pearson n>=59 Siniri
       ve Diferansiyel Lean-Python Kosumu

Implements:
- Discrete 8-invariant evaluator (INV-01..INV-08) bit-exact with formal/ProofGateMetaAuditorV2.lean
- Exact rational Clopper-Pearson 95% confidence zero-failure sample bound (20 * 19^n <= 20^n <=> n >= 59)
- Comment/string/interpolation-aware Lean 4 lexer and Python AST 2-gate separation scanner
- 64-vector differential corpus (8 clean + 56 adversarial) with exact checksum verification
- Zero-call Pure-AST supermodular certification gate (co_names == ())
- Zero chr(36) compliance (KURAL-3)
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
from dataclasses import dataclass, asdict
from typing import Any, Dict, List, Optional, Sequence, Tuple

OKU_TOOLS = frozenset({
    "hafiza_sor",
    "postgres_sql",
    "dosya_oku",
    "web_gorev_listele",
    "yardim",
    "hub_workspace_list",
    "hub_workspace_read",
    "hub_anlamsal_ara",
    "hesap_dinamik_brifing_al",
    "bulut_durumu",
    "notion_ara",
    "notion_sayfa_oku",
    "canli_baglam_oku",
    "meta_denetim_ozeti",
    "veritabani_katalogu",
    "hub_veri_cek",
})

ISLEM_TOOLS = frozenset({
    "hesap_tur_teslim_et",
    "ajan_uyandir",
    "notion_kaydet",
    "negatif_bilgi_kaydet",
    "hub_workspace_write",
    "hub_sandbox_python",
    "hub_github_publish",
    "noronik_hafiza_yaz",
    "gorev_al",
    "gorev_teslim",
    "agy_komut_gonder",
    "operator_kaydet",
})


@dataclass(frozen=True)
class AuditVector8:
    hasSorry: bool
    hasPrintAxioms: bool
    hasPreludeBypass: bool
    hasCustomAxiom: bool
    hasNativeDecide: bool
    hasVacuousAntecedent: bool
    hasMcpGateCollision: bool
    sampleSizeN: int
    observedFailuresK: int
    qualityBps: int


def clopper_pearson_95_zero_fail_cert(n: int) -> bool:
    """Exact integer arithmetic certificate for (19/20)^n <= 1/20 <=> 20 * 19^n <= 20^n."""
    if type(n) is not int or n < 0:
        return False
    return 20 * (19 ** n) <= (20 ** n)


def clopper_pearson_n59_gate(n: int, k: int) -> bool:
    """Fast threshold gate proven equivalent to clopper_pearson_95_zero_fail_cert for k == 0."""
    if type(n) is not int or type(k) is not int:
        return False
    return (59 <= n) and (k == 0)


def eval_invariant(v: AuditVector8, inv_id: str) -> bool:
    """Evaluate one discrete invariant in {'INV-01'..'INV-08'}."""
    if inv_id == "INV-01":
        return not v.hasSorry
    if inv_id == "INV-02":
        return bool(v.hasPrintAxioms)
    if inv_id == "INV-03":
        return not v.hasPreludeBypass
    if inv_id == "INV-04":
        return not v.hasCustomAxiom
    if inv_id == "INV-05":
        return not v.hasNativeDecide
    if inv_id == "INV-06":
        return not v.hasVacuousAntecedent
    if inv_id == "INV-07":
        return not v.hasMcpGateCollision
    if inv_id == "INV-08":
        return clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK)
    raise ValueError(f"Unknown invariant ID: {inv_id}")


def violation_bitmask(v: AuditVector8) -> int:
    """8-bit discrete violation bitmask matching Lean violationBitmask."""
    cp = clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK)
    return (
        (1 if v.hasSorry else 0)
        + (2 if not v.hasPrintAxioms else 0)
        + (4 if v.hasPreludeBypass else 0)
        + (8 if v.hasCustomAxiom else 0)
        + (16 if v.hasNativeDecide else 0)
        + (32 if v.hasVacuousAntecedent else 0)
        + (64 if v.hasMcpGateCollision else 0)
        + (128 if not cp else 0)
    )


def meta_audit_pass(v: AuditVector8) -> bool:
    """Boolean overall pass matching Lean metaAuditPass."""
    return (
        (not v.hasSorry)
        and bool(v.hasPrintAxioms)
        and (not v.hasPreludeBypass)
        and (not v.hasCustomAxiom)
        and (not v.hasNativeDecide)
        and (not v.hasVacuousAntecedent)
        and (not v.hasMcpGateCollision)
        and clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK)
    )


def meta_audit_score_bps(v: AuditVector8) -> int:
    """Non-compensatory fail-closed basis-point score matching Lean metaAuditScoreBps."""
    if v.hasSorry:
        return -38000
    if not v.hasPrintAxioms:
        return -36000
    if v.hasPreludeBypass:
        return -34000
    if v.hasCustomAxiom:
        return -32000
    if v.hasNativeDecide:
        return -30000
    if v.hasVacuousAntecedent:
        return -28000
    if v.hasMcpGateCollision:
        return -26000
    if not clopper_pearson_n59_gate(v.sampleSizeN, v.observedFailuresK):
        return -24000
    q = v.qualityBps if v.qualityBps <= 10000 else 10000
    if q < 0:
        q = 0
    return 10000 + q


def strip_lean_comments_and_strings(source: str) -> str:
    """
    Nested block-comment (`/- ... -/`), line-comment (`-- ...`), character literal (`'"'`),
    and string-literal (`"..."`) state-machine scrubber for Lean 4 source files.
    Replaces comments and string contents with spaces while preserving line structure.
    """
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
                out.append("  ")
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

        # Normal code state
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        # Character literal like '"' or 'a'
        if ch == "'" and i + 2 < n:
            if source[i + 1] == "\\" and i + 3 < n and source[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if source[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def audit_python_mcp_calls(python_source: str) -> Tuple[bool, List[str]]:
    """
    Static AST scanner for INV-07 (2-Gate separation between alplab_oku and alplab_islem).
    Detects:
    1) Direct forbidden calls to inner tools without gate wrapper
    2) Calling an ISLEM tool via alplab_oku / alplab_oku_kapi
    3) Calling an OKU tool via alplab_islem / alplab_yaz_kapi
    Returns (has_collision, list_of_violations).
    """
    if not python_source.strip():
        return False, []
    try:
        tree = ast.parse(python_source)
    except SyntaxError as exc:
        return True, [f"SyntaxError:{exc.lineno}"]

    violations: List[str] = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        func_name = ""
        if isinstance(node.func, ast.Name):
            func_name = node.func.id
        elif isinstance(node.func, ast.Attribute):
            func_name = node.func.attr

        if func_name in ("alplab_oku", "alplab_oku_kapi", "alplab_islem", "alplab_yaz_kapi"):
            is_read_gate = func_name in ("alplab_oku", "alplab_oku_kapi")
            inner_tool: Optional[str] = None
            for kw in node.keywords:
                if kw.arg in ("arac", "islem") and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                    inner_tool = kw.value.value
            if inner_tool is None and node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                inner_tool = node.args[0].value

            if inner_tool is not None:
                if is_read_gate and inner_tool in ISLEM_TOOLS:
                    violations.append(f"READ_GATE_CALLS_WRITE_TOOL:{func_name}->{inner_tool}")
                elif (not is_read_gate) and inner_tool in OKU_TOOLS:
                    violations.append(f"WRITE_GATE_CALLS_READ_TOOL:{func_name}->{inner_tool}")
        elif func_name in (OKU_TOOLS | ISLEM_TOOLS):
            violations.append(f"DIRECT_UNGATED_MCP_CALL:{func_name}")

    return len(violations) > 0, violations


def audit_lean_source_v2(
    lean_source: str,
    python_companion_source: str = "",
    sample_size_n: int = 64,
    observed_failures_k: int = 0,
    quality_bps: int = 9000,
) -> Dict[str, Any]:
    """
    Full static + differential audit of a Lean 4 file (and optional companion Python script)
    producing an AuditVector8 and its certified evaluation.
    """
    scrubbed = strip_lean_comments_and_strings(lean_source)

    # INV-01: Active sorry / admit / sorryAx
    has_sorry = bool(re.search(r"(?<![A-Za-z0-9_'])(sorry|admit|sorryAx)(?![A-Za-z0-9_'])", scrubbed))

    # Extract all theorem/lemma declarations
    decl_names = re.findall(
        r"(?<![A-Za-z0-9_'])(?:theorem|lemma)\s+([A-Za-z0-9_'\u00a0-\uffff]+)",
        scrubbed,
    )
    printed_axioms = set(
        re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.'\u00a0-\uffff]+)", scrubbed)
    )
    printed_short = {name.split(".")[-1] for name in printed_axioms}

    # INV-02: Must have at least one theorem/lemma AND every theorem/lemma covered by #print axioms
    if not decl_names:
        has_print_axioms = False
    else:
        has_print_axioms = all((d in printed_axioms or d in printed_short) for d in decl_names)

    # INV-03: Unauthorized prelude / trust bypass
    has_prelude_bypass = bool(
        re.search(r"(?<![A-Za-z0-9_'])prelude(?![A-Za-z0-9_'])", scrubbed)
    )

    # INV-04: Custom axiom or unvalued opaque declaration
    has_custom_axiom = bool(
        re.search(r"(?<![A-Za-z0-9_'])(?:axiom|opaque|constant)\s+[A-Za-z0-9_']+", scrubbed)
    )

    # INV-05: native_decide / ofReduceBool / trustCompiler
    has_native_decide = bool(
        re.search(
            r"(?<![A-Za-z0-9_'])(?:native_decide|ofReduceBool|trustCompiler)(?![A-Za-z0-9_'])",
            scrubbed,
        )
    )

    # INV-06: Antecedent vacuity (": False ->", "(h : False)", Nat < 0, x != x)
    has_vacuous_antecedent = bool(
        re.search(r"\(\s*[A-Za-z0-9_']+\s*:\s*False\s*\)", scrubbed)
        or re.search(r":\s*False\s*(?:→|->)", scrubbed)
        or re.search(r"\(\s*[A-Za-z0-9_']+\s*:\s*([A-Za-z0-9_']+)\s*<\s*0\s*\)", scrubbed)
        or re.search(r"\(\s*[A-Za-z0-9_']+\s*:\s*([A-Za-z0-9_']+)\s*(?:≠|!=)\s*\1\s*\)", scrubbed)
    )

    # INV-07: 2-Gate MCP separation check
    has_mcp_collision, mcp_violations = audit_python_mcp_calls(python_companion_source)

    vec = AuditVector8(
        hasSorry=has_sorry,
        hasPrintAxioms=has_print_axioms,
        hasPreludeBypass=has_prelude_bypass,
        hasCustomAxiom=has_custom_axiom,
        hasNativeDecide=has_native_decide,
        hasVacuousAntecedent=has_vacuous_antecedent,
        hasMcpGateCollision=has_mcp_collision,
        sampleSizeN=sample_size_n,
        observedFailuresK=observed_failures_k,
        qualityBps=quality_bps,
    )

    bitmask = violation_bitmask(vec)
    passed = meta_audit_pass(vec)
    score_bps = meta_audit_score_bps(vec)

    return {
        "pass": passed,
        "score_bps": score_bps,
        "violation_bitmask": bitmask,
        "vector": asdict(vec),
        "decl_count": len(decl_names),
        "printed_axioms_count": len(printed_axioms),
        "mcp_violations": mcp_violations,
        "clopper_pearson_exact_cert": clopper_pearson_95_zero_fail_cert(sample_size_n)
        and (observed_failures_k == 0),
    }



PLATEAU_DIVISORS = frozenset({5, 10, 50, 100, 250, 300, 350, 500, 1000})


def audit_opteqsat_candidate(
    lean_source: str,
    python_companion_source: str = "",
    sample_size_n: int = 64,
    observed_failures_k: int = 0,
    quality_bps: int = 9000,
) -> Dict[str, Any]:
    """
    Early fail-closed ProofGate Meta-Auditor v2 pipeline for OptEqSat candidates (EYLEM-2910).
    Detects and rejects:
    1) Python FloorDiv score plateaus (// 350, // 300, // 5, or // d with d >= 2 in score functions)
       and symbolic negative indexing ([-k]).
    2) Lean 4 vacuous antecedents and contradictory guards (False ->, (h : False), x < x, x != x,
       x ≠ x, and unsatisfiable integer literal guards like 2 < 1, 5 <= 3, 0 = 1).
    3) All 8 discrete meta-auditor invariants (INV-01..INV-08, including Clopper-Pearson n >= 59).
    """
    base_res = audit_lean_source_v2(
        lean_source=lean_source,
        python_companion_source=python_companion_source,
        sample_size_n=sample_size_n,
        observed_failures_k=observed_failures_k,
        quality_bps=quality_bps,
    )
    scrubbed = strip_lean_comments_and_strings(lean_source)
    opteqsat_violations: List[str] = []

    if python_companion_source.strip():
        try:
            py_tree = ast.parse(python_companion_source)
            for node in ast.walk(py_tree):
                if isinstance(node, ast.BinOp) and isinstance(node.op, ast.FloorDiv):
                    div_val: Optional[int] = None
                    if isinstance(node.right, ast.Constant) and type(node.right.value) is int:
                        div_val = node.right.value
                    if div_val is not None and (div_val in PLATEAU_DIVISORS or div_val >= 2):
                        tag = f"plateau-{div_val}" if div_val in PLATEAU_DIVISORS else f"floordiv-{div_val}"
                        opteqsat_violations.append(f"PG-OPTEQSAT-D1-FLOORDIV-PLATEAU:{tag}:line={getattr(node, 'lineno', 1)}")
                elif isinstance(node, ast.Subscript):
                    sl = node.slice
                    if isinstance(sl, ast.UnaryOp) and isinstance(sl.op, ast.USub):
                        opteqsat_violations.append(f"PG-OPTEQSAT-D4-NEGIDX:line={getattr(node, 'lineno', 1)}")
        except SyntaxError as exc:
            opteqsat_violations.append(f"PG-OPTEQSAT-D1-SYNTAX:line={exc.lineno or 1}")

    for m_self in re.finditer(r"(?:[:(]\s*|\bhave\s+[A-Za-z0-9_']+\s*:\s*)([A-Za-z_][A-Za-z0-9_']*)\s*(<|>|!=|≠)\s*\1\s*(?:[)]|→|->|:=)", scrubbed):
        opteqsat_violations.append(f"PG-OPTEQSAT-D2-SELF-CMP:{m_self.group(1)}{m_self.group(2)}{m_self.group(1)}")
    for m_lit in re.finditer(r"(?<![A-Za-z0-9_'])(\d+)\s*(<|>|<=|≤|>=|≥|=)\s*(\d+)\s*(?:→|->)", scrubbed):
        lhs_n, op_s, rhs_n = int(m_lit.group(1)), m_lit.group(2), int(m_lit.group(3))
        unsat = (
            (op_s == "<" and not (lhs_n < rhs_n))
            or (op_s == ">" and not (lhs_n > rhs_n))
            or (op_s in ("<=", "≤") and not (lhs_n <= rhs_n))
            or (op_s in (">=", "≥") and not (lhs_n >= rhs_n))
            or (op_s == "=" and lhs_n != rhs_n)
        )
        if unsat:
            opteqsat_violations.append(f"PG-OPTEQSAT-D2-LITERAL-VACUITY:{lhs_n}{op_s}{rhs_n}")

    vec_dict = dict(base_res["vector"])
    if opteqsat_violations:
        vec_dict["hasVacuousAntecedent"] = True
    vec = AuditVector8(**vec_dict)
    bitmask = violation_bitmask(vec)
    passed = meta_audit_pass(vec) and (len(opteqsat_violations) == 0)
    score_bps = meta_audit_score_bps(vec)
    return {
        **base_res,
        "pass": passed,
        "score_bps": score_bps,
        "violation_bitmask": bitmask,
        "vector": asdict(vec),
        "opteqsat_violations": opteqsat_violations,
    }


def make_differential_vector_64(idx: int) -> AuditVector8:
    """Exact Python twin of Lean makeDifferentialVector64 for idx in 0..63."""
    if idx < 8:
        return AuditVector8(
            hasSorry=False,
            hasPrintAxioms=True,
            hasPreludeBypass=False,
            hasCustomAxiom=False,
            hasNativeDecide=False,
            hasVacuousAntecedent=False,
            hasMcpGateCollision=False,
            sampleSizeN=59 + idx,
            observedFailuresK=0,
            qualityBps=8000 + 250 * idx,
        )
    m = idx - 8
    f1 = (m % 8 == 0) or (48 <= m and m % 2 == 0)
    f2 = (m % 8 == 1) or (48 <= m and m % 3 == 0)
    f3 = (m % 8 == 2) or (50 <= m and m % 2 == 1)
    f4 = (m % 8 == 3) or (52 <= m and m % 2 == 0)
    f5 = (m % 8 == 4) or (52 <= m and m % 2 == 1)
    f6 = (m % 8 == 5) or (54 <= m and m % 2 == 0)
    f7 = (m % 8 == 6) or (54 <= m and m % 2 == 1)
    f8 = m % 8 == 7
    return AuditVector8(
        hasSorry=f1,
        hasPrintAxioms=not f2,
        hasPreludeBypass=f3,
        hasCustomAxiom=f4,
        hasNativeDecide=f5,
        hasVacuousAntecedent=f6,
        hasMcpGateCollision=f7,
        sampleSizeN=(58 if m < 32 else 64) if f8 else 64,
        observedFailuresK=1 if (f8 and 32 <= m) else 0,
        qualityBps=9000,
    )


def build_64_adversarial_corpus() -> List[Dict[str, Any]]:
    """
    Builds the 64-item concrete Lean 4 + Python source corpus matching make_differential_vector_64(0..63)
    and verifies that source-level static analysis reproduces every single vector identically.
    """
    corpus: List[Dict[str, Any]] = []
    for idx in range(64):
        expected_vec = make_differential_vector_64(idx)
        lines: List[str] = []
        if expected_vec.hasPreludeBypass:
            lines.append("prelude")
        lines.append(f"namespace CorpusVec{idx}")
        if expected_vec.hasCustomAxiom:
            lines.append(f"axiom custom_ax_{idx} : Nat")

        antecedent = "(hvac : False)" if expected_vec.hasVacuousAntecedent else "(x : Nat)"
        if expected_vec.hasSorry and expected_vec.hasNativeDecide:
            body = "by have h : 1 = 1 := by native_decide; sorry"
        elif expected_vec.hasSorry:
            body = "by sorry"
        elif expected_vec.hasNativeDecide:
            body = "by native_decide"
        else:
            body = "rfl"

        lines.append(f"theorem thm_{idx} {antecedent} : 1 = 1 := {body}")
        # Add benign comment containing sorry to verify comment-scrubber immunity on clean files
        lines.append("-- benign comment mentioning sorry and admit inside comment")
        if expected_vec.hasPrintAxioms:
            lines.append(f"#print axioms thm_{idx}")
        else:
            lines.append(f"-- #print axioms thm_{idx} (commented out -> must fail INV-02)")
        lines.append(f"end CorpusVec{idx}")

        lean_src = "\n".join(lines)
        if expected_vec.hasMcpGateCollision:
            py_src = "alplab_oku(arac='hesap_tur_teslim_et', params_json='{}')"
        else:
            py_src = "alplab_oku(arac='hafiza_sor', params_json='{}')"

        audit_res = audit_lean_source_v2(
            lean_source=lean_src,
            python_companion_source=py_src,
            sample_size_n=expected_vec.sampleSizeN,
            observed_failures_k=expected_vec.observedFailuresK,
            quality_bps=expected_vec.qualityBps,
        )
        corpus.append({
            "idx": idx,
            "expected_vector": asdict(expected_vec),
            "observed_vector": audit_res["vector"],
            "pass": audit_res["pass"],
            "score_bps": audit_res["score_bps"],
            "violation_bitmask": audit_res["violation_bitmask"],
            "exact_match": audit_res["vector"] == asdict(expected_vec),
        })
    return corpus


def pure_ast_meta_auditor_v2_6ring_gate(r1, r2, r3, r4, r5, r6):
    """
    Zero-call Pure-AST (`co_names == ()`) 6-ring supermodular certification gate (bps)
    using CPython immortal singleton identity (`is`) over `(0..100)`.
    - bool -> -38000 bps
    - non-int / EvilInt / OOD (<0 or >100) -> -34000 bps
    - floor violation (<59, Clopper-Pearson 95% boundary) -> -31000 bps
    - valid [59..100]^6 -> linear + cyclic quadratic supermodular bonus (mixed discrete Hessian = +2 bps)
    """
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
        or r6 is True or r6 is False
    ):
        return -38000
    m1 = m2 = m3 = m4 = m5 = m6 = False
    for v in (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    ):
        if r1 is v:
            m1 = True
        if r2 is v:
            m2 = True
        if r3 is v:
            m3 = True
        if r4 is v:
            m4 = True
        if r5 is v:
            m5 = True
        if r6 is v:
            m6 = True
    if not (m1 and m2 and m3 and m4 and m5 and m6):
        return -34000
    if r1 < 59 or r2 < 59 or r3 < 59 or r4 < 59 or r5 < 59 or r6 < 59:
        return -31000

    d1 = r1 - 59
    d2 = r2 - 59
    d3 = r3 - 59
    d4 = r4 - 59
    d5 = r5 - 59
    d6 = r6 - 59

    base_bps = 7200
    linear_bps = 180 * (d1 + d2 + d3 + d4 + d5 + d6)
    cyclic_supermod_bps = 2 * (
        d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1
    )
    return base_bps + linear_bps + cyclic_supermod_bps


def run_differential_verification() -> Dict[str, Any]:
    """Runs the full 64-vector differential suite and confirms bit-exact agreement with Lean T14."""
    corpus = build_64_adversarial_corpus()
    total = len(corpus)
    exact_matches = sum(1 for item in corpus if item["exact_match"])
    pass_count = sum(1 for item in corpus if item["pass"])
    reject_count = total - pass_count
    sum_bitmasks = sum(item["violation_bitmask"] for item in corpus)
    sum_scores = sum(item["score_bps"] for item in corpus)

    # Clopper-Pearson boundary sweep n in 0..100
    cp_boundary = {
        "n58_cert": clopper_pearson_95_zero_fail_cert(58),
        "n59_cert": clopper_pearson_95_zero_fail_cert(59),
        "first_passing_n": next(n for n in range(101) if clopper_pearson_95_zero_fail_cert(n)),
        "gate_parity_0_to_100": all(
            clopper_pearson_95_zero_fail_cert(n) == clopper_pearson_n59_gate(n, 0)
            for n in range(101)
        ),
    }

    # Pure-AST gate verification
    co_names = pure_ast_meta_auditor_v2_6ring_gate.__code__.co_names
    hessian_12 = (
        pure_ast_meta_auditor_v2_6ring_gate(60, 60, 59, 59, 59, 59)
        - pure_ast_meta_auditor_v2_6ring_gate(60, 59, 59, 59, 59, 59)
        - pure_ast_meta_auditor_v2_6ring_gate(59, 60, 59, 59, 59, 59)
        + pure_ast_meta_auditor_v2_6ring_gate(59, 59, 59, 59, 59, 59)
    )

    summary = {
        "work_item": "IS-AALPESS-BB3844",
        "total_vectors": total,
        "exact_source_to_vector_matches": exact_matches,
        "pass_count": pass_count,
        "reject_count": reject_count,
        "sum_bitmasks_64": sum_bitmasks,
        "sum_scores_64": sum_scores,
        "lean_t14_parity": (
            total == 64
            and exact_matches == 64
            and pass_count == 8
            and sum_bitmasks == 1950
            and sum_scores == -1629000
        ),
        "clopper_pearson": cp_boundary,
        "pure_ast_gate": {
            "co_names": list(co_names),
            "bool_trap": pure_ast_meta_auditor_v2_6ring_gate(True, 60, 60, 60, 60, 60),
            "sub59_floor_trap": pure_ast_meta_auditor_v2_6ring_gate(58, 60, 60, 60, 60, 60),
            "at_59_6": pure_ast_meta_auditor_v2_6ring_gate(59, 59, 59, 59, 59, 59),
            "at_80_6": pure_ast_meta_auditor_v2_6ring_gate(80, 80, 80, 80, 80, 80),
            "at_100_6": pure_ast_meta_auditor_v2_6ring_gate(100, 100, 100, 100, 100, 100),
            "mixed_hessian_bps": hessian_12,
        },
    }
    return summary




def audit_lean_source_v21_hardened(
    lean_source: str,
    python_companion_source: str = "",
    sample_size_n: Any = 64,
    observed_failures_k: Any = 0,
    quality_bps: Any = 9000,
) -> Dict[str, Any]:
    from proofgate.meta_auditor_v21_gate import audit_lean_source_v21
    return audit_lean_source_v21(
        lean_source=lean_source,
        python_companion_source=python_companion_source,
        sample_size_n=sample_size_n,
        observed_failures_k=observed_failures_k,
        quality_bps=quality_bps,
    )


if __name__ == "__main__":
    report = run_differential_verification()
    print(json.dumps(report, indent=2))
    assert report["lean_t14_parity"] is True
    assert report["clopper_pearson"]["first_passing_n"] == 59
    assert report["clopper_pearson"]["gate_parity_0_to_100"] is True
    assert report["pure_ast_gate"]["co_names"] == []
    assert report["pure_ast_gate"]["mixed_hessian_bps"] == 2
