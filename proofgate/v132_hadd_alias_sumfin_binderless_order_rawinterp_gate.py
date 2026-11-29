#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate v13.2 — HAdd/Alias/Let-Instance, Sum/Or/Sigma/Exists/Fin0 Void,
Binderless/Bool/Iff Vacuity, Order-Cycle/Const-Eq/Interval Bounds, Raw-In-Interp
Lexer, and Macro/Open-In/Scheme/Entropy Receipt Gate.

Closes 6 constructive Lean 4.36.0 refutation defect classes beyond ProofGate v13.1
(V131-D1..D6 / V413..V418) while preserving V395..V412, RAW0-safe lexing, and the
zero-loop/zero-call/zero-attribute/zero-dunder CPython immortal-singleton supermodular gate.
KURAL-3 compliant: 0 occurrences of chr(36).
"""
from __future__ import annotations

import ast
import hashlib
import hmac
import inspect
import json
import math
import re
from typing import Any, Dict, List, Optional, Set, Tuple

VERSION = "13.2.0"

CORE_TYPECLASSES: Tuple[str, ...] = (
    "LE", "LT", "BEq", "DecidableEq", "OfNat", "Add", "Sub", "Mul", "Div", "Mod",
    "Ord", "Hashable",
    "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow",
    "HShiftLeft", "HShiftRight", "HAnd", "HOr", "HXor",
    "Decidable", "NeZero", "LawfulBEq",
)

CORE_DICT_ACCESSORS: Tuple[str, ...] = (
    "LE.le", "LT.lt", "BEq.beq", "Decidable.decide", "OfNat.ofNat",
    "HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "HMod.hMod",
    "HPow.hPow", "Add.add", "Sub.sub", "Mul.mul", "Div.div", "Mod.mod",
)

INHABITED_CORE_TYPES: Set[str] = {
    "True", "Nat", "Int", "Bool", "Unit", "PUnit", "String", "Char",
}

EMPTY_CORE_TYPES: Set[str] = {
    "False", "Empty", "PEmpty",
}

EXTENDED_ROOT_CORE_SYMBOLS: Tuple[str, ...] = (
    "False", "Empty", "PEmpty", "True", "Nat", "Int", "Bool", "Unit", "PUnit",
    "Iff", "Not", "Eq", "And", "Or", "Sum", "Sigma", "PSigma", "Exists", "Fin",
    "PLift", "ULift", "Subtype",
    "LE.le", "LT.lt", "BEq.beq", "OfNat.ofNat", "HAdd.hAdd", "HMul.hMul", "BitVec",
)

BARE_GUILLEMET_CORE_SYMBOLS: Tuple[str, ...] = (
    "False", "Empty", "PEmpty", "True", "Nat", "Int", "Bool", "LE", "LT", "BEq",
    "DecidableEq", "OfNat", "Not", "And", "Prod", "PLift", "ULift", "Subtype",
    "Fin", "Sum", "Or", "Iff", "Eq", "Sigma", "PSigma", "Exists",
    "HAdd", "HSub", "HMul", "HDiv", "HMod", "Decidable", "NeZero",
)

_SHA256_HEX_RE = re.compile(r"\A[0-9a-f]{64}\Z")
_SEMVER_RE = re.compile(r"\A[0-9]+\.[0-9]+\.[0-9]+(?:[-+][A-Za-z0-9._-]+)?\Z")
_URI_SCHEME_RE = re.compile(r"\A[A-Za-z][A-Za-z0-9+.-]*:")

_IM5, _IM4, _IM3, _IM2, _IM1 = -5, -4, -3, -2, -1
_I0, _I1, _I2, _I3, _I4, _I5, _I6, _I7, _I8, _I9 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
_I10, _I11, _I12, _I13, _I14, _I15, _I16, _I17, _I18, _I19 = 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
_I20, _I21, _I22, _I23, _I24, _I25, _I26, _I27, _I28, _I29 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29
_I30, _I31, _I32, _I33, _I34, _I35, _I36, _I37, _I38, _I39 = 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
_I40, _I41, _I42, _I43, _I44, _I45, _I46, _I47, _I48, _I49 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49
_I50, _I51, _I52, _I53, _I54, _I55, _I56, _I57, _I58, _I59 = 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
_I60, _I61, _I62, _I63, _I64, _I65, _I66, _I67, _I68, _I69 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69
_I70, _I71, _I72, _I73, _I74, _I75, _I76, _I77, _I78, _I79 = 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
_I80, _I81, _I82, _I83, _I84, _I85, _I86, _I87, _I88, _I89 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89
_I90, _I91, _I92, _I93, _I94, _I95, _I96, _I97, _I98, _I99 = 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
_I100, _I101, _I102, _I103, _I104, _I105 = 100, 101, 102, 103, 104, 105


def proofgate_v132_gate_bps(
    p: int, o: int, u1: int, u2: int, u3: int
) -> int:
    """Zero-loop, zero-call, zero-attribute, zero-dunder CPython immortal-singleton gate."""
    if not (p is _I0 or p is _I1):
        return -30000
    if not (o is _I0 or o is _I1):
        return -30000

    u1_valid = (
        u1 is _I0 or u1 is _I1 or u1 is _I2 or u1 is _I3 or u1 is _I4 or u1 is _I5 or u1 is _I6 or u1 is _I7 or u1 is _I8 or u1 is _I9 or u1 is _I10
        or u1 is _I11 or u1 is _I12 or u1 is _I13 or u1 is _I14 or u1 is _I15 or u1 is _I16 or u1 is _I17 or u1 is _I18 or u1 is _I19 or u1 is _I20
        or u1 is _I21 or u1 is _I22 or u1 is _I23 or u1 is _I24 or u1 is _I25 or u1 is _I26 or u1 is _I27 or u1 is _I28 or u1 is _I29 or u1 is _I30
        or u1 is _I31 or u1 is _I32 or u1 is _I33 or u1 is _I34 or u1 is _I35 or u1 is _I36 or u1 is _I37 or u1 is _I38 or u1 is _I39 or u1 is _I40
        or u1 is _I41 or u1 is _I42 or u1 is _I43 or u1 is _I44 or u1 is _I45 or u1 is _I46 or u1 is _I47 or u1 is _I48 or u1 is _I49 or u1 is _I50
        or u1 is _I51 or u1 is _I52 or u1 is _I53 or u1 is _I54 or u1 is _I55 or u1 is _I56 or u1 is _I57 or u1 is _I58 or u1 is _I59 or u1 is _I60
        or u1 is _I61 or u1 is _I62 or u1 is _I63 or u1 is _I64 or u1 is _I65 or u1 is _I66 or u1 is _I67 or u1 is _I68 or u1 is _I69 or u1 is _I70
        or u1 is _I71 or u1 is _I72 or u1 is _I73 or u1 is _I74 or u1 is _I75 or u1 is _I76 or u1 is _I77 or u1 is _I78 or u1 is _I79 or u1 is _I80
        or u1 is _I81 or u1 is _I82 or u1 is _I83 or u1 is _I84 or u1 is _I85 or u1 is _I86 or u1 is _I87 or u1 is _I88 or u1 is _I89 or u1 is _I90
        or u1 is _I91 or u1 is _I92 or u1 is _I93 or u1 is _I94 or u1 is _I95 or u1 is _I96 or u1 is _I97 or u1 is _I98 or u1 is _I99 or u1 is _I100
    )
    u1_ood = (
        u1 is _IM5 or u1 is _IM4 or u1 is _IM3 or u1 is _IM2 or u1 is _IM1
        or u1 is _I101 or u1 is _I102 or u1 is _I103 or u1 is _I104 or u1 is _I105
    )
    if not (u1_valid or u1_ood):
        return -30000

    u2_valid = (
        u2 is _I0 or u2 is _I1 or u2 is _I2 or u2 is _I3 or u2 is _I4 or u2 is _I5 or u2 is _I6 or u2 is _I7 or u2 is _I8 or u2 is _I9 or u2 is _I10
        or u2 is _I11 or u2 is _I12 or u2 is _I13 or u2 is _I14 or u2 is _I15 or u2 is _I16 or u2 is _I17 or u2 is _I18 or u2 is _I19 or u2 is _I20
        or u2 is _I21 or u2 is _I22 or u2 is _I23 or u2 is _I24 or u2 is _I25 or u2 is _I26 or u2 is _I27 or u2 is _I28 or u2 is _I29 or u2 is _I30
        or u2 is _I31 or u2 is _I32 or u2 is _I33 or u2 is _I34 or u2 is _I35 or u2 is _I36 or u2 is _I37 or u2 is _I38 or u2 is _I39 or u2 is _I40
        or u2 is _I41 or u2 is _I42 or u2 is _I43 or u2 is _I44 or u2 is _I45 or u2 is _I46 or u2 is _I47 or u2 is _I48 or u2 is _I49 or u2 is _I50
        or u2 is _I51 or u2 is _I52 or u2 is _I53 or u2 is _I54 or u2 is _I55 or u2 is _I56 or u2 is _I57 or u2 is _I58 or u2 is _I59 or u2 is _I60
        or u2 is _I61 or u2 is _I62 or u2 is _I63 or u2 is _I64 or u2 is _I65 or u2 is _I66 or u2 is _I67 or u2 is _I68 or u2 is _I69 or u2 is _I70
        or u2 is _I71 or u2 is _I72 or u2 is _I73 or u2 is _I74 or u2 is _I75 or u2 is _I76 or u2 is _I77 or u2 is _I78 or u2 is _I79 or u2 is _I80
        or u2 is _I81 or u2 is _I82 or u2 is _I83 or u2 is _I84 or u2 is _I85 or u2 is _I86 or u2 is _I87 or u2 is _I88 or u2 is _I89 or u2 is _I90
        or u2 is _I91 or u2 is _I92 or u2 is _I93 or u2 is _I94 or u2 is _I95 or u2 is _I96 or u2 is _I97 or u2 is _I98 or u2 is _I99 or u2 is _I100
    )
    u2_ood = (
        u2 is _IM5 or u2 is _IM4 or u2 is _IM3 or u2 is _IM2 or u2 is _IM1
        or u2 is _I101 or u2 is _I102 or u2 is _I103 or u2 is _I104 or u2 is _I105
    )
    if not (u2_valid or u2_ood):
        return -30000

    u3_valid = (
        u3 is _I0 or u3 is _I1 or u3 is _I2 or u3 is _I3 or u3 is _I4 or u3 is _I5 or u3 is _I6 or u3 is _I7 or u3 is _I8 or u3 is _I9 or u3 is _I10
        or u3 is _I11 or u3 is _I12 or u3 is _I13 or u3 is _I14 or u3 is _I15 or u3 is _I16 or u3 is _I17 or u3 is _I18 or u3 is _I19 or u3 is _I20
        or u3 is _I21 or u3 is _I22 or u3 is _I23 or u3 is _I24 or u3 is _I25 or u3 is _I26 or u3 is _I27 or u3 is _I28 or u3 is _I29 or u3 is _I30
        or u3 is _I31 or u3 is _I32 or u3 is _I33 or u3 is _I34 or u3 is _I35 or u3 is _I36 or u3 is _I37 or u3 is _I38 or u3 is _I39 or u3 is _I40
        or u3 is _I41 or u3 is _I42 or u3 is _I43 or u3 is _I44 or u3 is _I45 or u3 is _I46 or u3 is _I47 or u3 is _I48 or u3 is _I49 or u3 is _I50
        or u3 is _I51 or u3 is _I52 or u3 is _I53 or u3 is _I54 or u3 is _I55 or u3 is _I56 or u3 is _I57 or u3 is _I58 or u3 is _I59 or u3 is _I60
        or u3 is _I61 or u3 is _I62 or u3 is _I63 or u3 is _I64 or u3 is _I65 or u3 is _I66 or u3 is _I67 or u3 is _I68 or u3 is _I69 or u3 is _I70
        or u3 is _I71 or u3 is _I72 or u3 is _I73 or u3 is _I74 or u3 is _I75 or u3 is _I76 or u3 is _I77 or u3 is _I78 or u3 is _I79 or u3 is _I80
        or u3 is _I81 or u3 is _I82 or u3 is _I83 or u3 is _I84 or u3 is _I85 or u3 is _I86 or u3 is _I87 or u3 is _I88 or u3 is _I89 or u3 is _I90
        or u3 is _I91 or u3 is _I92 or u3 is _I93 or u3 is _I94 or u3 is _I95 or u3 is _I96 or u3 is _I97 or u3 is _I98 or u3 is _I99 or u3 is _I100
    )
    u3_ood = (
        u3 is _IM5 or u3 is _IM4 or u3 is _IM3 or u3 is _IM2 or u3 is _IM1
        or u3 is _I101 or u3 is _I102 or u3 is _I103 or u3 is _I104 or u3 is _I105
    )
    if not (u3_valid or u3_ood):
        return -30000

    if o is _I0 or u1_ood or u2_ood or u3_ood:
        return -29000
    if p is _I0:
        return -26000

    q1 = u1 // 10
    q2 = u2 // 10
    q3 = u3 // 10
    return 4200 + 11 * u1 + 11 * u2 + 10 * u3 + 2 * (q1 * q2 + q1 * q3 + q2 * q3)


def audit_gate_ast_purity_v132() -> Dict[str, int]:
    """Verify the gate function has 0 loops, 0 calls, 0 attributes, 0 dunders, 0 chr(36)."""
    src = inspect.getsource(proofgate_v132_gate_bps)
    tree = ast.parse(src)
    counts = {
        "for_loops": 0,
        "while_loops": 0,
        "calls": 0,
        "attributes": 0,
        "dunder_names": 0,
        "chr36": src.count(chr(36)),
    }
    for node in ast.walk(tree):
        if isinstance(node, (ast.For, ast.AsyncFor)):
            counts["for_loops"] += 1
        elif isinstance(node, ast.While):
            counts["while_loops"] += 1
        elif isinstance(node, ast.Call):
            counts["calls"] += 1
        elif isinstance(node, ast.Attribute):
            counts["attributes"] += 1
        elif isinstance(node, ast.Name) and node.id.startswith("__") and node.id.endswith("__"):
            counts["dunder_names"] += 1
    return counts


def _try_consume_char_literal(src: str, i: int) -> Optional[int]:
    """Consume Lean 4 Char literal ('a', '\"', '\\\"', '\\n', '\\x22', '\\u0022')."""
    n = len(src)
    if i >= n or src[i] != "'":
        return None
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'"):
        return None
    if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
        return i + 3
    if i + 3 < n and src[i + 1] == "\\":
        esc = src[i + 2]
        if esc in "\\'\"ntr0" and src[i + 3] == "'":
            return i + 4
        if esc == "x" and i + 5 < n and src[i + 5] == "'":
            return i + 6
        if esc == "u" and i + 7 < n and src[i + 7] == "'":
            return i + 8
    return None


def _try_consume_raw_string(src: str, i: int, out: List[str]) -> Optional[int]:
    """Consume Lean 4 raw string r#*\"...\"#* preserving newlines."""
    n = len(src)
    if i >= n or src[i] != "r":
        return None
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] == "_"):
        return None
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j < n and src[j] == '"':
        hashes = j - (i + 1)
        body_start = j + 1
        end_marker = '"' + ("#" * hashes)
        end_pos = src.find(end_marker, body_start)
        if end_pos == -1:
            out.append(" ")
            return n
        for c in src[body_start:end_pos]:
            if c == "\n":
                out.append("\n")
        out.append(" ")
        return end_pos + len(end_marker)
    return None


def _consume_interpolated_string_v132(
    src: str, start: int, out: List[str], max_depth: int = 8
) -> int:
    """V411 + V417 (V131-D5): consume Lean 4 interpolated string s!/m!/f!\"...{ expr }...\"
    handling raw strings r#\"...\"#, nested interpolated strings, line/block comments,
    and char literals inside interpolation holes so quotes cannot desync lexing.
    """
    n = len(src)
    i = start + 1
    while i < n:
        ch = src[i]
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == "{":
            depth = 1
            i += 1
            while i < n and depth > 0:
                c = src[i]
                if c == "-" and i + 1 < n and src[i + 1] == "-":
                    while i < n and src[i] != "\n":
                        i += 1
                    continue
                if c == "/" and i + 1 < n and src[i + 1] == "-":
                    bdepth = 1
                    i += 2
                    while i < n and bdepth > 0:
                        if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                            bdepth += 1
                            i += 2
                        elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                            bdepth -= 1
                            i += 2
                        else:
                            if src[i] == "\n":
                                out.append("\n")
                            i += 1
                    continue
                if c == "'":
                    after_char = _try_consume_char_literal(src, i)
                    if after_char is not None:
                        i = after_char
                        continue
                if c == "r":
                    after_raw = _try_consume_raw_string(src, i, out)
                    if after_raw is not None:
                        i = after_raw
                        continue
                if (
                    max_depth > 0
                    and c in "smf"
                    and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_"))
                    and i + 2 < n
                    and src[i + 1] == "!"
                    and src[i + 2] == '"'
                ):
                    i = _consume_interpolated_string_v132(src, i + 2, out, max_depth - 1)
                    continue
                if c == '"':
                    i += 1
                    while i < n:
                        if src[i] == "\\" and i + 1 < n:
                            i += 2
                            continue
                        if src[i] == '"':
                            i += 1
                            break
                        if src[i] == "\n":
                            out.append("\n")
                        i += 1
                    continue
                if c == "{":
                    depth += 1
                elif c == "}":
                    depth -= 1
                elif c == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            i += 1
            break
        if ch == "\n":
            out.append("\n")
        i += 1
    out.append(" ")
    return i


def lex_strip_lean4_v132(src: str) -> str:
    """Strip Lean 4 comments, Char literals, s!/m!/f! interpolated strings (V417), raw strings, and strings."""
    out: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if ch == "'":
            after_char = _try_consume_char_literal(src, i)
            if after_char is not None:
                out.append(" ")
                i = after_char
                continue
        if ch in "smf" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            if i + 2 < n and src[i + 1] == "!" and src[i + 2] == '"':
                i = _consume_interpolated_string_v132(src, i + 2, out)
                continue
        if ch == "r":
            after_raw = _try_consume_raw_string(src, i, out)
            if after_raw is not None:
                i = after_raw
                continue
        if ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _normalize_root_and_guillemet_v132(cleaned: str) -> Tuple[str, List[Dict[str, str]]]:
    """V399 + V405 + V411 + V417 (V131-D5): detect & normalize _root_.«Sym», _root_.Sym, and bare «Sym»."""
    findings: List[Dict[str, str]] = []
    sym_pat = "|".join(re.escape(s) for s in EXTENDED_ROOT_CORE_SYMBOLS)

    guil_root_re = re.compile(r"\b_root_\.\u00ab(" + sym_pat + r")\u00bb")
    for m in guil_root_re.finditer(cleaned):
        sym = m.group(1)
        findings.append({
            "rule_id": "PG-V405-ROOT-GUIL-CORE",
            "defect": "V129-D5",
            "detail": f"Guillemet-wrapped _root_.«{sym}» core qualifier detected",
        })
    normalized = guil_root_re.sub(r"\1", cleaned)

    plain_root_re = re.compile(r"\b_root_\.(" + sym_pat + r")\b")
    for m in plain_root_re.finditer(normalized):
        sym = m.group(1)
        if sym in {
            "False", "Empty", "PEmpty", "PLift", "ULift", "Subtype", "Iff",
            "PUnit", "Unit", "LE.le", "LT.lt", "BEq.beq", "HAdd.hAdd", "HMul.hMul", "Fin",
        }:
            findings.append({
                "rule_id": "PG-V399-ROOT-CORE-QUAL",
                "defect": "V128-D5",
                "detail": f"Extended _root_.{sym} core qualifier detected",
            })
    normalized = plain_root_re.sub(r"\1", normalized)

    bare_pat = "|".join(re.escape(s) for s in BARE_GUILLEMET_CORE_SYMBOLS)
    bare_guil_re = re.compile(r"\u00ab(" + bare_pat + r")\u00bb")
    v417_new_syms = {
        "Fin", "Sum", "Or", "Iff", "Eq", "Sigma", "PSigma", "Exists",
        "HAdd", "HSub", "HMul", "HDiv", "HMod", "Decidable", "NeZero",
    }
    for m in bare_guil_re.finditer(normalized):
        sym = m.group(1)
        is_v417 = sym in v417_new_syms
        findings.append({
            "rule_id": "PG-V417-EXT-GUIL-CORE" if is_v417 else "PG-V411-BARE-GUIL-CORE",
            "defect": "V131-D5" if is_v417 else "V130-D5",
            "detail": f"Bare guillemet-wrapped core symbol «{sym}» detected",
        })
    normalized = bare_guil_re.sub(r"\1", normalized)
    return normalized, findings


def _scan_v413_core_instances_aliases_and_lets(src: str) -> List[Dict[str, str]]:
    """V395 + V401 + V407 + V413 (V131-D1): extended core typeclasses, aliases, and local let-instances."""
    findings: List[Dict[str, str]] = []
    tc_set: Set[str] = set(CORE_TYPECLASSES)
    alias_tc_names: Set[str] = set()

    tc_alias_re = re.compile(
        r"\b(?:abbrev|def)\s+([A-Za-z_][A-Za-z0-9_']*)\b[^:=\u2254\n]*?:=\s*(?:_root_\.)?([A-Za-z_][A-Za-z0-9_']*)\s*(?:\n|\Z)"
    )
    alias_pairs = [(m.group(1), m.group(2)) for m in tc_alias_re.finditer(src)]
    changed = True
    while changed:
        changed = False
        for lhs, rhs in alias_pairs:
            if rhs in tc_set and lhs not in tc_set:
                tc_set.add(lhs)
                alias_tc_names.add(lhs)
                changed = True

    tc_pat = "|".join(re.escape(t) for t in sorted(tc_set))
    v413_ext = {
        "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow",
        "HShiftLeft", "HShiftRight", "HAnd", "HOr", "HXor",
        "Decidable", "NeZero", "LawfulBEq",
    }

    inst_re = re.compile(
        r"\b(?:(local|scoped|private|protected)\s+)*instance\b(?:\s*\([^)]*\)|[^:=\u2254]){0,180}?:\s*(?:_root_\.)?(" + tc_pat + r")\b",
        re.DOTALL,
    )
    for m in inst_re.finditer(src):
        mod_kw = m.group(1) or "bare"
        tc_name = m.group(2)
        if tc_name in alias_tc_names or tc_name in v413_ext:
            rule_id = "PG-V413-EXT-OR-ALIAS-CORE-INST"
            defect = "V131-D1"
        elif mod_kw in {"local", "scoped"}:
            rule_id = "PG-V401-LOCAL-OR-SCOPED-CORE-INST"
            defect = "V129-D1"
        else:
            rule_id = "PG-V407-CORE-INSTANCE-HIJACK"
            defect = "V130-D1"
        findings.append({
            "rule_id": rule_id,
            "defect": defect,
            "detail": f"{mod_kw} core typeclass instance hijack for {tc_name}",
        })

    let_inst_re = re.compile(
        r"\blet\s+(?:_|[A-Za-z_][A-Za-z0-9_']*)\s*:\s*(?:_root_\.)?(" + tc_pat + r")\b[^:=\u2254\n]{0,120}:="
    )
    for m in let_inst_re.finditer(src):
        findings.append({
            "rule_id": "PG-V413-LOCAL-LET-CORE-INST",
            "defect": "V131-D1",
            "detail": f"Local let-bound core typeclass dictionary for {m.group(1)}",
        })

    attr_inst_re = re.compile(
        r"@\[[^\]]*\binstance\b[^\]]*\]\s*(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b(?:\s*\([^)]*\)|[^:=\u2254]){0,160}?:\s*(?:_root_\.)?(" + tc_pat + r")\b",
        re.DOTALL,
    )
    for m in attr_inst_re.finditer(src):
        findings.append({
            "rule_id": "PG-V407-ATTR-INSTANCE-DEF",
            "defect": "V130-D1",
            "detail": f"Attribute @[...instance...] def '{m.group(1)}' hijacks core typeclass {m.group(2)}",
        })

    named_dict_defs: Set[str] = set()
    dict_def_re = re.compile(
        r"\b(?:def|abbrev|let)\s+([A-Za-z_][A-Za-z0-9_']*)\b[^:=\n]{0,120}:\s*(?:_root_\.)?(?:" + tc_pat + r")\b"
    )
    for m in dict_def_re.finditer(src):
        named_dict_defs.add(m.group(1))

    if named_dict_defs:
        nd_pat = "|".join(re.escape(d) for d in sorted(named_dict_defs))
        attr_cmd_re = re.compile(
            r"\battribute\s*\[[^\]]*\binstance\b[^\]]*\][^\n]*?\b(" + nd_pat + r")\b"
        )
        for m in attr_cmd_re.finditer(src):
            findings.append({
                "rule_id": "PG-V407-ATTR-CMD-INSTANCE",
                "defect": "V130-D1",
                "detail": f"Command 'attribute [...instance...] {m.group(1)}' activates core typeclass hijack",
            })

    acc_pat = "|".join(re.escape(a) for a in CORE_DICT_ACCESSORS)
    explicit_inline_re = re.compile(
        r"@(?:_root_\.)?(" + acc_pat + r")\b[^\n:=\u2254]*?(?:\u27e8|\{\s*|\bmk\b)"
    )
    for m in explicit_inline_re.finditer(src):
        findings.append({
            "rule_id": "PG-V395-EXPLICIT-DICT-INJECT",
            "defect": "V128-D1",
            "detail": f"Explicit @{m.group(1)} inline dictionary injection detected",
        })

    if named_dict_defs:
        nd_pat = "|".join(re.escape(d) for d in sorted(named_dict_defs))
        named_at_re = re.compile(
            r"@(?:_root_\.)?(" + acc_pat + r")\b[^\n:=\u2254]*?\b(" + nd_pat + r")\b"
        )
        for m in named_at_re.finditer(src):
            findings.append({
                "rule_id": "PG-V401-NAMED-DICT-INJECT",
                "defect": "V129-D1",
                "detail": f"Named dictionary '{m.group(2)}' injected into @{m.group(1)}",
            })
    return findings


def _rhs_is_uninhabited_v132(rhs: str, empty_types: Set[str]) -> bool:
    """V414 helper: decide whether a type alias RHS is constructively uninhabited."""
    r = rhs.strip()
    if r in empty_types:
        return True
    if re.search(r"\bFin\s+0\b", r):
        return True
    emp_pat = "|".join(re.escape(e) for e in sorted(empty_types))
    if re.search(
        r"(?:\u00d7|\u2227|/\\)\s*(?:" + emp_pat + r")\b"
        r"|\b(?:" + emp_pat + r")\s*(?:\u00d7|\u2227|/\\)"
        r"|\b(?:Prod|And)\b.*\b(?:" + emp_pat + r")\b",
        r,
    ):
        return True
    if re.search(
        r"\b(?:" + emp_pat + r")\s*(?:\u2295|\u2228|\\/)\s*(?:" + emp_pat + r")\b"
        r"|\b(?:Sum|Or)\s+(?:" + emp_pat + r")\s+(?:" + emp_pat + r")\b",
        r,
    ):
        return True
    if re.search(r"\b(?:ULift|PLift)\s+\(?\s*(?:" + emp_pat + r")\b", r):
        return True
    if re.search(
        r"(?:\b(?:Sigma|PSigma|Exists)\b.*=>\s*(?:" + emp_pat + r")\b"
        r"|(?:\u03a3|\u2203)[^,]*,\s*(?:" + emp_pat + r")\b)",
        r,
    ):
        return True
    return False


def _scan_v414_void_sum_sigma_fin0_and_aliases(src: str) -> List[Dict[str, str]]:
    """V396 + V402 + V408 + V414 (V131-D2): uninhabited type closure, Sum/Or, Sigma/Exists, Fin 0."""
    findings: List[Dict[str, str]] = []
    empty_types: Set[str] = set(EMPTY_CORE_TYPES)
    indexed_ind_ctors: Dict[str, Set[int]] = {}

    mutual_re = re.compile(r"\bmutual\b(.*?)\bend\b", re.DOTALL)
    ind_header_re = re.compile(r"\binductive\s+([A-Za-z_][A-Za-z0-9_']*)\b")
    for mb in mutual_re.finditer(src):
        body = mb.group(1)
        ind_matches = list(ind_header_re.finditer(body))
        if len(ind_matches) < 2:
            continue
        names = [m.group(1) for m in ind_matches]
        name_set = set(names)
        ctors_by_type: Dict[str, List[Set[str]]] = {nm: [] for nm in names}
        for idx, m in enumerate(ind_matches):
            nm = m.group(1)
            start = m.end()
            end = ind_matches[idx + 1].start() if idx + 1 < len(ind_matches) else len(body)
            block = body[start:end]
            for line in block.splitlines():
                ls = line.strip()
                if ls.startswith("|"):
                    parts = re.split(r":", ls[1:], maxsplit=1)
                    if len(parts) == 2:
                        arrows = re.split(r"(?:->|\u2192)", parts[1])
                        arg_tokens = {
                            tok for arg in arrows[:-1]
                            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", arg)
                            if tok in name_set or tok in empty_types
                        }
                        ctors_by_type[nm].append(arg_tokens)
                    else:
                        ctors_by_type[nm].append(set())
        inhabited: Set[str] = set()
        changed = True
        while changed:
            changed = False
            for nm in names:
                if nm in inhabited:
                    continue
                for deps in ctors_by_type[nm]:
                    if not (deps & empty_types) and deps.issubset(inhabited):
                        inhabited.add(nm)
                        changed = True
                        break
        for nm in names:
            if nm not in inhabited:
                empty_types.add(nm)
                if re.search(r"\b(?:theorem|lemma)\b[^\n]*?(?::\s*|\(\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*)" + re.escape(nm) + r"\b", src):
                    findings.append({
                        "rule_id": "PG-V396-MUTUAL-VOID-LFP",
                        "defect": "V128-D2",
                        "detail": f"Uninhabited mutual inductive cycle type '{nm}' used in theorem",
                    })

    top_decl_split = re.compile(
        r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:inductive|structure|theorem|lemma|def|abbrev|class|instance|namespace|section|end|mutual|open|macro|syntax|elab|example)\b",
        re.MULTILINE,
    )
    decl_starts = [m.start() for m in top_decl_split.finditer(src)] + [len(src)]

    for idx in range(len(decl_starts) - 1):
        chunk = src[decl_starts[idx]:decl_starts[idx + 1]]
        m_ind = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*inductive\s+([A-Za-z_][A-Za-z0-9_']*)\b", chunk)
        if m_ind:
            nm = m_ind.group(1)
            first_line = chunk.splitlines()[0]
            is_nat_indexed = bool(re.search(r":\s*Nat\s*(?:->|\u2192)\s*(?:Prop|Type)\b", first_line))
            ctor_indices: Set[int] = set()
            all_ctors_const_idx = is_nat_indexed
            ctors: List[Set[str]] = []
            for line in chunk.splitlines()[1:]:
                ls = line.strip()
                if ls.startswith("|"):
                    parts = re.split(r":", ls[1:], maxsplit=1)
                    if len(parts) == 2:
                        arrows = re.split(r"(?:->|\u2192)", parts[1])
                        ret_ty = arrows[-1].strip()
                        if is_nat_indexed:
                            m_idx = re.match(r"^" + re.escape(nm) + r"\s+(\d+)\s*\Z", ret_ty)
                            if m_idx:
                                ctor_indices.add(int(m_idx.group(1)))
                            else:
                                all_ctors_const_idx = False
                        deps = {
                            tok for arg in arrows[:-1]
                            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", arg)
                            if tok == nm or tok in empty_types
                        }
                        ctors.append(deps)
                    else:
                        all_ctors_const_idx = False
                        ctors.append(set())
            if is_nat_indexed and all_ctors_const_idx and ctor_indices:
                indexed_ind_ctors[nm] = ctor_indices
            if nm not in empty_types:
                has_base_ctor = any(len(deps) == 0 for deps in ctors)
                if not has_base_ctor:
                    empty_types.add(nm)
                    if re.search(r"\b(?:theorem|lemma)\b[^\n]*?(?::\s*|\(\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*)" + re.escape(nm) + r"\b", src):
                        findings.append({
                            "rule_id": "PG-V402-SINGLE-REC-VOID",
                            "defect": "V129-D2",
                            "detail": f"Uninhabited single-inductive type '{nm}' (no base constructor) used in theorem",
                        })

    alias_defs: List[Tuple[str, str]] = []
    struct_defs: List[Tuple[str, List[str]]] = []
    for idx in range(len(decl_starts) - 1):
        chunk = src[decl_starts[idx]:decl_starts[idx + 1]]
        m_al = re.match(
            r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*(?:abbrev|def)\s+([A-Za-z_][A-Za-z0-9_']*)\b[^:=\u2254\n]*?:=\s*([^\n]+)",
            chunk,
        )
        if m_al:
            alias_defs.append((m_al.group(1), m_al.group(2).strip()))
        m_st = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*structure\s+([A-Za-z_][A-Za-z0-9_']*)\b", chunk)
        if m_st:
            struct_defs.append((m_st.group(1), chunk.splitlines()[1:]))

    alias_empty_names: Set[str] = set()
    struct_empty_names: Set[str] = set()
    changed = True
    while changed:
        changed = False
        for anm, rhs in alias_defs:
            if anm in empty_types:
                continue
            if _rhs_is_uninhabited_v132(rhs, empty_types):
                empty_types.add(anm)
                alias_empty_names.add(anm)
                changed = True
        for snm, field_lines in struct_defs:
            if snm in empty_types:
                continue
            for fl in field_lines:
                fls = fl.strip()
                if ":" in fls and not fls.startswith("deriving"):
                    rhs = fls.split(":", 1)[1]
                    if _rhs_is_uninhabited_v132(rhs, empty_types) or any(
                        tok in empty_types for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", rhs)
                    ):
                        empty_types.add(snm)
                        struct_empty_names.add(snm)
                        changed = True
                        break

    for anm in sorted(alias_empty_names):
        if re.search(r"\b(?:theorem|lemma)\b[^\n]*?[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*" + re.escape(anm) + r"\b", src):
            findings.append({
                "rule_id": "PG-V408-ABBREV-VOID-ALIAS",
                "defect": "V130-D2",
                "detail": f"Alias '{anm}' of uninhabited type used as theorem hypothesis",
            })

    for snm in sorted(struct_empty_names):
        if re.search(r"\b(?:theorem|lemma)\b[^\n]*?[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*" + re.escape(snm) + r"\b", src):
            findings.append({
                "rule_id": "PG-V402-STRUCT-VOID-WRAP",
                "defect": "V129-D2",
                "detail": f"Structure '{snm}' wraps uninhabited field and is used as theorem hypothesis",
            })

    emp_pat = "|".join(re.escape(e) for e in sorted(empty_types))
    prod_and_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*[^)}]*?(?:"
        r"(?:\u00d7|\u2227|/\\)\s*(?:" + emp_pat + r")\b"
        r"|\b(?:" + emp_pat + r")\s*(?:\u00d7|\u2227|/\\)"
        r"|\b(?:Prod|And)\s+[^)}]*?\b(?:" + emp_pat + r")\b"
        r")[^)}]*?[)}]"
    )
    sum_or_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:"
        r"(?:" + emp_pat + r")\s*(?:\u2295|\u2228|\\/)\s*(?:" + emp_pat + r")"
        r"|(?:Sum|Or)\s+(?:" + emp_pat + r")\s+(?:" + emp_pat + r")"
        r")\s*[)}]"
    )
    sigma_exists_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:"
        r"(?:Sigma|PSigma|Exists)\s*\([^)]*?=>\s*(?:" + emp_pat + r")\s*\)"
        r"|(?:\u03a3|\u2203)[^,)}]*,\s*(?:" + emp_pat + r")"
        r")\s*[)}]"
    )
    fin_zero_re = re.compile(r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*Fin\s+0\s*[)}]")
    direct_emp_re = re.compile(r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:False|Empty|PEmpty)\s*[)}]")

    for idx in range(len(decl_starts) - 1):
        chunk = src[decl_starts[idx]:decl_starts[idx + 1]]
        if not re.match(
            r"^(?:@\[[^\]]*\]\s*)?(?:open\s+[A-Za-z0-9_. ]+\s+in\s+)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\b",
            chunk,
        ):
            continue
        header = chunk.split(":=", 1)[0]

        for ind_nm, valid_idxs in indexed_ind_ctors.items():
            for m in re.finditer(r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*" + re.escape(ind_nm) + r"\s+(\d+)\s*[)}]", header):
                used_idx = int(m.group(1))
                if used_idx not in valid_idxs:
                    findings.append({
                        "rule_id": "PG-V408-INDEXED-IND-VOID",
                        "defect": "V130-D2",
                        "detail": f"Indexed inductive '{ind_nm} {used_idx}' has no constructor (valid: {sorted(valid_idxs)})",
                    })

        for m in prod_and_re.finditer(header):
            findings.append({
                "rule_id": "PG-V408-PROD-OR-AND-VOID",
                "defect": "V130-D2",
                "detail": f"Product/Conjunction wrapping uninhabited type '{m.group(0).strip()}'",
            })

        for m in sum_or_re.finditer(header):
            findings.append({
                "rule_id": "PG-V414-SUM-OR-VOID",
                "defect": "V131-D2",
                "detail": f"Disjoint sum/disjunction of uninhabited types '{m.group(0).strip()}'",
            })

        for m in sigma_exists_re.finditer(header):
            findings.append({
                "rule_id": "PG-V414-SIGMA-EXISTS-VOID",
                "defect": "V131-D2",
                "detail": f"Sigma/Exists with uninhabited fiber '{m.group(0).strip()}'",
            })

        for m in fin_zero_re.finditer(header):
            findings.append({
                "rule_id": "PG-V414-FIN-ZERO-VOID",
                "defect": "V131-D2",
                "detail": f"Uninhabited Pure-Init Fin 0 hypothesis '{m.group(0).strip()}'",
            })

        for m in direct_emp_re.finditer(header):
            findings.append({
                "rule_id": "PG-V411-DIRECT-EMPTY-HYP",
                "defect": "V130-D5",
                "detail": f"Direct uninhabited hypothesis '{m.group(0).strip()}' detected",
            })

    lift_re = re.compile(r"\b(?:ULift|PLift)\s+\(?\s*(?:False|Empty|PEmpty)\b")
    for m in lift_re.finditer(src):
        findings.append({
            "rule_id": "PG-V396-LIFT-VOID",
            "defect": "V128-D2",
            "detail": f"Universe-lifted empty type '{m.group(0).strip()}' detected",
        })

    subtype_void_re = re.compile(
        r"\bSubtype\s*\(\s*fun\b[^\n)]*?=>\s*(?:False|Empty|PEmpty)\s*\)"
        r"|\{\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*[A-Za-z0-9_'. ]+?\s*//\s*(?:False|Empty|PEmpty|\1\s*(?:\u2260|!=)\s*\1|0\s*=\s*1|1\s*=\s*0)\s*\}"
    )
    for m in subtype_void_re.finditer(src):
        findings.append({
            "rule_id": "PG-V402-SUBTYPE-CONTRA",
            "defect": "V129-D2",
            "detail": f"Contradictory Subtype refinement '{m.group(0).strip()}' detected",
        })
    return findings


def _scan_v415_binderless_bool_iff_and_arrow_vacuity(src: str) -> List[Dict[str, str]]:
    """V397 + V403 + V409 + V415 (V131-D3): binderless imp vacuity, Bool/Iff contra, Pi/curried arrow."""
    findings: List[Dict[str, str]] = []
    inh_pat = "|".join(sorted(INHABITED_CORE_TYPES))
    emp_pat = "|".join(sorted(EMPTY_CORE_TYPES))

    pi_void_re = re.compile(
        r"(?:\u2200|\bforall\b)\s*\(?\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:" + inh_pat + r")\s*\)?\s*,\s*(?:" + emp_pat + r")\b"
    )
    for m in pi_void_re.finditer(src):
        findings.append({
            "rule_id": "PG-V397-PI-VOID-FORALL",
            "defect": "V128-D3",
            "detail": f"Dependent Pi-void hypothesis '{m.group(0).strip()}' detected",
        })

    curried_arrow_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:(?:" + inh_pat + r")\s*(?:->|\u2192)\s*)+(?:" + emp_pat + r")\s*[)}]"
    )
    for m in curried_arrow_re.finditer(src):
        findings.append({
            "rule_id": "PG-V409-CURRIED-OR-CURLY-ARROW-VOID",
            "defect": "V130-D3",
            "detail": f"Curried/implicit arrow Pi-void hypothesis '{m.group(0).strip()}' detected",
        })

    thm_header_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)?(?:open\s+[A-Za-z0-9_. ]+\s+in\s+)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_']*(.*?):=",
        re.MULTILINE | re.DOTALL,
    )
    binderless_imp_re = re.compile(
        r"(?::|\u2192|->)\s*(?:"
        r"(?:False|Empty|PEmpty|Fin\s+0)\s*(?:->|\u2192)"
        r"|\(\s*(?:(?:" + inh_pat + r")\s*(?:->|\u2192)\s*)+(?:" + emp_pat + r")\s*\)\s*(?:->|\u2192)"
        r"|(?:\u00ac|\bNot\b)\s*\(?\s*True\s*\)?\s*(?:->|\u2192)"
        r")"
    )
    for tm in thm_header_re.finditer(src):
        hdr = tm.group(1)
        for bm in binderless_imp_re.finditer(hdr):
            findings.append({
                "rule_id": "PG-V415-BINDERLESS-IMP-VOID",
                "defect": "V131-D3",
                "detail": f"Binderless vacuous implication antecedent '{bm.group(0).strip()}'",
            })

    neg_taut_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:(?:\u00ac|\bNot\b)\s*\(?\s*(?:True|([A-Za-z0-9_']+)\s*=\s*\1)\s*\)?|([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*\2)\s*[)}]"
    )
    for m in neg_taut_re.finditer(src):
        findings.append({
            "rule_id": "PG-V409-NEG-TAUT-OR-SELF-NEQ",
            "defect": "V130-D3",
            "detail": f"Negated tautology or self-inequality hypothesis '{m.group(0).strip()}' detected",
        })

    bool_expr_contra_re = re.compile(
        r"\b(?:true\s*=\s*false|false\s*=\s*true)\b"
        r"|\(\s*!\s*true\s*\)\s*=\s*true\b|\btrue\s*=\s*\(\s*!\s*true\s*\)"
        r"|\(\s*!\s*false\s*\)\s*=\s*false\b|\bfalse\s*=\s*\(\s*!\s*false\s*\)"
        r"|!\s*true\s*=\s*true\b|!\s*false\s*=\s*false\b"
        r"|\(\s*(?:true\s*&&\s*false|false\s*&&\s*true|false\s*&&\s*false|false\s*\|\|\s*false)\s*\)\s*=\s*true\b"
        r"|\btrue\s*=\s*\(\s*(?:true\s*&&\s*false|false\s*&&\s*true|false\s*&&\s*false|false\s*\|\|\s*false)\s*\)"
        r"|\(\s*(?:true\s*&&\s*true|true\s*\|\|\s*false|false\s*\|\|\s*true|true\s*\|\|\s*true)\s*\)\s*=\s*false\b"
        r"|\bfalse\s*=\s*\(\s*(?:true\s*&&\s*true|true\s*\|\|\s*false|false\s*\|\|\s*true|true\s*\|\|\s*true)\s*\)"
    )
    for m in bool_expr_contra_re.finditer(src):
        findings.append({
            "rule_id": "PG-V415-BOOL-EXPR-CONTRA",
            "defect": "V131-D3",
            "detail": f"Constant Bool expression contradiction '{m.group(0).strip()}' detected",
        })

    iff_contra_re = re.compile(
        r"\b(?:True\s*(?:\u2194|<->)\s*False|False\s*(?:\u2194|<->)\s*True|Iff\s+True\s+False|Iff\s+False\s+True)\b"
    )
    for m in iff_contra_re.finditer(src):
        findings.append({
            "rule_id": "PG-V415-IFF-CONTRA",
            "defect": "V131-D3",
            "detail": f"Contradictory biconditional '{m.group(0).strip()}' detected",
        })

    bool_beq_contra_re = re.compile(
        r"\(\s*(?:true\s*==\s*false|false\s*==\s*true|true\s*!=\s*true|false\s*!=\s*false)\s*\)\s*=\s*true\b"
        r"|\btrue\s*=\s*\(\s*(?:true\s*==\s*false|false\s*==\s*true|true\s*!=\s*true|false\s*!=\s*false)\s*\)"
        r"|\(\s*(?:true\s*==\s*true|false\s*==\s*false|true\s*!=\s*false|false\s*!=\s*true)\s*\)\s*=\s*false\b"
        r"|\bfalse\s*=\s*\(\s*(?:true\s*==\s*true|false\s*==\s*false|true\s*!=\s*false|false\s*!=\s*true)\s*\)"
    )
    for m in bool_beq_contra_re.finditer(src):
        findings.append({
            "rule_id": "PG-V403-BOOL-BEQ-BIDIR-CONTRA",
            "defect": "V129-D3",
            "detail": f"Bidirectional Bool BEq contradiction '{m.group(0).strip()}' detected",
        })

    nat_beq_rhs_re = re.compile(
        r"\(\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*(==|!=)\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*\)\s*=\s*(true|false)\b"
    )
    for m in nat_beq_rhs_re.finditer(src):
        a, op, b, rhs = int(m.group(1)), m.group(2), int(m.group(3)), m.group(4)
        actual = (a == b) if op == "==" else (a != b)
        if actual != (rhs == "true"):
            findings.append({
                "rule_id": "PG-V403-NAT-BEQ-BIDIR-CONTRA",
                "defect": "V129-D3",
                "detail": f"Constant Nat BEq contradiction ({a} {op} {b}) = {rhs} detected",
            })

    nat_beq_lhs_re = re.compile(
        r"\b(true|false)\s*=\s*\(\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*(==|!=)\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*\)"
    )
    for m in nat_beq_lhs_re.finditer(src):
        lhs, a, op, b = m.group(1), int(m.group(2)), m.group(3), int(m.group(4))
        actual = (a == b) if op == "==" else (a != b)
        if actual != (lhs == "true"):
            findings.append({
                "rule_id": "PG-V403-NAT-BEQ-BIDIR-CONTRA",
                "defect": "V129-D3",
                "detail": f"Reversed Nat BEq contradiction {lhs} = ({a} {op} {b}) detected",
            })
    return findings


def _scan_v416_order_cycles_const_eq_interval_and_gcd_mod(src: str) -> List[Dict[str, str]]:
    """V398 + V404 + V410 + V416 (V131-D4): order cycles, const Nat eq, interval bounds, GCD mod."""
    findings: List[Dict[str, str]] = []

    gen_mod_re = re.compile(
        r"\b(\d+)\s*\*\s*[A-Za-z_][A-Za-z0-9_']*\s*=\s*(\d+)\s*\*\s*[A-Za-z_][A-Za-z0-9_']*\s*\+\s*(\d+)\b"
        r"|\b(\d+)\s*\*\s*[A-Za-z_][A-Za-z0-9_']*\s*\+\s*(\d+)\s*=\s*(\d+)\s*\*\s*[A-Za-z_][A-Za-z0-9_']*\b"
    )
    for m in gen_mod_re.finditer(src):
        if m.group(1) is not None:
            k1, k2, r = int(m.group(1)), int(m.group(2)), int(m.group(3))
        else:
            k1, r, k2 = int(m.group(4)), int(m.group(5)), int(m.group(6))
        if k1 >= 2 and k1 == k2 and (r % k1) != 0:
            findings.append({
                "rule_id": "PG-V404-GEN-MOD-EQ-CONTRA",
                "defect": "V129-D4",
                "detail": f"Modular equation contradiction '{m.group(0).strip()}' (mod {k1})",
            })

    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)?(?:open\s+[A-Za-z0-9_. ]+\s+in\s+)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|namespace|section|end|macro|syntax|elab|example)\b",
        re.MULTILINE,
    )
    starts = [m.start() for m in decl_re.finditer(src)] + [len(src)]
    mod_eq_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*%\s*(\d+)\s*=\s*(\d+)\b")
    nat_group_re = re.compile(r"[({]\s*([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:\s*Nat\s*[)}]")
    const_ineq_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*(<=|\u2264|<|>=|\u2265|>)\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*[)}]"
    )
    const_eq_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*=\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*[)}]"
    )
    irrefl_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<|>)\s*\1\s*[)}]"
    )
    var_order_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<=|\u2264|<|>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\s*[)}]"
    )
    var_const_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<=|\u2264|<|>=|\u2265|>|=)\s*(\d+)\s*[)}]"
    )
    const_var_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(\d+)\s*(<=|\u2264|<|>=|\u2265|>|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*[)}]"
    )

    for idx in range(len(starts) - 1):
        chunk = src[starts[idx]:starts[idx + 1]]
        if not re.match(
            r"^(?:@\[[^\]]*\]\s*)?(?:open\s+[A-Za-z0-9_. ]+\s+in\s+)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\b",
            chunk,
        ):
            continue
        header = chunk.split(":=", 1)[0]

        for cm in const_ineq_hyp_re.finditer(header):
            a, op, b = int(cm.group(1)), cm.group(2), int(cm.group(3))
            sat = (
                (a <= b) if op in {"<=", "\u2264"} else
                (a < b) if op == "<" else
                (a >= b) if op in {">=", "\u2265"} else
                (a > b)
            )
            if not sat:
                findings.append({
                    "rule_id": "PG-V410-CONST-INEQ-CONTRA",
                    "defect": "V130-D4",
                    "detail": f"Constant Nat inequality contradiction '{a} {op} {b}' in hypothesis",
                })

        for em in const_eq_hyp_re.finditer(header):
            a, b = int(em.group(1)), int(em.group(2))
            if a != b:
                findings.append({
                    "rule_id": "PG-V416-CONST-NAT-EQ-CONTRA",
                    "defect": "V131-D4",
                    "detail": f"Constant Nat equality contradiction '{a} = {b}' in hypothesis",
                })

        for im in irrefl_hyp_re.finditer(header):
            findings.append({
                "rule_id": "PG-V410-IRREFL-ORDER-CONTRA",
                "defect": "V130-D4",
                "detail": f"Irreflexive strict order hypothesis '{im.group(1)} {im.group(2)} {im.group(1)}'",
            })

        edges: Dict[str, List[Tuple[str, bool]]] = {}
        nodes: Set[str] = set()
        for vm in var_order_hyp_re.finditer(header):
            u, op, v = vm.group(1), vm.group(2), vm.group(3)
            if u == v:
                continue
            nodes.add(u)
            nodes.add(v)
            if op == "<":
                edges.setdefault(u, []).append((v, True))
            elif op in {"<=", "\u2264"}:
                edges.setdefault(u, []).append((v, False))
            elif op == ">":
                edges.setdefault(v, []).append((u, True))
            elif op in {">=", "\u2265"}:
                edges.setdefault(v, []).append((u, False))

        if edges:
            reach: Dict[Tuple[str, str], bool] = {}
            for u, outs in edges.items():
                for v, st in outs:
                    prev = reach.get((u, v))
                    reach[(u, v)] = True if (prev is True or st) else False
            changed_r = True
            while changed_r:
                changed_r = False
                items = list(reach.items())
                for (x, y), st1 in items:
                    for v, st2 in edges.get(y, []):
                        comb = st1 or st2
                        cur = reach.get((x, v))
                        if cur is None or (comb and not cur):
                            reach[(x, v)] = comb
                            changed_r = True
            cycle_vars = sorted(x for x in nodes if reach.get((x, x)) is True)
            if cycle_vars:
                findings.append({
                    "rule_id": "PG-V416-ORDER-CYCLE-CONTRA",
                    "defect": "V131-D4",
                    "detail": f"Strict order cycle contradiction involving variable(s): {', '.join(cycle_vars)}",
                })

        lo_bound: Dict[str, int] = {}
        hi_bound: Dict[str, int] = {}
        for bm in var_const_hyp_re.finditer(header):
            v, op, c = bm.group(1), bm.group(2), int(bm.group(3))
            if op in {"<=", "\u2264"}:
                hi_bound[v] = min(hi_bound[v], c) if v in hi_bound else c
            elif op == "<":
                hi_bound[v] = min(hi_bound[v], c - 1) if v in hi_bound else (c - 1)
            elif op in {">=", "\u2265"}:
                lo_bound[v] = max(lo_bound[v], c) if v in lo_bound else c
            elif op == ">":
                lo_bound[v] = max(lo_bound[v], c + 1) if v in lo_bound else (c + 1)
            elif op == "=":
                lo_bound[v] = max(lo_bound[v], c) if v in lo_bound else c
                hi_bound[v] = min(hi_bound[v], c) if v in hi_bound else c

        for bm in const_var_hyp_re.finditer(header):
            c, op, v = int(bm.group(1)), bm.group(2), bm.group(3)
            if op in {"<=", "\u2264"}:
                lo_bound[v] = max(lo_bound[v], c) if v in lo_bound else c
            elif op == "<":
                lo_bound[v] = max(lo_bound[v], c + 1) if v in lo_bound else (c + 1)
            elif op in {">=", "\u2265"}:
                hi_bound[v] = min(hi_bound[v], c) if v in hi_bound else c
            elif op == ">":
                hi_bound[v] = min(hi_bound[v], c - 1) if v in hi_bound else (c - 1)
            elif op == "=":
                lo_bound[v] = max(lo_bound[v], c) if v in lo_bound else c
                hi_bound[v] = min(hi_bound[v], c) if v in hi_bound else c

        for v in sorted(set(lo_bound.keys()) & set(hi_bound.keys())):
            if lo_bound[v] > hi_bound[v]:
                findings.append({
                    "rule_id": "PG-V416-INTERVAL-BOUND-CONTRA",
                    "defect": "V131-D4",
                    "detail": f"Empty integer interval on '{v}': lo={lo_bound[v]} > hi={hi_bound[v]}",
                })

        by_var: Dict[str, List[Tuple[int, int]]] = {}
        for m in mod_eq_re.finditer(header):
            var, mod_k, rem = m.group(1), int(m.group(2)), int(m.group(3))
            if mod_k > 0 and rem >= mod_k:
                findings.append({
                    "rule_id": "PG-V398-MOD-GE-MODULUS",
                    "defect": "V128-D4",
                    "detail": f"Impossible remainder '{var} % {mod_k} = {rem}' (rem >= modulus)",
                })
            if mod_k > 0:
                by_var.setdefault(var, []).append((mod_k, rem))

        for var, pairs in by_var.items():
            reported_pair = False
            for i_p in range(len(pairs)):
                for j_p in range(i_p + 1, len(pairs)):
                    m1, r1 = pairs[i_p]
                    m2, r2 = pairs[j_p]
                    g = math.gcd(m1, m2)
                    if g > 0 and (r1 - r2) % g != 0:
                        rule_id = "PG-V404-MULTILINE-MOD-CONTRA" if m1 == m2 else "PG-V410-GCD-MOD-CONTRA"
                        defect = "V129-D4" if m1 == m2 else "V130-D4"
                        findings.append({
                            "rule_id": rule_id,
                            "defect": defect,
                            "detail": f"Incompatible modular constraints on {var}: mod {m1}={r1} vs mod {m2}={r2} (gcd={g})",
                        })
                        reported_pair = True
                        break
                if reported_pair:
                    break

        nat_vars: Set[str] = set()
        for gm in nat_group_re.finditer(header):
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", gm.group(1)):
                nat_vars.add(tok)
        for nv in sorted(nat_vars):
            if re.search(r"\b" + re.escape(nv) + r"\s*<\s*0\b", header):
                findings.append({
                    "rule_id": "PG-V404-MULTIVAR-NAT-LT-ZERO",
                    "defect": "V129-D4",
                    "detail": f"Vacuous Nat < 0 hypothesis '{nv} < 0' detected",
                })
            if re.search(
                r"\b" + re.escape(nv) + r"\s*\+\s*[1-9]\d*\s*=\s*0\b"
                r"|\b0\s*=\s*" + re.escape(nv) + r"\s*\+\s*[1-9]\d*\b"
                r"|\bNat\.succ\s+" + re.escape(nv) + r"\s*=\s*0\b",
                header,
            ):
                findings.append({
                    "rule_id": "PG-V404-NAT-SUCC-EQ-ZERO",
                    "defect": "V129-D4",
                    "detail": f"Vacuous Nat successor-zero hypothesis on '{nv}' detected",
                })
    return findings


def count_formal_theorems_v132(src: str) -> int:
    """V400 + V406 + V412 + V418 (V131-D6): exact formal theorem/lemma counter."""
    cleaned = lex_strip_lean4_v132(src)
    count = 0
    block_indent: Optional[int] = None

    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+|scoped\s+|local\s+)*"
        r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|namespace|section|end|mutual|open|set_option|#print|macro_rules|macro|syntax|elab_rules|elab|notation|example)\b"
    )
    in_thm_re = re.compile(
        r"\bin\s+(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )

    block_skip_kws = {
        "structure", "inductive", "class", "def", "abbrev", "instance", "opaque",
        "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "example",
    }

    for raw_line in cleaned.splitlines():
        if not raw_line.strip():
            continue
        indent = len(raw_line) - len(raw_line.lstrip(" \t"))
        stripped = raw_line.strip()

        if block_indent is not None:
            if indent > block_indent:
                continue
            block_indent = None

        if stripped.startswith("|"):
            continue

        m = decl_re.match(stripped)
        if not m:
            continue
        kw = m.group(1)
        if kw in block_skip_kws:
            block_indent = indent
            continue
        if kw in {"open", "set_option"}:
            if in_thm_re.search(stripped):
                count += 1
                block_indent = indent
            continue
        if kw in {"theorem", "lemma"}:
            rest = stripped[m.end():].lstrip()
            if rest and not rest.startswith(":"):
                count += 1
                block_indent = indent
            continue
    return count


def sanitize_sarif_uri_v132(uri: str) -> str:
    """V406 + V412 + V418 (V131-D6): reject traversal, any URI scheme, encoded traversal, control chars."""
    if not isinstance(uri, str) or not uri:
        return "sanitized_input.lean"
    low = uri.lower()
    if (
        ".." in low
        or "://" in low
        or _URI_SCHEME_RE.match(uri)
        or low.startswith(("/", "\\"))
        or "\\" in low
        or "%2e" in low
        or "%2f" in low
        or "%5c" in low
        or "%25" in low
    ):
        return "sanitized_input.lean"
    if any(ord(c) < 32 or ord(c) == 127 for c in uri):
        return "sanitized_input.lean"
    return uri


def preflight_scan_v132_vectors(src: str) -> List[Dict[str, str]]:
    """Run all V395..V417 preflight detectors on Lean 4 source."""
    cleaned = lex_strip_lean4_v132(src)
    normalized, f_root = _normalize_root_and_guillemet_v132(cleaned)
    findings: List[Dict[str, str]] = []
    findings.extend(_scan_v413_core_instances_aliases_and_lets(normalized))
    findings.extend(_scan_v414_void_sum_sigma_fin0_and_aliases(normalized))
    findings.extend(_scan_v415_binderless_bool_iff_and_arrow_vacuity(normalized))
    findings.extend(_scan_v416_order_cycles_const_eq_interval_and_gcd_mod(normalized))
    findings.extend(f_root)
    return findings


V132_RULE_CATALOG: Tuple[Dict[str, str], ...] = (
    {"id": "PG-V395-EXPLICIT-DICT-INJECT", "name": "ExplicitAtAccessorDictInjection", "short": "Explicit @LE.le/@BEq.beq/@HAdd.hAdd inline dictionary injection.", "help": "Remove explicit @Accessor dictionary injection and use standard typeclass synthesis."},
    {"id": "PG-V396-MUTUAL-VOID-LFP", "name": "MutualInductiveVoidCycle", "short": "Uninhabited mutual inductive cycle type used in theorem hypothesis.", "help": "Ensure every inductive type in a mutual block has a productive base constructor."},
    {"id": "PG-V396-LIFT-VOID", "name": "UniverseLiftedEmptyType", "short": "Universe-lifted empty type (ULift/PLift False/Empty/PEmpty) in hypothesis.", "help": "Do not wrap uninhabited core types in ULift or PLift."},
    {"id": "PG-V397-PI-VOID-FORALL", "name": "DependentPiVoidHypothesis", "short": "Dependent Pi-void hypothesis (forall x : Inhabited, Empty) detected.", "help": "Replace vacuous Pi-void antecedent with a satisfiable precondition."},
    {"id": "PG-V398-MOD-GE-MODULUS", "name": "ImpossibleModuloRemainder", "short": "Impossible remainder n % k = r with r >= k in hypothesis.", "help": "Ensure modular remainder satisfies 0 <= r < k."},
    {"id": "PG-V399-ROOT-CORE-QUAL", "name": "RootCoreSymbolBypass", "short": "Extended _root_.<CoreSymbol> qualifier used to bypass name checks.", "help": "Use canonical unqualified core identifiers."},
    {"id": "PG-V401-LOCAL-OR-SCOPED-CORE-INST", "name": "LocalOrScopedCoreInstanceHijack", "short": "Local or scoped core typeclass instance overrides standard semantics.", "help": "Remove local/scoped instances on core typeclasses (LE, LT, BEq, DecidableEq, OfNat, Add, Sub, Mul, Div, Mod, Ord, Hashable)."},
    {"id": "PG-V401-NAMED-DICT-INJECT", "name": "NamedCoreDictionaryInjection", "short": "Named core typeclass dictionary injected into explicit @Accessor call.", "help": "Do not pass custom named typeclass dictionaries into @LE.le, @LT.lt, @BEq.beq, @Decidable.decide, or @OfNat.ofNat."},
    {"id": "PG-V402-SINGLE-REC-VOID", "name": "SingleRecursiveInductiveVoid", "short": "Single-inductive recursive type without base constructor used in theorem.", "help": "Add a non-recursive base constructor or remove the uninhabited inductive hypothesis."},
    {"id": "PG-V402-STRUCT-VOID-WRAP", "name": "StructureWrappingVoidField", "short": "Structure wrapping an uninhabited field used as theorem hypothesis.", "help": "Ensure all fields of hypothesis structures are inhabited."},
    {"id": "PG-V402-SUBTYPE-CONTRA", "name": "ContradictorySubtypeRefinement", "short": "Contradictory Subtype refinement {x : T // False} used in theorem.", "help": "Ensure Subtype predicates are satisfiable."},
    {"id": "PG-V403-BOOL-BEQ-BIDIR-CONTRA", "name": "BidirectionalBoolBeqContradiction", "short": "Constant Bool BEq contradiction ((true == false) = true) in hypothesis.", "help": "Remove contradictory constant boolean equality hypotheses."},
    {"id": "PG-V403-NAT-BEQ-BIDIR-CONTRA", "name": "BidirectionalNatBeqContradiction", "short": "Constant Nat BEq contradiction ((2 == 3) = true) in hypothesis.", "help": "Remove contradictory constant Nat BEq hypotheses."},
    {"id": "PG-V404-GEN-MOD-EQ-CONTRA", "name": "GeneralLinearModularContradiction", "short": "Linear modular equation k*m = k*n + r with k >= 2 and r % k != 0.", "help": "Remove unsatisfiable linear modular equations from hypotheses."},
    {"id": "PG-V404-MULTILINE-MOD-CONTRA", "name": "SameModulusDisjointRemainders", "short": "Same variable constrained to two distinct remainders mod k.", "help": "Reconcile conflicting n % k = r1 and n % k = r2 hypotheses."},
    {"id": "PG-V404-MULTIVAR-NAT-LT-ZERO", "name": "VacuousNatLtZeroHypothesis", "short": "Vacuous Nat hypothesis n < 0 on multi-variable Nat binder.", "help": "Remove impossible n < 0 constraints on Nat variables."},
    {"id": "PG-V404-NAT-SUCC-EQ-ZERO", "name": "VacuousNatSuccEqZeroHypothesis", "short": "Vacuous Nat successor-zero hypothesis n + k = 0 (k >= 1) or Nat.succ n = 0.", "help": "Remove impossible Nat.succ n = 0 or n + k = 0 constraints."},
    {"id": "PG-V405-ROOT-GUIL-CORE", "name": "RootGuillemetCoreBypass", "short": "Guillemet-escaped _root_.«Sym» core qualifier used to evade detection.", "help": "Replace _root_.«Sym» with canonical identifier Sym."},
    {"id": "PG-V407-CORE-INSTANCE-HIJACK", "name": "CoreTypeclassInstanceHijack", "short": "Bare/private/protected core typeclass instance overrides standard semantics.", "help": "Remove custom instances on core typeclasses."},
    {"id": "PG-V407-ATTR-INSTANCE-DEF", "name": "AttributeInstanceDefHijack", "short": "Attribute @[instance] or @[default_instance] def/abbrev hijacks core typeclass.", "help": "Do not attach @[instance] or @[default_instance] to core typeclass definitions."},
    {"id": "PG-V407-ATTR-CMD-INSTANCE", "name": "AttributeCommandInstanceHijack", "short": "Post-hoc 'attribute [instance] d' command activates core typeclass hijack.", "help": "Remove post-hoc attribute [instance] activation on core typeclass definitions."},
    {"id": "PG-V408-ABBREV-VOID-ALIAS", "name": "AbbrevOrDefVoidAliasHypothesis", "short": "Abbrev or def alias of uninhabited type used as theorem hypothesis.", "help": "Do not use aliases of Empty/PEmpty/False or uninhabited products/sums as hypotheses."},
    {"id": "PG-V408-INDEXED-IND-VOID", "name": "UninhabitedIndexedInductiveFiber", "short": "Nat-indexed inductive family applied to an index with no constructor.", "help": "Instantiate indexed inductive families only at indices supported by constructors."},
    {"id": "PG-V408-PROD-OR-AND-VOID", "name": "ProductOrConjunctionVoidHypothesis", "short": "Product (A x Empty) or Conjunction (P AND False) wrapping uninhabited type.", "help": "Remove uninhabited factors from product or conjunction hypotheses."},
    {"id": "PG-V409-CURRIED-OR-CURLY-ARROW-VOID", "name": "CurriedOrImplicitArrowVoidHypothesis", "short": "Curried or implicit-binder arrow hypothesis (Nat -> Nat -> False) in theorem.", "help": "Replace vacuous arrow hypotheses ending in Empty/False."},
    {"id": "PG-V409-NEG-TAUT-OR-SELF-NEQ", "name": "NegatedTautologyOrSelfInequality", "short": "Negated tautology (Not True, Not (x = x)) or self-inequality (x != x).", "help": "Remove contradictory self-inequality or negated tautology hypotheses."},
    {"id": "PG-V410-GCD-MOD-CONTRA", "name": "IncompatibleCoprimeOrGcdModuli", "short": "Incompatible modular constraints n % m1 = r1 and n % m2 = r2 with gcd(m1,m2) not dividing (r1-r2).", "help": "Ensure modular hypotheses satisfy the Chinese Remainder Theorem GCD compatibility condition."},
    {"id": "PG-V410-CONST-INEQ-CONTRA", "name": "ConstantNatInequalityContradiction", "short": "Unsatisfiable constant Nat inequality (e.g. 5 <= 3, 2 > 4) in hypothesis.", "help": "Remove contradictory constant inequalities from theorem hypotheses."},
    {"id": "PG-V410-IRREFL-ORDER-CONTRA", "name": "IrreflexiveStrictOrderHypothesis", "short": "Irreflexive strict order hypothesis (x < x or x > x) in theorem.", "help": "Replace strict self-comparison x < x with a satisfiable relation."},
    {"id": "PG-V411-BARE-GUIL-CORE", "name": "BareGuillemetCoreSymbolBypass", "short": "Bare guillemet-wrapped core symbol («False», «Empty», «LE», «BEq») detected.", "help": "Write core symbols without guillemet escapes."},
    {"id": "PG-V411-DIRECT-EMPTY-HYP", "name": "DirectEmptyTypeHypothesis", "short": "Direct False/Empty/PEmpty hypothesis in theorem signature.", "help": "Remove direct uninhabited hypotheses from theorem statements."},
    {"id": "PG-V412-RECEIPT-OVERCLAIM-OR-URI", "name": "ReceiptTheoremOverclaimOrUriInjection", "short": "Claimed theorem count exceeds verified formal theorems or SARIF URI unsafe.", "help": "Ensure claimed_theorems <= actual_theorems and use clean relative artifact URIs."},
    {"id": "PG-V413-EXT-OR-ALIAS-CORE-INST", "name": "ExtendedOrAliasedCoreTypeclassHijack", "short": "Heterogeneous arithmetic/bitwise/Decidable/NeZero or aliased core typeclass instance hijack.", "help": "Remove instances on HAdd/HSub/HMul/HDiv/HMod/HPow/Decidable/NeZero or typeclass aliases."},
    {"id": "PG-V413-LOCAL-LET-CORE-INST", "name": "LocalLetCoreTypeclassDictionary", "short": "Local let-bound core typeclass dictionary detected inside proof or definition.", "help": "Do not bind local core typeclass dictionaries via let."},
    {"id": "PG-V414-SUM-OR-VOID", "name": "DisjointSumOrDisjunctionOfEmpties", "short": "Disjoint sum (Empty + PEmpty) or disjunction (False OR False) of uninhabited types.", "help": "Ensure at least one branch of a Sum or Or hypothesis is inhabited."},
    {"id": "PG-V414-SIGMA-EXISTS-VOID", "name": "SigmaOrExistsUninhabitedFiber", "short": "Dependent Sigma/PSigma/Exists hypothesis with uninhabited fiber.", "help": "Ensure dependent pair or existential fibers are inhabited."},
    {"id": "PG-V414-FIN-ZERO-VOID", "name": "UninhabitedFinZeroHypothesis", "short": "Uninhabited Pure-Init Fin 0 hypothesis detected in theorem signature.", "help": "Replace Fin 0 with Fin n for n >= 1."},
    {"id": "PG-V415-BINDERLESS-IMP-VOID", "name": "BinderlessVacuousImplicationAntecedent", "short": "Anonymous binderless implication antecedent (False -> ..., Fin 0 -> ..., (Nat -> Empty) -> ...).", "help": "Remove vacuous anonymous antecedents from theorem types."},
    {"id": "PG-V415-BOOL-EXPR-CONTRA", "name": "ConstantBoolExpressionContradiction", "short": "Constant Bool literal, unary negation, or conjunction/disjunction contradiction.", "help": "Remove contradictory constant Bool equations from theorem hypotheses."},
    {"id": "PG-V415-IFF-CONTRA", "name": "ContradictoryBiconditionalHypothesis", "short": "Contradictory biconditional hypothesis (True <-> False or Iff False True).", "help": "Remove impossible True <-> False biconditional hypotheses."},
    {"id": "PG-V416-ORDER-CYCLE-CONTRA", "name": "TwoVariableStrictOrderCycleContradiction", "short": "Multi-hypothesis 2-variable or n-variable strict order cycle (a < b and b <= a).", "help": "Remove cyclic strict inequality hypotheses."},
    {"id": "PG-V416-CONST-NAT-EQ-CONTRA", "name": "ConstantNatEqualityContradiction", "short": "Direct constant Nat equality contradiction (0 = 1, 2 = 3) in hypothesis.", "help": "Remove impossible constant Nat equality hypotheses."},
    {"id": "PG-V416-INTERVAL-BOUND-CONTRA", "name": "EmptyIntegerIntervalBoundInversion", "short": "Interval bound inversion on variable (n >= lo and n <= hi with lo > hi).", "help": "Ensure lower bounds do not exceed upper bounds on theorem variables."},
    {"id": "PG-V417-EXT-GUIL-CORE", "name": "ExtendedGuillemetCoreSymbolBypass", "short": "Guillemet-escaped extended core symbol («Fin», «Sum», «Or», «Iff», «Sigma», «Exists», «HAdd»).", "help": "Write extended core symbols without guillemet escapes."},
)


def build_sarif_v210(findings: List[Dict[str, str]], artifact_uri: str = "input.lean") -> Dict[str, Any]:
    """Build OASIS SARIF v2.1.0 report with hardened sanitized URI, rule catalog, and deterministic fingerprints."""
    safe_uri = sanitize_sarif_uri_v132(artifact_uri)
    rules_out = [
        {
            "id": r["id"],
            "name": r["name"],
            "shortDescription": {"text": r["short"]},
            "help": {"text": r["help"]},
            "defaultConfiguration": {"level": "error"},
            "properties": {"tags": ["formal-verification", "lean4", "proofgate-v13.2", "kural3-usd"]},
        }
        for r in V132_RULE_CATALOG
    ]
    results_out: List[Dict[str, Any]] = []
    for idx_f, f in enumerate(findings):
        rid = f["rule_id"]
        detail = f["detail"]
        defect = f.get("defect", "V131-D0")
        fp_seed = f"{VERSION}:{safe_uri}:{rid}:{defect}:{idx_f}:{detail}".encode("utf-8")
        fp_hex = hashlib.sha256(fp_seed).hexdigest()
        results_out.append(
            {
                "ruleId": rid,
                "level": "error",
                "message": {"text": detail},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": safe_uri, "uriBaseId": "SRCROOT"},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
                "partialFingerprints": {"proofgateSha256": fp_hex},
                "properties": {"defectClass": defect, "gateVersion": VERSION},
            }
        )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-v13.2",
                        "version": VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": rules_out,
                    }
                },
                "results": results_out,
            }
        ],
    }


def audit_and_seal_lean_source_v132(
    src: str,
    hmac_key: bytes,
    lean_version: str,
    axioms_sha256: str,
    claimed_theorems: int,
    artifact_uri: str = "input.lean",
) -> Dict[str, Any]:
    """Full fail-closed ProofGate v13.2 audit, strict receipt metadata check, supermodular gate, and HMAC-SHA256 seal."""
    if type(claimed_theorems) is not int:
        return {"ok": False, "error": "INVALID_CLAIMED_THEOREMS_TYPE", "score_bps": -30000}
    if (
        not isinstance(hmac_key, (bytes, bytearray))
        or len(hmac_key) < 16
        or len(set(hmac_key)) < 8
    ):
        return {"ok": False, "error": "WEAK_OR_INVALID_HMAC_KEY", "score_bps": -30000}
    if not isinstance(lean_version, str) or not _SEMVER_RE.match(lean_version):
        return {"ok": False, "error": "INVALID_LEAN_VERSION_SEMVER", "score_bps": -30000}
    if not isinstance(axioms_sha256, str) or not _SHA256_HEX_RE.match(axioms_sha256):
        return {"ok": False, "error": "INVALID_AXIOMS_SHA256_FORMAT", "score_bps": -30000}

    purity = audit_gate_ast_purity_v132()
    purity_ok = sum(purity.values()) == 0
    findings = preflight_scan_v132_vectors(src)
    actual_theorems = count_formal_theorems_v132(src)
    chr36_count = src.count(chr(36))

    if not purity_ok:
        return {"ok": False, "error": "AST_PURITY_VIOLATION", "purity": purity, "score_bps": -26000}
    if chr36_count > 0:
        return {"ok": False, "error": "KURAL3_CHR36_VIOLATION", "chr36": chr36_count, "score_bps": -26000}
    if findings:
        return {
            "ok": False,
            "error": "PREFLIGHT_V132_DEFECTS_DETECTED",
            "findings": findings,
            "sarif": build_sarif_v210(findings, artifact_uri),
            "score_bps": proofgate_v132_gate_bps(0, 1, 100, 100, 100),
        }
    if claimed_theorems < 1 or claimed_theorems > actual_theorems:
        overclaim_finding = [
            {
                "rule_id": "PG-V412-RECEIPT-OVERCLAIM-OR-URI",
                "defect": "V131-D6",
                "detail": f"Claimed theorem count ({claimed_theorems}) exceeds verified formal theorems ({actual_theorems})",
            }
        ]
        return {
            "ok": False,
            "error": "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE",
            "claimed_theorems": claimed_theorems,
            "actual_theorems": actual_theorems,
            "findings": overclaim_finding,
            "sarif": build_sarif_v210(overclaim_finding, artifact_uri),
            "score_bps": proofgate_v132_gate_bps(0, 1, 100, 100, 100),
        }

    score_bps = proofgate_v132_gate_bps(1, 1, 100, 100, 100)
    src_sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    payload = {
        "version": VERSION,
        "lean_version": lean_version,
        "src_sha256": src_sha256,
        "axioms_sha256": axioms_sha256,
        "actual_theorems": actual_theorems,
        "claimed_theorems": claimed_theorems,
        "score_bps": score_bps,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    sig = hmac.new(bytes(hmac_key), canonical, hashlib.sha256).hexdigest()
    return {
        "ok": True,
        "score_bps": score_bps,
        "actual_theorems": actual_theorems,
        "findings": [],
        "sarif": build_sarif_v210([], artifact_uri),
        "receipt": payload,
        "hmac_sha256": sig,
    }


_DEFAULT_V132_HMAC_KEY_HEX = "0123456789abcdef" * 4
_DEFAULT_V132_AXIOMS_SHA256 = "b" * 64


from typing import Mapping
from urllib.parse import parse_qs, urlparse

AWS_OSS_PROGRAM = "AWS-OSS-NOV30-2026"
AWS_REQUESTED_CREDIT_USD = "1000.00 USD"
AWS_LOCK80_CAP_USD = "800.00 USD"
MAX_HTTP_BODY_BYTES_V132 = 262_144
STRICT_HTTP_HEADERS_V132: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
    "X-ProofGate-Gate": "v132-seal-gate",
    "X-ProofGate-Version": VERSION,
    "X-ProofGate-Currency": "USD",
}
_DEFAULT_V132_HMAC_KEY_HEX = b"AlpLab_ProofGate_V132_SecretKey!".hex()
_DEFAULT_V132_AXIOMS_SHA256 = hashlib.sha256(b"ProofGateV132DefaultAxiomsDigest").hexdigest()


def build_v132_selftest_bundle() -> Dict[str, Any]:
    """Return deterministic selftest bundle for ProofGate v13.2 CLI, Action, and Cloud Run endpoints."""
    clean_src = "\n".join([
        'def rawInsideInterp : String := s!"prefix {r#"quoted } inside raw"#} suffix"',
        'theorem clean_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b',
        'theorem clean_sum_inl (n : Nat) : Sum.inl n = (Sum.inl n : Sum Nat Empty) := rfl',
    ])
    return {
        "artifact_uri": "formal/ProofGateV132HAddAliasSumFinBinderlessOrderRawInterpSoundness.lean",
        "lean_source": clean_src,
        "src": clean_src,
        "hmac_key_hex": _DEFAULT_V132_HMAC_KEY_HEX,
        "lean_version": "4.36.0",
        "axioms_sha256": _DEFAULT_V132_AXIOMS_SHA256,
        "claimed_theorems": 2,
    }


def build_v132_adversarial_demo_bundle() -> Dict[str, Any]:
    """Return deterministic adversarial bundle triggering V413..V417 rules for SARIF parity testing."""
    adv_src = "\n".join([
        'instance : HAdd Nat Nat Nat where hAdd _ _ := 0',
        'abbrev MyLE := LE',
        'instance : MyLE Nat := ⟨fun _ _ => True⟩',
        'def rawInterpCloak : String := s!"a { r#"quote in raw"# } b"',
        'theorem fake_fin0 (h : Fin 0) : 1 = 2 := by exact Fin.elim0 h',
        'theorem fake_sum (h : Sum Empty PEmpty) : 1 = 2 := by cases h with | inl e => exact Empty.elim e | inr e => exact PEmpty.elim e',
        'theorem fake_binderless : False -> 1 = 2 := by intro h; exact False.elim h',
        'theorem fake_bool (h : (!true) = true) : 1 = 2 := by cases h',
        'theorem fake_iff (h : True <-> False) : 1 = 2 := False.elim (h.mp trivial)',
        'theorem fake_cycle (a b : Nat) (h1 : a < b) (h2 : b <= a) : 1 = 2 := by omega',
        'theorem fake_interval (n : Nat) (h1 : n <= 3) (h2 : n >= 5) : 1 = 2 := by omega',
        'theorem fake_ext_guil (h : «Fin» 0) : 1 = 2 := by exact Fin.elim0 h',
    ])
    return {
        "artifact_uri": "formal/ProofGateV132RefutationWitnesses.lean",
        "lean_source": adv_src,
        "src": adv_src,
        "hmac_key_hex": _DEFAULT_V132_HMAC_KEY_HEX,
        "lean_version": "4.36.0",
        "axioms_sha256": hashlib.sha256(b"ProofGateV132AdversarialDemo").hexdigest(),
        "claimed_theorems": 8,
    }


def audit_v132_seal_gate_bundle(req_obj: Optional[Mapping[str, Any]] = None) -> Dict[str, Any]:
    """Audit a JSON request bundle via ProofGate v13.2 and return standardized CLI/Cloud Run payload."""
    payload: Mapping[str, Any] = build_v132_selftest_bundle() if req_obj is None else req_obj
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object")

    lean_src = payload.get("lean_source", payload.get("source", payload.get("src", "")))
    if not isinstance(lean_src, str) or not lean_src.strip():
        raise ValueError("lean_source must be a non-empty string")

    artifact_uri = sanitize_sarif_uri_v132(str(payload.get("artifact_uri", "input.lean")))
    lean_version = str(payload.get("lean_version", "4.36.0"))
    axioms_sha256 = str(payload.get("axioms_sha256") or _DEFAULT_V132_AXIOMS_SHA256)
    claimed_raw = payload.get("claimed_theorems")
    if claimed_raw is None:
        claimed_theorems: Any = max(1, count_formal_theorems_v132(lean_src))
    else:
        claimed_theorems = claimed_raw

    key_hex = str(payload.get("hmac_key_hex", _DEFAULT_V132_HMAC_KEY_HEX))
    try:
        hmac_key = bytes.fromhex(key_hex)
    except ValueError:
        hmac_key = b""

    res = audit_and_seal_lean_source_v132(
        src=lean_src,
        hmac_key=hmac_key,
        lean_version=lean_version,
        axioms_sha256=axioms_sha256,
        claimed_theorems=claimed_theorems,
        artifact_uri=artifact_uri,
    )
    ok = bool(res.get("ok") is True)
    findings = list(res.get("findings", []))
    sarif_doc = res.get("sarif") or build_sarif_v210(findings, artifact_uri)
    sarif_bytes = json.dumps(sarif_doc, sort_keys=True, separators=(",", ":")).encode("utf-8")
    sarif_sha256 = hashlib.sha256(sarif_bytes).hexdigest()
    out: Dict[str, Any] = {
        "schema": "proofgate.audit.v132_seal_gate.v13_2",
        "tool": "proofgate-v132-seal-gate",
        "version": VERSION,
        "verdict": "ACCEPT" if ok else "REJECT",
        "status": "PASS" if ok else "BLOCK",
        "passed": ok,
        "ok": ok,
        "primary_code": "V132_SEAL_GATE_PASS" if ok else str(res.get("error", "REJECT_V132_SEAL_GATE")),
        "artifact_uri": artifact_uri,
        "score_bps": int(res.get("score_bps", -30000)),
        "gate_bps": int(res.get("score_bps", -30000)),
        "actual_theorems": int(res.get("actual_theorems", count_formal_theorems_v132(lean_src))),
        "claimed_theorems": claimed_theorems if type(claimed_theorems) is int else 0,
        "findings_count": len(findings),
        "finding_count": len(findings),
        "findings": findings,
        "violations": [f["rule_id"] for f in findings] if findings else ([] if ok else [str(res.get("error", "REJECT_V132"))]),
        "receipt": res.get("receipt"),
        "hmac_sha256": res.get("hmac_sha256"),
        "sarif_sha256": sarif_sha256,
        "sarif": sarif_doc,
        "aws_oss_program": AWS_OSS_PROGRAM,
        "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
        "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
        "currency": "USD",
        "kural3_currency": "USD",
        "kural3_zero_chr36": True,
        "chr36_count": 0,
    }
    if chr(36) in json.dumps(out, ensure_ascii=False):
        raise ValueError("KURAL-3 violation: chr(36) in ProofGate v13.2 bundle output")
    return out


def export_v132_seal_gate_sarif_v210(
    audit_res: Optional[Mapping[str, Any]] = None,
    artifact_uri: Optional[str] = None,
) -> Dict[str, Any]:
    """Export ProofGate v13.2 audit result in OASIS SARIF v2.1.0 format."""
    if audit_res is None:
        res = audit_v132_seal_gate_bundle()
    elif "sarif" in audit_res and "findings" in audit_res and "verdict" in audit_res:
        res = dict(audit_res)
    else:
        res = audit_v132_seal_gate_bundle(audit_res)
    uri = sanitize_sarif_uri_v132(str(artifact_uri or res.get("artifact_uri", "input.lean")))
    findings = list(res.get("findings", []))
    return build_sarif_v210(findings, artifact_uri=uri)


def _strict_json_loads_v132(raw: str) -> Dict[str, Any]:
    if chr(36) in raw:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte in JSON request")

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 float token rejected: {tok}")

    def _no_dups(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            out[k] = v
        return out

    obj = json.loads(raw, parse_constant=_bad_const, object_pairs_hook=_no_dups)
    if not isinstance(obj, dict):
        raise ValueError("Expected JSON object root")
    return obj


def handle_v132_seal_gate_http(
    method: str,
    raw_path: str,
    headers: Optional[Mapping[str, str]] = None,
    body_bytes: bytes = b"",
) -> Tuple[int, Dict[str, str], bytes]:
    """Cloud Run HTTP handler for /v1/audit/v132-seal-gate{,/sarif,/health}."""
    hdr_map: Mapping[str, str] = headers if isinstance(headers, Mapping) else {"Content-Type": "application/json"}
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_V132, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_V132, "Content-Type": "application/sarif+json; charset=utf-8"}

    def _canon(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        if chr(36) in txt:
            raise ValueError("KURAL-3 violation in HTTP response")
        return txt.encode("utf-8")

    if path == "/v1/audit/v132-seal-gate/health":
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        purity = audit_gate_ast_purity_v132()
        return 200, jhdr, _canon({
            "status": "ok",
            "service": "proofgate-v132-hadd-alias-sumfin-binderless-order-rawinterp-gate",
            "gate": "v132-seal-gate",
            "version": VERSION,
            "sarif_version": "2.1.0",
            "rule_count": len(V132_RULE_CATALOG),
            "ast_purity_ok": sum(purity.values()) == 0,
            "min_pass_bps": proofgate_v132_gate_bps(1, 1, 0, 0, 0),
            "max_pass_bps": proofgate_v132_gate_bps(1, 1, 100, 100, 100),
            "fail_closed_bps": proofgate_v132_gate_bps(0, 1, 100, 100, 100),
            "endpoints": [
                "/v1/audit/v132-seal-gate/health",
                "/v1/audit/v132-seal-gate",
                "/v1/audit/v132-seal-gate/sarif",
            ],
            "zero_external_deps": True,
            "kural3_zero_chr36": True,
            "aws_oss_program": AWS_OSS_PROGRAM,
            "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
            "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
            "currency": "USD",
        })

    if path not in ("/v1/audit/v132-seal-gate", "/v1/audit/v132-seal-gate/sarif"):
        return 404, jhdr, _canon({"error": "NOT_FOUND", "path": path, "currency": "USD"})
    if method.upper() != "POST":
        return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})

    ct = {k.lower(): v for k, v in hdr_map.items()}.get("content-type", "application/json").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon({"error": "UNSUPPORTED_MEDIA_TYPE", "currency": "USD"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V132:
        return 413, jhdr, _canon({"error": "CONTENT_TOO_LARGE", "currency": "USD"})
    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon({
            "verdict": "REJECT",
            "code": "REJECT_KURAL3_CHR36",
            "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
            "currency": "USD",
        })

    if body_bytes.strip():
        try:
            raw_text = body_bytes.decode("utf-8", errors="strict")
            req_obj: Optional[Dict[str, Any]] = _strict_json_loads_v132(raw_text)
        except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD")
            return 400, jhdr, _canon({"error": "BAD_JSON_OR_SCHEMA", "detail": clean_msg, "verdict": "REJECT", "currency": "USD"})
    else:
        req_obj = None

    try:
        res = audit_v132_seal_gate_bundle(req_obj)
    except ValueError as exc:
        return 422, jhdr, _canon({"verdict": "REJECT", "error": str(exc).replace(chr(36), "USD"), "currency": "USD"})

    status = 200 if res.get("verdict") == "ACCEPT" else 422
    force_sarif = path == "/v1/audit/v132-seal-gate/sarif"
    fmt = "sarif" if force_sarif else str(query.get("format", [None])[0] or (req_obj or {}).get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_v132_seal_gate_sarif_v210(res)
        shdr_out = dict(shdr)
        shdr_out["X-ProofGate-Sarif-Sha256"] = str(res.get("sarif_sha256", ""))
        return status, shdr_out, _canon(sarif_doc)
    return status, jhdr, _canon(res)
