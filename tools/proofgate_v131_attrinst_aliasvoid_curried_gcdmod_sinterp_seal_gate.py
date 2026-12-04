#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""ProofGate v13.1 — Attribute/Private Instance, Alias/Indexed/Prod Void, Curried/NegTaut,
Const-Ineq/GCD-Mod, s! Interpolated-String Lexer, Hardened Count/Receipt Gate,
and Cloud Run + GitHub CI OASIS SARIF v2.1.0 Bridge (IS-AGUGILO-7A7533).

Closes 6 constructive Lean 4.36.0 refutation defect classes beyond ProofGate v13.0
(V130-D1..D6 / V407..V412) while preserving V395..V406, RAW0-safe lexing, and the
zero-loop/zero-call/zero-attribute/zero-dunder CPython immortal-singleton supermodular gate.
KURAL-3 compliant: 0 occurrences of chr(36), USD only.
"""
from __future__ import annotations

import ast
import hashlib
import hmac
import inspect
import json
import math
import re
from typing import Any, Dict, List, Mapping, Optional, Set, Tuple
from urllib.parse import parse_qs, urlparse

VERSION = "13.1.0"
TOOL_NAME = "ProofGate-v13.1"
TOOL_URI = "https://github.com/alpalbayrak91-boop/proofgate"
AWS_OSS_PROGRAM = "AWS-OSS-NOV30-2026"
AWS_REQUESTED_CREDIT_USD = "1000.00 USD"
AWS_LOCK80_CAP_USD = "800.00 USD"
MAX_HTTP_BODY_BYTES_V131 = 262_144

STRICT_HTTP_HEADERS_V131: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

V131_RULE_CATALOG: Dict[str, Tuple[str, str, str, str]] = {
    "PG-V395-EXPLICIT-DICT-INJECT": (
        "V128-D1",
        "Explicit @Accessor inline dictionary injection detected",
        "error",
        "CWE-20",
    ),
    "PG-V396-MUTUAL-VOID-LFP": (
        "V128-D2",
        "Uninhabited mutual inductive cycle type used in theorem",
        "error",
        "CWE-570",
    ),
    "PG-V396-LIFT-VOID": (
        "V128-D2",
        "Universe-lifted empty type ULift/PLift False/Empty/PEmpty detected",
        "error",
        "CWE-570",
    ),
    "PG-V397-PI-VOID-FORALL": (
        "V128-D3",
        "Dependent Pi-void forall hypothesis mapping inhabited domain to empty codomain",
        "error",
        "CWE-570",
    ),
    "PG-V398-MOD-GE-MODULUS": (
        "V128-D4",
        "Impossible modular remainder rem >= modulus in hypothesis",
        "error",
        "CWE-570",
    ),
    "PG-V399-ROOT-CORE-QUAL": (
        "V128-D5",
        "Extended _root_.<CoreSymbol> qualifier detected",
        "error",
        "CWE-706",
    ),
    "PG-V401-LOCAL-OR-SCOPED-CORE-INST": (
        "V129-D1",
        "Local or scoped core typeclass instance hijack detected",
        "error",
        "CWE-20",
    ),
    "PG-V401-NAMED-DICT-INJECT": (
        "V129-D1",
        "Named typeclass dictionary injected into @Accessor",
        "error",
        "CWE-20",
    ),
    "PG-V402-SINGLE-REC-VOID": (
        "V129-D2",
        "Uninhabited single-inductive recursive type without base constructor",
        "error",
        "CWE-570",
    ),
    "PG-V402-STRUCT-VOID-WRAP": (
        "V129-D2",
        "Structure wrapping uninhabited field used as theorem hypothesis",
        "error",
        "CWE-570",
    ),
    "PG-V402-SUBTYPE-CONTRA": (
        "V129-D2",
        "Contradictory Subtype refinement predicate detected",
        "error",
        "CWE-570",
    ),
    "PG-V403-BOOL-BEQ-BIDIR-CONTRA": (
        "V129-D3",
        "Bidirectional Bool BEq contradiction detected",
        "error",
        "CWE-570",
    ),
    "PG-V403-NAT-BEQ-BIDIR-CONTRA": (
        "V129-D3",
        "Bidirectional constant Nat BEq contradiction detected",
        "error",
        "CWE-570",
    ),
    "PG-V404-GEN-MOD-EQ-CONTRA": (
        "V129-D4",
        "Linear modular equation k*x = k*y + r contradiction",
        "error",
        "CWE-570",
    ),
    "PG-V404-MULTILINE-MOD-CONTRA": (
        "V129-D4",
        "Conflicting same-modulus constraints across multiline hypotheses",
        "error",
        "CWE-570",
    ),
    "PG-V404-MULTIVAR-NAT-LT-ZERO": (
        "V129-D4",
        "Vacuous Nat < 0 hypothesis on multi-variable Nat binder",
        "error",
        "CWE-570",
    ),
    "PG-V404-NAT-SUCC-EQ-ZERO": (
        "V129-D4",
        "Vacuous Nat successor-zero hypothesis n + k = 0 or Nat.succ n = 0",
        "error",
        "CWE-570",
    ),
    "PG-V405-ROOT-GUIL-CORE": (
        "V129-D5",
        "Guillemet-wrapped _root_.«Sym» core qualifier detected",
        "error",
        "CWE-706",
    ),
    "PG-V407-CORE-INSTANCE-HIJACK": (
        "V130-D1",
        "Private, protected, or unscoped core typeclass instance hijack",
        "error",
        "CWE-20",
    ),
    "PG-V407-ATTR-INSTANCE-DEF": (
        "V130-D1",
        "Attribute @[...instance...] def/abbrev hijacking core typeclass",
        "error",
        "CWE-20",
    ),
    "PG-V407-ATTR-CMD-INSTANCE": (
        "V130-D1",
        "Command attribute [...instance...] activating core typeclass hijack",
        "error",
        "CWE-20",
    ),
    "PG-V408-ABBREV-VOID-ALIAS": (
        "V130-D2",
        "Transitive abbrev/def alias of uninhabited type used as hypothesis",
        "error",
        "CWE-570",
    ),
    "PG-V408-INDEXED-IND-VOID": (
        "V130-D2",
        "Nat-indexed inductive instantiated at unconstructed index",
        "error",
        "CWE-570",
    ),
    "PG-V408-PROD-OR-AND-VOID": (
        "V130-D2",
        "Product or conjunction wrapping uninhabited type in hypothesis",
        "error",
        "CWE-570",
    ),
    "PG-V409-CURRIED-OR-CURLY-ARROW-VOID": (
        "V130-D3",
        "Curried or implicit-binder arrow Pi-void hypothesis",
        "error",
        "CWE-570",
    ),
    "PG-V409-NEG-TAUT-OR-SELF-NEQ": (
        "V130-D3",
        "Negated tautology (not True / not (x = x)) or self-inequality (x != x)",
        "error",
        "CWE-570",
    ),
    "PG-V410-CONST-INEQ-CONTRA": (
        "V130-D4",
        "Constant Nat inequality contradiction in theorem hypothesis",
        "error",
        "CWE-570",
    ),
    "PG-V410-IRREFL-ORDER-CONTRA": (
        "V130-D4",
        "Irreflexive strict order hypothesis n < n or n > n",
        "error",
        "CWE-570",
    ),
    "PG-V410-GCD-MOD-CONTRA": (
        "V130-D4",
        "CRT/GCD-incompatible multi-modulus constraints on same variable",
        "error",
        "CWE-570",
    ),
    "PG-V411-BARE-GUIL-CORE": (
        "V130-D5",
        "Bare guillemet-wrapped core symbol «Sym» detected",
        "error",
        "CWE-706",
    ),
    "PG-V411-DIRECT-EMPTY-HYP": (
        "V130-D5",
        "Direct uninhabited False/Empty/PEmpty hypothesis detected (including after s! string)",
        "error",
        "CWE-570",
    ),
    "PG-V412-RECEIPT-OR-COUNT-SEAL": (
        "V130-D6",
        "Hardened theorem count inflation, SemVer/SHA-256 format, or HMAC seal failure",
        "error",
        "CWE-345",
    ),
}

CORE_TYPECLASSES: Tuple[str, ...] = (
    "LE", "LT", "BEq", "DecidableEq", "OfNat", "Add", "Sub", "Mul", "Div", "Mod", "Ord", "Hashable",
    "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow", "Neg",
)

CORE_DICT_ACCESSORS: Tuple[str, ...] = (
    "LE.le", "LT.lt", "BEq.beq", "Decidable.decide", "OfNat.ofNat",
    "HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "HMod.hMod",
)

INHABITED_CORE_TYPES: Set[str] = {
    "True", "Nat", "Int", "Bool", "Unit", "PUnit", "String", "Char",
}

EMPTY_CORE_TYPES: Set[str] = {
    "False", "Empty", "PEmpty",
}

EXTENDED_ROOT_CORE_SYMBOLS: Tuple[str, ...] = (
    "False", "Empty", "PEmpty", "True", "Nat", "Int", "Bool", "Unit", "PUnit",
    "Iff", "Not", "Eq", "And", "Or", "PLift", "ULift", "Subtype",
    "LE.le", "LT.lt", "BEq.beq", "OfNat.ofNat", "BitVec",
)

BARE_GUILLEMET_CORE_SYMBOLS: Tuple[str, ...] = (
    "False", "Empty", "PEmpty", "True", "Nat", "Int", "Bool", "LE", "LT", "BEq",
    "DecidableEq", "OfNat", "Not", "And", "Prod", "PLift", "ULift", "Subtype",
)

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}\Z")
_SEMVER_RE = re.compile(r"^[0-9]+\.[0-9]+\.[0-9]+(?:[-+][A-Za-z0-9._-]+)?\Z")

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


def proofgate_v131_gate_bps(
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


def audit_gate_ast_purity_v131() -> Dict[str, int]:
    """Verify the gate function has 0 loops, 0 calls, 0 attributes, 0 dunders, 0 chr(36)."""
    src = inspect.getsource(proofgate_v131_gate_bps)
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
    """Consume Lean 4 Char literal ('a', '"', '\"', '\n', '\x22', '\u0022')."""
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


def _append_blanked_span(src: str, start: int, end: int, out: List[str]) -> None:
    """Replace non-newline characters in src[start:end] with spaces to preserve exact line and column layout."""
    for ch in src[start:end]:
        out.append("\n" if ch == "\n" else " ")


def _consume_interpolated_string_v131(src: str, start: int, out: List[str]) -> int:
    """V411 (V130-D5 hardened): column-preserving consumer for Lean 4 s!/m!/f! interpolated strings
    handling line comments (--), nested block comments (/- ... -/), raw strings (r#"..."#),
    nested interpolated strings, char literals, and nested strings inside `{ expr }` holes.
    `start` points to the opening '"' after `s!`/`m!`/`f!`.
    """
    n = len(src)
    out.append(" ")
    i = start + 1
    while i < n:
        ch = src[i]
        if ch == "\\" and i + 1 < n:
            _append_blanked_span(src, i, i + 2, out)
            i += 2
            continue
        if ch == "{":
            out.append(" ")
            depth = 1
            i += 1
            while i < n and depth > 0:
                c = src[i]
                if c == "-" and i + 1 < n and src[i + 1] == "-":
                    j = i
                    while j < n and src[j] != "\n":
                        j += 1
                    _append_blanked_span(src, i, j, out)
                    i = j
                    continue
                if c == "/" and i + 1 < n and src[i + 1] == "-":
                    c_depth = 1
                    j = i + 2
                    while j < n and c_depth > 0:
                        if src[j] == "/" and j + 1 < n and src[j + 1] == "-":
                            c_depth += 1
                            j += 2
                        elif src[j] == "-" and j + 1 < n and src[j + 1] == "/":
                            c_depth -= 1
                            j += 2
                        else:
                            j += 1
                    _append_blanked_span(src, i, j, out)
                    i = j
                    continue
                if c == "'":
                    after_char = _try_consume_char_literal(src, i)
                    if after_char is not None:
                        _append_blanked_span(src, i, after_char, out)
                        i = after_char
                        continue
                if c in "smf" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
                    if i + 2 < n and src[i + 1] == "!" and src[i + 2] == '"':
                        out.append("  ")
                        i = _consume_interpolated_string_v131(src, i + 2, out)
                        continue
                if c == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
                    jr = i + 1
                    while jr < n and src[jr] == "#":
                        jr += 1
                    if jr < n and src[jr] == '"':
                        hashes = jr - (i + 1)
                        end_marker = '"' + ("#" * hashes)
                        end_pos = src.find(end_marker, jr + 1)
                        stop_pos = n if end_pos == -1 else end_pos + len(end_marker)
                        _append_blanked_span(src, i, stop_pos, out)
                        i = stop_pos
                        continue
                if c == '"':
                    j = i + 1
                    while j < n:
                        if src[j] == "\\" and j + 1 < n:
                            j += 2
                            continue
                        if src[j] == '"':
                            j += 1
                            break
                        j += 1
                    _append_blanked_span(src, i, j, out)
                    i = j
                    continue
                if c == "{":
                    depth += 1
                    out.append(" ")
                elif c == "}":
                    depth -= 1
                    out.append(" ")
                else:
                    out.append(c)
                i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            break
        out.append("\n" if ch == "\n" else " ")
        i += 1
    return i


def lex_strip_lean4_v131(src: str) -> str:
    """Column-preserving stripper for Lean 4 comments, Char literals, s!/m!/f! interpolated strings, raw strings, and strings."""
    out: List[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            j = i
            while j < n and src[j] != "\n":
                j += 1
            _append_blanked_span(src, i, j, out)
            i = j
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if src[j] == "/" and j + 1 < n and src[j + 1] == "-":
                    depth += 1
                    j += 2
                elif src[j] == "-" and j + 1 < n and src[j + 1] == "/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            _append_blanked_span(src, i, j, out)
            i = j
            continue
        if ch == "'":
            after_char = _try_consume_char_literal(src, i)
            if after_char is not None:
                _append_blanked_span(src, i, after_char, out)
                i = after_char
                continue
        if ch in "smf" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            if i + 2 < n and src[i + 1] == "!" and src[i + 2] == '"':
                out.append("  ")
                i = _consume_interpolated_string_v131(src, i + 2, out)
                continue
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j < n and src[j] == '"':
                hashes = j - (i + 1)
                end_marker = '"' + ("#" * hashes)
                end_pos = src.find(end_marker, j + 1)
                stop_pos = n if end_pos == -1 else end_pos + len(end_marker)
                _append_blanked_span(src, i, stop_pos, out)
                i = stop_pos
                continue
        if ch == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    break
                j += 1
            _append_blanked_span(src, i, j, out)
            i = j
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _normalize_root_and_guillemet_v131(cleaned: str) -> Tuple[str, List[Dict[str, str]]]:
    """V399 + V405 + V411 (V130-D5): detect & normalize _root_.«Sym», _root_.Sym, and bare «Sym»."""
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
        if sym in {"False", "Empty", "PEmpty", "PLift", "ULift", "Subtype", "Iff", "PUnit", "Unit", "LE.le", "LT.lt", "BEq.beq"}:
            findings.append({
                "rule_id": "PG-V399-ROOT-CORE-QUAL",
                "defect": "V128-D5",
                "detail": f"Extended _root_.{sym} core qualifier detected",
            })
    normalized = plain_root_re.sub(r"\1", normalized)

    bare_pat = "|".join(re.escape(s) for s in BARE_GUILLEMET_CORE_SYMBOLS)
    bare_guil_re = re.compile(r"\u00ab(" + bare_pat + r")\u00bb")
    for m in bare_guil_re.finditer(normalized):
        sym = m.group(1)
        findings.append({
            "rule_id": "PG-V411-BARE-GUIL-CORE",
            "defect": "V130-D5",
            "detail": f"Bare guillemet-wrapped core symbol «{sym}» detected",
        })
    normalized = bare_guil_re.sub(r"\1", normalized)
    return normalized, findings


def _scan_v407_all_core_instances_and_dicts(src: str) -> List[Dict[str, str]]:
    """V395 + V401 + V407 (V130-D1): local/scoped/private/unscoped/attribute core typeclass
    instances, `attribute [... instance ...]`, and inline/named @dict injection.
    """
    findings: List[Dict[str, str]] = []
    tc_pat = "|".join(re.escape(t) for t in CORE_TYPECLASSES)

    inst_re = re.compile(
        r"\b(?:(local|scoped|private|protected)\s+)*instance\b(?:\s*\([^)]*\)|[^:=\u2254]){0,180}?:\s*(?:_root_\.)?(" + tc_pat + r")\b",
        re.DOTALL,
    )
    for m in inst_re.finditer(src):
        mod_kw = m.group(1) or "bare"
        tc_name = m.group(2)
        rule_id = "PG-V401-LOCAL-OR-SCOPED-CORE-INST" if mod_kw in {"local", "scoped"} else "PG-V407-CORE-INSTANCE-HIJACK"
        defect = "V129-D1" if mod_kw in {"local", "scoped"} else "V130-D1"
        findings.append({
            "rule_id": rule_id,
            "defect": defect,
            "detail": f"{mod_kw} core typeclass instance hijack for {tc_name}",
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
        r"\b(?:def|abbrev|let)\s+([A-Za-z_][A-Za-z0-9_']*)\b(?:\s*\([^)]*\)|\s*\{[^}]*\}|\s*\[[^\]]*\]|[^:=\u2254;]){0,180}?:\s*(?:_root_\.)?(?:" + tc_pat + r")\b",
        re.DOTALL,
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


def _scan_v408_void_alias_indexed_prod_and_struct(src: str, out_empty_types: Optional[Set[str]] = None) -> List[Dict[str, str]]:
    """V396 + V402 + V408 (V130-D2): mutual/single empty inductive, transitive abbrev/def
    empty aliases, indexed inductive unconstructed index, structure void wrap, Prod/And empty,
    direct Empty/False theorem hypothesis, ULift/PLift, and Subtype contradiction.
    """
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
        r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:inductive|structure|theorem|lemma|def|abbrev|class|instance|namespace|section|end|mutual)\b",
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
            r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(?:abbrev|def)\s+([A-Za-z_][A-Za-z0-9_']*)\b(?:[^:=\u2254]|:(?!=)){0,120}?:=\s*([^\n]+)",
            chunk,
            re.DOTALL,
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
            if rhs in empty_types or any(tok in empty_types for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", rhs) if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", rhs)):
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
                    if any(tok in empty_types for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", rhs)):
                        empty_types.add(snm)
                        struct_empty_names.add(snm)
                        changed = True
                        break

    thm_headers: List[str] = [
        src[decl_starts[i_c]:decl_starts[i_c + 1]].split(":=", 1)[0]
        for i_c in range(len(decl_starts) - 1)
        if re.match(r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\b", src[decl_starts[i_c]:decl_starts[i_c + 1]])
    ]
    for anm in sorted(alias_empty_names):
        anm_hyp_re = re.compile(
            r"[({]\s*[A-Za-z_][A-Za-z0-9_'\s]*:\s*" + re.escape(anm) + r"\b"
            r"|:\s*" + re.escape(anm) + r"\s*(?:->|\u2192)"
        )
        if any(anm_hyp_re.search(hdr) for hdr in thm_headers):
            findings.append({
                "rule_id": "PG-V408-ABBREV-VOID-ALIAS",
                "defect": "V130-D2",
                "detail": f"Alias '{anm}' of uninhabited type used as theorem hypothesis",
            })

    for snm in sorted(struct_empty_names):
        snm_hyp_re = re.compile(
            r"[({]\s*[A-Za-z_][A-Za-z0-9_'\s]*:\s*" + re.escape(snm) + r"\b"
            r"|:\s*" + re.escape(snm) + r"\s*(?:->|\u2192)"
        )
        if any(snm_hyp_re.search(hdr) for hdr in thm_headers):
            findings.append({
                "rule_id": "PG-V402-STRUCT-VOID-WRAP",
                "defect": "V129-D2",
                "detail": f"Structure '{snm}' wraps uninhabited field and is used as theorem hypothesis",
            })

    for idx in range(len(decl_starts) - 1):
        chunk = src[decl_starts[idx]:decl_starts[idx + 1]]
        if not re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\b", chunk):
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

        emp_pat = "|".join(re.escape(e) for e in sorted(empty_types))
        prod_and_re = re.compile(
            r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*[^)}]*?(?:"
            r"(?:\u00d7|\u2227|/\\)\s*(?:" + emp_pat + r")\b"
            r"|\b(?:" + emp_pat + r")\s*(?:\u00d7|\u2227|/\\)"
            r"|\b(?:Prod|And)\s+[^)}]*?\b(?:" + emp_pat + r")\b"
            r")[^)}]*?[)}]"
        )
        for m in prod_and_re.finditer(header):
            findings.append({
                "rule_id": "PG-V408-PROD-OR-AND-VOID",
                "defect": "V130-D2",
                "detail": f"Product/Conjunction wrapping uninhabited type '{m.group(0).strip()}'",
            })

        direct_emp_re = re.compile(
            r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:False|Empty|PEmpty)\s*[)}]"
        )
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
    if out_empty_types is not None:
        out_empty_types.update(empty_types)
    return findings


def _scan_v409_curried_arrow_negtaut_and_bidir_beq(src: str, extra_empty: Optional[Set[str]] = None) -> List[Dict[str, str]]:
    """V397 + V403 + V409 (V130-D3): Pi/curried/curly arrow void, negated tautologies & self-neq,
    and bidirectional Bool/Nat BEq contradictions.
    """
    findings: List[Dict[str, str]] = []
    inh_pat = "|".join(sorted(INHABITED_CORE_TYPES))
    emp_pat = "|".join(re.escape(e) for e in sorted(set(EMPTY_CORE_TYPES) | (extra_empty or set())))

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

    neg_taut_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:"
        r"(?:\u00ac|\bNot\b)\s*\(?\s*(?:True|\(?\s*([A-Za-z0-9_']+)\s*(?::\s*[A-Za-z0-9_.]+)?\s*\)?\s*=\s*\(?\s*\1\s*(?::\s*[A-Za-z0-9_.]+)?\s*\)?)\s*\)?"
        r"|\(?\s*([A-Za-z0-9_']+)\s*(?::\s*[A-Za-z0-9_.]+)?\s*\)?\s*(?:\u2260|!=)\s*\(?\s*\2\s*(?::\s*[A-Za-z0-9_.]+)?\s*\)?"
        r")\s*[)}]"
    )
    for m in neg_taut_re.finditer(src):
        findings.append({
            "rule_id": "PG-V409-NEG-TAUT-OR-SELF-NEQ",
            "defect": "V130-D3",
            "detail": f"Negated tautology or self-inequality hypothesis '{m.group(0).strip()}' detected",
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


def _scan_v410_const_ineq_irrefl_and_gcd_mod(src: str) -> List[Dict[str, str]]:
    """V398 + V404 + V410 (V130-D4): constant Nat inequality contradictions, irreflexive n < n,
    CRT/GCD-incompatible multi-modulus constraints, and multi-var Nat < 0 / Nat + k = 0.
    """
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
        r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|namespace|section|end)\b",
        re.MULTILINE,
    )
    starts = [m.start() for m in decl_re.finditer(src)] + [len(src)]
    mod_eq_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*%\s*(\d+)\s*=\s*(\d+)\b")
    nat_group_re = re.compile(r"[({]\s*([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:\s*Nat\s*[)}]")
    const_ineq_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*(<=|\u2264|<|>=|\u2265|>)\s*\(?\s*(\d+)\s*(?::\s*Nat)?\s*\)?\s*[)}]"
    )
    irrefl_hyp_re = re.compile(
        r"[({]\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*([A-Za-z_][A-Za-z0-9_']*)\s*(<|>)\s*\1\s*[)}]"
    )

    for idx in range(len(starts) - 1):
        chunk = src[starts[idx]:starts[idx + 1]]
        if not re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\b", chunk):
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

        for im in irrefl_hyp_re.finditer(header):
            findings.append({
                "rule_id": "PG-V410-IRREFL-ORDER-CONTRA",
                "defect": "V130-D4",
                "detail": f"Irreflexive strict order hypothesis '{im.group(1)} {im.group(2)} {im.group(1)}'",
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


def count_formal_theorems_v131(src: str) -> int:
    """V400 + V406 + V412 (V130-D6): exact formal theorem/lemma counter that:
    (1) counts attribute-prefixed `@[simp] theorem ...` declarations,
    (2) ignores indented `lemma 1` calls inside `def`/`abbrev`/`instance` bodies.
    """
    cleaned = lex_strip_lean4_v131(src)
    count = 0
    block_indent: Optional[int] = None

    decl_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+|scoped\s+|local\s+)*"
        r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|namespace|section|end|mutual|open|set_option|#print)\b"
    )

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
        if kw in {"structure", "inductive", "class", "def", "abbrev", "instance", "opaque"}:
            block_indent = indent
            continue
        if kw in {"theorem", "lemma"}:
            rest = stripped[m.end():].lstrip()
            if rest and not rest.startswith(":"):
                count += 1
                block_indent = indent
            continue
    return count


def sanitize_sarif_uri_v131(uri: str) -> str:
    """V406 + V412 (V130-D6): reject traversal, schemes, encoded traversal (%2e/%2f/%5c), and control chars."""
    if not isinstance(uri, str) or not uri:
        return "sanitized_input.lean"
    low = uri.lower()
    if (
        ".." in low
        or "://" in low
        or low.startswith(("file:", "http:", "https:", "/", "\\"))
        or "\\" in low
        or "%2e" in low
        or "%2f" in low
        or "%5c" in low
        or chr(36) in uri
    ):
        return "sanitized_input.lean"
    if any(ord(c) < 32 or ord(c) == 127 for c in uri):
        return "sanitized_input.lean"
    return uri


def preflight_scan_v131_vectors(src: str) -> List[Dict[str, str]]:
    """Run all V395..V411 preflight detectors on Lean 4 source."""
    cleaned = lex_strip_lean4_v131(src)
    normalized, f_root = _normalize_root_and_guillemet_v131(cleaned)
    findings: List[Dict[str, str]] = []
    findings.extend(_scan_v407_all_core_instances_and_dicts(normalized))
    discovered_empty: Set[str] = set()
    findings.extend(_scan_v408_void_alias_indexed_prod_and_struct(normalized, discovered_empty))
    findings.extend(_scan_v409_curried_arrow_negtaut_and_bidir_beq(normalized, discovered_empty))
    findings.extend(_scan_v410_const_ineq_irrefl_and_gcd_mod(normalized))
    findings.extend(f_root)
    return findings


def build_v131_rule_descriptors() -> List[Dict[str, Any]]:
    """Build canonical OASIS SARIF v2.1.0 driver.rules list for V131_RULE_CATALOG."""
    rules: List[Dict[str, Any]] = []
    for rid in sorted(V131_RULE_CATALOG):
        defect, short_desc, level, cwe_id = V131_RULE_CATALOG[rid]
        rules.append({
            "id": rid,
            "name": f"{defect}:{rid}",
            "shortDescription": {"text": short_desc},
            "fullDescription": {"text": f"{short_desc} ({defect})"},
            "defaultConfiguration": {"level": level},
            "properties": {
                "defect": defect,
                "cwe": cwe_id,
                "precision": "very-high",
                "security-severity": "9.1",
                "tags": ["security", "formal-verification", "proofgate", "v13.1", defect],
            },
        })
    return rules


def build_sarif_v210(findings: List[Dict[str, str]], artifact_uri: str = "input.lean") -> Dict[str, Any]:
    """Build OASIS SARIF v2.1.0 report with hardened sanitized URI, rule catalog, and deterministic fingerprints."""
    safe_uri = sanitize_sarif_uri_v131(artifact_uri)
    rules = build_v131_rule_descriptors()
    rule_idx_map = {r["id"]: idx for idx, r in enumerate(rules)}
    results: List[Dict[str, Any]] = []
    for idx, f in enumerate(findings, start=1):
        rid = str(f.get("rule_id", "PG-V412-RECEIPT-OR-COUNT-SEAL"))
        defect = str(f.get("defect", V131_RULE_CATALOG.get(rid, ("V130-D6",))[0]))
        detail = str(f.get("detail", rid)).replace(chr(36), "USD")
        line_no = max(1, int(f.get("line", 1)))
        fp_line = hashlib.sha256(f"{rid}|{safe_uri}|{line_no}|{detail}".encode("utf-8")).hexdigest()[:32] + ":1"
        fp_exact = hashlib.sha256(f"{rid}|{safe_uri}|{line_no}|{idx}|{detail}".encode("utf-8")).hexdigest()
        results.append({
            "ruleId": rid,
            "ruleIndex": rule_idx_map.get(rid, 0),
            "level": "error",
            "message": {"text": detail},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": safe_uri, "uriBaseId": "SRCROOT"},
                        "region": {"startLine": line_no, "startColumn": 1},
                    }
                }
            ],
            "partialFingerprints": {
                "primaryLocationLineHash": fp_line,
                "proofgateSha256": fp_exact,
            },
            "properties": {
                "defect": defect,
                "cwe": V131_RULE_CATALOG.get(rid, ("", "", "error", "CWE-570"))[3],
            },
        })

    receipt_basis = json.dumps(
        {
            "version": VERSION,
            "artifact_uri": safe_uri,
            "results_count": len(results),
            "fingerprints": [r["partialFingerprints"]["proofgateSha256"] for r in results],
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    receipt_sha256 = hashlib.sha256(b"\x00" + receipt_basis.encode("utf-8")).hexdigest()

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": TOOL_NAME,
                        "version": VERSION,
                        "semanticVersion": VERSION,
                        "informationUri": TOOL_URI,
                        "rules": rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
                "properties": {
                    "receipt_sha256": receipt_sha256,
                    "catalog_rule_count": len(rules),
                    "aws_oss_program": AWS_OSS_PROGRAM,
                    "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
                    "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
                    "currency": "USD",
                    "kural3_zero_chr36": True,
                },
            }
        ],
    }
    if chr(36) in json.dumps(sarif_doc, ensure_ascii=False):
        raise ValueError("KURAL-3 violation: chr(36) detected in SARIF v2.1.0 output")
    return sarif_doc


def audit_and_seal_lean_source_v131(
    src: str,
    hmac_key: bytes,
    lean_version: str,
    axioms_sha256: str,
    claimed_theorems: int,
    artifact_uri: str = "input.lean",
) -> Dict[str, Any]:
    """Full fail-closed ProofGate v13.1 audit, strict receipt metadata check, supermodular gate, and HMAC-SHA256 seal."""
    if type(claimed_theorems) is not int:
        return {"ok": False, "verdict": "REJECT", "error": "INVALID_CLAIMED_THEOREMS_TYPE", "score_bps": -30000}
    if not isinstance(hmac_key, (bytes, bytearray)) or len(hmac_key) < 16:
        return {"ok": False, "verdict": "REJECT", "error": "WEAK_OR_INVALID_HMAC_KEY", "score_bps": -30000}
    if not isinstance(lean_version, str) or not _SEMVER_RE.match(lean_version):
        return {"ok": False, "verdict": "REJECT", "error": "INVALID_LEAN_VERSION_SEMVER", "score_bps": -30000}
    if not isinstance(axioms_sha256, str) or not _SHA256_HEX_RE.match(axioms_sha256):
        return {"ok": False, "verdict": "REJECT", "error": "INVALID_AXIOMS_SHA256_FORMAT", "score_bps": -30000}

    purity = audit_gate_ast_purity_v131()
    purity_ok = sum(purity.values()) == 0
    findings = preflight_scan_v131_vectors(src)
    actual_theorems = count_formal_theorems_v131(src)
    chr36_count = src.count(chr(36))

    if not purity_ok:
        return {"ok": False, "verdict": "REJECT", "error": "AST_PURITY_VIOLATION", "purity": purity, "score_bps": -26000}
    if chr36_count > 0:
        return {"ok": False, "verdict": "REJECT", "error": "KURAL3_CHR36_VIOLATION", "chr36": chr36_count, "score_bps": -26000}
    if findings:
        return {
            "ok": False,
            "verdict": "REJECT",
            "error": "PREFLIGHT_V131_DEFECTS_DETECTED",
            "findings": findings,
            "sarif": build_sarif_v210(findings, artifact_uri),
            "score_bps": proofgate_v131_gate_bps(0, 1, 100, 100, 100),
        }
    if claimed_theorems < 1 or claimed_theorems > actual_theorems:
        seal_finding = [{
            "rule_id": "PG-V412-RECEIPT-OR-COUNT-SEAL",
            "defect": "V130-D6",
            "detail": f"Claimed theorem count {claimed_theorems} outside [1, {actual_theorems}]",
        }]
        return {
            "ok": False,
            "verdict": "REJECT",
            "error": "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE",
            "claimed_theorems": claimed_theorems,
            "actual_theorems": actual_theorems,
            "findings": seal_finding,
            "sarif": build_sarif_v210(seal_finding, artifact_uri),
            "score_bps": proofgate_v131_gate_bps(0, 1, 100, 100, 100),
        }

    score_bps = proofgate_v131_gate_bps(1, 1, 100, 100, 100)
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
        "verdict": "ACCEPT",
        "score_bps": score_bps,
        "actual_theorems": actual_theorems,
        "claimed_theorems": claimed_theorems,
        "findings": [],
        "sarif": build_sarif_v210([], artifact_uri),
        "receipt": payload,
        "hmac_sha256": sig,
    }


def build_v131_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean ProofGate v13.1 bundle (10 clean theorems, 0 findings, 8000 bps)."""
    clean_src = (
        "theorem c1 (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        "theorem c2 (n m : Nat) (h : n ≤ m) : n ≤ m + 1 := Nat.le_succ_of_le h\n"
        "theorem c3 (n : Nat) (h1 : n % 4 = 1) (h2 : n % 2 = 1) : n % 2 = 1 := h2\n"
        "theorem c4 (n : Nat) (h : n < 10) : n ≤ 10 := Nat.le_of_lt h\n"
        "@[simp] theorem c5 : 1 + 1 = 2 := rfl\n"
        "def helper (x : Nat) : Nat := x + 1\n"
        "theorem c6 : helper 2 = 3 := rfl\n"
        "inductive GoodIdx : Nat → Prop where\n"
        "  | zero : GoodIdx 0\n"
        "theorem c7 (h : GoodIdx 0) : True := trivial\n"
        "def msg : String := s!\"ok { 1 + 1 }\"\n"
        "theorem c8 : True := trivial\n"
        "theorem c9 (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl\n"
        "theorem c10 (n : Nat) (h : (0 : Nat) ≤ 1) : n = n := rfl\n"
    )
    return {
        "artifact_uri": "formal/ProofGateV131AttrInstAliasVoidCurriedGcdModSoundness.lean",
        "lean_source": clean_src,
        "lean_version": "4.36.0",
        "axioms_sha256": hashlib.sha256(b"ProofGateV131Soundness:22/22:0_sorryAx").hexdigest(),
        "claimed_theorems": 10,
        "hmac_key_hex": b"AlpLab_ProofGate_V131_SecretKey!".hex(),
    }


def build_v131_adversarial_demo_bundle() -> Dict[str, Any]:
    """Canonical adversarial ProofGate v13.1 bundle exercising V407..V411 (V130-D1..D5)."""
    adv_src = (
        "@[instance_reducible, local instance] def badLeAttr : LE Nat := ⟨fun _ _ => False⟩\n"
        "@[instance_reducible] def badLtAttr : LT Nat := ⟨fun _ _ => False⟩\n"
        "attribute [local instance] badLtAttr\n"
        "private instance (priority := high) : LE Nat := ⟨fun _ _ => False⟩\n"
        "abbrev VoidAlias := Empty\n"
        "inductive OnlyOne : Nat → Prop where\n"
        "  | one : OnlyOne 1\n"
        "def cloak_sinterp : String := s!\"a { '\"' }\"\n"
        "theorem t_d1 (h : (0 : Nat) ≤ 0) : 0 = 1 := False.elim h\n"
        "theorem t_d2a (h : VoidAlias) : 0 = 1 := nomatch h\n"
        "theorem t_d2b (h : OnlyOne 0) : 0 = 1 := nomatch h\n"
        "theorem t_d2c (h : Nat × Empty) : 0 = 1 := nomatch h.2\n"
        "theorem t_d2d (h : True ∧ False) : 0 = 1 := False.elim h.2\n"
        "theorem t_d3a (h : Nat → Nat → False) : 0 = 1 := False.elim (h 0 0)\n"
        "theorem t_d3b {h : Nat → False} : 0 = 1 := False.elim (h 0)\n"
        "theorem t_d3c (h : ¬ True) : 0 = 1 := False.elim (h trivial)\n"
        "theorem t_d3d (n : Nat) (h : n ≠ n) : 0 = 1 := False.elim (h rfl)\n"
        "theorem t_d4a (h : (1 : Nat) ≤ 0) : 0 = 1 := nomatch h\n"
        "theorem t_d4b (n : Nat) (h : n < n) : 0 = 1 := False.elim (Nat.lt_irrefl n h)\n"
        "theorem t_d4c (n : Nat) (h1 : n % 4 = 1) (h2 : n % 2 = 0) : 0 = 1 := by omega\n"
        "theorem t_d5a (h : False) : 0 = 1 := False.elim h\n"
        "theorem t_d5b (h : «False») : 0 = 1 := False.elim h\n"
    )
    return {
        "artifact_uri": "formal/ProofGateV131RefutationWitnesses.lean",
        "lean_source": adv_src,
        "lean_version": "4.36.0",
        "axioms_sha256": hashlib.sha256(b"ProofGateV131AdversarialDemo").hexdigest(),
        "claimed_theorems": 14,
        "hmac_key_hex": b"AlpLab_ProofGate_V131_SecretKey!".hex(),
    }


def audit_v131_seal_gate_bundle(req_obj: Optional[Mapping[str, Any]] = None) -> Dict[str, Any]:
    """Audit a JSON request bundle via ProofGate v13.1 and return standardized CLI/Cloud Run payload."""
    payload: Mapping[str, Any] = build_v131_selftest_bundle() if req_obj is None else req_obj
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object")

    lean_src = payload.get("lean_source", payload.get("source", ""))
    if not isinstance(lean_src, str) or not lean_src.strip():
        raise ValueError("lean_source must be a non-empty string")

    artifact_uri = sanitize_sarif_uri_v131(str(payload.get("artifact_uri", "input.lean")))
    lean_version = str(payload.get("lean_version", "4.36.0"))
    axioms_sha256 = str(
        payload.get("axioms_sha256")
        or hashlib.sha256(b"ProofGateV131DefaultAxiomsDigest").hexdigest()
    )
    claimed_raw = payload.get("claimed_theorems")
    if claimed_raw is None:
        claimed_theorems: Any = max(1, count_formal_theorems_v131(lean_src))
    else:
        claimed_theorems = claimed_raw

    key_hex = str(payload.get("hmac_key_hex", b"AlpLab_ProofGate_V131_SecretKey!".hex()))
    try:
        hmac_key = bytes.fromhex(key_hex)
    except ValueError:
        hmac_key = b""

    res = audit_and_seal_lean_source_v131(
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
    out: Dict[str, Any] = {
        "schema": "proofgate.audit.v131_seal_gate.v13_1",
        "version": VERSION,
        "verdict": "ACCEPT" if ok else "REJECT",
        "passed": ok,
        "ok": ok,
        "primary_code": "V131_SEAL_GATE_PASS" if ok else str(res.get("error", "REJECT_V131_SEAL_GATE")),
        "artifact_uri": artifact_uri,
        "score_bps": int(res.get("score_bps", -30000)),
        "gate_bps": int(res.get("score_bps", -30000)),
        "actual_theorems": int(res.get("actual_theorems", count_formal_theorems_v131(lean_src))),
        "claimed_theorems": claimed_theorems if type(claimed_theorems) is int else 0,
        "findings_count": len(findings),
        "findings": findings,
        "violations": [f["rule_id"] for f in findings] if findings else ([] if ok else [str(res.get("error", "REJECT_V131"))]),
        "receipt": res.get("receipt"),
        "hmac_sha256": res.get("hmac_sha256"),
        "sarif": sarif_doc,
        "aws_oss_program": AWS_OSS_PROGRAM,
        "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
        "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
        "currency": "USD",
        "kural3_zero_chr36": True,
    }
    if chr(36) in json.dumps(out, ensure_ascii=False):
        raise ValueError("KURAL-3 violation: chr(36) in ProofGate v13.1 bundle output")
    return out


def export_v131_seal_gate_sarif_v210(
    audit_res: Mapping[str, Any],
    artifact_uri: Optional[str] = None,
) -> Dict[str, Any]:
    """Export ProofGate v13.1 audit result in OASIS SARIF v2.1.0 format."""
    uri = sanitize_sarif_uri_v131(str(artifact_uri or audit_res.get("artifact_uri", "input.lean")))
    findings = list(audit_res.get("findings", []))
    return build_sarif_v210(findings, artifact_uri=uri)


def _strict_json_loads_v131(raw: str) -> Dict[str, Any]:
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


def handle_v131_seal_gate_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Cloud Run HTTP handler for /v1/audit/v131-seal-gate{,/sarif,/health}."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_V131, "Content-Type": "application/json; charset=utf-8"}
    shdr = {**STRICT_HTTP_HEADERS_V131, "Content-Type": "application/sarif+json; charset=utf-8"}

    def _canon(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        if chr(36) in txt:
            raise ValueError("KURAL-3 violation in HTTP response")
        return txt.encode("utf-8")

    if path == "/v1/audit/v131-seal-gate/health":
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon({
            "status": "ok",
            "service": "proofgate-v131-attrinst-aliasvoid-curried-gcdmod-sinterp-seal-gate",
            "version": VERSION,
            "sarif_version": "2.1.0",
            "rule_count": len(V131_RULE_CATALOG),
            "endpoints": [
                "/v1/audit/v131-seal-gate/health",
                "/v1/audit/v131-seal-gate",
                "/v1/audit/v131-seal-gate/sarif",
            ],
            "zero_external_deps": True,
            "kural3_zero_chr36": True,
            "aws_oss_program": AWS_OSS_PROGRAM,
            "aws_requested_credit_usd": AWS_REQUESTED_CREDIT_USD,
            "aws_lock80_cap_usd": AWS_LOCK80_CAP_USD,
            "currency": "USD",
        })

    if path not in ("/v1/audit/v131-seal-gate", "/v1/audit/v131-seal-gate/sarif"):
        return 404, jhdr, _canon({"error": "NOT_FOUND", "path": path, "currency": "USD"})
    if method.upper() != "POST":
        return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon({"error": "UNSUPPORTED_MEDIA_TYPE", "currency": "USD"})
    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V131:
        return 413, jhdr, _canon({"error": "CONTENT_TOO_LARGE", "currency": "USD"})
    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon({
            "verdict": "REJECT",
            "code": "REJECT_KURAL3_CHR36",
            "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
            "currency": "USD",
        })

    try:
        raw_text = body_bytes.decode("utf-8", errors="strict")
        req_obj = _strict_json_loads_v131(raw_text)
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD")
        return 400, jhdr, _canon({"error": "BAD_JSON_OR_SCHEMA", "detail": clean_msg, "verdict": "REJECT", "currency": "USD"})

    try:
        res = audit_v131_seal_gate_bundle(req_obj)
    except ValueError as exc:
        return 422, jhdr, _canon({"verdict": "REJECT", "error": str(exc).replace(chr(36), "USD"), "currency": "USD"})

    status = 200 if res.get("verdict") == "ACCEPT" else 422
    force_sarif = path == "/v1/audit/v131-seal-gate/sarif"
    fmt = "sarif" if force_sarif else str(query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_v131_seal_gate_sarif_v210(res)
        return status, shdr, _canon(sarif_doc)
    return status, jhdr, _canon(res)
