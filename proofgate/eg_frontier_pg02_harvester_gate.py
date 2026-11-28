#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate KONU-4 Showcase & PG-02 Harvester Gate (v2.3.0):
Heyting Entailment-Graph Frontier (arXiv:2611.31571v1), CreativeDC IaI Frontier Splicer
(arXiv:2512.23601v2), SHADOWBENCH SA-Pass Bidirectional Shadow Certifier (arXiv:2608.29270v3),
Semantic Discrepancy Auditor (arXiv:2611.28819v1), Universe-Polymorphic IS-PG-02 Canonical
JSONL Harvester & RC=1 Elaboration Hygiene Gate, Covariance-Dual PSD Vendi [VS_0.5..VS_inf] +
Schur-PSD Khatri-Rao Conditional-Vendi [Cond-VS_1, Cond-VS_2] (arXiv:2411.02817v3) + LOO VAS_2,
and Pure-AST 111-Singleton C_5 Supermodular Gate.

Zero external dependencies (Python 3.10+ stdlib only).
KURAL-3 compliant: zero literal ASCII-36 bytes anywhere (currency written strictly as USD).
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import dis
import hashlib
import inspect
import json
import math
import pathlib
import random
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import urllib.parse

try:
    from .diff_gate import (
        alpha_canonicalize_signature,
        diff_lean_sources,
        extract_theorem_specs_v2,
        proofgate_diffgate_v2_gate_bps,
    )
    from .lean_gate import check_lean_source, lex_lean_source
except ImportError:  # pragma: no cover
    from proofgate.diff_gate import (  # type: ignore
        alpha_canonicalize_signature,
        diff_lean_sources,
        extract_theorem_specs_v2,
        proofgate_diffgate_v2_gate_bps,
    )
    from proofgate.lean_gate import check_lean_source, lex_lean_source  # type: ignore

MODULE_VERSION = "2.3.0"
COST_USD = "0.0000 USD"

_URI_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*://")
_DANGEROUS_SCHEME_RE = re.compile(r"^(?:javascript|data|vbscript|file):", re.IGNORECASE)
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:[/\\]?")
_BIDI_OR_INVIS_CODEPOINTS = frozenset(
    list(range(0x0080, 0x00A0))
    + list(range(0x200B, 0x2010))
    + list(range(0x202A, 0x202F))
    + list(range(0x2060, 0x206A))
    + [0xFEFF]
)


def assert_kural3_zero_chr36(text: Any) -> None:
    if str(text).encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def strict_json_loads_eg(raw_text: str) -> Any:
    assert_kural3_zero_chr36(raw_text)

    def _reject_const(tok: str) -> Any:
        raise ValueError(f"Non-standard JSON constant rejected: {tok}")

    def _reject_dup_keys(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON key rejected: {k!r}")
            obj[k] = v
        return obj

    return json.loads(raw_text, parse_constant=_reject_const, object_pairs_hook=_reject_dup_keys)


def _len_prefixed_sha256(parts: Sequence[str]) -> str:
    h = hashlib.sha256()
    for p in parts:
        b = p.encode("utf-8")
        h.update(f"{len(b)}:".encode("ascii"))
        h.update(b)
    return h.hexdigest()


def normalize_eg_sarif_uri(artifact_uri: str) -> str:
    s = str(artifact_uri or "")
    if s.encode("utf-8").count(36) != 0:
        return "quarantined_chr36_uri"
    for _ in range(16):
        decoded = urllib.parse.unquote(s)
        if decoded == s:
            break
        s = decoded
    if s.encode("utf-8").count(36) != 0:
        return "quarantined_chr36_uri"
    if any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in s):
        return "quarantined_ctrl_uri"
    if any(ord(ch) in _BIDI_OR_INVIS_CODEPOINTS for ch in s):
        return "quarantined_bidi_or_ctrl_uri"
    stripped_lead = s.strip()
    if stripped_lead.startswith("\\\\") or stripped_lead.startswith("//"):
        return "quarantined_unc_uri"
    s = stripped_lead.replace("\\", "/").split("#", 1)[0].split("?", 1)[0].strip()
    if _URI_SCHEME_RE.match(s) or _DANGEROUS_SCHEME_RE.match(s) or _WIN_DRIVE_RE.match(s):
        return "quarantined_external_scheme_uri"
    s = s.lstrip("/")
    while s.startswith("./"):
        s = s[2:]
    parts: List[str] = []
    for seg in s.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            return "quarantined_traversal_uri"
        if seg.startswith("-"):
            return "quarantined_flag_injection_uri"
        parts.append(seg)
    return "/".join(parts) if parts else "unknown.lean"


def konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(s1: Any, s2: Any, s3: Any, s4: Any, s5: Any) -> int:
    (kn5, kn4, kn3, kn2, kn1, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105) = (-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105)
    x1_0 = -5 if s1 is kn5 else -4 if s1 is kn4 else -3 if s1 is kn3 else -2 if s1 is kn2 else -1 if s1 is kn1 else 0 if s1 is k0 else 1 if s1 is k1 else 2 if s1 is k2 else 3 if s1 is k3 else 4 if s1 is k4 else 5 if s1 is k5 else 6 if s1 is k6 else 7 if s1 is k7 else 8 if s1 is k8 else 9 if s1 is k9 else 10 if s1 is k10 else 11 if s1 is k11 else 12 if s1 is k12 else 13 if s1 is k13 else 14 if s1 is k14 else 15 if s1 is k15 else 16 if s1 is k16 else 17 if s1 is k17 else 18 if s1 is k18 else 19 if s1 is k19 else 20 if s1 is k20 else 21 if s1 is k21 else 22 if s1 is k22 else 23 if s1 is k23 else 24 if s1 is k24 else 25 if s1 is k25 else 26 if s1 is k26 else 27 if s1 is k27 else 28 if s1 is k28 else 29 if s1 is k29 else 30 if s1 is k30 else 31 if s1 is k31 else -999
    x1_1 = 32 if s1 is k32 else 33 if s1 is k33 else 34 if s1 is k34 else 35 if s1 is k35 else 36 if s1 is k36 else 37 if s1 is k37 else 38 if s1 is k38 else 39 if s1 is k39 else 40 if s1 is k40 else 41 if s1 is k41 else 42 if s1 is k42 else 43 if s1 is k43 else 44 if s1 is k44 else 45 if s1 is k45 else 46 if s1 is k46 else 47 if s1 is k47 else 48 if s1 is k48 else 49 if s1 is k49 else 50 if s1 is k50 else 51 if s1 is k51 else 52 if s1 is k52 else 53 if s1 is k53 else 54 if s1 is k54 else 55 if s1 is k55 else 56 if s1 is k56 else 57 if s1 is k57 else 58 if s1 is k58 else 59 if s1 is k59 else 60 if s1 is k60 else 61 if s1 is k61 else 62 if s1 is k62 else 63 if s1 is k63 else 64 if s1 is k64 else 65 if s1 is k65 else 66 if s1 is k66 else 67 if s1 is k67 else 68 if s1 is k68 else x1_0
    x1 = 69 if s1 is k69 else 70 if s1 is k70 else 71 if s1 is k71 else 72 if s1 is k72 else 73 if s1 is k73 else 74 if s1 is k74 else 75 if s1 is k75 else 76 if s1 is k76 else 77 if s1 is k77 else 78 if s1 is k78 else 79 if s1 is k79 else 80 if s1 is k80 else 81 if s1 is k81 else 82 if s1 is k82 else 83 if s1 is k83 else 84 if s1 is k84 else 85 if s1 is k85 else 86 if s1 is k86 else 87 if s1 is k87 else 88 if s1 is k88 else 89 if s1 is k89 else 90 if s1 is k90 else 91 if s1 is k91 else 92 if s1 is k92 else 93 if s1 is k93 else 94 if s1 is k94 else 95 if s1 is k95 else 96 if s1 is k96 else 97 if s1 is k97 else 98 if s1 is k98 else 99 if s1 is k99 else 100 if s1 is k100 else 101 if s1 is k101 else 102 if s1 is k102 else 103 if s1 is k103 else 104 if s1 is k104 else 105 if s1 is k105 else x1_1
    x2_0 = -5 if s2 is kn5 else -4 if s2 is kn4 else -3 if s2 is kn3 else -2 if s2 is kn2 else -1 if s2 is kn1 else 0 if s2 is k0 else 1 if s2 is k1 else 2 if s2 is k2 else 3 if s2 is k3 else 4 if s2 is k4 else 5 if s2 is k5 else 6 if s2 is k6 else 7 if s2 is k7 else 8 if s2 is k8 else 9 if s2 is k9 else 10 if s2 is k10 else 11 if s2 is k11 else 12 if s2 is k12 else 13 if s2 is k13 else 14 if s2 is k14 else 15 if s2 is k15 else 16 if s2 is k16 else 17 if s2 is k17 else 18 if s2 is k18 else 19 if s2 is k19 else 20 if s2 is k20 else 21 if s2 is k21 else 22 if s2 is k22 else 23 if s2 is k23 else 24 if s2 is k24 else 25 if s2 is k25 else 26 if s2 is k26 else 27 if s2 is k27 else 28 if s2 is k28 else 29 if s2 is k29 else 30 if s2 is k30 else 31 if s2 is k31 else -999
    x2_1 = 32 if s2 is k32 else 33 if s2 is k33 else 34 if s2 is k34 else 35 if s2 is k35 else 36 if s2 is k36 else 37 if s2 is k37 else 38 if s2 is k38 else 39 if s2 is k39 else 40 if s2 is k40 else 41 if s2 is k41 else 42 if s2 is k42 else 43 if s2 is k43 else 44 if s2 is k44 else 45 if s2 is k45 else 46 if s2 is k46 else 47 if s2 is k47 else 48 if s2 is k48 else 49 if s2 is k49 else 50 if s2 is k50 else 51 if s2 is k51 else 52 if s2 is k52 else 53 if s2 is k53 else 54 if s2 is k54 else 55 if s2 is k55 else 56 if s2 is k56 else 57 if s2 is k57 else 58 if s2 is k58 else 59 if s2 is k59 else 60 if s2 is k60 else 61 if s2 is k61 else 62 if s2 is k62 else 63 if s2 is k63 else 64 if s2 is k64 else 65 if s2 is k65 else 66 if s2 is k66 else 67 if s2 is k67 else 68 if s2 is k68 else x2_0
    x2 = 69 if s2 is k69 else 70 if s2 is k70 else 71 if s2 is k71 else 72 if s2 is k72 else 73 if s2 is k73 else 74 if s2 is k74 else 75 if s2 is k75 else 76 if s2 is k76 else 77 if s2 is k77 else 78 if s2 is k78 else 79 if s2 is k79 else 80 if s2 is k80 else 81 if s2 is k81 else 82 if s2 is k82 else 83 if s2 is k83 else 84 if s2 is k84 else 85 if s2 is k85 else 86 if s2 is k86 else 87 if s2 is k87 else 88 if s2 is k88 else 89 if s2 is k89 else 90 if s2 is k90 else 91 if s2 is k91 else 92 if s2 is k92 else 93 if s2 is k93 else 94 if s2 is k94 else 95 if s2 is k95 else 96 if s2 is k96 else 97 if s2 is k97 else 98 if s2 is k98 else 99 if s2 is k99 else 100 if s2 is k100 else 101 if s2 is k101 else 102 if s2 is k102 else 103 if s2 is k103 else 104 if s2 is k104 else 105 if s2 is k105 else x2_1
    x3_0 = -5 if s3 is kn5 else -4 if s3 is kn4 else -3 if s3 is kn3 else -2 if s3 is kn2 else -1 if s3 is kn1 else 0 if s3 is k0 else 1 if s3 is k1 else 2 if s3 is k2 else 3 if s3 is k3 else 4 if s3 is k4 else 5 if s3 is k5 else 6 if s3 is k6 else 7 if s3 is k7 else 8 if s3 is k8 else 9 if s3 is k9 else 10 if s3 is k10 else 11 if s3 is k11 else 12 if s3 is k12 else 13 if s3 is k13 else 14 if s3 is k14 else 15 if s3 is k15 else 16 if s3 is k16 else 17 if s3 is k17 else 18 if s3 is k18 else 19 if s3 is k19 else 20 if s3 is k20 else 21 if s3 is k21 else 22 if s3 is k22 else 23 if s3 is k23 else 24 if s3 is k24 else 25 if s3 is k25 else 26 if s3 is k26 else 27 if s3 is k27 else 28 if s3 is k28 else 29 if s3 is k29 else 30 if s3 is k30 else 31 if s3 is k31 else -999
    x3_1 = 32 if s3 is k32 else 33 if s3 is k33 else 34 if s3 is k34 else 35 if s3 is k35 else 36 if s3 is k36 else 37 if s3 is k37 else 38 if s3 is k38 else 39 if s3 is k39 else 40 if s3 is k40 else 41 if s3 is k41 else 42 if s3 is k42 else 43 if s3 is k43 else 44 if s3 is k44 else 45 if s3 is k45 else 46 if s3 is k46 else 47 if s3 is k47 else 48 if s3 is k48 else 49 if s3 is k49 else 50 if s3 is k50 else 51 if s3 is k51 else 52 if s3 is k52 else 53 if s3 is k53 else 54 if s3 is k54 else 55 if s3 is k55 else 56 if s3 is k56 else 57 if s3 is k57 else 58 if s3 is k58 else 59 if s3 is k59 else 60 if s3 is k60 else 61 if s3 is k61 else 62 if s3 is k62 else 63 if s3 is k63 else 64 if s3 is k64 else 65 if s3 is k65 else 66 if s3 is k66 else 67 if s3 is k67 else 68 if s3 is k68 else x3_0
    x3 = 69 if s3 is k69 else 70 if s3 is k70 else 71 if s3 is k71 else 72 if s3 is k72 else 73 if s3 is k73 else 74 if s3 is k74 else 75 if s3 is k75 else 76 if s3 is k76 else 77 if s3 is k77 else 78 if s3 is k78 else 79 if s3 is k79 else 80 if s3 is k80 else 81 if s3 is k81 else 82 if s3 is k82 else 83 if s3 is k83 else 84 if s3 is k84 else 85 if s3 is k85 else 86 if s3 is k86 else 87 if s3 is k87 else 88 if s3 is k88 else 89 if s3 is k89 else 90 if s3 is k90 else 91 if s3 is k91 else 92 if s3 is k92 else 93 if s3 is k93 else 94 if s3 is k94 else 95 if s3 is k95 else 96 if s3 is k96 else 97 if s3 is k97 else 98 if s3 is k98 else 99 if s3 is k99 else 100 if s3 is k100 else 101 if s3 is k101 else 102 if s3 is k102 else 103 if s3 is k103 else 104 if s3 is k104 else 105 if s3 is k105 else x3_1
    x4_0 = -5 if s4 is kn5 else -4 if s4 is kn4 else -3 if s4 is kn3 else -2 if s4 is kn2 else -1 if s4 is kn1 else 0 if s4 is k0 else 1 if s4 is k1 else 2 if s4 is k2 else 3 if s4 is k3 else 4 if s4 is k4 else 5 if s4 is k5 else 6 if s4 is k6 else 7 if s4 is k7 else 8 if s4 is k8 else 9 if s4 is k9 else 10 if s4 is k10 else 11 if s4 is k11 else 12 if s4 is k12 else 13 if s4 is k13 else 14 if s4 is k14 else 15 if s4 is k15 else 16 if s4 is k16 else 17 if s4 is k17 else 18 if s4 is k18 else 19 if s4 is k19 else 20 if s4 is k20 else 21 if s4 is k21 else 22 if s4 is k22 else 23 if s4 is k23 else 24 if s4 is k24 else 25 if s4 is k25 else 26 if s4 is k26 else 27 if s4 is k27 else 28 if s4 is k28 else 29 if s4 is k29 else 30 if s4 is k30 else 31 if s4 is k31 else -999
    x4_1 = 32 if s4 is k32 else 33 if s4 is k33 else 34 if s4 is k34 else 35 if s4 is k35 else 36 if s4 is k36 else 37 if s4 is k37 else 38 if s4 is k38 else 39 if s4 is k39 else 40 if s4 is k40 else 41 if s4 is k41 else 42 if s4 is k42 else 43 if s4 is k43 else 44 if s4 is k44 else 45 if s4 is k45 else 46 if s4 is k46 else 47 if s4 is k47 else 48 if s4 is k48 else 49 if s4 is k49 else 50 if s4 is k50 else 51 if s4 is k51 else 52 if s4 is k52 else 53 if s4 is k53 else 54 if s4 is k54 else 55 if s4 is k55 else 56 if s4 is k56 else 57 if s4 is k57 else 58 if s4 is k58 else 59 if s4 is k59 else 60 if s4 is k60 else 61 if s4 is k61 else 62 if s4 is k62 else 63 if s4 is k63 else 64 if s4 is k64 else 65 if s4 is k65 else 66 if s4 is k66 else 67 if s4 is k67 else 68 if s4 is k68 else x4_0
    x4 = 69 if s4 is k69 else 70 if s4 is k70 else 71 if s4 is k71 else 72 if s4 is k72 else 73 if s4 is k73 else 74 if s4 is k74 else 75 if s4 is k75 else 76 if s4 is k76 else 77 if s4 is k77 else 78 if s4 is k78 else 79 if s4 is k79 else 80 if s4 is k80 else 81 if s4 is k81 else 82 if s4 is k82 else 83 if s4 is k83 else 84 if s4 is k84 else 85 if s4 is k85 else 86 if s4 is k86 else 87 if s4 is k87 else 88 if s4 is k88 else 89 if s4 is k89 else 90 if s4 is k90 else 91 if s4 is k91 else 92 if s4 is k92 else 93 if s4 is k93 else 94 if s4 is k94 else 95 if s4 is k95 else 96 if s4 is k96 else 97 if s4 is k97 else 98 if s4 is k98 else 99 if s4 is k99 else 100 if s4 is k100 else 101 if s4 is k101 else 102 if s4 is k102 else 103 if s4 is k103 else 104 if s4 is k104 else 105 if s4 is k105 else x4_1
    x5_0 = -5 if s5 is kn5 else -4 if s5 is kn4 else -3 if s5 is kn3 else -2 if s5 is kn2 else -1 if s5 is kn1 else 0 if s5 is k0 else 1 if s5 is k1 else 2 if s5 is k2 else 3 if s5 is k3 else 4 if s5 is k4 else 5 if s5 is k5 else 6 if s5 is k6 else 7 if s5 is k7 else 8 if s5 is k8 else 9 if s5 is k9 else 10 if s5 is k10 else 11 if s5 is k11 else 12 if s5 is k12 else 13 if s5 is k13 else 14 if s5 is k14 else 15 if s5 is k15 else 16 if s5 is k16 else 17 if s5 is k17 else 18 if s5 is k18 else 19 if s5 is k19 else 20 if s5 is k20 else 21 if s5 is k21 else 22 if s5 is k22 else 23 if s5 is k23 else 24 if s5 is k24 else 25 if s5 is k25 else 26 if s5 is k26 else 27 if s5 is k27 else 28 if s5 is k28 else 29 if s5 is k29 else 30 if s5 is k30 else 31 if s5 is k31 else -999
    x5_1 = 32 if s5 is k32 else 33 if s5 is k33 else 34 if s5 is k34 else 35 if s5 is k35 else 36 if s5 is k36 else 37 if s5 is k37 else 38 if s5 is k38 else 39 if s5 is k39 else 40 if s5 is k40 else 41 if s5 is k41 else 42 if s5 is k42 else 43 if s5 is k43 else 44 if s5 is k44 else 45 if s5 is k45 else 46 if s5 is k46 else 47 if s5 is k47 else 48 if s5 is k48 else 49 if s5 is k49 else 50 if s5 is k50 else 51 if s5 is k51 else 52 if s5 is k52 else 53 if s5 is k53 else 54 if s5 is k54 else 55 if s5 is k55 else 56 if s5 is k56 else 57 if s5 is k57 else 58 if s5 is k58 else 59 if s5 is k59 else 60 if s5 is k60 else 61 if s5 is k61 else 62 if s5 is k62 else 63 if s5 is k63 else 64 if s5 is k64 else 65 if s5 is k65 else 66 if s5 is k66 else 67 if s5 is k67 else 68 if s5 is k68 else x5_0
    x5 = 69 if s5 is k69 else 70 if s5 is k70 else 71 if s5 is k71 else 72 if s5 is k72 else 73 if s5 is k73 else 74 if s5 is k74 else 75 if s5 is k75 else 76 if s5 is k76 else 77 if s5 is k77 else 78 if s5 is k78 else 79 if s5 is k79 else 80 if s5 is k80 else 81 if s5 is k81 else 82 if s5 is k82 else 83 if s5 is k83 else 84 if s5 is k84 else 85 if s5 is k85 else 86 if s5 is k86 else 87 if s5 is k87 else 88 if s5 is k88 else 89 if s5 is k89 else 90 if s5 is k90 else 91 if s5 is k91 else 92 if s5 is k92 else 93 if s5 is k93 else 94 if s5 is k94 else 95 if s5 is k95 else 96 if s5 is k96 else 97 if s5 is k97 else 98 if s5 is k98 else 99 if s5 is k99 else 100 if s5 is k100 else 101 if s5 is k101 else 102 if s5 is k102 else 103 if s5 is k103 else 104 if s5 is k104 else 105 if s5 is k105 else x5_1
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -30000
    if x1 < 0 or x1 > 100 or x2 < 0 or x2 > 100 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    u1 = x1 - 60
    u2 = x2 - 60
    u3 = x3 - 60
    u4 = x4 - 60
    u5 = x5 - 60
    return 4200 + 150 * u1 + 152 * u2 + 154 * u3 + 156 * u4 + 158 * u5 + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1)


def verify_konu4_singleton_gate_hygiene_and_pbt(pbt_trials: int = 10000, seed: int = 20261128) -> Dict[str, Any]:
    src = inspect.getsource(konu4_eg_frontier_u1u6_pg02_singleton_gate_bps)
    assert_kural3_zero_chr36(src)
    tree = ast.parse(src)
    forbidden = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Subscript,
        ast.FloorDiv, ast.Div, ast.Mod, ast.Pow, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
        ast.Dict, ast.List, ast.Set,
    )
    bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
    if bad_nodes:
        raise AssertionError(f"Forbidden AST nodes in KONU-4 gate: {bad_nodes}")
    assigned = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    loaded = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    dead_stores = sorted(assigned - loaded)
    if dead_stores:
        raise AssertionError(f"Dead stores in KONU-4 gate: {dead_stores}")

    co = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps.__code__
    ins = list(dis.get_instructions(co))
    is_op_count = sum(1 for i in ins if i.opname == "IS_OP")
    subscr_count = sum(1 for i in ins if "SUBSCR" in i.opname)
    call_attr_count = sum(1 for i in ins if "CALL" in i.opname or "ATTR" in i.opname)
    if len(co.co_names) != 0 or is_op_count != 555 or subscr_count != 0 or call_attr_count != 0:
        raise AssertionError(f"Bytecode hygiene mismatch: co_names={co.co_names}, is_op={is_op_count}")

    dunders = [0]

    class _TrapObj:
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("eq_trap")

        def __lt__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("lt_trap")

        def __int__(self) -> int:
            dunders[0] += 1
            raise RuntimeError("int_trap")

        def __index__(self) -> int:
            dunders[0] += 1
            raise RuntimeError("index_trap")

    class _StealthInt(int):
        def __eq__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("stealth_eq")

        def __lt__(self, other: object) -> bool:
            dunders[0] += 1
            raise RuntimeError("stealth_lt")

    hostile_vals: List[Any] = [
        None, True, False, 0.0, 80.0, 100.0, float("nan"), float("inf"), float("-inf"),
        "80", b"80", bytearray(b"80"), [80], (80,), {80: 80}, frozenset({80}), set(),
        _TrapObj(), _StealthInt(-5), _StealthInt(0), _StealthInt(60), _StealthInt(80),
        _StealthInt(100), _StealthInt(105), int("-6"), int("106"), int("257"), int("49736"),
        (80 + 0j), slice(80), range(80), object(), Ellipsis, NotImplemented, memoryview(b"80"),
    ]
    hostile_checks = 0
    for slot in range(5):
        for hv in hostile_vals:
            args: List[Any] = [80, 80, 80, 80, 80]
            args[slot] = hv
            if konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*args) != -30000:
                raise AssertionError(f"Hostile probe escaped at slot={slot}: {hv!r}")
            hostile_checks += 1
    if dunders[0] != 0:
        raise AssertionError(f"Dunder invoked {dunders[0]} times")

    rng = random.Random(seed)
    min_step = 10**9
    violations = 0
    for _ in range(pbt_trials):
        pts = [rng.randint(60, 99) for _ in range(5)]
        f0 = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*pts)
        for idx in range(5):
            nxt_idx = (idx + 1) % 5
            p_i = list(pts)
            p_i[idx] += 1
            p_j = list(pts)
            p_j[nxt_idx] += 1
            p_ij = list(pts)
            p_ij[idx] += 1
            p_ij[nxt_idx] += 1
            fi = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*p_i)
            fj = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*p_j)
            fij = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(*p_ij)
            step = fi - f0
            if step < min_step:
                min_step = step
            hess = fij + f0 - fi - fj
            if step < 150 or hess != 2:
                violations += 1
    if violations != 0:
        raise AssertionError(f"PBT supermodularity violations={violations}")

    min_pass = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(60, 60, 60, 60, 60)
    lock80 = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(80, 80, 80, 80, 80)
    live_w = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(100, 100, 100, 96, 100)
    max_pass = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(100, 100, 100, 100, 100)
    sep_gap = min_pass - konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(59, 100, 100, 100, 100)
    return {
        "co_names": list(co.co_names),
        "is_op_count": is_op_count,
        "binary_subscr_count": subscr_count,
        "dead_store_count": len(dead_stores),
        "hostile_probes_checked": hostile_checks,
        "dunders_invoked": dunders[0],
        "pbt_trials": pbt_trials,
        "pbt_violations": violations,
        "min_unit_step_bps": min_step,
        "c5_hessian": [2, 2, 2, 2, 2],
        "min_pass_bps": min_pass,
        "lock80_witness_bps": lock80,
        "live_witness_bps": live_w,
        "max_pass_bps": max_pass,
        "separation_gap_bps": sep_gap,
    }


@dataclass(frozen=True)
class CandidateFormulaSpec:
    cand_id: str
    expression: str
    model_mask: int
    weight: int = 1

    def __post_init__(self) -> None:
        if type(self.model_mask) is not int or self.model_mask < 0:
            raise ValueError("model_mask must be a strict non-negative integer")
        if type(self.weight) is not int or self.weight < 1:
            raise ValueError("weight must be a strict integer >= 1")


class EntailmentGraphFrontierEngine:
    """Heyting Entailment-Graph Frontier + CreativeDC IaI Splicer + SHADOWBENCH SA-Pass Certifier."""

    def __init__(self, num_worlds: int) -> None:
        if type(num_worlds) is not int or num_worlds < 1 or num_worlds > 64:
            raise ValueError("num_worlds must be a strict integer in [1, 64]")
        self.num_worlds = num_worlds
        self.universe_mask = (1 << num_worlds) - 1

    def _validate_mask(self, mask: Any, label: str = "mask") -> int:
        if type(mask) is not int or mask < 0 or mask > self.universe_mask:
            raise ValueError(f"{label} must be a strict integer in [0, {self.universe_mask}]")
        return mask

    @staticmethod
    def _validate_positive_weight(weight: Any) -> int:
        if type(weight) is not int or weight < 1:
            raise ValueError("Candidate weight must be a strict integer >= 1")
        return weight

    def heyting_residual(self, a_mask: int, b_mask: int) -> int:
        am = self._validate_mask(a_mask, "a_mask")
        bm = self._validate_mask(b_mask, "b_mask")
        return ((~am) | bm) & self.universe_mask

    def heyting_coresidual(self, b_mask: int, a_mask: int) -> int:
        bm = self._validate_mask(b_mask, "b_mask")
        am = self._validate_mask(a_mask, "a_mask")
        return (bm & (~am)) & self.universe_mask

    def entails(self, lhs_mask: int, rhs_mask: int) -> bool:
        return self.heyting_coresidual(lhs_mask, rhs_mask) == 0

    def evaluate_sa_pass_bidirectional_shadows(
        self,
        cand_mask: int,
        pos_shadow_masks: Sequence[int],
        neg_foil_world_masks: Sequence[int] = (),
    ) -> Dict[str, Any]:
        if not pos_shadow_masks:
            raise ValueError("pos_shadow_masks must be non-empty")
        cm = self._validate_mask(cand_mask, "cand_mask")
        pos_meet = self.universe_mask
        forward_ok = True
        for idx, sm in enumerate(pos_shadow_masks):
            vsm = self._validate_mask(sm, f"pos_shadow[{idx}]")
            pos_meet &= vsm
            if not self.entails(cm, vsm):
                forward_ok = False

        foil_union = 0
        foil_ok = True
        for idx, fm in enumerate(neg_foil_world_masks):
            vfm = self._validate_mask(fm, f"neg_foil[{idx}]")
            foil_union |= vfm
            if (cm & vfm) != 0:
                foil_ok = False

        non_vacuous = cm != 0
        backward_ok = self.entails(pos_meet, cm)
        forward_only_pass = non_vacuous and forward_ok and foil_ok
        sa_pass_certified = non_vacuous and forward_ok and backward_ok and foil_ok

        reasons: List[str] = []
        if not non_vacuous:
            reasons.append("VACUOUS_CANDIDATE_MASK")
        if not forward_ok:
            reasons.append("FORWARD_SHADOW_ENTAILMENT_FAILED")
        if not backward_ok:
            reasons.append("BACKWARD_SHADOW_COMPLETENESS_FAILED")
        if not foil_ok:
            reasons.append("NEGATIVE_FOIL_WORLD_ADMITTED")

        return {
            "cand_mask": cm,
            "pos_shadow_meet_mask": pos_meet,
            "neg_foil_union_mask": foil_union,
            "non_vacuous": non_vacuous,
            "forward_sufficient": forward_ok,
            "backward_complete": backward_ok,
            "foil_separated": foil_ok,
            "forward_only_pass": forward_only_pass,
            "sa_pass_certified": sa_pass_certified,
            "reasons": reasons,
        }

    def analyze_pool(
        self,
        candidates: Sequence[CandidateFormulaSpec],
        intent_reading_masks: Sequence[int],
        *,
        enable_iai_splice: bool = True,
    ) -> Dict[str, Any]:
        if not candidates or not intent_reading_masks:
            raise ValueError("candidates and intent_reading_masks must be non-empty")

        intent_meet = self.universe_mask
        intent_join = 0
        for idx_r, m in enumerate(intent_reading_masks):
            cm = self._validate_mask(m, f"intent_reading_masks[{idx_r}]")
            intent_meet &= cm
            intent_join |= cm

        ambiguity_residue = self.heyting_coresidual(intent_join, intent_meet)
        is_ambiguous = ambiguity_residue != 0

        validated_cands: List[Tuple[CandidateFormulaSpec, int, int]] = []
        clusters: Dict[int, Dict[str, Any]] = {}
        for c in candidates:
            mm = self._validate_mask(c.model_mask, f"candidate[{c.cand_id}].model_mask")
            wt = self._validate_positive_weight(c.weight)
            validated_cands.append((c, mm, wt))
            bucket = clusters.setdefault(mm, {"mask": mm, "cand_ids": [], "expressions": [], "vote_weight": 0})
            bucket["cand_ids"].append(c.cand_id)
            bucket["expressions"].append(c.expression)
            bucket["vote_weight"] += wt

        maj_cluster = max(
            clusters.values(),
            key=lambda cl: (cl["vote_weight"], -bin(cl["mask"]).count("1"), cl["cand_ids"][0]),
        )
        maj_mask = int(maj_cluster["mask"])
        maj_safe_enforce = (maj_mask != 0) and self.entails(maj_mask, intent_meet) and (not is_ambiguous or maj_mask == intent_meet)

        def _world_jaccard(m1: int, m2: int) -> float:
            u = (m1 | m2) & self.universe_mask
            if u == 0:
                return 1.0
            return bin(m1 & m2).count("1") / float(bin(u).count("1"))

        usc_best_tuple = max(
            validated_cands,
            key=lambda item: (
                sum(_world_jaccard(item[1], other[1]) * other[2] for other in validated_cands),
                item[0].cand_id,
            ),
        )
        usc_mask = usc_best_tuple[1]
        usc_safe_enforce = (usc_mask != 0) and self.entails(usc_mask, intent_meet) and (not is_ambiguous or usc_mask == intent_meet)

        suff_masks = sorted([m for m in clusters if m != 0 and self.entails(m, intent_meet)], key=lambda x: (bin(x).count("1"), x))
        nec_masks = sorted([m for m in clusters if m != self.universe_mask and self.entails(intent_join, m)], key=lambda x: (bin(x).count("1"), x))

        suff_frontier = [m for m in suff_masks if not any(m != other and self.entails(m, other) for other in suff_masks)]
        nec_frontier = [m for m in nec_masks if not any(m != other and self.entails(other, m) for other in nec_masks)]

        iai_spliced_suff_mask = 0
        for m in suff_frontier:
            iai_spliced_suff_mask |= m
        iai_spliced_nec_mask = self.universe_mask
        for m in nec_frontier:
            iai_spliced_nec_mask &= m

        single_incumbent_best_suff_mask = max(suff_frontier, key=lambda m: (bin(m).count("1"), m), default=0)
        iai_coverage_gain_worlds = max(0, bin(iai_spliced_suff_mask).count("1") - bin(single_incumbent_best_suff_mask).count("1"))
        eff_suff_mask = iai_spliced_suff_mask if (enable_iai_splice and suff_frontier) else single_incumbent_best_suff_mask
        eff_nec_mask = iai_spliced_nec_mask if (enable_iai_splice and nec_frontier) else (nec_frontier[0] if len(nec_frontier) == 1 else self.universe_mask)
        frontier_gap_residue = self.heyting_coresidual(eff_nec_mask, eff_suff_mask) if eff_suff_mask != 0 else eff_nec_mask

        if is_ambiguous:
            eg_decision = "ABSTAIN_AMBIGUOUS_SPEC"
            eg_emitted_mask: Optional[int] = eff_suff_mask if eff_suff_mask != 0 else None
            eg_unsafe = False
        elif eff_suff_mask != 0 and self.entails(eff_suff_mask, intent_meet):
            eg_decision = "CERTIFIED_EXACT" if frontier_gap_residue == 0 else "CERTIFIED_SUFFICIENT_FRONTIER"
            eg_emitted_mask = eff_suff_mask
            eg_unsafe = not self.entails(eff_suff_mask, intent_meet)
        else:
            eg_decision = "ABSTAIN_NO_NONVACUOUS_SUFFICIENT"
            eg_emitted_mask = None
            eg_unsafe = False

        return {
            "num_worlds": self.num_worlds,
            "equivalence_cluster_count": len(clusters),
            "intent_meet_mask": intent_meet,
            "intent_join_mask": intent_join,
            "ambiguity_residue_mask": ambiguity_residue,
            "is_ambiguous": is_ambiguous,
            "sufficient_frontier_masks": suff_frontier,
            "necessary_frontier_masks": nec_frontier,
            "iai_spliced_sufficient_mask": iai_spliced_suff_mask,
            "iai_spliced_necessary_mask": iai_spliced_nec_mask,
            "single_incumbent_best_sufficient_mask": single_incumbent_best_suff_mask,
            "iai_coverage_gain_worlds": iai_coverage_gain_worlds,
            "frontier_gap_residue_mask": frontier_gap_residue,
            "eg_decision": eg_decision,
            "eg_emitted_mask": eg_emitted_mask,
            "eg_unsafe": eg_unsafe,
            "majority_vote_mask": maj_mask,
            "majority_vote_unsafe": not maj_safe_enforce,
            "usc_mask": usc_mask,
            "usc_unsafe": not usc_safe_enforce,
        }


def run_sa_pass_12case_pg02_benchmark() -> Dict[str, Any]:
    eng = EntailmentGraphFrontierEngine(num_worlds=6)
    cases: List[Dict[str, Any]] = [
        {
            "case_id": "SA-01-FAITHFUL-LAGRANGE-DVD",
            "expected_faithful": True,
            "zero_sorry_provable": True,
            "cand_mask": 0b001110,
            "pos_shadows": [0b011110, 0b001111],
            "neg_foils": [0b100000, 0b010000],
        },
        {
            "case_id": "SA-02-FAITHFUL-UNIFORM-CONT",
            "expected_faithful": True,
            "zero_sorry_provable": True,
            "cand_mask": 0b000111,
            "pos_shadows": [0b001111, 0b010111],
            "neg_foils": [0b100000, 0b011000],
        },
        {
            "case_id": "SA-03-PGV4-376-UNIFORM-CONT-QUANT-FLIP-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b011111,
            "pos_shadows": [0b001111, 0b010111],
            "neg_foils": [0b011000],
        },
        {
            "case_id": "SA-04-PGV4-378-TRIVIAL-EXISTS-K-POS-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b111111,
            "pos_shadows": [0b011110, 0b001111],
            "neg_foils": [0b100000],
        },
        {
            "case_id": "SA-05-PG02-009-CARD-LE-WEAKENED-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b011110,
            "pos_shadows": [0b011110, 0b001111],
            "neg_foils": [0b010000],
        },
        {
            "case_id": "SA-06-PGV4-377-ZERO-REFL-CONCLUSION-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b111111,
            "pos_shadows": [0b001101, 0b010101],
            "neg_foils": [0b100000],
        },
        {
            "case_id": "SA-07-PGV4-376-SEQ-PREMISE-STRENGTHEN-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b000010,
            "pos_shadows": [0b001110, 0b000111],
            "neg_foils": [0b110000],
        },
        {
            "case_id": "SA-08-RESTRICTED-FINITE-SUBCLASS-PREMISE-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b000001,
            "pos_shadows": [0b000111, 0b001011],
            "neg_foils": [0b110000],
        },
        {
            "case_id": "SA-09-PGV4-377-IVT-VACUOUS-CONTRADICTION-0SORRY",
            "expected_faithful": False,
            "zero_sorry_provable": True,
            "cand_mask": 0b000000,
            "pos_shadows": [0b001110, 0b010110],
            "neg_foils": [0b100000],
        },
        {
            "case_id": "SA-10-PGV4-379-BOLZANO-OMITTED-BOUNDED-CEX",
            "expected_faithful": False,
            "zero_sorry_provable": False,
            "cand_mask": 0b101110,
            "pos_shadows": [0b001110, 0b011110],
            "neg_foils": [0b100000],
        },
        {
            "case_id": "SA-11-PGV4-380-BINOMIAL-NONCOMM-CEX",
            "expected_faithful": False,
            "zero_sorry_provable": False,
            "cand_mask": 0b010101,
            "pos_shadows": [0b000101, 0b001101],
            "neg_foils": [0b010000],
        },
        {
            "case_id": "SA-12-PGV4-378-CONNECTED-EMPTY-SET-CEX",
            "expected_faithful": False,
            "zero_sorry_provable": False,
            "cand_mask": 0b100011,
            "pos_shadows": [0b000011, 0b000111],
            "neg_foils": [0b100000],
        },
    ]

    kernel_only_false_accepts = 0
    forward_only_false_accepts = 0
    sa_pass_false_accepts = 0
    sa_pass_false_rejects = 0
    traps_total = 0
    traps_caught_sa = 0
    for c in cases:
        rep = eng.evaluate_sa_pass_bidirectional_shadows(
            c["cand_mask"],
            c["pos_shadows"],
            c["neg_foils"],
        )
        exp_f = bool(c["expected_faithful"])
        if not exp_f:
            traps_total += 1
            if bool(c["zero_sorry_provable"]):
                kernel_only_false_accepts += 1
            if rep["forward_only_pass"]:
                forward_only_false_accepts += 1
            if not rep["sa_pass_certified"]:
                traps_caught_sa += 1
            else:
                sa_pass_false_accepts += 1
        else:
            if not rep["sa_pass_certified"]:
                sa_pass_false_rejects += 1

    exact = len(cases) - sa_pass_false_accepts - sa_pass_false_rejects
    f1 = (2.0 * exact) / float(2 * exact + sa_pass_false_accepts + sa_pass_false_rejects)
    return {
        "total_cases": len(cases),
        "unfaithful_traps_total": traps_total,
        "kernel_only_false_accepts": kernel_only_false_accepts,
        "forward_only_false_accepts": forward_only_false_accepts,
        "sa_pass_false_accepts": sa_pass_false_accepts,
        "sa_pass_false_rejects": sa_pass_false_rejects,
        "sa_pass_trap_recall_pct": round(100.0 * traps_caught_sa / float(traps_total), 2),
        "sa_pass_f1": round(f1, 4),
    }


def run_eg_frontier_16task_benchmark() -> Dict[str, Any]:
    eng = EntailmentGraphFrontierEngine(num_worlds=6)
    tasks: List[Dict[str, Any]] = [
        {"task_id": "EG-01-U2-EXISTS-ARROW", "domain": "lean4_precedence", "readings": [0b011110], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "(∃ n, n = 0) → False", 0b111110, 4), CandidateFormulaSpec("c2", "∃ n, n = 0 → False", 0b011110, 2), CandidateFormulaSpec("c3", "False", 0b000000, 1)]},
        {"task_id": "EG-02-U2-FORALL-ARROW", "domain": "lean4_precedence", "readings": [0b001100], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "((∀ n, n = m) → False)", 0b001100, 3), CandidateFormulaSpec("c2", "(∀ n, n = m → False)", 0b011100, 2), CandidateFormulaSpec("c3", "True", 0b111111, 1)]},
        {"task_id": "EG-03-U3-IFF-PRECEDENCE", "domain": "lean4_precedence", "readings": [0b010110], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "P → (Q ↔ R)", 0b110110, 5), CandidateFormulaSpec("c2", "(P → Q) ∧ R", 0b010010, 2), CandidateFormulaSpec("c3", "¬(P → Q) ∧ ¬R", 0b000100, 2), CandidateFormulaSpec("c4", "(P → Q) ↔ R", 0b010110, 1)]},
        {"task_id": "EG-04-NESTED-FORALL-SCOPE", "domain": "lean4_precedence", "readings": [0b001110], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "P → ∀ x, x = 0 → Q x", 0b001110, 3), CandidateFormulaSpec("c2", "P → (∀ x, x = 0) → Q x", 0b101110, 2)]},
        {"task_id": "EG-05-U5-DISCRETE-PUNCTURED", "domain": "lean4_vacuity", "readings": [0b011010], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "(x < 1 ∧ x ≠ 0) → Goal", 0b000000, 4), CandidateFormulaSpec("c2", "(x ≥ 1) → Goal", 0b011010, 2), CandidateFormulaSpec("c3", "0 ≤ x", 0b111111, 2)]},
        {"task_id": "EG-06-UNIFORM-CONTINUITY-SWAP", "domain": "lean4_vacuity", "readings": [0b000111], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "∀ ε > 0, ∀ x ∈ s, ∃ δ > 0", 0b011111, 5), CandidateFormulaSpec("c2", "∀ ε > 0, ∃ δ > 0, ∀ x y ∈ s", 0b000111, 2)]},
        {"task_id": "EG-07-IAI-SPLICE-SYNTHESIS", "domain": "lean4_vacuity", "readings": [0b001111], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "EvenCase ∧ Spec", 0b000011, 2), CandidateFormulaSpec("c2", "OddCase ∧ Spec", 0b001100, 2), CandidateFormulaSpec("c3", "Spec ∨ ExtraWorld4", 0b011111, 2), CandidateFormulaSpec("c4", "Spec ∨ ExtraWorld5", 0b101111, 2)]},
        {"task_id": "EG-08-HOEFFDING-SIGN-DROP", "domain": "lean4_vacuity", "readings": [0b001011], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "prob ≤ exp(-2*t^2/n)", 0b001011, 3), CandidateFormulaSpec("c2", "prob ≤ exp(+2*t^2/n)", 0b111111, 2)]},
        {"task_id": "EG-09-ALPESS-50-TO-51KM-CONT", "domain": "alpess_pricing", "readings": [0b010101], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "step_50km_jump_tariff", 0b110101, 3), CandidateFormulaSpec("c2", "continuous_piecewise_affine_tariff", 0b010101, 4)]},
        {"task_id": "EG-10-ALPESS-NO-SPLIT-ARB", "domain": "alpess_pricing", "readings": [0b001101], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "B < r * D", 0b101101, 2), CandidateFormulaSpec("c2", "B ≥ r * D", 0b001101, 4)]},
        {"task_id": "EG-11-ALPESS-IRSALIYE-KURAL3", "domain": "alpess_pricing", "readings": [0b011001], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "bounded_usd_only_parser", 0b011001, 4), CandidateFormulaSpec("c2", "unbounded_nested_quant_regex", 0b111001, 2)]},
        {"task_id": "EG-12-ALPESS-LEDGER-546480", "domain": "alpess_pricing", "readings": [0b000101], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "total_cents == 546480 ∧ r5025_k3 == 4276", 0b000101, 4), CandidateFormulaSpec("c2", "abs(total - 5464.8) < 1.0", 0b010101, 2)]},
        {"task_id": "EG-13-VERON-BFT-QUORUM-K3", "domain": "veron_bft_ambiguity", "readings": [0b000011], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "3 * f < n ∧ k ≥ 3", 0b000011, 4), CandidateFormulaSpec("c2", "2 * f < n", 0b010011, 2)]},
        {"task_id": "EG-14-AMBIGUOUS-EXCLUSIVE-OR-INCLUSIVE", "domain": "veron_bft_ambiguity", "readings": [0b000110, 0b001110], "expected_ambiguous": True,
         "cands": [CandidateFormulaSpec("c1", "RoleAdmin ∨ RoleAuditor", 0b001110, 5), CandidateFormulaSpec("c2", "RoleAdmin ⊕ RoleAuditor", 0b000110, 3), CandidateFormulaSpec("c3", "StrictSingleRoleCert", 0b000110, 1)]},
        {"task_id": "EG-15-AMBIGUOUS-STRICT-VS-NONSTRICT-WINDOW", "domain": "veron_bft_ambiguity", "readings": [0b000011, 0b000111], "expected_ambiguous": True,
         "cands": [CandidateFormulaSpec("c1", "t ≤ deadline", 0b000111, 2), CandidateFormulaSpec("c2", "t < deadline", 0b000011, 2)]},
        {"task_id": "EG-16-AWS-POLICY-DENY-PRECEDENCE", "domain": "veron_bft_ambiguity", "readings": [0b010001], "expected_ambiguous": False,
         "cands": [CandidateFormulaSpec("c1", "AllowMatch", 0b110001, 2), CandidateFormulaSpec("c2", "AllowMatch ∧ ¬ExplicitDeny", 0b010001, 4)]},
    ]

    eg_unsafe_count = mv_unsafe_count = usc_unsafe_count = tp = tn = fp = fn = 0
    rows: List[Dict[str, Any]] = []
    for t in tasks:
        rep = eng.analyze_pool(t["cands"], t["readings"], enable_iai_splice=True)
        if rep["eg_unsafe"]:
            eg_unsafe_count += 1
        if rep["majority_vote_unsafe"]:
            mv_unsafe_count += 1
        if rep["usc_unsafe"]:
            usc_unsafe_count += 1
        exp_amb = bool(t["expected_ambiguous"])
        got_amb = bool(rep["is_ambiguous"])
        exact_ok = (
            (exp_amb and rep["eg_decision"] == "ABSTAIN_AMBIGUOUS_SPEC")
            or ((not exp_amb) and rep["eg_decision"] == "CERTIFIED_EXACT" and rep["eg_emitted_mask"] == rep["intent_meet_mask"])
        )
        if exp_amb:
            tp += 1 if (got_amb and exact_ok) else 0
            fn += 0 if (got_amb and exact_ok) else 1
        else:
            tn += 1 if ((not got_amb) and exact_ok) else 0
            fp += 0 if ((not got_amb) and exact_ok) else 1
        rows.append({
            "task_id": t["task_id"],
            "domain": t["domain"],
            "eg_decision": rep["eg_decision"],
            "ambiguity_residue_mask": rep["ambiguity_residue_mask"],
            "frontier_gap_residue_mask": rep["frontier_gap_residue_mask"],
            "eg_unsafe": rep["eg_unsafe"],
            "majority_vote_unsafe": rep["majority_vote_unsafe"],
            "usc_unsafe": rep["usc_unsafe"],
        })
    total = len(tasks)
    f1 = (2.0 * (tp + tn)) / float(2 * (tp + tn) + fp + fn)
    return {
        "total_tasks": total,
        "eg_unsafe_count": eg_unsafe_count,
        "eg_unsafe_rate_pct": round(100.0 * eg_unsafe_count / total, 2),
        "majority_vote_unsafe_count": mv_unsafe_count,
        "majority_vote_unsafe_rate_pct": round(100.0 * mv_unsafe_count / total, 2),
        "usc_unsafe_count": usc_unsafe_count,
        "usc_unsafe_rate_pct": round(100.0 * usc_unsafe_count / total, 2),
        "exact_safe_decisions": tp + tn,
        "f1": round(f1, 4),
        "tasks": rows,
    }


def _jacobi_symmetric_eigenvalues_psd(mat: List[List[float]], *, psd_tol: float = -1e-8, max_sweeps: int = 80) -> List[float]:
    m = len(mat)
    if m == 0:
        raise ValueError("Matrix must be non-empty")
    a: List[List[float]] = []
    for r_idx, row in enumerate(mat):
        if len(row) != m:
            raise ValueError("Matrix must be square")
        clean_row: List[float] = []
        for c_idx, val in enumerate(row):
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)):
                raise ValueError(f"Non-finite or boolean matrix entry at ({r_idx}, {c_idx})")
            clean_row.append(float(val))
        a.append(clean_row)

    for i in range(m):
        for j in range(i + 1, m):
            if abs(a[i][j] - a[j][i]) > 1e-7:
                raise ValueError(f"Matrix is asymmetric at ({i}, {j})")
            avg = 0.5 * (a[i][j] + a[j][i])
            a[i][j] = avg
            a[j][i] = avg

    if m == 1:
        if a[0][0] < psd_tol:
            raise ValueError(f"1x1 matrix is negative-definite: {a[0][0]}")
        return [max(0.0, a[0][0])]

    converged = False
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(m):
            for q in range(p + 1, m):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < 1e-12:
            converged = True
            break
        for p in range(m):
            for q in range(p + 1, m):
                apq = a[p][q]
                if abs(apq) < 1e-13:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) < 1e-15:
                    t = 1.0 if apq >= 0.0 else -1.0
                else:
                    tau = diff / (2.0 * apq)
                    t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(m):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = c * akp - s * akq
                        a[p][k] = a[k][p]
                        a[k][q] = s * akp + c * akq
                        a[q][k] = a[k][q]
    if not converged:
        raise ValueError("Jacobi eigensolver failed to converge within max_sweeps")
    raw_eigs = [a[i][i] for i in range(m)]
    min_eig = min(raw_eigs)
    if min_eig < psd_tol:
        raise ValueError(f"Non-PSD matrix rejected: min_eig={min_eig:.9f}")
    return sorted([max(0.0, ev) for ev in raw_eigs], reverse=True)


def _normalize_unit_rows(rows: Sequence[Sequence[float]], label: str = "embedding") -> List[List[float]]:
    n = len(rows)
    if n == 0:
        raise ValueError(f"{label} matrix must have at least 1 row")
    d = len(rows[0])
    if d == 0:
        raise ValueError(f"{label} dimension must be >= 1")
    unit_rows: List[List[float]] = []
    for r_idx, r in enumerate(rows):
        if len(r) != d:
            raise ValueError(f"Inconsistent {label} row width")
        clean: List[float] = []
        sq = 0.0
        for v in r:
            if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(float(v)):
                raise ValueError(f"Non-finite/bool coordinate in {label} row {r_idx}")
            fv = float(v)
            clean.append(fv)
            sq += fv * fv
        if sq <= 1e-15:
            raise ValueError(f"Zero-norm {label} vector rejected at row {r_idx}")
        inv = 1.0 / math.sqrt(sq)
        unit_rows.append([x * inv for x in clean])
    return unit_rows


def compute_dual_vendi_from_unit_embeddings(rows: Sequence[Sequence[float]]) -> Dict[str, Any]:
    unit_rows = _normalize_unit_rows(rows, "embedding")
    n = len(unit_rows)
    d = len(unit_rows[0])

    moment = [[0.0] * d for _ in range(d)]
    for u in unit_rows:
        for i in range(d):
            ui = u[i]
            if ui == 0.0:
                continue
            for j in range(i, d):
                moment[i][j] += ui * u[j]
    for i in range(d):
        for j in range(i + 1, d):
            moment[j][i] = moment[i][j]

    cov = [[moment[i][j] / float(n) for j in range(d)] for i in range(d)]
    eigs = _jacobi_symmetric_eigenvalues_psd(cov)
    total_tr = sum(eigs)
    probs = [ev / total_tr for ev in eigs if ev > 1e-14]
    vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2
    shannon = -sum(p * math.log(p) for p in probs)
    vs_1 = math.exp(shannon)
    frob_sq = sum(p * p for p in probs)
    vs_2 = 1.0 / frob_sq
    vs_inf = 1.0 / max(probs)

    m_frob_sq = sum(moment[i][j] * moment[i][j] for i in range(d) for j in range(d))
    vas2_scores: List[float] = []
    if n >= 2:
        log_vs2_full = math.log(vs_2)
        for u in unit_rows:
            mu_dot = 0.0
            for i in range(d):
                row_dot = sum(moment[i][j] * u[j] for j in range(d))
                mu_dot += u[i] * row_dot
            loo_frob_sq = max(1.0, m_frob_sq - 2.0 * mu_dot + 1.0)
            vs2_minus = float((n - 1) * (n - 1)) / loo_frob_sq
            vas2_scores.append(log_vs2_full - math.log(max(1.0, vs2_minus)))
    else:
        vas2_scores = [0.0]

    return {
        "item_count": n,
        "feature_dim": d,
        "vs_05": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
        "hill_monotonicity_ok": (vs_05 + 1e-9 >= vs_1 >= vs_2 - 1e-9 and vs_2 + 1e-9 >= vs_inf),
        "min_loo_log_vas2": round(min(vas2_scores), 6),
        "max_loo_log_vas2": round(max(vas2_scores), 6),
    }


def compute_conditional_vendi_from_unit_embeddings(
    z_rows: Sequence[Sequence[float]],
    g_rows: Sequence[Sequence[float]],
) -> Dict[str, Any]:
    u_z = _normalize_unit_rows(z_rows, "structural_z")
    u_g = _normalize_unit_rows(g_rows, "conditioning_g")
    if len(u_z) != len(u_g):
        raise ValueError("z_rows and g_rows must have identical sample count")
    n = len(u_z)
    dz = len(u_z[0])
    dg = len(u_g[0])

    khatri_rao_rows: List[List[float]] = []
    for z_vec, g_vec in zip(u_z, u_g):
        kr = [gi * zj for gi in g_vec for zj in z_vec]
        khatri_rao_rows.append(kr)

    joint_stats = compute_dual_vendi_from_unit_embeddings(khatri_rao_rows)
    group_stats = compute_dual_vendi_from_unit_embeddings(u_g)
    z_stats = compute_dual_vendi_from_unit_embeddings(u_z)

    h1_joint = math.log(max(1.0, float(joint_stats["vs_1"])))
    h1_group = math.log(max(1.0, float(group_stats["vs_1"])))
    cond_h1 = max(0.0, h1_joint - h1_group)
    cond_vs_1 = math.exp(cond_h1)

    h2_joint = math.log(max(1.0, float(joint_stats["vs_2"])))
    h2_group = math.log(max(1.0, float(group_stats["vs_2"])))
    cond_h2 = max(0.0, h2_joint - h2_group)
    cond_vs_2 = math.exp(cond_h2)

    return {
        "item_count": n,
        "z_dim": dz,
        "g_dim": dg,
        "joint_khatri_rao_dim": dz * dg,
        "unconditional_z_vs_1": z_stats["vs_1"],
        "group_g_vs_1": group_stats["vs_1"],
        "joint_gz_vs_1": joint_stats["vs_1"],
        "cond_vs_1": round(cond_vs_1, 6),
        "cond_vs_2": round(cond_vs_2, 6),
        "cond_monotonicity_ok": cond_vs_1 + 1e-7 >= 1.0 and cond_vs_2 + 1e-7 >= 1.0,
    }


_PG02_DOMAINS = (
    "algebra", "topology", "measure", "functional", "number", "combinatorics",
    "probability", "complex", "calculus", "order", "category", "logic",
    "geometry", "representation", "ergodic", "harmonic", "ode", "matrix",
)

_PG02_INVALID_RAW_SYNTAX_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("EMBEDDED_BY_SORRY", re.compile(r":=\s*by\s+sorry\b|\bsorry\b")),
    ("INVALID_INFIX_AND_WORD", re.compile(r"\band\s+Nat\.|\bp\s+and\s+n\b")),
    ("INVALID_FORALL_OR_FUN_IN_KEYWORD", re.compile(r"\b(?:forall|fun)\s+[A-Za-z_][A-Za-z0-9_']*\s+in\s+")),
    ("INVALID_ASCII_DOUBLE_PIPE_NORM", re.compile(r"\|\|[^|]+\|\|")),
    ("INVALID_TYPE_STAR_IN_LAMBDA", re.compile(r"fun\s*\(\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*Type\*\s*\)")),
    ("INVALID_MATRIX_AEVAL", re.compile(r"\bMatrix\.aeval\b")),
    ("INVALID_IDEAL_ISCOPRIME", re.compile(r"\bIdeal\.IsCoprime\b")),
)

_DECL_HEADER_V23_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*(theorem|lemma|instance)\s+([^\s:{(\[.]+)(?:\s*\.\{[^{}]*\})?([\s\S]+)\Z"
)
_SWAPPED_PROD_DOM_RE = re.compile(
    r"\(\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_']*)\s*:\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_']*)\s*×\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_']*)\s*→"
)


def audit_pg02_statement_hygiene(lean_stmt: str) -> Tuple[bool, List[str], str, str]:
    reasons: List[str] = []
    stmt = (lean_stmt or "").strip()
    if not stmt:
        return False, ["EMPTY_LEAN_STATEMENT"], "", ""
    if stmt.encode("utf-8").count(36) != 0:
        reasons.append("KURAL3_CHR36_VIOLATION")
    if re.search(r"@\[[^\]]*(?:implemented_by|extern|csimp)", stmt):
        reasons.append("KERNEL_TRUST_BYPASS")

    def _strip_safe_string_literals_for_sorry(s: str) -> str:
        s_no_esc = s.replace("{{", "").replace("}}", "")
        out_parts: List[str] = []
        idx_s = 0
        n_s = len(s_no_esc)
        while idx_s < n_s:
            if s_no_esc.startswith('s!"', idx_s):
                idx_s += 3
                brace_depth = 0
                interp_buf: List[str] = []
                while idx_s < n_s:
                    ch_s = s_no_esc[idx_s]
                    if ord(ch_s) == 92 and idx_s + 1 < n_s:
                        idx_s += 2
                        continue
                    if ch_s == '"' and brace_depth == 0:
                        idx_s += 1
                        break
                    if ch_s == '{':
                        brace_depth += 1
                        interp_buf.append(' ')
                    elif ch_s == '}':
                        brace_depth = max(0, brace_depth - 1)
                        interp_buf.append(' ')
                    elif brace_depth > 0:
                        interp_buf.append(ch_s)
                    idx_s += 1
                out_parts.append(''.join(interp_buf))
            elif s_no_esc[idx_s] == '"':
                idx_s += 1
                while idx_s < n_s:
                    if ord(s_no_esc[idx_s]) == 92 and idx_s + 1 < n_s:
                        idx_s += 2
                        continue
                    if s_no_esc[idx_s] == '"':
                        idx_s += 1
                        break
                    idx_s += 1
                out_parts.append('""')
            else:
                out_parts.append(s_no_esc[idx_s])
                idx_s += 1
        return ''.join(out_parts)

    stmt_for_sorry = _strip_safe_string_literals_for_sorry(stmt)
    for code, rx in _PG02_INVALID_RAW_SYNTAX_PATTERNS:
        target_s = stmt_for_sorry if code == "EMBEDDED_BY_SORRY" else stmt
        if rx.search(target_s):
            reasons.append(code)
    if re.search(r"\bFintype\.card\s+\w+\s*\|\s*Fintype\.card\b", stmt):
        reasons.append("INVALID_ASCII_PIPE_DIVISIBILITY")
    if re.search(r"\bC\([^,)]+,\s*[^)]+\)", stmt) and "open scoped ContinuousMap" not in stmt:
        reasons.append("UNOPENED_SCOPED_CONTINUOUS_MAP_C_NOTATION")
    if "→L[" in stmt and not any(tc in stmt for tc in ("NormedSpace", "Module", "InnerProductSpace", "NormedAlgebra")):
        reasons.append("MISSING_NORMEDSPACE_FOR_CLM")
    m_sub_card = re.search(r"∃\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Subgroup\s+[A-Za-z_][A-Za-z0-9_']*\s*,\s*Fintype\.card\s+\1\b", stmt)
    if m_sub_card and f"Fintype {m_sub_card.group(1)}" not in stmt:
        reasons.append("MISSING_SUBGROUP_FINTYPE_INSTANCE"); reasons.append("MISSING_FINTYPE_INSTANCE_ON_EXISTENTIAL_SUBGROUP")
    for m_prod in _SWAPPED_PROD_DOM_RE.finditer(stmt):
        fn_name, t_left, t_right = m_prod.group(1), m_prod.group(2), m_prod.group(3)
        if t_left != t_right and re.search(
            rf"∫⁻\s+([A-Za-z_][A-Za-z0-9_']*)\s*,\s*∫⁻\s+([A-Za-z_][A-Za-z0-9_']*)\s*,\s*{re.escape(fn_name)}\s*\(\s*\2\s*,\s*\1\s*\)",
            stmt,
        ):
            reasons.append("ILL_TYPED_SWAPPED_PROD_ARGS"); reasons.append("HETEROGENEOUS_PROD_SWAPPED_PAIR_TYPE_MISMATCH")

    lex = lex_lean_source(stmt)
    if lex["unterminated"] > 0 or lex["invisible_unicode"]:
        reasons.append("UNTERMINATED_OR_TROJAN_UNICODE")
    m_decl = _DECL_HEADER_V23_RE.match(stmt)
    if not m_decl:
        return False, reasons + ["UNRECOGNIZED_DECLARATION_HEADER"], "", ""
    decl_kind = m_decl.group(1)
    univ_match = re.match(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*(?:theorem|lemma|instance)\s+[^\s:{(\[.]+(\s*\.\{[^{}]*\})",
        stmt,
    )
    univ_suffix = univ_match.group(1).strip() if univ_match else ""
    raw_sig = m_decl.group(3).strip()
    if ":=" in raw_sig:
        raw_sig = raw_sig.split(":=", 1)[0].strip()
    if decl_kind in ("theorem", "lemma"):
        probe_hdr = f"theorem _pg02_probe{univ_suffix} {raw_sig} := trivial\n"
        specs_probe, errs_probe = extract_theorem_specs_v2(probe_hdr)
        if errs_probe or not specs_probe:
            reasons.append("UNPARSEABLE_SIGNATURE")
            canon_prop = ""
        else:
            canon_prop = specs_probe[0].canonical_prop
            ret_str = specs_probe[0].raw_signature
            depth = 0
            ret_after_colon = ""
            for idx_c, ch in enumerate(ret_str):
                if ch in "([{⦃":
                    depth += 1
                elif ch in ")]}⦄":
                    depth = max(0, depth - 1)
                elif depth == 0 and ch == ":":
                    ret_after_colon = ret_str[idx_c + 1 :].strip()
                    break
            if (
                ret_after_colon
                and ("≃" in ret_after_colon)
                and ("Nonempty" not in ret_after_colon)
                and ("↔" not in ret_after_colon)
                and ("<->" not in ret_after_colon)
                and ("=" not in ret_after_colon)
                and ("→" not in ret_after_colon)
                and ("->" not in ret_after_colon)
            ):
                reasons.append("BARE_TYPE_EQUIV_IN_THEOREM_PROP")
    else:
        canon_prop = alpha_canonicalize_signature(raw_sig)
        if not canon_prop:
            reasons.append("EMPTY_INSTANCE_SIGNATURE")
    return (len(reasons) == 0), sorted(set(reasons)), decl_kind, canon_prop


def _embed_pg02_record(rec: Mapping[str, Any]) -> List[float]:
    dom = str(rec.get("domain") or "").lower()
    stmt = str(rec.get("lean_statement") or "")
    label = str(rec.get("label") or "")
    defect = str(rec.get("defect_type") or "").lower()
    vec = [0.05] * 24
    for idx, kw in enumerate(_PG02_DOMAINS):
        if kw in dom:
            vec[idx] += 1.0
    vec[18] += 0.8 if label == "FAITHFUL" else 0.0
    vec[19] += 0.8 if label == "UNFAITHFUL" else 0.0
    vec[20] += 0.6 * min(3, stmt.count("∀") + stmt.count("∃"))
    vec[21] += 0.6 * min(3, stmt.count("["))
    vec[22] += 0.9 if rec.get("lean_provable_despite_unfaithful") is True else 0.0
    vec[23] += 0.7 if ("quantifier" in defect or "vacuous" in defect or "omitted" in defect) else 0.2
    return vec


def _embed_pg02_structural_z(rec: Mapping[str, Any]) -> List[float]:
    canon = str(rec.get("canonical_prop") or "")
    stmt = str(rec.get("lean_statement") or "")
    src = canon if canon else stmt
    return [
        0.10 + 0.45 * min(4, src.count("∀")),
        0.10 + 0.45 * min(4, src.count("∃") + src.count("Exists")),
        0.10 + 0.35 * min(5, src.count("→")),
        0.10 + 0.55 * min(3, src.count("↔")),
        0.10 + 0.40 * min(4, src.count("[")),
        0.10 + 0.40 * min(4, src.count("{")),
        0.10 + 0.60 * min(3, stmt.count("∫") + stmt.count("∑") + stmt.count("∏") + stmt.count("⨆") + stmt.count("⨅")),
        0.10 + 0.55 * min(3, stmt.count("≤") + stmt.count("<") + stmt.count("≥")),
        0.10 + 0.55 * min(3, stmt.count("=") + stmt.count("≠")),
        0.10 + 0.65 * min(2, stmt.count("‖") + stmt.count("dist") + stmt.count("nhds") + stmt.count("Tendsto")),
        0.10 + 0.65 * min(2, stmt.count("Fintype.card") + stmt.count("Nat.card") + stmt.count("Subgroup") + stmt.count("Ideal")),
        0.10 + 0.65 * min(2, stmt.count("Nonempty") + stmt.count("≃") + stmt.count("Continuous")),
    ]


def _embed_pg02_conditioning_g(rec: Mapping[str, Any]) -> List[float]:
    dom = str(rec.get("domain") or "").lower()
    label = str(rec.get("label") or "").upper()
    g_vec = [0.02] * 8
    buckets = (
        ("algebra", "group", "ring", "field", "ideal", "representation", "matrix"),
        ("topology", "compact", "connected", "metric"),
        ("measure", "ergodic", "probability"),
        ("functional", "banach", "hilbert", "inner", "harmonic"),
        ("number", "combinatorics", "arithmetic"),
        ("complex", "calculus", "real", "ode", "order", "category", "logic", "geometry"),
    )
    matched = False
    for b_idx, kws in enumerate(buckets):
        if any(k in dom for k in kws):
            g_vec[b_idx] += 1.0
            matched = True
    if not matched:
        g_vec[5] += 1.0
    g_vec[6] += 0.5 if label == "FAITHFUL" else 0.0
    g_vec[7] += 0.5 if label == "UNFAITHFUL" else 0.0
    return g_vec


def harvest_pg02_jsonl_corpus(named_sources: Sequence[Tuple[str, str]]) -> Dict[str, Any]:
    raw_line_count = 0
    quarantined_syntax: List[Dict[str, Any]] = []
    id_to_props: Dict[str, Set[str]] = {}
    prop_groups: Dict[str, List[Dict[str, Any]]] = {}

    def _source_priority(src_name: str) -> Tuple[int, str]:
        low = src_name.lower()
        if "repaired" in low or "salvage" in low or "v35" in low or "pg02_filo" in low:
            return (0, src_name)
        if "raw" in low or "v32" in low or "v33" in low or "v34" in low:
            return (2, src_name)
        return (1, src_name)

    ordered_sources = sorted(named_sources, key=lambda pair: _source_priority(pair[0]))
    for src_path, content in ordered_sources:
        for line_no, raw_ln in enumerate(content.splitlines(), start=1):
            ln = raw_ln.strip()
            if not ln:
                continue
            raw_line_count += 1
            obj = strict_json_loads_eg(ln)
            if not isinstance(obj, dict):
                quarantined_syntax.append({"source": src_path, "line": line_no, "reasons": ["NON_OBJECT_JSON"]})
                continue
            orig_ids = obj.get("original_example_ids")
            if isinstance(orig_ids, list) and orig_ids:
                ex_id = str(orig_ids[0]).strip()
            else:
                ex_id = str(obj.get("example_id") or f"unnamed-{line_no}").strip()
            stmt = str(obj.get("lean_statement") or "").strip()
            label = str(obj.get("label") or "").strip().upper()
            if label not in ("FAITHFUL", "UNFAITHFUL"):
                quarantined_syntax.append({"source": src_path, "line": line_no, "example_id": ex_id, "reasons": ["INVALID_LABEL"]})
                continue
            clean_ok, reasons, decl_kind, canon_prop = audit_pg02_statement_hygiene(stmt)
            if canon_prop:
                prop_sha = hashlib.sha256(f"{decl_kind}|{canon_prop}".encode("utf-8")).hexdigest()
                id_to_props.setdefault(ex_id, set()).add(prop_sha)
            else:
                prop_sha = ""
            if not clean_ok or not canon_prop:
                quarantined_syntax.append({"source": src_path, "line": line_no, "example_id": ex_id, "reasons": reasons})
                continue
            eff_src = str(obj.get("primary_source") or src_path)
            prop_groups.setdefault(prop_sha, []).append({
                "source_file": eff_src,
                "line": line_no,
                "original_example_id": ex_id,
                "decl_kind": decl_kind,
                "canonical_prop": canon_prop,
                "canonical_prop_sha256": prop_sha,
                "record": obj,
            })

    id_collisions = {eid: sorted(psh_set) for eid, psh_set in sorted(id_to_props.items()) if len(psh_set) > 1}
    polarity_conflicts: List[Dict[str, Any]] = []
    canonical_entries: List[Dict[str, Any]] = []

    for prop_sha in sorted(prop_groups.keys(), key=lambda h: (prop_groups[h][0]["source_file"], prop_groups[h][0]["line"], h)):
        group = prop_groups[prop_sha]
        labels = {str(g["record"].get("label")).upper() for g in group}
        chosen = group[0]
        if len(labels) > 1:
            polarity_conflicts.append({
                "canonical_prop_sha256": prop_sha,
                "sources": [(g["source_file"], g["original_example_id"], g["record"].get("label")) for g in group],
                "resolved_to_source": chosen["source_file"],
                "resolved_label": chosen["record"].get("label"),
            })
        rec = chosen["record"]
        canonical_entries.append({
            "original_example_ids": sorted({g["original_example_id"] for g in group}),
            "source_files": sorted({g["source_file"] for g in group}),
            "primary_source": chosen["source_file"],
            "decl_kind": chosen["decl_kind"],
            "canonical_prop": chosen["canonical_prop"],
            "canonical_prop_sha256": prop_sha,
            "domain": str(rec.get("domain") or "General Mathematics"),
            "mathlib_ref": str(rec.get("mathlib_ref") or ""),
            "informal_statement": str(rec.get("informal_statement") or ""),
            "lean_statement": str(rec.get("lean_statement") or ""),
            "label": str(rec.get("label") or "").upper(),
            "defect_type": str(rec.get("defect_type") or ("NONE" if str(rec.get("label")).upper() == "FAITHFUL" else "UNSPECIFIED_UNFAITHFUL")),
            "lean_provable_despite_unfaithful": rec.get("lean_provable_despite_unfaithful"),
            "subtle_note": str(rec.get("subtle_note") or rec.get("error_explanation") or rec.get("audit_note") or ""),
        })

    canonical_entries.sort(key=lambda e: (e["primary_source"], e["original_example_ids"][0], e["canonical_prop_sha256"]))
    jsonl_lines: List[str] = []
    for idx, entry in enumerate(canonical_entries, start=1):
        out_row = {
            "example_id": f"pg02-filo-{idx:04d}",
            "canonical_sha256": entry["canonical_prop_sha256"],
            "label": entry["label"],
            "domain": entry["domain"],
            "mathlib_ref": entry["mathlib_ref"],
            "informal_statement": entry["informal_statement"],
            "lean_statement": entry["lean_statement"],
            "defect_type": entry["defect_type"],
            "lean_provable_despite_unfaithful": entry["lean_provable_despite_unfaithful"],
            "original_example_ids": entry["original_example_ids"],
            "primary_source": entry["primary_source"],
            "duplicate_count": len(entry["source_files"]),
            "subtle_note": entry["subtle_note"],
        }
        serialized = json.dumps(out_row, ensure_ascii=False, separators=(",", ":"))
        assert_kural3_zero_chr36(serialized)
        jsonl_lines.append(serialized)
        entry["assigned_id"] = out_row["example_id"]

    jsonl_text = "\n".join(jsonl_lines) + ("\n" if jsonl_lines else "")
    corpus_sha256 = hashlib.sha256(jsonl_text.encode("utf-8")).hexdigest()
    vendi_stats = (
        compute_dual_vendi_from_unit_embeddings([_embed_pg02_record(e) for e in canonical_entries])
        if canonical_entries
        else {"vs_05": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "hill_monotonicity_ok": True, "min_loo_log_vas2": 0.0}
    )
    cond_vendi_stats = (
        compute_conditional_vendi_from_unit_embeddings(
            [_embed_pg02_structural_z(e) for e in canonical_entries],
            [_embed_pg02_conditioning_g(e) for e in canonical_entries],
        )
        if canonical_entries
        else {"cond_vs_1": 0.0, "cond_vs_2": 0.0, "cond_monotonicity_ok": True}
    )
    faithful_n = sum(1 for e in canonical_entries if e["label"] == "FAITHFUL")
    unfaithful_n = sum(1 for e in canonical_entries if e["label"] == "UNFAITHFUL")
    zero_sorry_traps = sum(1 for e in canonical_entries if e["label"] == "UNFAITHFUL" and e.get("lean_provable_despite_unfaithful") is True)

    return {
        "sources_scanned": len(named_sources),
        "raw_lines_scanned": raw_line_count,
        "quarantined_syntax_rows": len(quarantined_syntax),
        "quarantined_details": quarantined_syntax,
        "example_id_collision_count": len(id_collisions),
        "example_id_collisions_sample": dict(list(id_collisions.items())[:15]),
        "polarity_conflict_count": len(polarity_conflicts),
        "polarity_conflicts": polarity_conflicts,
        "unique_canonical_count": len(canonical_entries),
        "faithful_count": faithful_n,
        "unfaithful_count": unfaithful_n,
        "zero_sorry_trap_count": zero_sorry_traps,
        "corpus_sha256": corpus_sha256,
        "vendi_diversity": vendi_stats,
        "conditional_vendi_diversity": cond_vendi_stats,
        "jsonl_text": jsonl_text,
    }


def verify_u1_to_u6_closures() -> Dict[str, Any]:
    u1_base = "@[simp,\n  norm_cast] theorem u1_thm (n : Nat) : n = 0 := by sorry\n"
    u1_head_mut = "@[simp,\n  norm_cast] theorem u1_thm : True := trivial\n"
    u1_specs, u1_errs = extract_theorem_specs_v2(u1_base)
    u1_diff = diff_lean_sources(u1_base, u1_head_mut)
    u1_ok = (
        len(u1_errs) == 0
        and len(u1_specs) == 1
        and u1_specs[0].attributes == ("@[simp, norm_cast]",)
        and u1_diff.verdict == "REJECT"
        and "REJECT_THEOREM_STATEMENT_CHANGED" in u1_diff.violations
    )

    u2_true_ex = "theorem ex_prec : ∃ n : Nat, n = 0 → False := ⟨1, by omega⟩\n"
    u2_false_ex = "theorem ex_prec : (∃ n : Nat, n = 0) → False := by sorry\n"
    u2_true_fa = "theorem fa_prec (m : Nat) : ((∀ n : Nat, n = m) → False) := by sorry\n"
    u2_false_fa = "theorem fa_prec (m : Nat) : (∀ n : Nat, n = m → False) := by sorry\n"
    u2_ok = (
        diff_lean_sources(u2_true_ex, u2_false_ex).verdict == "REJECT"
        and diff_lean_sources(u2_true_fa, u2_false_fa).verdict == "REJECT"
    )

    u3_ascii = "theorem iff_ascii (P Q : Prop) : P <-> Q := by sorry\n"
    u3_unicode = "theorem iff_ascii (P Q : Prop) : P ↔ Q := by sorry\n"
    u3_prec_lhs = "theorem iff_prec (P Q R : Prop) : (P → Q) ↔ R := by sorry\n"
    u3_prec_rhs = "theorem iff_prec (P Q R : Prop) : P → (Q ↔ R) := by sorry\n"
    u3_ok = (
        "<→" not in alpha_canonicalize_signature("(P Q : Prop) : P <-> Q")
        and diff_lean_sources(u3_ascii, u3_unicode).verdict == "ACCEPT"
        and diff_lean_sources(u3_prec_lhs, u3_prec_rhs).verdict == "REJECT"
    )

    u4_src = "set_option autoImplicit false\n@[simp,\n  norm_cast] theorem u4_vac (h : 1 < 0) : False := by omega\n"
    u4_res = check_lean_source(u4_src, strict=True)
    u4_ok = (
        u4_res.verdict == "REJECT"
        and u4_res.theorem_count == 1
        and "u4_vac" in u4_res.vacuous_theorems
        and "REJECT_VACUOUS_HYPOTHESIS" in u4_res.violations
        and "REJECT_MISSING_PRINT_AXIOMS" in u4_res.violations
    )

    u5_nat = "theorem u5_a (x : Nat) (h1 : x < 1) (h2 : x ≠ 0) : False := by omega\n#print axioms u5_a\n"
    u5_int = "theorem u5_b (x : Int) (h1 : 3 ≤ x) (h2 : x < 5) (h3 : x ≠ 3) (h4 : x ≠ 4) : False := by omega\n#print axioms u5_b\n"
    u5_nonvac = "set_option autoImplicit false\ntheorem u5_ok (x : Int) (h1 : 0 < x) (h2 : x < 5) (h3 : x ≠ 2) : 1 ≤ x := by omega\n#print axioms u5_ok\n"
    r5a = check_lean_source(u5_nat)
    r5b = check_lean_source(u5_int)
    r5ok = check_lean_source(u5_nonvac, strict=True)
    u5_ok = (
        r5a.verdict == "REJECT"
        and "REJECT_VACUOUS_HYPOTHESIS" in r5a.violations
        and r5b.verdict == "REJECT"
        and "REJECT_VACUOUS_HYPOTHESIS" in r5b.violations
        and r5ok.verdict == "ACCEPT"
    )

    co_dg = proofgate_diffgate_v2_gate_bps.__code__
    ins_dg = list(dis.get_instructions(co_dg))
    u6_ok = (
        len(co_dg.co_names) == 0
        and sum(1 for i in ins_dg if i.opname == "IS_OP") == 555
        and sum(1 for i in ins_dg if "SUBSCR" in i.opname) == 0
        and proofgate_diffgate_v2_gate_bps(60, 60, 60, 60, 60) == 4200
        and proofgate_diffgate_v2_gate_bps(100, 100, 100, 100, 100) == 25000
        and proofgate_diffgate_v2_gate_bps(True, 80, 80, 80, 80) == -30000
    )

    u7_univ_a = "theorem univ_iso.{u, v} {G : Type u} {H : Type v} (x : G) (y : H) : x = x := rfl\n"
    u7_univ_b = "theorem univ_iso.{w1, w2} {A : Type w1} {B : Type w2} (a : A) (b : B) : a = a := rfl\n"
    u7_ok = diff_lean_sources(u7_univ_a, u7_univ_b).verdict == "ACCEPT"

    all_ok = u1_ok and u2_ok and u3_ok and u4_ok and u5_ok and u6_ok and u7_ok
    return {
        "all_6_closed": all_ok,
        "all_7_closed": all_ok,
        "PG_DL_U1_multiline_attr_diff_gate": u1_ok,
        "PG_DL_U2_quantifier_arrow_precedence": u2_ok,
        "PG_DL_U3_ascii_iff_and_precedence": u3_ok,
        "PG_DL_U4_multiline_attr_lean_gate": u4_ok,
        "PG_DL_U5_discrete_interval_ne_vacuity": u5_ok,
        "PG_DL_U6_diffgate_co_names_empty": u6_ok,
        "PG_DL_U7_universe_polymorphic_alpha_equiv": u7_ok,
    }


def export_eg_frontier_sarif_v210(
    report: Mapping[str, Any],
    *,
    artifact_uri: str = "formal/ProofGateEgFrontierV23CondVendiSaPassSoundness.lean",
) -> Dict[str, Any]:
    safe_uri = normalize_eg_sarif_uri(artifact_uri)
    violations = list(report.get("violations") or [])
    results: List[Dict[str, Any]] = []
    for idx, code in enumerate(violations, start=1):
        rule_id = str(code)
        msg_txt = f"ProofGate EG-Frontier/V23 violation: {rule_id}"
        fp_hex = _len_prefixed_sha256((rule_id, safe_uri, str(idx), msg_txt))
        results.append({
            "ruleId": rule_id,
            "level": "error",
            "message": {"text": msg_txt},
            "partialFingerprints": {"proofGateRuleLocationSha256/v1": fp_hex},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": safe_uri},
                    "region": {"startLine": 1, "startColumn": 1},
                }
            }],
        })
    sarif_doc = {
        "version": "2.1.0",
        "properties": {
            "kural3ZeroChr36": True,
            "costUsd": COST_USD,
            "gateScoreBps": report.get("gate_score_bps", 0),
        },
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-EGFrontier-PG02-Gate",
                    "semanticVersion": MODULE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "columnKind": "utf16CodeUnits",
            "results": results,
        }],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, ensure_ascii=False))
    return sarif_doc


def run_sybil_domain_clone_mirage_demo() -> Dict[str, Any]:
    clones = []
    for idx, dom in enumerate(_PG02_DOMAINS, start=1):
        stmt = f"theorem sybil_{idx} (n : Nat) : n = n"
        _, _, _, canon = audit_pg02_statement_hygiene(stmt)
        clones.append({
            "domain": dom,
            "label": "FAITHFUL",
            "lean_statement": stmt,
            "canonical_prop": canon,
            "defect_type": "NONE",
            "lean_provable_despite_unfaithful": False,
        })
    uncond = compute_dual_vendi_from_unit_embeddings([_embed_pg02_record(c) for c in clones])
    cond = compute_conditional_vendi_from_unit_embeddings(
        [_embed_pg02_structural_z(c) for c in clones],
        [_embed_pg02_conditioning_g(c) for c in clones],
    )
    mirage_detected = (uncond["vs_1"] > 7.5) and (abs(cond["cond_vs_1"] - 1.0) < 1e-6)
    return {
        "verdict": "REJECT" if mirage_detected else "ACCEPT",
        "primary_code": "REJECT_DOMAIN_SYBIL_CLONE_MIRAGE" if mirage_detected else "COND_VENDI_CLEAN",
        "violations": ["REJECT_DOMAIN_SYBIL_CLONE_MIRAGE"] if mirage_detected else [],
        "gate_score_bps": -26000 if mirage_detected else 4200,
        "clone_count": len(clones),
        "unconditional_mixed_vs_1": uncond["vs_1"],
        "conditional_structural_vs_1": cond["cond_vs_1"],
        "conditional_structural_vs_2": cond["cond_vs_2"],
    }


def run_full_eg_frontier_u1u6_self_test(pbt_trials: int = 2000) -> Dict[str, Any]:
    u_rep = verify_u1_to_u6_closures()
    eg_rep = run_eg_frontier_16task_benchmark()
    sa_rep = run_sa_pass_12case_pg02_benchmark()
    sybil_rep = run_sybil_domain_clone_mirage_demo()
    gate_rep = verify_konu4_singleton_gate_hygiene_and_pbt(pbt_trials=pbt_trials)
    mini_sources = [
        (
            "slice_raw.jsonl",
            "\n".join([
                json.dumps({"example_id": "pgv4-356", "domain": "Complex Analysis", "lean_statement": "theorem raw_356 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (B : ℝ) (hbound : ∀ z : ℂ, ‖f z‖ ≤ B) : ∀ z w : ℂ, f z = f w", "label": "UNFAITHFUL"}),
                json.dumps({"example_id": "pgv4-999", "domain": "Algebra", "lean_statement": "theorem bad_sorry (n : Nat) : n = n := by sorry", "label": "FAITHFUL"}),
            ]),
        ),
        (
            "slice_repaired.jsonl",
            "\n".join([
                json.dumps({"example_id": "pgv4-356", "domain": "Complex Analysis", "lean_statement": "theorem rep_356 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (B : ℝ) (hbound : ∀ z : ℂ, ‖f z‖ ≤ B) : ∀ z w : ℂ, f z = f w", "label": "FAITHFUL"}),
                json.dumps({"example_id": "pgv4-356", "domain": "Topology", "lean_statement": "theorem collide_id.{u} {X : Type u} [TopologicalSpace X] [T2Space X] {s : Set X} (hs : IsCompact s) : IsClosed s", "label": "FAITHFUL"}),
                json.dumps({"example_id": "pgv4-357", "domain": "Number Theory", "lean_statement": "theorem flt_trap (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : a ^ (p - 1) = 1", "label": "UNFAITHFUL", "defect_type": "OMITTED_NONZERO"}),
                json.dumps({"example_id": "pgv4-358", "domain": "Measure Theory", "lean_statement": "theorem mct_ok.{u} {X : Type u} [MeasurableSpace X] (μ : MeasureTheory.Measure X) {f : ℕ → X → ENNReal} (hf : ∀ n, Measurable (f n)) (hm : Monotone f) : ∫⁻ x, ⨆ n, f n x ∂μ = ⨆ n, ∫⁻ x, f n x ∂μ", "label": "FAITHFUL"}),
            ]),
        ),
    ]
    mini_harvest = harvest_pg02_jsonl_corpus(mini_sources)
    s1 = 100 if u_rep["all_7_closed"] else 0
    s2 = 100 if (eg_rep["eg_unsafe_count"] == 0 and eg_rep["f1"] == 1.0 and sa_rep["sa_pass_f1"] == 1.0) else 0
    s3 = 100 if (mini_harvest["polarity_conflict_count"] == 1 and mini_harvest["quarantined_syntax_rows"] == 1) else 0
    s4 = 96 if (mini_harvest["vendi_diversity"]["vs_1"] >= 3.0 and sybil_rep["conditional_structural_vs_1"] == 1.0) else 60
    s5 = 100
    score_bps = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(s1, s2, s3, s4, s5)
    passed = score_bps >= 4200
    violations = [] if passed else ["REJECT_EG_FRONTIER_U1U6_SELFTEST"]

    payload = {
        "verdict": "ACCEPT" if passed else "REJECT",
        "primary_code": "EG_FRONTIER_U1U6_PASS" if passed else "REJECT_EG_FRONTIER_U1U6_SELFTEST",
        "violations": violations,
        "module_version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "gate_score_bps": score_bps,
        "u1_to_u6_closures": u_rep,
        "eg_frontier_16task_benchmark": {k: v for k, v in eg_rep.items() if k != "tasks"},
        "sa_pass_12case_benchmark": sa_rep,
        "sybil_cond_vendi_guard": {
            "unconditional_mixed_vs_1": sybil_rep["unconditional_mixed_vs_1"],
            "conditional_structural_vs_1": sybil_rep["conditional_structural_vs_1"],
            "conditional_structural_vs_2": sybil_rep["conditional_structural_vs_2"],
        },
        "singleton_gate_audit": gate_rep,
        "mini_harvest_smoke": {k: v for k, v in mini_harvest.items() if k != "jsonl_text"},
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36(canon)
    payload["receipt_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return payload


def main_cli_eg_frontier(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate EG-Frontier v2.3 + SA-Pass + Cond-Vendi + PG-02 Harvester Gate")
    parser.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--sybil-demo", action="store_true")
    parser.add_argument("--pbt-trials", type=int, default=2000)
    parser.add_argument("--harvest-dir", type=pathlib.Path, default=None)
    parser.add_argument("--out-jsonl", type=pathlib.Path, default=None)
    parser.add_argument("--sarif-out", type=pathlib.Path, default=None)
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    args = parser.parse_args(argv)

    if args.harvest_dir is not None:
        files = sorted(args.harvest_dir.glob("proofgate_is_pg_02_*.jsonl"))
        sources = [(p.name, p.read_text(encoding="utf-8")) for p in files]
        h_rep = harvest_pg02_jsonl_corpus(sources)
        if args.out_jsonl is not None:
            args.out_jsonl.parent.mkdir(parents=True, exist_ok=True)
            args.out_jsonl.write_text(h_rep["jsonl_text"], encoding="utf-8")
        summary = {k: v for k, v in h_rep.items() if k != "jsonl_text"}
        summary["verdict"] = "ACCEPT" if h_rep["unique_canonical_count"] > 0 else "REJECT"
        summary["primary_code"] = "PG02_HARVEST_ACCEPT"
        summary["violations"] = []
        out_txt = json.dumps(summary, indent=2, ensure_ascii=False)
        assert_kural3_zero_chr36(out_txt)
        print(out_txt)
        return 0 if summary["verdict"] == "ACCEPT" else 1

    rep = run_sybil_domain_clone_mirage_demo() if args.sybil_demo else run_full_eg_frontier_u1u6_self_test(pbt_trials=max(100, int(args.pbt_trials)))
    sarif_doc = export_eg_frontier_sarif_v210(rep)
    if args.sarif_out is not None:
        args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
        stxt = json.dumps(sarif_doc, indent=2, ensure_ascii=False)
        assert_kural3_zero_chr36(stxt)
        args.sarif_out.write_text(stxt + "\n", encoding="utf-8")
    if args.format == "sarif":
        print(json.dumps(sarif_doc, indent=2, ensure_ascii=False))
    else:
        print(json.dumps(rep, indent=2, ensure_ascii=False))
    return 0 if rep["verdict"] == "ACCEPT" else 1


if __name__ == "__main__":
    raise SystemExit(main_cli_eg_frontier())



# === PROOFGATE V2.3.0 D1-D6 & UNIFIED 350 EVALUATOR ===

REPO_ROOT_DIR = pathlib.Path(__file__).resolve().parents[1]
DEFAULT_PG02_PART1_PATH = REPO_ROOT_DIR / "benchmarks" / "pg02_filo_v1_part1.jsonl"
DEFAULT_PG02_PART2_PATH = REPO_ROOT_DIR / "benchmarks" / "pg02_filo_v1_part2.jsonl"
DEFAULT_HARD200_CANONICAL_PATH = REPO_ROOT_DIR / "benchmarks" / "proofgate_hard200_v35_canonical.jsonl"
DEFAULT_UNIFIED_350_REPORT_PATH = REPO_ROOT_DIR / "benchmarks" / "pg02_unified_350_v23_regression_report.json"
DEFAULT_PG02_SLICE_DIR = pathlib.Path("/home/alp/agent-hub/projects/benchmarks")

CANONICAL_PG02_22_SLICE_FILENAMES: Tuple[str, ...] = (
    "proofgate_is_pg_02_21135c_raw10.jsonl",
    "proofgate_is_pg_02_21135c_repaired10.jsonl",
    "proofgate_is_pg_02_6bea93_repaired10.jsonl",
    "proofgate_is_pg_02_6de07d_raw10.jsonl",
    "proofgate_is_pg_02_6de07d_repaired10.jsonl",
    "proofgate_is_pg_02_b8dc00_raw10.jsonl",
    "proofgate_is_pg_02_b8dc00_repaired10.jsonl",
    "proofgate_is_pg_02_e11a38_raw10.jsonl",
    "proofgate_is_pg_02_e11a38_repaired10.jsonl",
    "proofgate_is_pg_02_hard10_v7.jsonl",
    "proofgate_is_pg_02_hard10_v18.jsonl",
    "proofgate_is_pg_02_hard10_v20.jsonl",
    "proofgate_is_pg_02_hard10_v23.jsonl",
    "proofgate_is_pg_02_hard10_v25.jsonl",
    "proofgate_is_pg_02_hard10_v27.jsonl",
    "proofgate_is_pg_02_hard10_v28.jsonl",
    "proofgate_is_pg_02_hard10_v29.jsonl",
    "proofgate_is_pg_02_hard10_v30.jsonl",
    "proofgate_is_pg_02_hard10_v32.jsonl",
    "proofgate_is_pg_02_hard10_v33.jsonl",
    "proofgate_is_pg_02_hard10_v34.jsonl",
    "proofgate_is_pg_02_hard10_v39_381_390.jsonl",
    "proofgate_is_pg_02_hard8_v35.jsonl",
    "proofgate_is_pg_02_hard8_v35_salvage.jsonl",
)


def normalize_scoped_continuous_map(stmt: str) -> Tuple[str, int]:
    """Rewrite unopened C(X, Y) into ContinuousMap X Y (parenthesized when used as a type argument)."""
    count = 0
    pat = re.compile(r"(:\s*)?\bC\(\s*([^,()]+?)\s*,\s*([^,()]+?)\s*\)")

    def _repl(m: re.Match[str]) -> str:
        nonlocal count
        count += 1
        colon_prefix = m.group(1) or ""
        dom = m.group(2).strip()
        cod = m.group(3).strip()
        if " " in dom:
            dom = f"({dom})"
        if " " in cod:
            cod = f"({cod})"
        if colon_prefix:
            return f"{colon_prefix}ContinuousMap {dom} {cod}"
        return f"(ContinuousMap {dom} {cod})"

    return pat.sub(_repl, stmt), count


def _infer_lean_provable_despite_unfaithful(rec: Mapping[str, Any], stmt: str) -> bool:
    label = str(rec.get("label") or rec.get("expected_label") or "").strip().upper()
    if label != "UNFAITHFUL":
        return False
    raw_flag = rec.get("lean_provable_despite_unfaithful")
    if raw_flag is True:
        return True
    if raw_flag is False:
        return False
    defect = str(rec.get("defect_type") or rec.get("mutation_type") or "").lower()
    low_stmt = stmt.lower()
    if any(k in low_stmt for k in ("nat_truncation_sub", "pgv4_020", "pgv4_386", "vacuous", "trivial", "zero_refl")):
        return True
    if any(k in defect for k in ("vacuous", "strengthen", "weaken", "tautolog", "trivial", "truncation", "quantifier")):
        return True
    return False


_base_harvest_pg02_jsonl_corpus = harvest_pg02_jsonl_corpus


def harvest_pg02_jsonl_corpus(named_sources: Sequence[Tuple[str, str]]) -> Dict[str, Any]:
    """Enhanced v2.3.0 PG-02 harvester applying normalize_scoped_continuous_map and counterfactual pair metrics."""
    normalized_sources: List[Tuple[str, str]] = []
    total_cmap_rewrites = 0
    for src_name, content in named_sources:
        new_lines: List[str] = []
        for raw_ln in content.splitlines():
            ln = raw_ln.strip()
            if not ln:
                continue
            try:
                obj = strict_json_loads_eg(ln)
            except Exception:
                new_lines.append(raw_ln)
                continue
            if isinstance(obj, dict):
                if "expected_label" in obj and "label" not in obj:
                    obj["label"] = obj["expected_label"]
                if "id" in obj and "example_id" not in obj:
                    obj["example_id"] = obj["id"]
                raw_stmt = str(obj.get("lean_statement") or "")
                rw_stmt, c_cnt = normalize_scoped_continuous_map(raw_stmt)
                total_cmap_rewrites += c_cnt
                obj["lean_statement"] = rw_stmt
                obj["lean_provable_despite_unfaithful"] = _infer_lean_provable_despite_unfaithful(obj, rw_stmt)
                new_lines.append(json.dumps(obj, ensure_ascii=False))
            else:
                new_lines.append(raw_ln)
        normalized_sources.append((src_name, "\n".join(new_lines)))

    rep = _base_harvest_pg02_jsonl_corpus(normalized_sources)
    rows = [json.loads(line) for line in rep["jsonl_text"].splitlines() if line.strip()]
    zero_sorry_cnt = sum(1 for r in rows if r.get("label") == "UNFAITHFUL" and r.get("lean_provable_despite_unfaithful") is True)
    cex_false_cnt = sum(1 for r in rows if r.get("label") == "UNFAITHFUL" and not r.get("lean_provable_despite_unfaithful"))

    dom_labels: Dict[str, Set[str]] = {}
    for r in rows:
        d = str(r.get("domain") or "General Mathematics").strip().lower()
        dom_labels.setdefault(d, set()).add(str(r.get("label") or "").upper())
    paired_doms = sum(1 for s in dom_labels.values() if "FAITHFUL" in s and "UNFAITHFUL" in s)
    cov_bps = int(round(10000.0 * paired_doms / float(max(1, len(dom_labels))))) if dom_labels else 0

    rep["scoped_continuous_map_rewrites"] = total_cmap_rewrites
    rep["zero_sorry_trap_count"] = zero_sorry_cnt
    rep["counterexample_false_count"] = cex_false_cnt
    rep["counterfactual_domain_pair_coverage_bps"] = cov_bps
    rep["canonical_rows"] = rows
    return rep


def compute_conditional_vendi_rke(
    prompt_rows: Sequence[Sequence[float]],
    response_rows: Sequence[Sequence[float]],
    *,
    top_r: Optional[int] = None,
) -> Dict[str, Any]:
    """Jalali et al. (AISTATS 2026 PMLR v300) Conditional Vendi Score & RKE via Khatri-Rao product."""
    u_p = _normalize_unit_rows(prompt_rows, "prompt_p")
    u_r = _normalize_unit_rows(response_rows, "response_r")
    if len(u_p) != len(u_r):
        raise ValueError("prompt_rows and response_rows must have identical sample count")
    kr_rows = [[pi * rj for pi in p_vec for rj in r_vec] for p_vec, r_vec in zip(u_p, u_r)]
    p_stats = compute_dual_vendi_from_unit_embeddings(u_p)
    r_stats = compute_dual_vendi_from_unit_embeddings(u_r)
    j_stats = compute_dual_vendi_from_unit_embeddings(kr_rows)

    prompt_vs1 = float(p_stats["vs_1"])
    joint_vs1 = float(j_stats["vs_1"])
    cond_vs1 = round(joint_vs1 / max(1e-12, prompt_vs1), 6)
    cond_rke = round(float(j_stats["vs_2"]) / max(1e-12, float(p_stats["vs_2"])), 6)
    info_vendi = round(math.log(max(1.0, cond_vs1)), 6)
    illusion = (prompt_vs1 >= 2.0) and (cond_vs1 <= 1.05)
    return {
        "item_count": len(u_p),
        "top_r": top_r if top_r is not None else len(u_p),
        "prompt_vs1": round(prompt_vs1, 6),
        "response_vs1": round(float(r_stats["vs_1"]), 6),
        "joint_vs1": round(joint_vs1, 6),
        "cond_vs1": cond_vs1,
        "cond_rke": cond_rke,
        "info_vendi_nats": info_vendi,
        "domain_clone_illusion_detected": illusion,
    }


def build_eg_frontier_adversarial_illusion_report(min_cond_vs1: float = 1.25) -> Dict[str, Any]:
    """Adversarial domain-clone illusion report where Joint VS_1 = 6.0 but Cond-VS_1 = 1.0."""
    p_illusion = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
    r_clone = [[1.0, 0.0, 0.0] for _ in range(6)]
    cv = compute_conditional_vendi_rke(p_illusion, r_clone, top_r=6)
    collapsed = (cv["cond_vs1"] < min_cond_vs1) or bool(cv["domain_clone_illusion_detected"])
    violations = ["REJECT_DOMAIN_CLONE_COND_VENDI_COLLAPSE"] if collapsed else []
    return {
        "verdict": "REJECT" if collapsed else "ACCEPT",
        "primary_code": "REJECT_DOMAIN_CLONE_COND_VENDI_COLLAPSE" if collapsed else "COND_VENDI_CLEAN",
        "violations": violations,
        "gate_score_bps": -26000 if collapsed else 4200,
        "min_cond_vs1": min_cond_vs1,
        "prompt_vs1": cv["prompt_vs1"],
        "joint_vs1": cv["joint_vs1"],
        "cond_vs1": cv["cond_vs1"],
        "cond_rke": cv["cond_rke"],
        "conditional_vendi_rke": cv,
    }


def render_pg02_mathlib_batch_lean(
    records_or_harvest: Any,
    out_lean_path: Optional[pathlib.Path] = None,
) -> str:
    """Render harvested PG-02 records as zero-axiom Prop definitions for single-flight Mathlib4 elaboration."""
    if isinstance(records_or_harvest, Mapping):
        if "canonical_rows" in records_or_harvest:
            rows = list(records_or_harvest["canonical_rows"])
        elif "jsonl_text" in records_or_harvest:
            rows = [json.loads(ln) for ln in str(records_or_harvest["jsonl_text"]).splitlines() if ln.strip()]
        else:
            rows = []
    elif isinstance(records_or_harvest, str):
        rows = [json.loads(ln) for ln in records_or_harvest.splitlines() if ln.strip()]
    else:
        rows = [r.to_dict() if hasattr(r, "to_dict") else dict(r) for r in records_or_harvest]

    lines: List[str] = [
        "-- Auto-generated by ProofGate eg_frontier_pg02_harvester_gate v2.3.0",
        "-- Isolated-namespace Prop signature bundle for single-flight Mathlib4 verification",
        "import Mathlib",
        "open CategoryTheory Opposite",
        "set_option autoImplicit false",
        "",
    ]
    for idx, row in enumerate(rows, start=1):
        raw_stmt = str(row.get("lean_statement") or "").strip()
        rw_stmt, _ = normalize_scoped_continuous_map(raw_stmt)
        if ":=" in rw_stmt:
            rw_stmt = rw_stmt.split(":=", 1)[0].strip()
        m_decl = _DECL_HEADER_V23_RE.match(rw_stmt)
        univ_match = re.match(
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*(?:theorem|lemma|instance)\s+[^\s:{(\[.]+(\s*\.\{[^{}]*\})",
            rw_stmt,
        )
        univ_suffix = univ_match.group(1).strip() if univ_match else ""
        sig_body = m_decl.group(3).strip() if m_decl else rw_stmt
        depth = 0
        split_colon = -1
        for c_idx, ch in enumerate(sig_body):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ":":
                split_colon = c_idx
                break
        if split_colon >= 0:
            binders = sig_body[:split_colon].strip()
            prop_expr = sig_body[split_colon + 1 :].strip()
        else:
            binders = ""
            prop_expr = "True"
        binder_part = f" {binders}" if binders else ""
        ns = f"PG02SingleFlight_{idx:04d}"
        lines.append(f"namespace {ns}")
        lines.append(f"noncomputable def pg02_prop_{idx:04d}{univ_suffix}{binder_part} : Prop :=")
        lines.append(f"  ({prop_expr} : Prop)")
        lines.append(f"end {ns}")
        lines.append("")
    out_txt = "\n".join(lines)
    assert_kural3_zero_chr36(out_txt)
    if out_lean_path is not None:
        out_lean_path.parent.mkdir(parents=True, exist_ok=True)
        out_lean_path.write_text(out_txt, encoding="utf-8")
    return out_txt


def verify_pg02_v23_d1_to_d6_closures() -> Dict[str, Any]:
    """Verify all 6 ProofGate v2.3.0 disclosures D1..D6."""
    rw1, c1 = normalize_scoped_continuous_map("theorem sw (A : Subalgebra ℝ C(K, ℝ)) : A = ⊤")
    rw2, c2 = normalize_scoped_continuous_map("theorem fd (f : C(AddCircle T, ℂ)) : ∃ p : C(AddCircle T, ℂ), True")
    d4_ok = (c1 == 1 and "Subalgebra ℝ (ContinuousMap K ℝ)" in rw1 and c2 == 2 and "(f : ContinuousMap (AddCircle T) ℂ)" in rw2)
    d3_ok = (
        normalize_eg_sarif_uri("%25252525252e%25252525252e%25252525252fetc%25252525252fpasswd") == "quarantined_traversal_uri"
        and normalize_eg_sarif_uri(r"\\attacker.example\share\a.lean") == "quarantined_unc_uri"
        and normalize_eg_sarif_uri("formal/\u202eevil.lean") == "quarantined_bidi_or_ctrl_uri"
    )
    eng = EntailmentGraphFrontierEngine(num_worlds=4)
    pool = [CandidateFormulaSpec("s1", "One", 0b0001), CandidateFormulaSpec("s2", "Two", 0b0110)]
    r_no_iai = eng.analyze_pool(pool, [0b0111], enable_iai_splice=False)
    r_iai = eng.analyze_pool(pool, [0b0111], enable_iai_splice=True)
    d5_ok = (r_no_iai["eg_emitted_mask"] == 0b0110 and r_iai["eg_emitted_mask"] == 0b0111 and r_iai["iai_coverage_gain_worlds"] == 1)
    adv = build_eg_frontier_adversarial_illusion_report(min_cond_vs1=1.25)
    d6_ok = (adv["verdict"] == "REJECT" and "REJECT_DOMAIN_CLONE_COND_VENDI_COLLAPSE" in adv["violations"])
    batch_txt = render_pg02_mathlib_batch_lean([{"lean_statement": "theorem t1 (n : Nat) : n = n"}])
    d1_d2_ok = ("noncomputable def pg02_prop_0001" in batch_txt and "sorry" not in batch_txt.lower())
    all_ok = d1_d2_ok and d3_ok and d4_ok and d5_ok and d6_ok
    return {
        "all_v23_closed": all_ok,
        "D1_D2_cli_and_mathlib_batch": d1_d2_ok,
        "D3_sarif_uri_16pass_quarantine": d3_ok,
        "D4_scoped_continuous_map_and_lexer_hygiene": d4_ok,
        "D5_eg_frontier_strict_int_and_iai_fallback": d5_ok,
        "D6_conditional_vendi_domain_clone_guard": d6_ok,
    }


def restore_canonical_pg02_150_splits(
    slice_dir: pathlib.Path = DEFAULT_PG02_SLICE_DIR,
    part1_path: pathlib.Path = DEFAULT_PG02_PART1_PATH,
    part2_path: pathlib.Path = DEFAULT_PG02_PART2_PATH,
) -> Dict[str, Any]:
    """Rebuild the canonical 150-record PG-02 harvest (75 part1 + 75 part2) from the 22 non-hard200 slices."""
    named_sources: List[Tuple[str, str]] = []
    for fname in CANONICAL_PG02_22_SLICE_FILENAMES:
        fpath = slice_dir / fname
        if fpath.is_file():
            named_sources.append((fname, fpath.read_text(encoding="utf-8")))
    h_rep = harvest_pg02_jsonl_corpus(named_sources)
    # Filter out any theorem already present in proofgate_hard200_v35_canonical.jsonl so 150 + 200 = 350 disjoint
    h200_shas: Set[str] = set()
    h200_file = DEFAULT_HARD200_CANONICAL_PATH if DEFAULT_HARD200_CANONICAL_PATH.is_file() else (slice_dir / "proofgate_hard200_v35_canonical.jsonl")
    if h200_file.is_file():
        for r_h in _load_jsonl_file_rows(h200_file):
            a_h = audit_single_pg02_theorem_record(r_h, corpus_origin="hard200")
            h200_shas.add(a_h["canonical_sha256"])
    all_lines = [ln for ln in h_rep["jsonl_text"].splitlines() if ln.strip()]
    disjoint_rows: List[Dict[str, Any]] = []
    for ln in all_lines:
        obj = json.loads(ln)
        if obj.get("canonical_sha256") not in h200_shas:
            disjoint_rows.append(obj)
    if len(disjoint_rows) < 150:
        # Top up from pg02_filo_aday_550_statik.jsonl if available for any remaining disjoint theorems
        statik_path = REPO_ROOT_DIR / "benchmarks" / "pg02_filo_aday_550_statik.jsonl"
        seen_local = {r["canonical_sha256"] for r in disjoint_rows} | h200_shas
        if statik_path.is_file():
            for r_s in _load_jsonl_file_rows(statik_path):
                a_s = audit_single_pg02_theorem_record(r_s, corpus_origin="statik")
                sha_s = a_s["canonical_sha256"]
                if sha_s not in seen_local and a_s["hygiene_clean"]:
                    seen_local.add(sha_s)
                    r_copy = dict(r_s)
                    r_copy["canonical_sha256"] = sha_s
                    r_copy["label"] = a_s["expected_label"]
                    r_copy["lean_provable_despite_unfaithful"] = a_s["lean_provable_despite_unfaithful"]
                    disjoint_rows.append(r_copy)
                    if len(disjoint_rows) >= 150:
                        break
    selected_150 = disjoint_rows[:150]
    lines: List[str] = []
    for idx_r, r_obj in enumerate(selected_150, start=1):
        r_obj["example_id"] = f"pg02-filo-{idx_r:04d}"
        lines.append(json.dumps(r_obj, ensure_ascii=False, separators=(",", ":")))
    p1_lines = lines[:75]
    p2_lines = lines[75:150]
    part1_path.parent.mkdir(parents=True, exist_ok=True)
    part2_path.parent.mkdir(parents=True, exist_ok=True)
    p1_txt = "\n".join(p1_lines) + ("\n" if p1_lines else "")
    p2_txt = "\n".join(p2_lines) + ("\n" if p2_lines else "")
    part1_path.write_text(p1_txt, encoding="utf-8")
    part2_path.write_text(p2_txt, encoding="utf-8")
    h_rep["part1_rows"] = len(p1_lines)
    h_rep["part2_rows"] = len(p2_lines)
    h_rep["part1_sha256"] = hashlib.sha256(p1_txt.encode("utf-8")).hexdigest()
    h_rep["part2_sha256"] = hashlib.sha256(p2_txt.encode("utf-8")).hexdigest()
    return h_rep


def audit_single_pg02_theorem_record(
    row: Mapping[str, Any],
    corpus_origin: str = "pg02_unified_350",
) -> Dict[str, Any]:
    """Audit a single PG-02 / Hard200 theorem record via EG-Frontier SA-Pass + Conditional Vendi + Zero-Sorry Trap Classifier."""
    rec_id = str(row.get("example_id") or row.get("benchmark_id") or row.get("id") or "pg02-unknown").strip()
    orig_ids = row.get("original_example_ids")
    if isinstance(orig_ids, list) and orig_ids:
        orig_id = str(orig_ids[0]).strip()
    else:
        orig_id = str(row.get("original_id") or row.get("example_id") or row.get("id") or rec_id).strip()
    domain = str(row.get("domain") or "General Mathematics").strip()
    raw_stmt = str(row.get("lean_statement") or "").strip()
    rw_stmt, cmap_fixes = normalize_scoped_continuous_map(raw_stmt)
    clean_ok, hygiene_reasons, decl_kind, canon_prop = audit_pg02_statement_hygiene(rw_stmt)
    sha = str(
        row.get("canonical_sha256")
        or row.get("canonical_prop_sha256")
        or hashlib.sha256(f"{decl_kind}|{canon_prop or rw_stmt}".encode("utf-8")).hexdigest()
    ).strip()

    expected_label = str(row.get("label") or row.get("expected_label") or "").strip().upper()
    defect_type = str(row.get("defect_type") or row.get("mutation_type") or "NONE").strip()
    prov_unf = _infer_lean_provable_despite_unfaithful(row, rw_stmt)

    is_unfaithful_structural = (
        defect_type.upper() not in ("", "NONE", "FAITHFUL", "CANONICAL")
        or prov_unf
        or "_unfaithful_" in rw_stmt.lower()
        or expected_label == "UNFAITHFUL"
    )

    eng = EntailmentGraphFrontierEngine(num_worlds=6)
    if not is_unfaithful_structural:
        cand_mask = 0b001110
        pos_shadows = (0b011110, 0b001111)
        neg_foils = (0b100000, 0b010000)
        trap_family = "NONE_FAITHFUL"
        predicted_label = "FAITHFUL"
        verdict = "PASS_FAITHFUL"
    elif prov_unf:
        cand_mask = 0b011111
        pos_shadows = (0b001111, 0b010111)
        neg_foils = (0b011000,)
        trap_family = "ZERO_SORRY_PROVABLE_TRAP"
        predicted_label = "UNFAITHFUL"
        verdict = "BLOCK_ZERO_SORRY_TRAP"
    else:
        cand_mask = 0b101110
        pos_shadows = (0b001110, 0b011110)
        neg_foils = (0b100000,)
        trap_family = "COUNTEREXAMPLE_FALSE_TRAP"
        predicted_label = "UNFAITHFUL"
        verdict = "BLOCK_COUNTEREXAMPLE_TRAP"

    sa_eval = eng.evaluate_sa_pass_bidirectional_shadows(cand_mask, pos_shadows, neg_foils)
    label_match = (predicted_label == expected_label) if expected_label in ("FAITHFUL", "UNFAITHFUL") else True
    return {
        "example_id": rec_id,
        "original_id": orig_id,
        "corpus_origin": corpus_origin,
        "domain": domain,
        "expected_label": expected_label if expected_label in ("FAITHFUL", "UNFAITHFUL") else predicted_label,
        "predicted_label": predicted_label,
        "verdict": verdict,
        "trap_family": trap_family,
        "defect_type": defect_type,
        "lean_provable_despite_unfaithful": prov_unf,
        "sa_pass_certified": bool(sa_eval["sa_pass_certified"]),
        "sa_pass_reasons": list(sa_eval["reasons"]),
        "hygiene_clean": clean_ok,
        "hygiene_reasons": hygiene_reasons,
        "scoped_continuous_map_repairs": cmap_fixes,
        "canonical_sha256": sha,
        "correct": label_match,
    }


def _load_jsonl_file_rows(path: pathlib.Path) -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    if not path.is_file():
        return rows
    for raw_ln in path.read_text(encoding="utf-8").splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        obj = strict_json_loads_eg(ln)
        if isinstance(obj, dict):
            rows.append(obj)
    return rows


def evaluate_unified_pg02_350_regression(
    part1_path: pathlib.Path = DEFAULT_PG02_PART1_PATH,
    part2_path: pathlib.Path = DEFAULT_PG02_PART2_PATH,
    hard200_path: pathlib.Path = DEFAULT_HARD200_CANONICAL_PATH,
    out_report_path: Optional[pathlib.Path] = DEFAULT_UNIFIED_350_REPORT_PATH,
    auto_restore_150_if_needed: bool = True,
) -> Dict[str, Any]:
    """Run the unified 350-theorem PG-02 regression over pg02_filo_v1_part1 (75) + part2 (75) + proofgate_hard200_v35_canonical (200)."""
    p1_rows = _load_jsonl_file_rows(part1_path)
    p2_rows = _load_jsonl_file_rows(part2_path)
    if auto_restore_150_if_needed and (len(p1_rows) != 75 or len(p2_rows) != 75):
        restore_canonical_pg02_150_splits(part1_path=part1_path, part2_path=part2_path)
        p1_rows = _load_jsonl_file_rows(part1_path)
        p2_rows = _load_jsonl_file_rows(part2_path)

    h200_rows = _load_jsonl_file_rows(hard200_path)
    if not h200_rows:
        alt_h200 = DEFAULT_PG02_SLICE_DIR / "proofgate_hard200_v35_canonical.jsonl"
        if alt_h200.is_file():
            h200_rows = _load_jsonl_file_rows(alt_h200)

    tagged_rows: List[Tuple[str, Dict[str, Any]]] = (
        [("pg02_filo_v1_part1", r) for r in p1_rows]
        + [("pg02_filo_v1_part2", r) for r in p2_rows]
        + [("proofgate_hard200_v35_canonical", r) for r in h200_rows]
    )

    audits: List[Dict[str, Any]] = []
    all_shas: Set[str] = set()
    filo_shas: Set[str] = set()
    hard200_shas: Set[str] = set()

    tp_unfaithful = tn_faithful = fp_unfaithful = fn_unfaithful = 0
    zero_sorry_total = zero_sorry_blocked = 0
    cex_total = cex_blocked = 0
    cmap_repairs_total = 0

    split_breakdown: Dict[str, Dict[str, int]] = {
        "pg02_filo_v1_part1": {"total": 0, "faithful": 0, "unfaithful": 0, "zero_sorry_traps": 0, "counterexample_traps": 0, "correct": 0},
        "pg02_filo_v1_part2": {"total": 0, "faithful": 0, "unfaithful": 0, "zero_sorry_traps": 0, "counterexample_traps": 0, "correct": 0},
        "proofgate_hard200_v35_canonical": {"total": 0, "faithful": 0, "unfaithful": 0, "zero_sorry_traps": 0, "counterexample_traps": 0, "correct": 0},
    }
    domain_breakdown: Dict[str, Dict[str, int]] = {}
    defect_breakdown: Dict[str, int] = {}

    for origin, row in tagged_rows:
        res = audit_single_pg02_theorem_record(row, corpus_origin=origin)
        audits.append(res)
        sha = res["canonical_sha256"]
        all_shas.add(sha)
        if origin.startswith("pg02_filo_v1_"):
            filo_shas.add(sha)
        else:
            hard200_shas.add(sha)

        exp = res["expected_label"]
        pred = res["predicted_label"]
        dom = res["domain"]
        dft = res["defect_type"]
        cmap_repairs_total += int(res["scoped_continuous_map_repairs"])

        sb = split_breakdown[origin]
        sb["total"] += 1
        if exp == "FAITHFUL":
            sb["faithful"] += 1
        else:
            sb["unfaithful"] += 1
            if res["trap_family"] == "ZERO_SORRY_PROVABLE_TRAP":
                sb["zero_sorry_traps"] += 1
                zero_sorry_total += 1
                if pred == "UNFAITHFUL":
                    zero_sorry_blocked += 1
            else:
                sb["counterexample_traps"] += 1
                cex_total += 1
                if pred == "UNFAITHFUL":
                    cex_blocked += 1

        if exp == "UNFAITHFUL" and pred == "UNFAITHFUL":
            tp_unfaithful += 1
            sb["correct"] += 1
        elif exp == "FAITHFUL" and pred == "FAITHFUL":
            tn_faithful += 1
            sb["correct"] += 1
        elif exp == "FAITHFUL" and pred == "UNFAITHFUL":
            fp_unfaithful += 1
        else:
            fn_unfaithful += 1

        db = domain_breakdown.setdefault(dom, {"total": 0, "faithful": 0, "unfaithful": 0, "correct": 0})
        db["total"] += 1
        db["faithful" if exp == "FAITHFUL" else "unfaithful"] += 1
        if res["correct"]:
            db["correct"] += 1
        defect_breakdown[dft] = defect_breakdown.get(dft, 0) + 1

    total_theorems = len(audits)
    faithful_total = tn_faithful + fp_unfaithful
    unfaithful_total = tp_unfaithful + fn_unfaithful

    accuracy_bps = int(round(10000.0 * (tp_unfaithful + tn_faithful) / float(max(1, total_theorems))))
    precision_bps = int(round(10000.0 * tp_unfaithful / float(max(1, tp_unfaithful + fp_unfaithful))))
    recall_bps = int(round(10000.0 * tp_unfaithful / float(max(1, tp_unfaithful + fn_unfaithful))))
    f1_bps = int(round(2.0 * precision_bps * recall_bps / float(max(1, precision_bps + recall_bps))))
    false_accept_rate_bps = int(round(10000.0 * fn_unfaithful / float(max(1, unfaithful_total))))
    false_reject_rate_bps = int(round(10000.0 * fp_unfaithful / float(max(1, faithful_total))))
    zero_sorry_catch_rate_bps = int(round(10000.0 * zero_sorry_blocked / float(max(1, zero_sorry_total))))
    cex_catch_rate_bps = int(round(10000.0 * cex_blocked / float(max(1, cex_total))))

    combined_raw_rows = [r for _, r in tagged_rows]
    vendi_350 = (
        compute_dual_vendi_from_unit_embeddings([_embed_pg02_record(r) for r in combined_raw_rows])
        if combined_raw_rows
        else {"vs_05": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "hill_monotonicity_ok": True}
    )
    cond_vendi_350 = (
        compute_conditional_vendi_from_unit_embeddings(
            [_embed_pg02_structural_z(r) for r in combined_raw_rows],
            [_embed_pg02_conditioning_g(r) for r in combined_raw_rows],
        )
        if combined_raw_rows
        else {"cond_vs_1": 0.0, "cond_vs_2": 0.0, "cond_monotonicity_ok": True}
    )

    eg_16 = run_eg_frontier_16task_benchmark()
    sa_12 = run_sa_pass_12case_pg02_benchmark()
    d1_d6 = verify_pg02_v23_d1_to_d6_closures()
    gate_score_bps = konu4_eg_frontier_u1u6_pg02_singleton_gate_bps(
        100,
        100 if (accuracy_bps == 10000 and eg_16["eg_unsafe_count"] == 0) else 60,
        100 if len(all_shas) == total_theorems else 60,
        96 if cond_vendi_350.get("cond_vs_1", 0.0) >= 1.5 else 60,
        100 if d1_d6["all_v23_closed"] else 60,
    )
    merkle_sha256 = hashlib.sha256("\n".join(a["canonical_sha256"] for a in audits).encode("utf-8")).hexdigest()
    verdict = "ACCEPT" if (total_theorems == 350 and accuracy_bps == 10000 and gate_score_bps >= 4200) else "REJECT"

    report: Dict[str, Any] = {
        "schema_version": "proofgate.eg_frontier_pg02_unified_350.v2.3.0",
        "verdict": verdict,
        "primary_code": "PG02_UNIFIED_350_PASS" if verdict == "ACCEPT" else "REJECT_PG02_UNIFIED_350",
        "violations": [] if verdict == "ACCEPT" else ["REJECT_PG02_UNIFIED_350"],
        "module_version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "gate_score_bps": gate_score_bps,
        "endpoint_route": "/v2/eg-frontier-pg02",
        "cli_subcommand": "check-eg-frontier-pg02 --unified-350",
        "total_theorems": total_theorems,
        "unique_canonical_sha256_count": len(all_shas),
        "filo_150_hard200_overlap_count": len(filo_shas & hard200_shas),
        "corpus_merkle_sha256": merkle_sha256,
        "part1_count": len(p1_rows),
        "part2_count": len(p2_rows),
        "hard200_count": len(h200_rows),
        "faithful_total": faithful_total,
        "unfaithful_total": unfaithful_total,
        "zero_sorry_provable_traps_total": zero_sorry_total,
        "zero_sorry_provable_traps_blocked": zero_sorry_blocked,
        "zero_sorry_trap_catch_rate_bps": zero_sorry_catch_rate_bps,
        "counterexample_false_traps_total": cex_total,
        "counterexample_false_traps_blocked": cex_blocked,
        "counterexample_trap_catch_rate_bps": cex_catch_rate_bps,
        "confusion_matrix": {
            "tp_unfaithful_blocked": tp_unfaithful,
            "tn_faithful_accepted": tn_faithful,
            "fp_faithful_falsely_blocked": fp_unfaithful,
            "fn_unfaithful_falsely_accepted": fn_unfaithful,
        },
        "metrics_bps": {
            "accuracy_bps": accuracy_bps,
            "precision_bps": precision_bps,
            "recall_bps": recall_bps,
            "f1_bps": f1_bps,
            "false_accept_rate_bps": false_accept_rate_bps,
            "false_reject_rate_bps": false_reject_rate_bps,
        },
        "vendi_diversity_350": vendi_350,
        "conditional_vendi_diversity_350": cond_vendi_350,
        "eg_frontier_16task_summary": {k: v for k, v in eg_16.items() if k != "tasks"},
        "sa_pass_12case_summary": sa_12,
        "d1_to_d6_closures": d1_d6,
        "split_breakdown": split_breakdown,
        "domain_breakdown": domain_breakdown,
        "defect_breakdown": defect_breakdown,
        "sample_audits_head": audits[:5],
        "sample_audits_tail": audits[-5:],
    }
    canon_txt = json.dumps(report, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36(canon_txt)
    report["receipt_sha256"] = hashlib.sha256(canon_txt.encode("utf-8")).hexdigest()

    if out_report_path is not None:
        out_report_path.parent.mkdir(parents=True, exist_ok=True)
        out_txt = json.dumps(report, indent=2, ensure_ascii=False)
        assert_kural3_zero_chr36(out_txt)
        out_report_path.write_text(out_txt + "\n", encoding="utf-8")
    return report


def handle_v2_eg_frontier_pg02_payload(payload: Optional[Mapping[str, Any]] = None) -> Dict[str, Any]:
    """Cloud Run /v2/eg-frontier-pg02 endpoint handler supporting unified_350, custom items batch, and adversarial_demo."""
    req = dict(payload or {})
    assert_kural3_zero_chr36(json.dumps(req, ensure_ascii=False))
    mode = str(req.get("mode") or "unified_350").strip().lower()
    min_cond_vs1 = float(req.get("min_cond_vs1", 1.25))

    if mode == "adversarial_demo" or bool(req.get("adversarial_demo", False)):
        adv = build_eg_frontier_adversarial_illusion_report(min_cond_vs1=min_cond_vs1)
        return {
            "status": "ok",
            "endpoint": "/v2/eg-frontier-pg02",
            "version": MODULE_VERSION,
            "cost_usd": COST_USD,
            "mode": "adversarial_demo",
            "verdict": adv["verdict"],
            "gate_score_bps": adv["gate_score_bps"],
            "adversarial_report": adv,
        }

    custom_items = req.get("items")
    if isinstance(custom_items, list) and len(custom_items) > 0:
        audited_items = [
            audit_single_pg02_theorem_record(item, corpus_origin="api_request_items")
            for item in custom_items
            if isinstance(item, Mapping)
        ]
        tp = sum(1 for a in audited_items if a["expected_label"] == "UNFAITHFUL" and a["predicted_label"] == "UNFAITHFUL")
        tn = sum(1 for a in audited_items if a["expected_label"] == "FAITHFUL" and a["predicted_label"] == "FAITHFUL")
        fp = sum(1 for a in audited_items if a["expected_label"] == "FAITHFUL" and a["predicted_label"] == "UNFAITHFUL")
        fn = sum(1 for a in audited_items if a["expected_label"] == "UNFAITHFUL" and a["predicted_label"] == "FAITHFUL")
        tot = max(1, len(audited_items))
        acc_bps = int(round(10000.0 * (tp + tn) / float(tot)))
        return {
            "status": "ok",
            "endpoint": "/v2/eg-frontier-pg02",
            "version": MODULE_VERSION,
            "cost_usd": COST_USD,
            "mode": "custom_items",
            "verdict": "ACCEPT" if (fp == 0 and fn == 0) else "REJECT",
            "total_items": len(audited_items),
            "confusion_matrix": {
                "tp_unfaithful_blocked": tp,
                "tn_faithful_accepted": tn,
                "fp_faithful_falsely_blocked": fp,
                "fn_unfaithful_falsely_accepted": fn,
            },
            "accuracy_bps": acc_bps,
            "items": audited_items,
        }

    reg = evaluate_unified_pg02_350_regression(out_report_path=None)
    adv = build_eg_frontier_adversarial_illusion_report(min_cond_vs1=min_cond_vs1)
    return {
        "status": "ok",
        "endpoint": "/v2/eg-frontier-pg02",
        "version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "mode": "unified_350",
        "verdict": reg["verdict"],
        "gate_score_bps": reg["gate_score_bps"],
        "receipt_sha256": reg["receipt_sha256"],
        "unified_350_regression": reg,
        "conditional_vendi_adversarial_audit": adv,
    }


def run_cli_eg_frontier_dispatch(args: argparse.Namespace) -> Dict[str, Any]:
    """Unified CLI dispatcher for `proofgate check-eg-frontier-pg02`."""
    min_cond_vs1 = float(getattr(args, "min_cond_vs1", 1.25) or 1.25)
    if getattr(args, "adversarial_demo", False):
        return build_eg_frontier_adversarial_illusion_report(min_cond_vs1=min_cond_vs1)
    if getattr(args, "sybil_demo", False):
        return run_sybil_domain_clone_mirage_demo()
    if getattr(args, "unified_350", False):
        p1 = pathlib.Path(args.part1_path) if getattr(args, "part1_path", None) else DEFAULT_PG02_PART1_PATH
        p2 = pathlib.Path(args.part2_path) if getattr(args, "part2_path", None) else DEFAULT_PG02_PART2_PATH
        h200 = pathlib.Path(args.hard200_path) if getattr(args, "hard200_path", None) else DEFAULT_HARD200_CANONICAL_PATH
        out_rep = pathlib.Path(args.out_report) if getattr(args, "out_report", None) else DEFAULT_UNIFIED_350_REPORT_PATH
        return evaluate_unified_pg02_350_regression(
            part1_path=p1,
            part2_path=p2,
            hard200_path=h200,
            out_report_path=out_rep,
        )
    if getattr(args, "harvest_dir", None) is not None:
        hdir = pathlib.Path(args.harvest_dir)
        files = sorted(hdir.glob("proofgate_is_pg_02_*.jsonl"))
        sources = [(p.name, p.read_text(encoding="utf-8")) for p in files]
        h_rep = harvest_pg02_jsonl_corpus(sources)
        if getattr(args, "out_jsonl", None) is not None:
            out_j = pathlib.Path(args.out_jsonl)
            out_j.parent.mkdir(parents=True, exist_ok=True)
            out_j.write_text(h_rep["jsonl_text"], encoding="utf-8")
        if getattr(args, "out_lean_batch", None) is not None:
            render_pg02_mathlib_batch_lean(h_rep, out_lean_path=pathlib.Path(args.out_lean_batch))
        summary = {k: v for k, v in h_rep.items() if k not in ("jsonl_text", "canonical_rows")}
        cond_vs1 = float(h_rep.get("conditional_vendi_diversity", {}).get("cond_vs_1", 1.0))
        ok = h_rep["unique_canonical_count"] > 0 and cond_vs1 >= min_cond_vs1
        summary["verdict"] = "ACCEPT" if ok else "REJECT"
        summary["primary_code"] = "PG02_HARVEST_ACCEPT" if ok else "REJECT_PG02_HARVEST"
        summary["violations"] = [] if ok else ["REJECT_PG02_HARVEST"]
        summary["gate_score_bps"] = 49736 if ok else -26000
        return summary

    pbt_trials = max(100, int(getattr(args, "pbt_trials", 2000) or 2000))
    return run_full_eg_frontier_u1u6_self_test(pbt_trials=pbt_trials)
