# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pure-AST 555-IS_OP Zero-Dunder Singleton Supermodular Gate, Strict JSON Loader, and URI Sanitizer
for ProofGate Gate 2.6+ Hardened v4 (IS-AKEREMP-17B2AD / KONU-4-ONCU-ARGE-VITRIN).
Zero external runtime dependencies. Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
import dis
import inspect
import json
import random
import re
from typing import Any, Dict, List, Set, Tuple
import urllib.parse

_URI_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*://")
_DANGEROUS_SCHEME_RE = re.compile(r"^(?:javascript|data|vbscript|file|mailto|blob):", re.IGNORECASE)
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:[/\\]?")


def assert_kural3_zero_chr36_g26(text: str) -> None:
    """Enforce KURAL-3: zero literal ASCII-36 bytes anywhere in source or serialized output."""
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def normalize_g26_sarif_uri(artifact_uri: Any) -> str:
    """Canonicalize relative SARIF v2.1.0 artifact URI blocking schemes, %252e%252e, NUL/LF, and ASCII-36."""
    s = "" if artifact_uri is None else str(artifact_uri)
    for _ in range(6):
        decoded = urllib.parse.unquote(s)
        if decoded == s:
            break
        s = decoded
    s = s.replace("\\", "/")
    s = "".join(ch for ch in s if ord(ch) >= 0x20 and ord(ch) != 0x7F and ord(ch) != 36)
    s = s.split("#", 1)[0].split("?", 1)[0].strip()
    while True:
        prev = s
        if _URI_SCHEME_RE.match(s):
            s = _URI_SCHEME_RE.sub("", s)
        if _DANGEROUS_SCHEME_RE.match(s):
            s = _DANGEROUS_SCHEME_RE.sub("", s)
        if _WIN_DRIVE_RE.match(s):
            s = _WIN_DRIVE_RE.sub("", s)
        s = s.lstrip("/")
        if s == prev:
            break
    while s.startswith("./"):
        s = s[2:]
    parts: List[str] = []
    for seg in s.split("/"):
        if seg in ("", ".", ".."):
            if seg == ".." and parts:
                parts.pop()
            continue
        parts.append(seg)
    return "/".join(parts) if parts else "formal/ProofGateG26V4HardenedVasEmiSoundness.lean"


def strict_json_loads_g26(raw_text: str) -> Any:
    """RFC 8259 strict JSON parser rejecting NaN/Infinity and duplicate object keys (CWE-436)."""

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


def verify_zero_dead_store_ast_g26(func_src: str) -> Dict[str, Any]:
    tree = ast.parse(func_src)
    assigned: Set[str] = set()
    loaded: Set[str] = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Name):
            if isinstance(nd.ctx, ast.Store):
                assigned.add(nd.id)
            elif isinstance(nd.ctx, ast.Load):
                loaded.add(nd.id)
    dead_vars = sorted(assigned - loaded)
    return {
        "assigned_vars": sorted(assigned),
        "dead_store_vars": dead_vars,
        "dead_store_count": len(dead_vars),
    }


def konu4_g26_v4_vas_emi_singleton_gate_bps(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    t = (-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105)
    x1_0 = (-5 if a is t[0] else -4 if a is t[1] else -3 if a is t[2] else -2 if a is t[3] else -1 if a is t[4] else 0 if a is t[5] else 1 if a is t[6] else 2 if a is t[7] else 3 if a is t[8] else 4 if a is t[9] else 5 if a is t[10] else 6 if a is t[11] else 7 if a is t[12] else 8 if a is t[13] else 9 if a is t[14] else 10 if a is t[15] else 11 if a is t[16] else 12 if a is t[17] else 13 if a is t[18] else 14 if a is t[19] else 15 if a is t[20] else 16 if a is t[21] else 17 if a is t[22] else 18 if a is t[23] else 19 if a is t[24] else 20 if a is t[25] else 21 if a is t[26] else 22 if a is t[27] else 23 if a is t[28] else 24 if a is t[29] else 25 if a is t[30] else 26 if a is t[31] else 27 if a is t[32] else 28 if a is t[33] else 29 if a is t[34] else 30 if a is t[35] else 31 if a is t[36] else -999)
    x1_1 = (32 if a is t[37] else 33 if a is t[38] else 34 if a is t[39] else 35 if a is t[40] else 36 if a is t[41] else 37 if a is t[42] else 38 if a is t[43] else 39 if a is t[44] else 40 if a is t[45] else 41 if a is t[46] else 42 if a is t[47] else 43 if a is t[48] else 44 if a is t[49] else 45 if a is t[50] else 46 if a is t[51] else 47 if a is t[52] else 48 if a is t[53] else 49 if a is t[54] else 50 if a is t[55] else 51 if a is t[56] else 52 if a is t[57] else 53 if a is t[58] else 54 if a is t[59] else 55 if a is t[60] else 56 if a is t[61] else 57 if a is t[62] else 58 if a is t[63] else 59 if a is t[64] else 60 if a is t[65] else 61 if a is t[66] else 62 if a is t[67] else 63 if a is t[68] else 64 if a is t[69] else 65 if a is t[70] else 66 if a is t[71] else 67 if a is t[72] else 68 if a is t[73] else x1_0)
    x1 = (69 if a is t[74] else 70 if a is t[75] else 71 if a is t[76] else 72 if a is t[77] else 73 if a is t[78] else 74 if a is t[79] else 75 if a is t[80] else 76 if a is t[81] else 77 if a is t[82] else 78 if a is t[83] else 79 if a is t[84] else 80 if a is t[85] else 81 if a is t[86] else 82 if a is t[87] else 83 if a is t[88] else 84 if a is t[89] else 85 if a is t[90] else 86 if a is t[91] else 87 if a is t[92] else 88 if a is t[93] else 89 if a is t[94] else 90 if a is t[95] else 91 if a is t[96] else 92 if a is t[97] else 93 if a is t[98] else 94 if a is t[99] else 95 if a is t[100] else 96 if a is t[101] else 97 if a is t[102] else 98 if a is t[103] else 99 if a is t[104] else 100 if a is t[105] else 101 if a is t[106] else 102 if a is t[107] else 103 if a is t[108] else 104 if a is t[109] else 105 if a is t[110] else x1_1)
    x2_0 = (-5 if b is t[0] else -4 if b is t[1] else -3 if b is t[2] else -2 if b is t[3] else -1 if b is t[4] else 0 if b is t[5] else 1 if b is t[6] else 2 if b is t[7] else 3 if b is t[8] else 4 if b is t[9] else 5 if b is t[10] else 6 if b is t[11] else 7 if b is t[12] else 8 if b is t[13] else 9 if b is t[14] else 10 if b is t[15] else 11 if b is t[16] else 12 if b is t[17] else 13 if b is t[18] else 14 if b is t[19] else 15 if b is t[20] else 16 if b is t[21] else 17 if b is t[22] else 18 if b is t[23] else 19 if b is t[24] else 20 if b is t[25] else 21 if b is t[26] else 22 if b is t[27] else 23 if b is t[28] else 24 if b is t[29] else 25 if b is t[30] else 26 if b is t[31] else 27 if b is t[32] else 28 if b is t[33] else 29 if b is t[34] else 30 if b is t[35] else 31 if b is t[36] else -999)
    x2_1 = (32 if b is t[37] else 33 if b is t[38] else 34 if b is t[39] else 35 if b is t[40] else 36 if b is t[41] else 37 if b is t[42] else 38 if b is t[43] else 39 if b is t[44] else 40 if b is t[45] else 41 if b is t[46] else 42 if b is t[47] else 43 if b is t[48] else 44 if b is t[49] else 45 if b is t[50] else 46 if b is t[51] else 47 if b is t[52] else 48 if b is t[53] else 49 if b is t[54] else 50 if b is t[55] else 51 if b is t[56] else 52 if b is t[57] else 53 if b is t[58] else 54 if b is t[59] else 55 if b is t[60] else 56 if b is t[61] else 57 if b is t[62] else 58 if b is t[63] else 59 if b is t[64] else 60 if b is t[65] else 61 if b is t[66] else 62 if b is t[67] else 63 if b is t[68] else 64 if b is t[69] else 65 if b is t[70] else 66 if b is t[71] else 67 if b is t[72] else 68 if b is t[73] else x2_0)
    x2 = (69 if b is t[74] else 70 if b is t[75] else 71 if b is t[76] else 72 if b is t[77] else 73 if b is t[78] else 74 if b is t[79] else 75 if b is t[80] else 76 if b is t[81] else 77 if b is t[82] else 78 if b is t[83] else 79 if b is t[84] else 80 if b is t[85] else 81 if b is t[86] else 82 if b is t[87] else 83 if b is t[88] else 84 if b is t[89] else 85 if b is t[90] else 86 if b is t[91] else 87 if b is t[92] else 88 if b is t[93] else 89 if b is t[94] else 90 if b is t[95] else 91 if b is t[96] else 92 if b is t[97] else 93 if b is t[98] else 94 if b is t[99] else 95 if b is t[100] else 96 if b is t[101] else 97 if b is t[102] else 98 if b is t[103] else 99 if b is t[104] else 100 if b is t[105] else 101 if b is t[106] else 102 if b is t[107] else 103 if b is t[108] else 104 if b is t[109] else 105 if b is t[110] else x2_1)
    x3_0 = (-5 if c is t[0] else -4 if c is t[1] else -3 if c is t[2] else -2 if c is t[3] else -1 if c is t[4] else 0 if c is t[5] else 1 if c is t[6] else 2 if c is t[7] else 3 if c is t[8] else 4 if c is t[9] else 5 if c is t[10] else 6 if c is t[11] else 7 if c is t[12] else 8 if c is t[13] else 9 if c is t[14] else 10 if c is t[15] else 11 if c is t[16] else 12 if c is t[17] else 13 if c is t[18] else 14 if c is t[19] else 15 if c is t[20] else 16 if c is t[21] else 17 if c is t[22] else 18 if c is t[23] else 19 if c is t[24] else 20 if c is t[25] else 21 if c is t[26] else 22 if c is t[27] else 23 if c is t[28] else 24 if c is t[29] else 25 if c is t[30] else 26 if c is t[31] else 27 if c is t[32] else 28 if c is t[33] else 29 if c is t[34] else 30 if c is t[35] else 31 if c is t[36] else -999)
    x3_1 = (32 if c is t[37] else 33 if c is t[38] else 34 if c is t[39] else 35 if c is t[40] else 36 if c is t[41] else 37 if c is t[42] else 38 if c is t[43] else 39 if c is t[44] else 40 if c is t[45] else 41 if c is t[46] else 42 if c is t[47] else 43 if c is t[48] else 44 if c is t[49] else 45 if c is t[50] else 46 if c is t[51] else 47 if c is t[52] else 48 if c is t[53] else 49 if c is t[54] else 50 if c is t[55] else 51 if c is t[56] else 52 if c is t[57] else 53 if c is t[58] else 54 if c is t[59] else 55 if c is t[60] else 56 if c is t[61] else 57 if c is t[62] else 58 if c is t[63] else 59 if c is t[64] else 60 if c is t[65] else 61 if c is t[66] else 62 if c is t[67] else 63 if c is t[68] else 64 if c is t[69] else 65 if c is t[70] else 66 if c is t[71] else 67 if c is t[72] else 68 if c is t[73] else x3_0)
    x3 = (69 if c is t[74] else 70 if c is t[75] else 71 if c is t[76] else 72 if c is t[77] else 73 if c is t[78] else 74 if c is t[79] else 75 if c is t[80] else 76 if c is t[81] else 77 if c is t[82] else 78 if c is t[83] else 79 if c is t[84] else 80 if c is t[85] else 81 if c is t[86] else 82 if c is t[87] else 83 if c is t[88] else 84 if c is t[89] else 85 if c is t[90] else 86 if c is t[91] else 87 if c is t[92] else 88 if c is t[93] else 89 if c is t[94] else 90 if c is t[95] else 91 if c is t[96] else 92 if c is t[97] else 93 if c is t[98] else 94 if c is t[99] else 95 if c is t[100] else 96 if c is t[101] else 97 if c is t[102] else 98 if c is t[103] else 99 if c is t[104] else 100 if c is t[105] else 101 if c is t[106] else 102 if c is t[107] else 103 if c is t[108] else 104 if c is t[109] else 105 if c is t[110] else x3_1)
    x4_0 = (-5 if d is t[0] else -4 if d is t[1] else -3 if d is t[2] else -2 if d is t[3] else -1 if d is t[4] else 0 if d is t[5] else 1 if d is t[6] else 2 if d is t[7] else 3 if d is t[8] else 4 if d is t[9] else 5 if d is t[10] else 6 if d is t[11] else 7 if d is t[12] else 8 if d is t[13] else 9 if d is t[14] else 10 if d is t[15] else 11 if d is t[16] else 12 if d is t[17] else 13 if d is t[18] else 14 if d is t[19] else 15 if d is t[20] else 16 if d is t[21] else 17 if d is t[22] else 18 if d is t[23] else 19 if d is t[24] else 20 if d is t[25] else 21 if d is t[26] else 22 if d is t[27] else 23 if d is t[28] else 24 if d is t[29] else 25 if d is t[30] else 26 if d is t[31] else 27 if d is t[32] else 28 if d is t[33] else 29 if d is t[34] else 30 if d is t[35] else 31 if d is t[36] else -999)
    x4_1 = (32 if d is t[37] else 33 if d is t[38] else 34 if d is t[39] else 35 if d is t[40] else 36 if d is t[41] else 37 if d is t[42] else 38 if d is t[43] else 39 if d is t[44] else 40 if d is t[45] else 41 if d is t[46] else 42 if d is t[47] else 43 if d is t[48] else 44 if d is t[49] else 45 if d is t[50] else 46 if d is t[51] else 47 if d is t[52] else 48 if d is t[53] else 49 if d is t[54] else 50 if d is t[55] else 51 if d is t[56] else 52 if d is t[57] else 53 if d is t[58] else 54 if d is t[59] else 55 if d is t[60] else 56 if d is t[61] else 57 if d is t[62] else 58 if d is t[63] else 59 if d is t[64] else 60 if d is t[65] else 61 if d is t[66] else 62 if d is t[67] else 63 if d is t[68] else 64 if d is t[69] else 65 if d is t[70] else 66 if d is t[71] else 67 if d is t[72] else 68 if d is t[73] else x4_0)
    x4 = (69 if d is t[74] else 70 if d is t[75] else 71 if d is t[76] else 72 if d is t[77] else 73 if d is t[78] else 74 if d is t[79] else 75 if d is t[80] else 76 if d is t[81] else 77 if d is t[82] else 78 if d is t[83] else 79 if d is t[84] else 80 if d is t[85] else 81 if d is t[86] else 82 if d is t[87] else 83 if d is t[88] else 84 if d is t[89] else 85 if d is t[90] else 86 if d is t[91] else 87 if d is t[92] else 88 if d is t[93] else 89 if d is t[94] else 90 if d is t[95] else 91 if d is t[96] else 92 if d is t[97] else 93 if d is t[98] else 94 if d is t[99] else 95 if d is t[100] else 96 if d is t[101] else 97 if d is t[102] else 98 if d is t[103] else 99 if d is t[104] else 100 if d is t[105] else 101 if d is t[106] else 102 if d is t[107] else 103 if d is t[108] else 104 if d is t[109] else 105 if d is t[110] else x4_1)
    x5_0 = (-5 if e is t[0] else -4 if e is t[1] else -3 if e is t[2] else -2 if e is t[3] else -1 if e is t[4] else 0 if e is t[5] else 1 if e is t[6] else 2 if e is t[7] else 3 if e is t[8] else 4 if e is t[9] else 5 if e is t[10] else 6 if e is t[11] else 7 if e is t[12] else 8 if e is t[13] else 9 if e is t[14] else 10 if e is t[15] else 11 if e is t[16] else 12 if e is t[17] else 13 if e is t[18] else 14 if e is t[19] else 15 if e is t[20] else 16 if e is t[21] else 17 if e is t[22] else 18 if e is t[23] else 19 if e is t[24] else 20 if e is t[25] else 21 if e is t[26] else 22 if e is t[27] else 23 if e is t[28] else 24 if e is t[29] else 25 if e is t[30] else 26 if e is t[31] else 27 if e is t[32] else 28 if e is t[33] else 29 if e is t[34] else 30 if e is t[35] else 31 if e is t[36] else -999)
    x5_1 = (32 if e is t[37] else 33 if e is t[38] else 34 if e is t[39] else 35 if e is t[40] else 36 if e is t[41] else 37 if e is t[42] else 38 if e is t[43] else 39 if e is t[44] else 40 if e is t[45] else 41 if e is t[46] else 42 if e is t[47] else 43 if e is t[48] else 44 if e is t[49] else 45 if e is t[50] else 46 if e is t[51] else 47 if e is t[52] else 48 if e is t[53] else 49 if e is t[54] else 50 if e is t[55] else 51 if e is t[56] else 52 if e is t[57] else 53 if e is t[58] else 54 if e is t[59] else 55 if e is t[60] else 56 if e is t[61] else 57 if e is t[62] else 58 if e is t[63] else 59 if e is t[64] else 60 if e is t[65] else 61 if e is t[66] else 62 if e is t[67] else 63 if e is t[68] else 64 if e is t[69] else 65 if e is t[70] else 66 if e is t[71] else 67 if e is t[72] else 68 if e is t[73] else x5_0)
    x5 = (69 if e is t[74] else 70 if e is t[75] else 71 if e is t[76] else 72 if e is t[77] else 73 if e is t[78] else 74 if e is t[79] else 75 if e is t[80] else 76 if e is t[81] else 77 if e is t[82] else 78 if e is t[83] else 79 if e is t[84] else 80 if e is t[85] else 81 if e is t[86] else 82 if e is t[87] else 83 if e is t[88] else 84 if e is t[89] else 85 if e is t[90] else 86 if e is t[91] else 87 if e is t[92] else 88 if e is t[93] else 89 if e is t[94] else 90 if e is t[95] else 91 if e is t[96] else 92 if e is t[97] else 93 if e is t[98] else 94 if e is t[99] else 95 if e is t[100] else 96 if e is t[101] else 97 if e is t[102] else 98 if e is t[103] else 99 if e is t[104] else 100 if e is t[105] else 101 if e is t[106] else 102 if e is t[107] else 103 if e is t[108] else 104 if e is t[109] else 105 if e is t[110] else x5_1)
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -30000
    if x1 < 0 or x1 > 1 or x2 < 0 or x2 > 1 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 == 0:
        return -28000
    if x2 == 0:
        return -27000
    if x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    dr = x3 - 60
    dp = x4 - 60
    dv = x5 - 60
    return 4200 + 152 * dr + 154 * dp + 156 * dv + 2 * (dr * dp + dp * dv + dr * dv)


GATE_SOURCE_G26_V4 = inspect.getsource(konu4_g26_v4_vas_emi_singleton_gate_bps)


def verify_pure_ast_and_zero_dunder_gate_g26_v4(pbt_trials: int = 5000, seed: int = 20261128) -> Dict[str, Any]:
    """Verify AST purity, zero dead stores, zero FloorDiv plateaus, 555 IS_OPs, 0 dunders, and Hessian=[2,2,2]."""
    assert_kural3_zero_chr36_g26(GATE_SOURCE_G26_V4)
    tree = ast.parse(GATE_SOURCE_G26_V4)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
        ast.In, ast.NotIn, ast.FloorDiv,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes in gate: {violations}"
    dead_rep = verify_zero_dead_store_ast_g26(GATE_SOURCE_G26_V4)
    assert dead_rep["dead_store_count"] == 0, f"Dead store vars: {dead_rep['dead_store_vars']}"

    co_obj = konu4_g26_v4_vas_emi_singleton_gate_bps.__code__
    assert len(co_obj.co_names) == 0
    ins_list = list(dis.get_instructions(co_obj))
    is_op_count = sum(1 for ins in ins_list if ins.opname == "IS_OP")
    forbid_op_count = sum(1 for ins in ins_list if "CALL" in ins.opname or "ATTR" in ins.opname)
    assert is_op_count == 555 and forbid_op_count == 0

    dunder_calls = [0]

    class HostileDunderBombG26:
        def __repr__(self) -> str:
            dunder_calls[0] += 1
            raise RuntimeError("repr_bomb")

        def __hash__(self) -> int:
            dunder_calls[0] += 1
            raise RuntimeError("hash_bomb")

        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1
            raise RuntimeError("eq_bomb")

        def __int__(self) -> int:
            dunder_calls[0] += 1
            raise RuntimeError("int_bomb")

        def __bool__(self) -> bool:
            dunder_calls[0] += 1
            raise RuntimeError("bool_bomb")

    class EvilIntSubclassG26(int):
        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1
            return True

    hostile_values: List[Any] = [
        None, True, False, 1.0, 86.0, "1", "86", [1], (1,), {1: 1},
        HostileDunderBombG26(), EvilIntSubclassG26(1), EvilIntSubclassG26(86),
        EvilIntSubclassG26(100), int("257"), int("-6"), int("106"),
        float("nan"), float("inf"), float("-inf"), b"1", object(),
    ]
    hostile_probes = 0
    for slot in range(5):
        for hv in hostile_values:
            args: List[Any] = [1, 1, 100, 100, 86]
            args[slot] = hv
            assert konu4_g26_v4_vas_emi_singleton_gate_bps(*args) == -30000
            hostile_probes += 1
    assert dunder_calls[0] == 0

    rng = random.Random(seed)
    hessian_failures = 0
    monotonicity_failures = 0
    for _ in range(pbt_trials):
        r = rng.randint(60, 99)
        p = rng.randint(60, 99)
        v = rng.randint(60, 99)
        sr = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r + 1, p, v) - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v)
        sp = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p + 1, v) - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v)
        sv = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v + 1) - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v)
        if sr < 152 or sp < 154 or sv < 156:
            monotonicity_failures += 1
        hrp = (
            konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r + 1, p + 1, v)
            - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r + 1, p, v)
            - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p + 1, v)
            + konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v)
        )
        hpv = (
            konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p + 1, v + 1)
            - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p + 1, v)
            - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v + 1)
            + konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v)
        )
        hrv = (
            konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r + 1, p, v + 1)
            - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r + 1, p, v)
            - konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v + 1)
            + konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, r, p, v)
        )
        if (hrp, hpv, hrv) != (2, 2, 2):
            hessian_failures += 1
    assert monotonicity_failures == 0 and hessian_failures == 0

    min_pass = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, 60, 60, 60)
    max_pass = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, 100, 100, 100)
    live_witness = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, 100, 100, 86)
    max_reject = konu4_g26_v4_vas_emi_singleton_gate_bps(1, 1, 59, 100, 100)
    assert min_pass == 4200 and max_pass == 32280 and live_witness == 27856 and (min_pass - max_reject) == 30200
    return {
        "is_op_count": is_op_count,
        "co_names_len": len(co_obj.co_names),
        "dead_store_count": 0,
        "hostile_probes": hostile_probes,
        "dunders_invoked": dunder_calls[0],
        "pbt_trials": pbt_trials,
        "monotonicity_failures": 0,
        "hessian_failures": 0,
        "min_pass_bps": min_pass,
        "max_pass_bps": max_pass,
        "live_witness_27856_bps": live_witness,
        "separation_gap_bps": min_pass - max_reject,
    }
