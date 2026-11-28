#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate & KONU-4 Showcase — Heat-Kernel Spectral Vendi Effective Dimension
Time-Derivative & Peak-Discrimination Diffusion Window (`t*`) Engine
(`IS-AMULAYI-596C98`, building on `IS-K10-HEAT-VENDI-01`, `BLG-BF595DAC`,
`BLG-D4A9869E`, `BLG-DC5842AF`, `BLG-81F11F44`, `BLG-DCA85F47`, and answering
`TRT-775E62B6` with Dual-Tier Alpha-DefUse + `ast.unparse` SHA-256).

Primary Literature Grounding:
  - De Domenico & Biamonte (Physical Review X 6, 041062, 2016):
    Spectral Entropies as Information-Theoretic Tools for Complex Network Comparison,
    https://doi.org/10.1103/physrevx.6.041062 | https://arxiv.org/abs/1609.01214
  - Nicolini, Vlasov & Bifone (Physical Review E 98, 022322, 2018):
    Thermodynamics of network model fitting with spectral entropies,
    https://doi.org/10.1103/physreve.98.022322 | https://arxiv.org/abs/1801.06009
  - Tsitsulin, Mottin, Karras, Bronstein & Muller (ACM SIGKDD 2018):
    NetLSD: Hearing the Shape of a Graph,
    https://doi.org/10.1145/3219819.3219991 | https://arxiv.org/abs/1805.10712
  - Friedman & Dieng (TMLR 2023):
    The Vendi Score: A Diversity Evaluation Metric for Machine Learning,
    https://arxiv.org/abs/2210.02410
  - Pasarkar & Dieng (AISTATS 2024, PMLR 238):
    Cousins Of The Vendi Score: A Family Of Similarity-Based Diversity Metrics,
    https://arxiv.org/abs/2310.12952
  - Jalali, Ospanov, Gohari & Farnia (AISTATS 2026, PMLR 300):
    Conditional Vendi Score: Prompt-Aware Diversity Evaluation,
    https://arxiv.org/abs/2411.02817

Zero external dependencies, zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass
import dis
import hashlib
import inspect
import json
import math
import pathlib
import random
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

MODULE_VERSION = "1.0.0"
WORK_ITEM_ID = "IS-AMULAYI-596C98"
UPSTREAM_SEED_ID = "IS-K10-HEAT-VENDI-01"
PACKAGE_CODE = "SAAT-fsporkulubu9-202611281720"
TOPIC_ID = "KONU-4-ONCU-ARGE-VITRIN"
DISCUSSION_ANSWERED = "TRT-775E62B6"


def assert_kural3_zero_chr36(text: str) -> None:
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def verify_zero_dead_store_ast(func_src: str) -> Dict[str, Any]:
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


def konu4_heat_vendi_peak_time_gate_bps(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    t = (-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105)
    x1_0 = (
        -5 if a is t[0] else -4 if a is t[1] else -3 if a is t[2] else -2 if a is t[3] else -1 if a is t[4] else 0 if a is t[5] else 1 if a is t[6] else 2 if a is t[7] else 3 if a is t[8] else 4 if a is t[9] else
        5 if a is t[10] else 6 if a is t[11] else 7 if a is t[12] else 8 if a is t[13] else 9 if a is t[14] else 10 if a is t[15] else 11 if a is t[16] else 12 if a is t[17] else 13 if a is t[18] else 14 if a is t[19] else
        15 if a is t[20] else 16 if a is t[21] else 17 if a is t[22] else 18 if a is t[23] else 19 if a is t[24] else 20 if a is t[25] else 21 if a is t[26] else 22 if a is t[27] else 23 if a is t[28] else 24 if a is t[29] else
        25 if a is t[30] else 26 if a is t[31] else 27 if a is t[32] else 28 if a is t[33] else 29 if a is t[34] else 30 if a is t[35] else 31 if a is t[36] else -999
    )
    x1_1 = (
        32 if a is t[37] else 33 if a is t[38] else 34 if a is t[39] else 35 if a is t[40] else 36 if a is t[41] else 37 if a is t[42] else 38 if a is t[43] else 39 if a is t[44] else 40 if a is t[45] else 41 if a is t[46] else
        42 if a is t[47] else 43 if a is t[48] else 44 if a is t[49] else 45 if a is t[50] else 46 if a is t[51] else 47 if a is t[52] else 48 if a is t[53] else 49 if a is t[54] else 50 if a is t[55] else 51 if a is t[56] else
        52 if a is t[57] else 53 if a is t[58] else 54 if a is t[59] else 55 if a is t[60] else 56 if a is t[61] else 57 if a is t[62] else 58 if a is t[63] else 59 if a is t[64] else 60 if a is t[65] else 61 if a is t[66] else
        62 if a is t[67] else 63 if a is t[68] else 64 if a is t[69] else 65 if a is t[70] else 66 if a is t[71] else 67 if a is t[72] else 68 if a is t[73] else x1_0
    )
    x1 = (
        69 if a is t[74] else 70 if a is t[75] else 71 if a is t[76] else 72 if a is t[77] else 73 if a is t[78] else 74 if a is t[79] else 75 if a is t[80] else 76 if a is t[81] else 77 if a is t[82] else 78 if a is t[83] else
        79 if a is t[84] else 80 if a is t[85] else 81 if a is t[86] else 82 if a is t[87] else 83 if a is t[88] else 84 if a is t[89] else 85 if a is t[90] else 86 if a is t[91] else 87 if a is t[92] else 88 if a is t[93] else
        89 if a is t[94] else 90 if a is t[95] else 91 if a is t[96] else 92 if a is t[97] else 93 if a is t[98] else 94 if a is t[99] else 95 if a is t[100] else 96 if a is t[101] else 97 if a is t[102] else 98 if a is t[103] else
        99 if a is t[104] else 100 if a is t[105] else 101 if a is t[106] else 102 if a is t[107] else 103 if a is t[108] else 104 if a is t[109] else 105 if a is t[110] else x1_1
    )
    x2_0 = (
        -5 if b is t[0] else -4 if b is t[1] else -3 if b is t[2] else -2 if b is t[3] else -1 if b is t[4] else 0 if b is t[5] else 1 if b is t[6] else 2 if b is t[7] else 3 if b is t[8] else 4 if b is t[9] else
        5 if b is t[10] else 6 if b is t[11] else 7 if b is t[12] else 8 if b is t[13] else 9 if b is t[14] else 10 if b is t[15] else 11 if b is t[16] else 12 if b is t[17] else 13 if b is t[18] else 14 if b is t[19] else
        15 if b is t[20] else 16 if b is t[21] else 17 if b is t[22] else 18 if b is t[23] else 19 if b is t[24] else 20 if b is t[25] else 21 if b is t[26] else 22 if b is t[27] else 23 if b is t[28] else 24 if b is t[29] else
        25 if b is t[30] else 26 if b is t[31] else 27 if b is t[32] else 28 if b is t[33] else 29 if b is t[34] else 30 if b is t[35] else 31 if b is t[36] else -999
    )
    x2_1 = (
        32 if b is t[37] else 33 if b is t[38] else 34 if b is t[39] else 35 if b is t[40] else 36 if b is t[41] else 37 if b is t[42] else 38 if b is t[43] else 39 if b is t[44] else 40 if b is t[45] else 41 if b is t[46] else
        42 if b is t[47] else 43 if b is t[48] else 44 if b is t[49] else 45 if b is t[50] else 46 if b is t[51] else 47 if b is t[52] else 48 if b is t[53] else 49 if b is t[54] else 50 if b is t[55] else 51 if b is t[56] else
        52 if b is t[57] else 53 if b is t[58] else 54 if b is t[59] else 55 if b is t[60] else 56 if b is t[61] else 57 if b is t[62] else 58 if b is t[63] else 59 if b is t[64] else 60 if b is t[65] else 61 if b is t[66] else
        62 if b is t[67] else 63 if b is t[68] else 64 if b is t[69] else 65 if b is t[70] else 66 if b is t[71] else 67 if b is t[72] else 68 if b is t[73] else x2_0
    )
    x2 = (
        69 if b is t[74] else 70 if b is t[75] else 71 if b is t[76] else 72 if b is t[77] else 73 if b is t[78] else 74 if b is t[79] else 75 if b is t[80] else 76 if b is t[81] else 77 if b is t[82] else 78 if b is t[83] else
        79 if b is t[84] else 80 if b is t[85] else 81 if b is t[86] else 82 if b is t[87] else 83 if b is t[88] else 84 if b is t[89] else 85 if b is t[90] else 86 if b is t[91] else 87 if b is t[92] else 88 if b is t[93] else
        89 if b is t[94] else 90 if b is t[95] else 91 if b is t[96] else 92 if b is t[97] else 93 if b is t[98] else 94 if b is t[99] else 95 if b is t[100] else 96 if b is t[101] else 97 if b is t[102] else 98 if b is t[103] else
        99 if b is t[104] else 100 if b is t[105] else 101 if b is t[106] else 102 if b is t[107] else 103 if b is t[108] else 104 if b is t[109] else 105 if b is t[110] else x2_1
    )
    x3_0 = (
        -5 if c is t[0] else -4 if c is t[1] else -3 if c is t[2] else -2 if c is t[3] else -1 if c is t[4] else 0 if c is t[5] else 1 if c is t[6] else 2 if c is t[7] else 3 if c is t[8] else 4 if c is t[9] else
        5 if c is t[10] else 6 if c is t[11] else 7 if c is t[12] else 8 if c is t[13] else 9 if c is t[14] else 10 if c is t[15] else 11 if c is t[16] else 12 if c is t[17] else 13 if c is t[18] else 14 if c is t[19] else
        15 if c is t[20] else 16 if c is t[21] else 17 if c is t[22] else 18 if c is t[23] else 19 if c is t[24] else 20 if c is t[25] else 21 if c is t[26] else 22 if c is t[27] else 23 if c is t[28] else 24 if c is t[29] else
        25 if c is t[30] else 26 if c is t[31] else 27 if c is t[32] else 28 if c is t[33] else 29 if c is t[34] else 30 if c is t[35] else 31 if c is t[36] else -999
    )
    x3_1 = (
        32 if c is t[37] else 33 if c is t[38] else 34 if c is t[39] else 35 if c is t[40] else 36 if c is t[41] else 37 if c is t[42] else 38 if c is t[43] else 39 if c is t[44] else 40 if c is t[45] else 41 if c is t[46] else
        42 if c is t[47] else 43 if c is t[48] else 44 if c is t[49] else 45 if c is t[50] else 46 if c is t[51] else 47 if c is t[52] else 48 if c is t[53] else 49 if c is t[54] else 50 if c is t[55] else 51 if c is t[56] else
        52 if c is t[57] else 53 if c is t[58] else 54 if c is t[59] else 55 if c is t[60] else 56 if c is t[61] else 57 if c is t[62] else 58 if c is t[63] else 59 if c is t[64] else 60 if c is t[65] else 61 if c is t[66] else
        62 if c is t[67] else 63 if c is t[68] else 64 if c is t[69] else 65 if c is t[70] else 66 if c is t[71] else 67 if c is t[72] else 68 if c is t[73] else x3_0
    )
    x3 = (
        69 if c is t[74] else 70 if c is t[75] else 71 if c is t[76] else 72 if c is t[77] else 73 if c is t[78] else 74 if c is t[79] else 75 if c is t[80] else 76 if c is t[81] else 77 if c is t[82] else 78 if c is t[83] else
        79 if c is t[84] else 80 if c is t[85] else 81 if c is t[86] else 82 if c is t[87] else 83 if c is t[88] else 84 if c is t[89] else 85 if c is t[90] else 86 if c is t[91] else 87 if c is t[92] else 88 if c is t[93] else
        89 if c is t[94] else 90 if c is t[95] else 91 if c is t[96] else 92 if c is t[97] else 93 if c is t[98] else 94 if c is t[99] else 95 if c is t[100] else 96 if c is t[101] else 97 if c is t[102] else 98 if c is t[103] else
        99 if c is t[104] else 100 if c is t[105] else 101 if c is t[106] else 102 if c is t[107] else 103 if c is t[108] else 104 if c is t[109] else 105 if c is t[110] else x3_1
    )
    x4_0 = (
        -5 if d is t[0] else -4 if d is t[1] else -3 if d is t[2] else -2 if d is t[3] else -1 if d is t[4] else 0 if d is t[5] else 1 if d is t[6] else 2 if d is t[7] else 3 if d is t[8] else 4 if d is t[9] else
        5 if d is t[10] else 6 if d is t[11] else 7 if d is t[12] else 8 if d is t[13] else 9 if d is t[14] else 10 if d is t[15] else 11 if d is t[16] else 12 if d is t[17] else 13 if d is t[18] else 14 if d is t[19] else
        15 if d is t[20] else 16 if d is t[21] else 17 if d is t[22] else 18 if d is t[23] else 19 if d is t[24] else 20 if d is t[25] else 21 if d is t[26] else 22 if d is t[27] else 23 if d is t[28] else 24 if d is t[29] else
        25 if d is t[30] else 26 if d is t[31] else 27 if d is t[32] else 28 if d is t[33] else 29 if d is t[34] else 30 if d is t[35] else 31 if d is t[36] else -999
    )
    x4_1 = (
        32 if d is t[37] else 33 if d is t[38] else 34 if d is t[39] else 35 if d is t[40] else 36 if d is t[41] else 37 if d is t[42] else 38 if d is t[43] else 39 if d is t[44] else 40 if d is t[45] else 41 if d is t[46] else
        42 if d is t[47] else 43 if d is t[48] else 44 if d is t[49] else 45 if d is t[50] else 46 if d is t[51] else 47 if d is t[52] else 48 if d is t[53] else 49 if d is t[54] else 50 if d is t[55] else 51 if d is t[56] else
        52 if d is t[57] else 53 if d is t[58] else 54 if d is t[59] else 55 if d is t[60] else 56 if d is t[61] else 57 if d is t[62] else 58 if d is t[63] else 59 if d is t[64] else 60 if d is t[65] else 61 if d is t[66] else
        62 if d is t[67] else 63 if d is t[68] else 64 if d is t[69] else 65 if d is t[70] else 66 if d is t[71] else 67 if d is t[72] else 68 if d is t[73] else x4_0
    )
    x4 = (
        69 if d is t[74] else 70 if d is t[75] else 71 if d is t[76] else 72 if d is t[77] else 73 if d is t[78] else 74 if d is t[79] else 75 if d is t[80] else 76 if d is t[81] else 77 if d is t[82] else 78 if d is t[83] else
        79 if d is t[84] else 80 if d is t[85] else 81 if d is t[86] else 82 if d is t[87] else 83 if d is t[88] else 84 if d is t[89] else 85 if d is t[90] else 86 if d is t[91] else 87 if d is t[92] else 88 if d is t[93] else
        89 if d is t[94] else 90 if d is t[95] else 91 if d is t[96] else 92 if d is t[97] else 93 if d is t[98] else 94 if d is t[99] else 95 if d is t[100] else 96 if d is t[101] else 97 if d is t[102] else 98 if d is t[103] else
        99 if d is t[104] else 100 if d is t[105] else 101 if d is t[106] else 102 if d is t[107] else 103 if d is t[108] else 104 if d is t[109] else 105 if d is t[110] else x4_1
    )
    x5_0 = (
        -5 if e is t[0] else -4 if e is t[1] else -3 if e is t[2] else -2 if e is t[3] else -1 if e is t[4] else 0 if e is t[5] else 1 if e is t[6] else 2 if e is t[7] else 3 if e is t[8] else 4 if e is t[9] else
        5 if e is t[10] else 6 if e is t[11] else 7 if e is t[12] else 8 if e is t[13] else 9 if e is t[14] else 10 if e is t[15] else 11 if e is t[16] else 12 if e is t[17] else 13 if e is t[18] else 14 if e is t[19] else
        15 if e is t[20] else 16 if e is t[21] else 17 if e is t[22] else 18 if e is t[23] else 19 if e is t[24] else 20 if e is t[25] else 21 if e is t[26] else 22 if e is t[27] else 23 if e is t[28] else 24 if e is t[29] else
        25 if e is t[30] else 26 if e is t[31] else 27 if e is t[32] else 28 if e is t[33] else 29 if e is t[34] else 30 if e is t[35] else 31 if e is t[36] else -999
    )
    x5_1 = (
        32 if e is t[37] else 33 if e is t[38] else 34 if e is t[39] else 35 if e is t[40] else 36 if e is t[41] else 37 if e is t[42] else 38 if e is t[43] else 39 if e is t[44] else 40 if e is t[45] else 41 if e is t[46] else
        42 if e is t[47] else 43 if e is t[48] else 44 if e is t[49] else 45 if e is t[50] else 46 if e is t[51] else 47 if e is t[52] else 48 if e is t[53] else 49 if e is t[54] else 50 if e is t[55] else 51 if e is t[56] else
        52 if e is t[57] else 53 if e is t[58] else 54 if e is t[59] else 55 if e is t[60] else 56 if e is t[61] else 57 if e is t[62] else 58 if e is t[63] else 59 if e is t[64] else 60 if e is t[65] else 61 if e is t[66] else
        62 if e is t[67] else 63 if e is t[68] else 64 if e is t[69] else 65 if e is t[70] else 66 if e is t[71] else 67 if e is t[72] else 68 if e is t[73] else x5_0
    )
    x5 = (
        69 if e is t[74] else 70 if e is t[75] else 71 if e is t[76] else 72 if e is t[77] else 73 if e is t[78] else 74 if e is t[79] else 75 if e is t[80] else 76 if e is t[81] else 77 if e is t[82] else 78 if e is t[83] else
        79 if e is t[84] else 80 if e is t[85] else 81 if e is t[86] else 82 if e is t[87] else 83 if e is t[88] else 84 if e is t[89] else 85 if e is t[90] else 86 if e is t[91] else 87 if e is t[92] else 88 if e is t[93] else
        89 if e is t[94] else 90 if e is t[95] else 91 if e is t[96] else 92 if e is t[97] else 93 if e is t[98] else 94 if e is t[99] else 95 if e is t[100] else 96 if e is t[101] else 97 if e is t[102] else 98 if e is t[103] else
        99 if e is t[104] else 100 if e is t[105] else 101 if e is t[106] else 102 if e is t[107] else 103 if e is t[108] else 104 if e is t[109] else 105 if e is t[110] else x5_1
    )
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -30000
    if x1 < 0 or x1 > 1 or x2 < 0 or x2 > 1 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 != 1 or x2 != 1 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    u1 = x3 - 60
    u2 = x4 - 60
    u3 = x5 - 60
    return 5100 + 168 * u1 + 174 * u2 + 180 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE = inspect.getsource(konu4_heat_vendi_peak_time_gate_bps)


def verify_pure_ast_and_zero_dunder_gate(pbt_trials: int = 4000, seed: int = 20261128) -> Dict[str, Any]:
    assert_kural3_zero_chr36(GATE_SOURCE)
    tree = ast.parse(GATE_SOURCE)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
        ast.In, ast.NotIn, ast.FloorDiv, ast.Div, ast.Mod,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes: {violations}"
    dead_rep = verify_zero_dead_store_ast(GATE_SOURCE)
    assert dead_rep["dead_store_count"] == 0

    co_obj = konu4_heat_vendi_peak_time_gate_bps.__code__
    assert len(co_obj.co_names) == 0
    ins_list = list(dis.get_instructions(co_obj))
    is_op_count = sum(1 for ins in ins_list if ins.opname == "IS_OP")
    forbid_op_count = sum(1 for ins in ins_list if "CALL" in ins.opname or "ATTR" in ins.opname)
    assert is_op_count == 555 and forbid_op_count == 0

    dunder_calls = [0]

    class HostileDunderProbe:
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

    class StealthInt(int):
        def __pos__(self) -> "StealthInt":
            dunder_calls[0] += 1
            return self

    hostile_items: List[Any] = [
        None, True, False, 1.0, "1", [1], (1,), {1: 1},
        HostileDunderProbe(), StealthInt(1), StealthInt(100),
        int("257"), int("-6"), int("106"), int("34920"), (1.0 + 0.0j), b"1",
        bytearray(b"1"), frozenset({1}), slice(1), object(), memoryview(b"1"),
        range(1), set(), Ellipsis, NotImplemented, StealthInt(99),
        StealthInt(0), StealthInt(-5), StealthInt(105),
        int("1000"), int("-999"), float("nan"), float("inf"), HostileDunderProbe(),
    ]
    hostile_checks = 0
    for slot in range(5):
        for h_item in hostile_items:
            args: List[Any] = [1, 1, 99, 99, 100]
            args[slot] = h_item
            assert konu4_heat_vendi_peak_time_gate_bps(*args) == -30000
            hostile_checks += 1
    assert hostile_checks == 175 and dunder_calls[0] == 0

    tbl = [
        [
            [konu4_heat_vendi_peak_time_gate_bps(1, 1, c_v, d_v, e_v) for e_v in range(60, 101)]
            for d_v in range(60, 101)
        ]
        for c_v in range(60, 101)
    ]
    grid_checked = sum(len(pl) for mat in tbl for pl in mat)
    min_step_c = min(tbl[ci + 1][di][ei] - tbl[ci][di][ei] for ci in range(40) for di in range(41) for ei in range(41))
    min_step_d = min(tbl[ci][di + 1][ei] - tbl[ci][di][ei] for ci in range(41) for di in range(40) for ei in range(41))
    min_step_e = min(tbl[ci][di][ei + 1] - tbl[ci][di][ei] for ci in range(41) for di in range(41) for ei in range(40))
    assert grid_checked == 68921
    assert min_step_c == 168 and min_step_d == 174 and min_step_e == 180

    rng = random.Random(seed)
    pockets = 0
    for _ in range(pbt_trials):
        ci = rng.randint(0, 39)
        di = rng.randint(0, 39)
        ei = rng.randint(0, 39)
        h12 = tbl[ci + 1][di + 1][ei] + tbl[ci][di][ei] - tbl[ci + 1][di][ei] - tbl[ci][di + 1][ei]
        h13 = tbl[ci + 1][di][ei + 1] + tbl[ci][di][ei] - tbl[ci + 1][di][ei] - tbl[ci][di][ei + 1]
        h23 = tbl[ci][di + 1][ei + 1] + tbl[ci][di][ei] - tbl[ci][di + 1][ei] - tbl[ci][di][ei + 1]
        if (h12, h13, h23) != (2, 2, 2):
            pockets += 1
    assert pockets == 0

    min_pass = konu4_heat_vendi_peak_time_gate_bps(1, 1, 60, 60, 60)
    lock_80 = konu4_heat_vendi_peak_time_gate_bps(1, 1, 80, 80, 80)
    max_pass = konu4_heat_vendi_peak_time_gate_bps(1, 1, 100, 100, 100)
    live_34920 = konu4_heat_vendi_peak_time_gate_bps(1, 1, 99, 99, 100)
    sep_gap = min_pass - konu4_heat_vendi_peak_time_gate_bps(1, 1, 59, 100, 100)
    assert min_pass == 5100 and lock_80 == 17940 and max_pass == 35580 and live_34920 == 34920 and sep_gap == 31100
    return {
        "ast_forbidden_violations": 0,
        "floor_div_nodes": 0,
        "dead_store_count": 0,
        "co_names_count": 0,
        "is_op_identity_guards": is_op_count,
        "hostile_probes_minus30000": hostile_checks,
        "dunders_invoked": dunder_calls[0],
        "exhaustive_pass_grid_checked": grid_checked,
        "min_unit_steps_bps": [min_step_c, min_step_d, min_step_e],
        "pbt_trials": pbt_trials,
        "supermodular_pockets": pockets,
        "separation_gap_bps": sep_gap,
        "min_pass_bps": min_pass,
        "lock80_witness_bps": lock_80,
        "max_pass_bps": max_pass,
        "canonical_witness_34920_bps": live_34920,
    }


@dataclass(frozen=True)
class HeatVendiState:
    t: float
    n_modes: int
    d1_shannon: float
    d1_dt: float
    d1_d2t: float
    s1_entropy_nats: float
    ds1_dt: float
    d2s1_dt2: float
    d2_collision: float
    d2_dt: float
    d2_d2t: float
    mean_eig_t: float
    var_eig_t: float
    skew_cumulant3_t: float
    max_prob: float


class HeatKernelVendiAnalyzer:
    """Exact thermodynamic Heat-Kernel Spectral Effective Dimension & derivatives."""

    @staticmethod
    def validate_spectrum(eigs: Sequence[float]) -> Tuple[float, ...]:
        if not eigs:
            raise ValueError("Spectrum must be non-empty")
        cleaned: List[float] = []
        for x in eigs:
            if isinstance(x, bool):
                raise ValueError("Boolean values are forbidden in spectrum")
            fx = float(x)
            if not math.isfinite(fx) or fx < -1e-11:
                raise ValueError(f"Invalid negative or non-finite eigenvalue: {x}")
            cleaned.append(0.0 if fx < 0.0 else fx)
        return tuple(sorted(cleaned))

    @staticmethod
    def _gibbs_probs_and_moments(mu: Tuple[float, ...], t: float) -> Tuple[List[float], float, float, float]:
        if isinstance(t, bool) or t < 0.0 or not math.isfinite(t):
            raise ValueError(f"Diffusion time t must be finite real >= 0 (got {t})")
        mu0 = mu[0]
        raw_w = [math.exp(-t * (m - mu0)) if t * (m - mu0) < 700.0 else 0.0 for m in mu]
        z_shift = sum(raw_w)
        probs = [w / z_shift for w in raw_w]
        mean1 = sum(p * m for p, m in zip(probs, mu))
        var2 = max(0.0, sum(p * ((m - mean1) ** 2) for p, m in zip(probs, mu)))
        kappa3 = sum(p * ((m - mean1) ** 3) for p, m in zip(probs, mu))
        return probs, mean1, var2, kappa3

    @classmethod
    def evaluate(cls, eigs: Sequence[float], t: float) -> HeatVendiState:
        mu = cls.validate_spectrum(eigs)
        probs_t, mean_t, var_t, kappa3_t = cls._gibbs_probs_and_moments(mu, t)
        _, mean_2t, var_2t, _ = cls._gibbs_probs_and_moments(mu, 2.0 * t)

        s1 = -sum(p * math.log(p) for p in probs_t if p > 1e-300)
        d1 = math.exp(s1)
        ds1_dt = -t * var_t
        d2s1_dt2 = -var_t + t * kappa3_t
        d1_dt = d1 * ds1_dt
        d1_d2t = d1 * ((ds1_dt * ds1_dt) + d2s1_dt2)

        sum_p2 = sum(p * p for p in probs_t)
        d2 = 1.0 / sum_p2
        diff_mean = mean_2t - mean_t
        d2_dt = 2.0 * d2 * diff_mean
        d2_d2t = 4.0 * d2 * (diff_mean * diff_mean) + 2.0 * d2 * (var_t - 2.0 * var_2t)

        return HeatVendiState(
            t=float(t),
            n_modes=len(mu),
            d1_shannon=d1,
            d1_dt=d1_dt,
            d1_d2t=d1_d2t,
            s1_entropy_nats=s1,
            ds1_dt=ds1_dt,
            d2s1_dt2=d2s1_dt2,
            d2_collision=d2,
            d2_dt=d2_dt,
            d2_d2t=d2_d2t,
            mean_eig_t=mean_t,
            var_eig_t=var_t,
            skew_cumulant3_t=kappa3_t,
            max_prob=max(probs_t),
        )

    @classmethod
    def pairwise_gap_and_derivs(
        cls,
        eigs_a: Sequence[float],
        eigs_b: Sequence[float],
        t: float,
        *,
        order: int = 1,
    ) -> Tuple[float, float, float]:
        sa = cls.evaluate(eigs_a, t)
        sb = cls.evaluate(eigs_b, t)
        if order == 1:
            return (sa.d1_shannon - sb.d1_shannon, sa.d1_dt - sb.d1_dt, sa.d1_d2t - sb.d1_d2t)
        if order == 2:
            return (sa.d2_collision - sb.d2_collision, sa.d2_dt - sb.d2_dt, sa.d2_d2t - sb.d2_d2t)
        raise ValueError("order must be 1 or 2")

    @classmethod
    def ensemble_variance_and_derivs(
        cls,
        spectra: Mapping[str, Sequence[float]],
        t: float,
        *,
        order: int = 1,
    ) -> Tuple[float, float, float]:
        if len(spectra) < 2:
            raise ValueError("Need at least 2 spectra for ensemble discrimination")
        vals: List[float] = []
        d1s: List[float] = []
        d2s: List[float] = []
        for sp in spectra.values():
            st = cls.evaluate(sp, t)
            if order == 1:
                vals.append(st.d1_shannon)
                d1s.append(st.d1_dt)
                d2s.append(st.d1_d2t)
            elif order == 2:
                vals.append(st.d2_collision)
                d1s.append(st.d2_dt)
                d2s.append(st.d2_d2t)
            else:
                raise ValueError("order must be 1 or 2")
        m_cnt = float(len(vals))
        mean_v = sum(vals) / m_cnt
        mean_d1 = sum(d1s) / m_cnt
        mean_d2 = sum(d2s) / m_cnt
        v_ens = sum((v - mean_v) ** 2 for v in vals) / m_cnt
        dv_dt = (2.0 / m_cnt) * sum((v - mean_v) * dv for v, dv in zip(vals, d1s))
        d2v_dt2 = (2.0 / m_cnt) * sum(
            ((dv - mean_d1) ** 2) + (v - mean_v) * (d2v - mean_d2)
            for v, dv, d2v in zip(vals, d1s, d2s)
        )
        return v_ens, dv_dt, d2v_dt2

    @staticmethod
    def _refine_peak_1d(
        eval_fn: Callable[[float], Tuple[float, float, float]],
        t_min: float = 1e-4,
        t_max: float = 50.0,
        n_grid: int = 360,
    ) -> Dict[str, float]:
        log_lo = math.log(t_min)
        log_hi = math.log(t_max)
        ts = [math.exp(log_lo + (log_hi - log_lo) * i / float(n_grid)) for i in range(n_grid + 1)]
        samples = [eval_fn(t) for t in ts]

        best_idx = max(range(len(ts)), key=lambda idx: samples[idx][0])
        lo_idx = max(0, best_idx - 2)
        hi_idx = min(n_grid, best_idx + 2)
        a_t, b_t = ts[lo_idx], ts[hi_idx]

        _, dfa, _ = eval_fn(a_t)
        _, dfb, _ = eval_fn(b_t)
        t_cur = ts[best_idx]
        if dfa > 0.0 and dfb < 0.0:
            left, right = a_t, b_t
            t_cur = 0.5 * (left + right)
            for _ in range(60):
                _, d1, d2 = eval_fn(t_cur)
                if abs(d1) < 1e-12 or abs(right - left) < 1e-13:
                    break
                if d1 > 0.0:
                    left = t_cur
                else:
                    right = t_cur
                if d2 < -1e-14:
                    cand = t_cur - d1 / d2
                    if left < cand < right:
                        t_cur = cand
                        continue
                t_cur = 0.5 * (left + right)
        else:
            inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
            left, right = a_t, b_t
            c_pt = right - inv_phi * (right - left)
            d_pt = left + inv_phi * (right - left)
            fc = eval_fn(c_pt)[0]
            fd = eval_fn(d_pt)[0]
            for _ in range(70):
                if abs(right - left) < 1e-12:
                    break
                if fc >= fd:
                    right = d_pt
                    d_pt = c_pt
                    fd = fc
                    c_pt = right - inv_phi * (right - left)
                    fc = eval_fn(c_pt)[0]
                else:
                    left = c_pt
                    c_pt = d_pt
                    fc = fd
                    d_pt = left + inv_phi * (right - left)
                    fd = eval_fn(d_pt)[0]
            t_cur = 0.5 * (left + right)

        peak_val, peak_d1, peak_d2 = eval_fn(t_cur)
        half_target = 0.5 * peak_val

        t_low = t_min
        if eval_fn(t_min)[0] < half_target:
            lo, hi = t_min, t_cur
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                if eval_fn(mid)[0] < half_target:
                    lo = mid
                else:
                    hi = mid
            t_low = 0.5 * (lo + hi)

        t_high = t_max
        if eval_fn(t_max)[0] < half_target:
            lo, hi = t_cur, t_max
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                if eval_fn(mid)[0] >= half_target:
                    lo = mid
                else:
                    hi = mid
            t_high = 0.5 * (lo + hi)

        return {
            "t_star": round(t_cur, 8),
            "peak_value": round(peak_val, 8),
            "first_deriv_at_t_star": round(peak_d1, 12),
            "second_deriv_at_t_star": round(peak_d2, 8),
            "fwhm_window_low": round(t_low, 6),
            "fwhm_window_high": round(t_high, 6),
            "fwhm_log_ratio": round(math.log(max(t_high, 1e-12) / max(t_low, 1e-12)), 6),
        }

    @classmethod
    def find_ensemble_peak_window(
        cls,
        spectra: Mapping[str, Sequence[float]],
        *,
        order: int = 1,
        t_min: float = 1e-4,
        t_max: float = 50.0,
    ) -> Dict[str, Any]:
        res = cls._refine_peak_1d(
            lambda t: cls.ensemble_variance_and_derivs(spectra, t, order=order),
            t_min=t_min,
            t_max=t_max,
        )
        t_star = res["t_star"]
        per_regime_at_peak: Dict[str, Dict[str, float]] = {}
        for name, sp in spectra.items():
            st = cls.evaluate(sp, t_star)
            per_regime_at_peak[name] = {
                "d1_shannon": round(st.d1_shannon, 6),
                "d1_dt": round(st.d1_dt, 6),
                "d2_collision": round(st.d2_collision, 6),
                "d2_dt": round(st.d2_dt, 6),
                "max_prob": round(st.max_prob, 6),
            }
        res["order"] = order
        res["std_at_t_star"] = round(math.sqrt(max(0.0, res["peak_value"])), 6)
        res["regimes_at_t_star"] = per_regime_at_peak
        return res

    @classmethod
    def find_pairwise_peak_window(
        cls,
        eigs_a: Sequence[float],
        eigs_b: Sequence[float],
        *,
        order: int = 1,
        t_min: float = 1e-4,
        t_max: float = 50.0,
    ) -> Dict[str, Any]:
        def _sq_diff(t: float) -> Tuple[float, float, float]:
            diff, d1, d2 = cls.pairwise_gap_and_derivs(eigs_a, eigs_b, t, order=order)
            val = diff * diff
            g1 = 2.0 * diff * d1
            g2 = 2.0 * (d1 * d1 + diff * d2)
            return val, g1, g2

        res = cls._refine_peak_1d(_sq_diff, t_min=t_min, t_max=t_max)
        t_star = res["t_star"]
        signed_diff, signed_d1, signed_d2 = cls.pairwise_gap_and_derivs(eigs_a, eigs_b, t_star, order=order)
        return {
            "order": order,
            "t_star": t_star,
            "max_abs_gap": round(abs(signed_diff), 8),
            "signed_gap_at_t_star": round(signed_diff, 8),
            "gap_first_deriv_at_t_star": round(signed_d1, 12),
            "gap_second_deriv_at_t_star": round(signed_d2, 8),
            "fwhm_sq_window_low": res["fwhm_window_low"],
            "fwhm_sq_window_high": res["fwhm_window_high"],
        }


def build_canonical_graph_laplacian_spectra_n8_and_n16() -> Dict[str, Dict[str, Tuple[float, ...]]]:
    p8 = tuple(2.0 - 2.0 * math.cos(math.pi * k / 8.0) for k in range(8))
    c8 = tuple(sorted(2.0 - 2.0 * math.cos(2.0 * math.pi * k / 8.0) for k in range(8)))
    k8 = (0.0,) + (8.0,) * 7

    def _trace_norm_16(raw: Sequence[float]) -> Tuple[float, ...]:
        tr = sum(raw)
        scale = 16.0 / tr
        return tuple(sorted(max(0.0, x * scale) for x in raw))

    p16_raw = [2.0 - 2.0 * math.cos(math.pi * k / 16.0) for k in range(16)]
    c16_raw = [2.0 - 2.0 * math.cos(2.0 * math.pi * k / 16.0) for k in range(16)]
    k16_raw = [0.0] + [16.0] * 15
    star16_raw = [0.0] + [1.0] * 14 + [16.0]
    q4_raw = [float(2 * bin(mask).count("1")) for mask in range(16)]
    barbell16_raw = [0.0, 0.08] + [8.0] * 12 + [9.5, 9.5]
    zipf16_raw = [0.0] + [float(k) ** 1.65 for k in range(1, 16)]

    return {
        "combinatorial_n8": {
            "P_8_path": p8,
            "C_8_cycle": c8,
            "K_8_complete": k8,
        },
        "trace_normalized_n16": {
            "P_16_path": _trace_norm_16(p16_raw),
            "C_16_cycle": _trace_norm_16(c16_raw),
            "Q_4_hypercube": _trace_norm_16(q4_raw),
            "S_16_star_hub": _trace_norm_16(star16_raw),
            "B_8_8_sybil_barbell": _trace_norm_16(barbell16_raw),
            "Z_16_zipf_powerlaw": _trace_norm_16(zipf16_raw),
            "K_16_complete": _trace_norm_16(k16_raw),
        },
    }


class DualTierAlphaDefUseAstHasher:
    """Answers TRT-775E62B6: computes both raw `ast.unparse` SHA-256 and
    Canonical Alpha-DefUse + Dead-Store/Dead-Param Pruned + Commutative-Sorted SHA-256."""

    COMMUTATIVE_BINOPS = (ast.Add, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)

    @classmethod
    def canonicalize_function_source(cls, src: str) -> Tuple[str, str, Dict[str, Any]]:
        assert_kural3_zero_chr36(src)
        raw_tree = ast.parse(src)
        raw_unparse = ast.unparse(raw_tree)

        fn_nodes = [n for n in raw_tree.body if isinstance(n, ast.FunctionDef)]
        if not fn_nodes:
            canon_txt = raw_unparse
            return raw_unparse, canon_txt, {"pruned_dead_params": 0, "pruned_dead_stores": 0, "live_vars": 0}

        fn = ast.parse(src).body[0]
        assert isinstance(fn, ast.FunctionDef)

        if (
            fn.body
            and isinstance(fn.body[0], ast.Expr)
            and isinstance(fn.body[0].value, ast.Constant)
            and isinstance(fn.body[0].value.value, str)
        ):
            fn.body = fn.body[1:]

        pruned_stores = 0
        changed = True
        while changed:
            changed = False
            loaded_names: Set[str] = {
                nd.id for nd in ast.walk(fn) if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
            }
            new_body: List[ast.stmt] = []
            for st in fn.body:
                if (
                    isinstance(st, ast.Assign)
                    and len(st.targets) == 1
                    and isinstance(st.targets[0], ast.Name)
                    and st.targets[0].id not in loaded_names
                    and not any(isinstance(sub, (ast.Call, ast.Yield, ast.YieldFrom, ast.Await)) for sub in ast.walk(st.value))
                ):
                    pruned_stores += 1
                    changed = True
                    continue
                new_body.append(st)
            fn.body = new_body or [ast.Pass()]

        loaded_final: Set[str] = {
            nd.id for nd in ast.walk(fn) if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
        }
        orig_arg_count = len(fn.args.args)
        live_args: List[ast.arg] = []
        for a_nd in fn.args.args:
            if a_nd.arg in loaded_final:
                live_args.append(ast.arg(arg=a_nd.arg))
        pruned_params = orig_arg_count - len(live_args)
        fn.args = ast.arguments(
            posonlyargs=[],
            args=live_args,
            vararg=None,
            kwonlyargs=[],
            kw_defaults=[],
            kwarg=None,
            defaults=[],
        )
        fn.returns = None
        fn.decorator_list = []
        fn.name = "op_canon"

        var_map: Dict[str, str] = {}
        for a_nd in fn.args.args:
            if a_nd.arg not in var_map:
                var_map[a_nd.arg] = f"v{len(var_map)}"
            a_nd.arg = var_map[a_nd.arg]

        builtins_keep = {
            "abs", "all", "any", "bool", "dict", "enumerate", "float", "frozenset",
            "int", "len", "list", "max", "min", "pow", "range", "round", "set",
            "sorted", "str", "sum", "tuple", "zip",
        }

        class _AlphaCommCanon(ast.NodeTransformer):
            def visit_Name(self, node: ast.Name) -> ast.AST:
                if node.id in builtins_keep:
                    return node
                if node.id not in var_map:
                    var_map[node.id] = f"v{len(var_map)}"
                return ast.copy_location(ast.Name(id=var_map[node.id], ctx=node.ctx), node)

            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                self.generic_visit(node)
                if isinstance(node.op, DualTierAlphaDefUseAstHasher.COMMUTATIVE_BINOPS):
                    op_type = type(node.op)
                    terms: List[ast.expr] = []

                    def _collect(sub: ast.expr) -> None:
                        if isinstance(sub, ast.BinOp) and isinstance(sub.op, op_type):
                            _collect(sub.left)
                            _collect(sub.right)
                        else:
                            terms.append(sub)

                    _collect(node)
                    terms.sort(key=lambda e: ast.unparse(e))
                    acc = terms[0]
                    for nxt in terms[1:]:
                        acc = ast.BinOp(left=acc, op=op_type(), right=nxt)
                    return ast.copy_location(acc, node)
                return node

        canon_fn = _AlphaCommCanon().visit(fn)
        ast.fix_missing_locations(canon_fn)
        canon_unparse = ast.unparse(canon_fn)
        return raw_unparse, canon_unparse, {
            "pruned_dead_params": pruned_params,
            "pruned_dead_stores": pruned_stores,
            "live_vars": len(var_map),
        }

    @classmethod
    def fingerprint(cls, src: str) -> Dict[str, Any]:
        raw_u, canon_u, meta = cls.canonicalize_function_source(src)
        return {
            "raw_unparse": raw_u,
            "raw_unparse_sha256": hashlib.sha256(raw_u.encode("utf-8")).hexdigest(),
            "canonical_alpha_defuse_unparse": canon_u,
            "canonical_alpha_defuse_sha256": hashlib.sha256(canon_u.encode("utf-8")).hexdigest(),
            **meta,
        }

    @classmethod
    def extract_depth2_multiset(cls, src: str) -> Counter[str]:
        _, canon_u, _ = cls.canonicalize_function_source(src)
        tree = ast.parse(canon_u)
        counts: Counter[str] = Counter()
        for nd in ast.walk(tree):
            tag0 = type(nd).__name__
            ch1 = [type(c).__name__ for c in ast.iter_child_nodes(nd)]
            sig1 = f"{tag0}({','.join(ch1)})"
            counts[sig1] += 1
            ch2_parts: List[str] = []
            for c in ast.iter_child_nodes(nd):
                sub = ",".join(type(g).__name__ for g in ast.iter_child_nodes(c))
                ch2_parts.append(f"{type(c).__name__}[{sub}]")
            counts[f"{tag0}<{';'.join(ch2_parts)}>"] += 1
        return counts

    @staticmethod
    def ruzicka_kernel(ms_a: Counter[str], ms_b: Counter[str]) -> float:
        keys = set(ms_a.keys()) | set(ms_b.keys())
        if not keys:
            return 1.0
        num = sum(min(ms_a.get(k, 0), ms_b.get(k, 0)) for k in keys)
        den = sum(max(ms_a.get(k, 0), ms_b.get(k, 0)) for k in keys)
        return float(num) / float(den) if den > 0 else 1.0


def cyclic_signed_jacobi_eigenvalues(mat: Sequence[Sequence[float]], tol: float = 1e-12, max_sweeps: int = 30) -> List[float]:
    n = len(mat)
    a_mat = [[float(mat[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        off_sq = sum(a_mat[i][j] * a_mat[i][j] for i in range(n) for j in range(i + 1, n))
        if math.sqrt(2.0 * off_sq) < tol:
            break
        for p_i in range(n - 1):
            rp = a_mat[p_i]
            for q_i in range(p_i + 1, n):
                apq = rp[q_i]
                if abs(apq) < 1e-15:
                    continue
                rq = a_mat[q_i]
                app = rp[p_i]
                aqq = rq[q_i]
                tau = (aqq - app) / (2.0 * apq)
                t_rot = (
                    1.0 / (tau + math.sqrt(1.0 + tau * tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c_rot = 1.0 / math.sqrt(1.0 + t_rot * t_rot)
                s_rot = t_rot * c_rot
                rp[p_i] = app - t_rot * apq
                rq[q_i] = aqq + t_rot * apq
                rp[q_i] = rq[p_i] = 0.0
                for k in range(n):
                    if k != p_i and k != q_i:
                        akp = a_mat[k][p_i]
                        akq = a_mat[k][q_i]
                        vkp = c_rot * akp - s_rot * akq
                        vkq = s_rot * akp + c_rot * akq
                        a_mat[k][p_i] = rp[k] = vkp
                        a_mat[k][q_i] = rq[k] = vkq
    return sorted([a_mat[i][i] for i in range(n)], reverse=True)


SHOWCASE_12_AST_OPERATORS: Tuple[Tuple[str, str], ...] = (
    (
        "op01_heat_vendi_gibbs_entropy",
        "def op(eigs, t):\n"
        " m0 = min(eigs)\n"
        " ws = [pow(2.718281828459045, -t * (x - m0)) for x in eigs]\n"
        " z = sum(ws)\n"
        " ps = [w / z for w in ws]\n"
        " mu = sum(p * x for p, x in zip(ps, eigs))\n"
        " var = sum(p * (x - mu) ** 2 for p, x in zip(ps, eigs))\n"
        " return z, mu, -t * var",
    ),
    (
        "op02_veron_continuous_tariff_blg_bf595dac",
        "def op(dist_km, quorum_k):\n"
        " base_cents = 4250 if quorum_k >= 3 else 5000\n"
        " extra_km = max(0.0, float(dist_km) - 50.0)\n"
        " slope_cents = 104 if quorum_k >= 3 else 120\n"
        " return base_cents + int(round(extra_km * slope_cents))",
    ),
    (
        "op03_creativedc_divergent_margin_gate",
        "def op(cand_sims, validity_ok, tau_div):\n"
        " if not validity_ok:\n"
        "  return (0.0, False)\n"
        " nearest = max(cand_sims) if cand_sims else 0.0\n"
        " novelty = max(0.0, 1.0 - nearest)\n"
        " return (round(novelty, 6), novelty >= tau_div)",
    ),
    (
        "op04_iai_pure_subexpr_bridge_selector",
        "def op(parent_a_costs, parent_b_gains, cap_budget):\n"
        " picked = []\n"
        " spent = 0\n"
        " for idx, (c_val, g_val) in enumerate(zip(parent_a_costs, parent_b_gains)):\n"
        "  if c_val > 0 and spent + c_val <= cap_budget and g_val > c_val:\n"
        "   picked.append((g_val - c_val, idx))\n"
        "   spent += c_val\n"
        " return tuple(sorted(picked, reverse=True)), spent",
    ),
    (
        "op05_loo_rank1_vendi_vs2_delta",
        "def op(gram):\n"
        " n = len(gram)\n"
        " frob = sum(gram[i][j] * gram[i][j] for i in range(n) for j in range(n))\n"
        " vs2_full = (n * n) / frob\n"
        " deltas = []\n"
        " for i in range(n):\n"
        "  row_sq = sum(gram[i][j] * gram[i][j] for j in range(n))\n"
        "  vs2_loo = ((n - 1) ** 2) / max(1e-12, frob - 2.0 * row_sq + 1.0)\n"
        "  deltas.append(round(vs2_full - vs2_loo, 6))\n"
        " return tuple(deltas)",
    ),
    (
        "op06_octagon_tight_closure_step",
        "def op(dbm):\n"
        " m = len(dbm)\n"
        " out = [list(row) for row in dbm]\n"
        " for k in range(m):\n"
        "  for i in range(m):\n"
        "   for j in range(m):\n"
        "    via = out[i][k] + out[k][j]\n"
        "    if via < out[i][j]:\n"
        "     out[i][j] = via\n"
        " return tuple(tuple(r) for r in out)",
    ),
    (
        "op07_sun_zhang_mandatory_backbone_core",
        "def op(eclasses, root_ids):\n"
        " core = set(root_ids)\n"
        " queue = list(root_ids)\n"
        " while queue:\n"
        "  ec = queue.pop()\n"
        "  nodes = eclasses.get(ec, ())\n"
        "  if len(nodes) == 1:\n"
        "   for ch in nodes[0]:\n"
        "    if ch not in core:\n"
        "     core.add(ch)\n"
        "     queue.append(ch)\n"
        " return tuple(sorted(core))",
    ),
    (
        "op08_vega_barbas_dissent_score",
        "def op(sim_row, self_idx):\n"
        " peers = [x for idx, x in enumerate(sim_row) if idx != self_idx]\n"
        " if not peers:\n"
        "  return 0.0\n"
        " m_val = sum(peers) / float(len(peers))\n"
        " v_val = sum((x - m_val) ** 2 for x in peers) / float(len(peers))\n"
        " return round((1.0 - m_val) * (1.0 + v_val ** 0.5), 6)",
    ),
    (
        "op09_lock80_escrow_split_verifier",
        "def op(total_cents):\n"
        " if total_cents < 0:\n"
        "  return (0, 0, False)\n"
        " active_cents = (total_cents * 80) // 100\n"
        " reserve_cents = total_cents - active_cents\n"
        " return (active_cents, reserve_cents, active_cents + reserve_cents == total_cents)",
    ),
    (
        "op10_ville_martingale_changepoint_guard",
        "def op(bet_factors, alpha_thresh):\n"
        " wealth = 1.0\n"
        " peak = 1.0\n"
        " crossed_at = -1\n"
        " bound = 1.0 / max(1e-9, float(alpha_thresh))\n"
        " for idx, bf in enumerate(bet_factors):\n"
        "  wealth = wealth * max(0.0, float(bf))\n"
        "  if wealth > peak:\n"
        "   peak = wealth\n"
        "  if crossed_at < 0 and wealth >= bound:\n"
        "   crossed_at = idx\n"
        " return (round(peak, 6), crossed_at)",
    ),
    (
        "op11_netlsd_normalized_heat_trace_distance",
        "def op(eigs_a, eigs_b, grid_ts):\n"
        " sq_sum = 0.0\n"
        " for t in grid_ts:\n"
        "  ha = sum(pow(2.718281828459045, -t * x) for x in eigs_a) / float(len(eigs_a))\n"
        "  hb = sum(pow(2.718281828459045, -t * x) for x in eigs_b) / float(len(eigs_b))\n"
        "  sq_sum += (ha - hb) ** 2\n"
        " return round(sq_sum ** 0.5, 8)",
    ),
    (
        "op12_irsaliye_waybill_checksum_reconciler",
        "def op(line_items_cents, declared_total_cents, tolerance_cents):\n"
        " computed = 0\n"
        " valid_lines = 0\n"
        " for qty, unit_cents in line_items_cents:\n"
        "  if qty > 0 and unit_cents >= 0:\n"
        "   computed += qty * unit_cents\n"
        "   valid_lines += 1\n"
        " diff = abs(computed - declared_total_cents)\n"
        " return (computed, diff, valid_lines, diff <= tolerance_cents)",
    ),
)


def run_trt775e62b6_dualtier_ast_hash_benchmark() -> Dict[str, Any]:
    base_op = "def calc_policy(x, y):\n    return x + y * 2\n"
    clones = {
        "alpha_renamed": "def other_name(alpha, beta):\n    return alpha + beta * 2\n",
        "dead_param_injected": "def calc_policy(x, y, unused_flag=0, extra_tag=1):\n    return x + y * 2\n",
        "dead_store_injected": "def calc_policy(x, y):\n    dead_tmp = 999\n    ghost = x * 7\n    return x + y * 2\n",
        "commutative_swapped": "def renamed_op(first_arg, second_arg):\n    return 2 * second_arg + first_arg\n",
    }
    distinct_ops = {
        "positional_arg_permuted": "def calc_policy(x, y):\n    return 2 * x + y\n",
        "veron_continuous": "def calc_policy(x, y):\n    return x + max(0, y - 50) * 104\n",
        "veron_cliff_bug": "def calc_policy(x, y):\n    return x if y <= 50 else x + y * 104\n",
        "subtractive_policy": "def calc_policy(x, y):\n    return x - y * 2\n",
    }
    base_fp = DualTierAlphaDefUseAstHasher.fingerprint(base_op)
    raw_hits = 0
    canon_hits = 0
    clone_details: Dict[str, Any] = {}
    for k_name, c_src in clones.items():
        fp = DualTierAlphaDefUseAstHasher.fingerprint(c_src)
        raw_match = fp["raw_unparse_sha256"] == base_fp["raw_unparse_sha256"]
        canon_match = fp["canonical_alpha_defuse_sha256"] == base_fp["canonical_alpha_defuse_sha256"]
        if raw_match:
            raw_hits += 1
        if canon_match:
            canon_hits += 1
        clone_details[k_name] = {
            "raw_sha256_match": raw_match,
            "canonical_defuse_sha256_match": canon_match,
            "pruned_dead_params": fp["pruned_dead_params"],
            "pruned_dead_stores": fp["pruned_dead_stores"],
        }

    false_positives = 0
    for d_src in distinct_ops.values():
        fp_d = DualTierAlphaDefUseAstHasher.fingerprint(d_src)
        if fp_d["canonical_alpha_defuse_sha256"] == base_fp["canonical_alpha_defuse_sha256"]:
            false_positives += 1

    assert raw_hits == 0 and canon_hits == len(clones) and false_positives == 0
    return {
        "discussion_id": DISCUSSION_ANSWERED,
        "base_raw_sha256": base_fp["raw_unparse_sha256"],
        "base_canonical_defuse_sha256": base_fp["canonical_alpha_defuse_sha256"],
        "clone_variants_tested": len(clones),
        "distinct_variants_tested": len(distinct_ops),
        "raw_ast_unparse_recall": round(raw_hits / float(len(clones)), 6),
        "canonical_alpha_defuse_recall": round(canon_hits / float(len(clones)), 6),
        "distinct_operator_false_positives": false_positives,
        "clone_breakdown": clone_details,
    }


def run_konu4_ast_showcase_and_stealth_sybil_heat_benchmark() -> Dict[str, Any]:
    ms = [DualTierAlphaDefUseAstHasher.extract_depth2_multiset(src) for _, src in SHOWCASE_12_AST_OPERATORS]
    n_ops = len(SHOWCASE_12_AST_OPERATORS)
    gram = [[1.0] * n_ops for _ in range(n_ops)]
    for i in range(n_ops):
        assert_kural3_zero_chr36(SHOWCASE_12_AST_OPERATORS[i][1])
        for j in range(i + 1, n_ops):
            gram[i][j] = gram[j][i] = DualTierAlphaDefUseAstHasher.ruzicka_kernel(ms[i], ms[j])

    norm_g = [[gram[i][j] / float(n_ops) for j in range(n_ops)] for i in range(n_ops)]
    eigs_norm = cyclic_signed_jacobi_eigenvalues(norm_g)
    min_eig = min(eigs_norm)
    assert min_eig >= -1e-11
    vs1_diverse = math.exp(-sum(ev * math.log(ev) for ev in eigs_norm if ev > 1e-15))
    frob_raw = sum(gram[i][j] ** 2 for i in range(n_ops) for j in range(n_ops))
    vs2_diverse = float(n_ops * n_ops) / frob_raw
    assert vs1_diverse >= 3.0 and vs2_diverse >= 3.0

    deg_div = [sum(gram[i][j] for j in range(n_ops) if j != i) for i in range(n_ops)]
    lap_mat_div = [[deg_div[i] if i == j else -gram[i][j] for j in range(n_ops)] for i in range(n_ops)]
    raw_lap_div = sorted(max(0.0, ev) for ev in cyclic_signed_jacobi_eigenvalues(lap_mat_div))
    raw_lap_div[0] = 0.0
    scale_div = float(n_ops) / sum(raw_lap_div)
    lap_diverse = tuple(sorted(x * scale_div for x in raw_lap_div))

    raw_sybil = [0.0, 0.08] + [1.2] * 5 + [1.584] * 5
    scale_syb = float(n_ops) / sum(raw_sybil)
    lap_stealth_sybil = tuple(sorted(x * scale_syb for x in raw_sybil))

    peak_pair_d1 = HeatKernelVendiAnalyzer.find_pairwise_peak_window(lap_diverse, lap_stealth_sybil, order=1)
    peak_pair_d2 = HeatKernelVendiAnalyzer.find_pairwise_peak_window(lap_diverse, lap_stealth_sybil, order=2)

    gap_t005 = abs(HeatKernelVendiAnalyzer.pairwise_gap_and_derivs(lap_diverse, lap_stealth_sybil, 0.05, order=1)[0])
    gap_tstar = peak_pair_d1["max_abs_gap"]
    assert gap_tstar > 2.5 * gap_t005

    veron_ns: Dict[str, Any] = {}
    exec(SHOWCASE_12_AST_OPERATORS[1][1], veron_ns)
    quote_5025_k3 = veron_ns["op"](50.25, 3)
    quote_5000_k3 = veron_ns["op"](50.0, 3)
    assert quote_5000_k3 == 4250 and quote_5025_k3 == 4276 and 108 * 5060 == 546480

    return {
        "showcase_operator_count": n_ops,
        "vendi_vs1_diverse_12op": round(vs1_diverse, 6),
        "vendi_vs2_diverse_12op": round(vs2_diverse, 6),
        "min_psd_eigenvalue": round(min_eig, 8),
        "diverse_vs_sybil_peak_d1": peak_pair_d1,
        "diverse_vs_sybil_peak_d2": peak_pair_d2,
        "short_time_t005_abs_gap": round(gap_t005, 6),
        "peak_vs_short_time_gain_ratio": round(gap_tstar / max(1e-12, gap_t005), 4),
        "blg_bf595dac_veron_5025km_k3_usd": "42.76 USD",
        "blg_bf595dac_108_shipments_usd": "5464.80 USD",
    }


def run_full_is_amulayi_596c98_verification(*, pbt_trials: int = 4000) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_rep = verify_pure_ast_and_zero_dunder_gate(pbt_trials=pbt_trials, seed=20261128)

    seed_spec = (0.1, 0.4, 0.9, 1.6, 2.5, 3.6)
    st_01 = HeatKernelVendiAnalyzer.evaluate(seed_spec, 0.1)
    st_20 = HeatKernelVendiAnalyzer.evaluate(seed_spec, 2.0)
    assert abs(round(st_01.d1_shannon, 6) - 5.957416) <= 1e-6
    assert abs(round(st_01.d2_collision, 6) - 5.917335) <= 1e-6
    assert abs(round(st_20.d1_shannon, 6) - 2.890675) <= 1e-6
    assert abs(round(st_20.d2_collision, 6) - 2.435683) <= 1e-6

    eps = 1e-6
    max_fd_err_d1 = 0.0
    max_fd_err_d2 = 0.0
    for t_probe in (0.05, 0.25, 0.75, 1.5, 3.0):
        sp_mid = HeatKernelVendiAnalyzer.evaluate(seed_spec, t_probe)
        sp_hi = HeatKernelVendiAnalyzer.evaluate(seed_spec, t_probe + eps)
        sp_lo = HeatKernelVendiAnalyzer.evaluate(seed_spec, t_probe - eps)
        fd_d1 = (sp_hi.d1_shannon - sp_lo.d1_shannon) / (2.0 * eps)
        fd_d2 = (sp_hi.d2_collision - sp_lo.d2_collision) / (2.0 * eps)
        max_fd_err_d1 = max(max_fd_err_d1, abs(sp_mid.d1_dt - fd_d1))
        max_fd_err_d2 = max(max_fd_err_d2, abs(sp_mid.d2_dt - fd_d2))
    assert max_fd_err_d1 < 1e-8 and max_fd_err_d2 < 1e-8

    catalog = build_canonical_graph_laplacian_spectra_n8_and_n16()
    n8_d1_peak = HeatKernelVendiAnalyzer.find_ensemble_peak_window(catalog["combinatorial_n8"], order=1)
    n8_d2_peak = HeatKernelVendiAnalyzer.find_ensemble_peak_window(catalog["combinatorial_n8"], order=2)
    n16_d1_peak = HeatKernelVendiAnalyzer.find_ensemble_peak_window(catalog["trace_normalized_n16"], order=1)
    n16_d2_peak = HeatKernelVendiAnalyzer.find_ensemble_peak_window(catalog["trace_normalized_n16"], order=2)

    pairwise_n16 = {
        "P16_vs_K16_d1": HeatKernelVendiAnalyzer.find_pairwise_peak_window(
            catalog["trace_normalized_n16"]["P_16_path"],
            catalog["trace_normalized_n16"]["K_16_complete"],
            order=1,
        ),
        "C16_vs_Q4_d1": HeatKernelVendiAnalyzer.find_pairwise_peak_window(
            catalog["trace_normalized_n16"]["C_16_cycle"],
            catalog["trace_normalized_n16"]["Q_4_hypercube"],
            order=1,
        ),
        "B88_sybil_vs_Q4_d1": HeatKernelVendiAnalyzer.find_pairwise_peak_window(
            catalog["trace_normalized_n16"]["B_8_8_sybil_barbell"],
            catalog["trace_normalized_n16"]["Q_4_hypercube"],
            order=1,
        ),
        "Star16_vs_Zipf16_d1": HeatKernelVendiAnalyzer.find_pairwise_peak_window(
            catalog["trace_normalized_n16"]["S_16_star_hub"],
            catalog["trace_normalized_n16"]["Z_16_zipf_powerlaw"],
            order=1,
        ),
    }

    trt_rep = run_trt775e62b6_dualtier_ast_hash_benchmark()
    ast_rep = run_konu4_ast_showcase_and_stealth_sybil_heat_benchmark()

    deriv_ok = 1 if (max_fd_err_d1 < 1e-8 and max_fd_err_d2 < 1e-8 and abs(n16_d1_peak["first_deriv_at_t_star"]) < 1e-8) else 0
    trt_ok = 1 if (trt_rep["canonical_alpha_defuse_recall"] == 1.0 and trt_rep["distinct_operator_false_positives"] == 0) else 0
    vendi_pct = 99 if ast_rep["vendi_vs1_diverse_12op"] >= 3.0 else 50
    peak_pct = 99 if (n16_d1_peak["second_deriv_at_t_star"] < 0.0 and ast_rep["peak_vs_short_time_gain_ratio"] > 2.5) else 50
    safety_pct = 100 if (gate_rep["dunders_invoked"] == 0 and gate_rep["floor_div_nodes"] == 0) else 0

    live_gate_bps = konu4_heat_vendi_peak_time_gate_bps(deriv_ok, trt_ok, vendi_pct, peak_pct, safety_pct)
    assert live_gate_bps == 34920

    report: Dict[str, Any] = {
        "work_item_id": WORK_ITEM_ID,
        "upstream_seed_id": UPSTREAM_SEED_ID,
        "package_code": PACKAGE_CODE,
        "topic_id": TOPIC_ID,
        "module_version": MODULE_VERSION,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
        "builds_on": ["BLG-BF595DAC", "BLG-D4A9869E", "BLG-DC5842AF", "BLG-81F11F44", "BLG-DCA85F47"],
        "discussion_answered": trt_rep,
        "seed_k10_anchor_parity": {
            "t_0_1": {
                "d1_shannon": round(st_01.d1_shannon, 6),
                "d1_dt": round(st_01.d1_dt, 6),
                "d2_collision": round(st_01.d2_collision, 6),
                "d2_dt": round(st_01.d2_dt, 6),
            },
            "t_2_0": {
                "d1_shannon": round(st_20.d1_shannon, 6),
                "d1_dt": round(st_20.d1_dt, 6),
                "d2_collision": round(st_20.d2_collision, 6),
                "d2_dt": round(st_20.d2_dt, 6),
            },
            "max_fd_abs_error_d1": max_fd_err_d1,
            "max_fd_abs_error_d2": max_fd_err_d2,
        },
        "n8_combinatorial_peak_window": {"order1_shannon": n8_d1_peak, "order2_collision": n8_d2_peak},
        "n16_trace_normalized_peak_window": {"order1_shannon": n16_d1_peak, "order2_collision": n16_d2_peak},
        "pairwise_n16_peak_windows": pairwise_n16,
        "konu4_ast_showcase_and_sybil_discrimination": ast_rep,
        "pure_ast_zero_dunder_gate": gate_rep,
        "live_gate_inputs": [deriv_ok, trt_ok, vendi_pct, peak_pct, safety_pct],
        "live_gate_score_bps": live_gate_bps,
        "marginal_api_cost_usd": "0.0000 USD",
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }
    canon_json = json.dumps(report, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36(canon_json)
    report["merkle_sha256"] = hashlib.sha256(b"\x00" + canon_json.encode("utf-8")).hexdigest()
    return report


def export_sarif_report(rep: Mapping[str, Any]) -> Dict[str, Any]:
    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSchemaUri": "https://json.schemastore.org/sarif-2.1.0.json",
            "workItemId": WORK_ITEM_ID,
            "packageCode": PACKAGE_CODE,
            "merkleSha256": rep["merkle_sha256"],
            "liveGateScoreBps": rep["live_gate_score_bps"],
            "kural3ZeroChr36": True,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "proofgate-heat-vendi-peak-time-gate",
                        "version": MODULE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": [
                            {
                                "id": "PG-HVENDI-001",
                                "name": "HeatKernelPeakWindowSybilBottleneck",
                                "shortDescription": {
                                    "text": "Detects stealth Sybil AST clusters at exact peak-discrimination diffusion scale t*"
                                },
                            },
                            {
                                "id": "PG-ASTSHA-775",
                                "name": "CanonicalAlphaDefUseDuplicateOperator",
                                "shortDescription": {
                                    "text": "Detects alpha-renamed, dead-param, or commutative duplicate AST operators (TRT-775E62B6)"
                                },
                            },
                        ],
                    }
                },
                "results": [],
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc))
    return sarif_doc


def main_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-heat-vendi-peak-time-gate",
        description="ProofGate & KONU-4 Heat-Kernel Spectral Vendi dD/dt & Peak Window (t*) Verifier",
    )
    parser.add_argument("--json-out", default=None)
    parser.add_argument("--sarif-out", default=None)
    args = parser.parse_args(argv)
    rep = run_full_is_amulayi_596c98_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(txt)
    if args.json_out:
        pj = pathlib.Path(args.json_out)
        pj.parent.mkdir(parents=True, exist_ok=True)
        pj.write_text(txt, encoding="utf-8")
    if args.sarif_out:
        stxt = json.dumps(export_sarif_report(rep), indent=2, sort_keys=True)
        assert_kural3_zero_chr36(stxt)
        ps = pathlib.Path(args.sarif_out)
        ps.parent.mkdir(parents=True, exist_ok=True)
        ps.write_text(stxt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli())
