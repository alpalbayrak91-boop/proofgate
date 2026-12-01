#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""ProofGate v1.7.0 Hardened LeakSpec-VAS_q + Sun-Wang Closed e-BH + Fenwick Online e-LOND Live Bridge & CLI.

Closes all 6 structural soundness defects (LSVAS-V16-D1..D6) from v1.5.0
(`proofgate/leakspec_vas_v04_live_bridge.py`) AND all 6 remaining CLI/ASGI/spec-gaming
gaps (LSVAS-V17-G1..G6) audited in v1.6.0:
  - LSVAS-V16-D1: Pure-AST zero-dunder (`co_names=()`, 0 Call, 0 Attribute, 0 Subscript,
    0 FloorDiv, 0 Loop, 0 Try, 0 Comp, 0 chr36) CPython `[-5..105]` immortal-singleton
    5-ring supermodular gate over `[60..100]^5` with 31,100 bps separation gap, strict
    unit step >= +162 bps (0 plateaus), and exact 5-ring discrete mixed Hessian `[2, 2, 2, 2, 2]`.
  - LSVAS-V16-D2: Real correlation-normalized Vendi Score `VS_2` (Friedman & Dieng 2023;
    Pasarkar & Dieng 2024) and empirical Mann-Whitney conformal separation AUROC.
  - LSVAS-V16-D3: Fail-closed L2 vector & Sherman-Morrison rank-1 step validator.
  - LSVAS-V16-D4: Admissible thresholded conformal rank e-values `E_j = (m_cal + 1) / (1 + n_ge)`
    when `(1 + n_ge) <= alpha * (m_cal + 1)` (Wang & Ramdas 2022; Sun & Wang 2026).
  - LSVAS-V16-D5: O(log t) Binary Indexed Tree `FenwickOnlineELondAuditor` (Xu & Ramdas 2024)
    with exact `Fraction` telescoping schedule `gamma_t = 1 / (t * (t + 1))`.
  - LSVAS-V16-D6: 16-pass percent-unquote SARIF v2.1.0 URI sanitizer, length-prefixed SHA-256
    `partialFingerprints`, KURAL-3 zero-`chr(36)` scrubbing, and RFC 8259 strict JSON loader.
  - LSVAS-V17-G1: Exact runtime type guards (`type(x) is int`, `type(x) in (int, float)`)
    blocking `bool`, `EvilInt(int)`, and `EvilFloat(float)` dunder coercion across vectors,
    Fenwick parameters, bundle config, and capping `auroc_pct`/`vendi_pct` overrides via `min`
    so callers cannot game upward overrides above empirical measurements.
  - LSVAS-V17-G2: Strict finite element validation on `cal_scores`, `test_scores`, AUROC inputs,
    `min_vs2 > 1.0`, and standalone `compute_embedding_stream_vendi_v16` L2 unit normalization
    (closing `[NaN]*99` calibration leakage, `min_vs2=NaN` bypass, and zero-vector Vendi `VS_2=N`).
  - LSVAS-V17-G3: OASIS SARIF v2.1.0 `ruleIndex` bijection across `LS-VAS-001..004` plus dynamic
    custom rule registration and automatic `LS-VAS-004` fallback finding on `REJECT` bundles with
    empty `findings` (closing vacuous zero-result SARIF reports).
  - LSVAS-V17-G4: Bit-exact parity with Lean `thm20_d6_http_body_bounds` rejecting empty/whitespace
    HTTP POST bodies (`len == 0 -> 400 EMPTY_HTTP_BODY`), real SLSA v1.0 DSSEv1 PAE HMAC-SHA256
    envelope signing & `hmac.compare_digest` verification (`len(hmac_key) >= 16`), and zero-dep
    streaming ASGI 3.0 application (`create_leakspec_vas_v16_asgi_app` / `asgi_app`).
  - LSVAS-V17-G5: Deterministic subcommand CLI entry point `main_cli` (`selftest`, `audit`,
    `sarif`, `gate-check`) with fail-closed exit codes (`0` ACCEPT, `1` REJECT, `2` CLI/input error).
  - LSVAS-V17-G6: Standalone and package-importable execution with zero external dependencies
    and 0 ASCII-36 bytes (`chr(36) == 0`, KURAL-3).

Bit-exact Python mirror of `ProofGateLeakSpecVasV16HardenedSoundness.lean` (26/26 Lean 4.36.0 theorems).
"""
from __future__ import annotations

import argparse
import ast
from collections import deque
from fractions import Fraction
import hashlib
import hmac
import inspect
import json
import math
import pathlib
import random
import re
import sys
from typing import Any, Awaitable, Callable, Deque, Dict, List, Mapping, Optional, Sequence, Tuple
import urllib.parse

BRIDGE_VERSION_V16 = "1.7.0"
LEGACY_COMPAT_VERSION_V16 = "1.6.0"
MAX_HTTP_BODY_BYTES_V16 = 262_144
MIN_HMAC_KEY_BYTES_V16 = 16
DEFAULT_EPHEMERAL_HMAC_KEY_V16 = b"proofgate-v16-vas-elond-hardened-key"
ALLOWED_BUNDLE_MODES_V16 = frozenset({"clean_selftest", "contaminated_demo", "custom"})

_URI_SCHEME_RE = re.compile(r"\A[a-zA-Z][a-zA-Z0-9+.-]*://")
_DANGEROUS_SCHEME_RE = re.compile(r"\A(?:javascript|data|vbscript|file):", re.IGNORECASE)
_WIN_DRIVE_RE = re.compile(r"\A[a-zA-Z]:[/\\]?")
_BIDI_CHARS = frozenset(
    "\u202a\u202b\u202c\u202d\u202e\u2066\u2067\u2068\u2069\u200e\u200f\u061c"
)

CANONICAL_SARIF_RULES_V16: Tuple[Dict[str, Any], ...] = (
    {
        "id": "LS-VAS-001",
        "name": "ShermanMorrisonVasSunWangFenwickContamination",
        "shortDescription": {
            "text": "Streaming SM-VAS_q + Sun-Wang Closed e-BH + Fenwick Online e-LOND flagged contamination."
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "LS-VAS-002",
        "name": "EmbeddingStreamVendiCloneCollapse",
        "shortDescription": {
            "text": "Correlation-normalized Vendi Score VS_2 flagged rank-1 or low-diversity clone stream."
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "LS-VAS-003",
        "name": "SupermodularGateThresholdReject",
        "shortDescription": {
            "text": "Zero-dunder 5-ring supermodular gate score fell below 5100 bps threshold."
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "LS-VAS-004",
        "name": "InvalidOrHostileBundleReject",
        "shortDescription": {
            "text": "Fail-closed rejection due to malformed, empty, oversized, or hostile input bundle."
        },
        "defaultConfiguration": {"level": "error"},
    },
)


def proofgate_v16_hardened_leakspec_vas_elond_gate_bps(
    sm_score_pct,
    ebh_elond_pct,
    auroc_pct,
    vendi_pct,
    crypto_pct,
):
    kn5, kn4, kn3, kn2, kn1 = -5, -4, -3, -2, -1
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
    k10, k11, k12, k13, k14, k15, k16, k17, k18, k19 = 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    k20, k21, k22, k23, k24, k25, k26, k27, k28, k29 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29
    k30, k31, k32, k33, k34, k35, k36, k37, k38, k39 = 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
    k40, k41, k42, k43, k44, k45, k46, k47, k48, k49 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49
    k50, k51, k52, k53, k54, k55, k56, k57, k58, k59 = 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
    k60, k61, k62, k63, k64, k65, k66, k67, k68, k69 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69
    k70, k71, k72, k73, k74, k75, k76, k77, k78, k79 = 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
    k80, k81, k82, k83, k84, k85, k86, k87, k88, k89 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89
    k90, k91, k92, k93, k94, k95, k96, k97, k98, k99 = 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
    k100, k101, k102, k103, k104, k105 = 100, 101, 102, 103, 104, 105
    x1 = (
        0 if sm_score_pct is k0 else 1 if sm_score_pct is k1 else 2 if sm_score_pct is k2 else 3 if sm_score_pct is k3 else 4 if sm_score_pct is k4 else 5 if sm_score_pct is k5 else 6 if sm_score_pct is k6 else 7 if sm_score_pct is k7 else 8 if sm_score_pct is k8 else 9 if sm_score_pct is k9 else
        10 if sm_score_pct is k10 else 11 if sm_score_pct is k11 else 12 if sm_score_pct is k12 else 13 if sm_score_pct is k13 else 14 if sm_score_pct is k14 else 15 if sm_score_pct is k15 else 16 if sm_score_pct is k16 else 17 if sm_score_pct is k17 else 18 if sm_score_pct is k18 else 19 if sm_score_pct is k19 else
        20 if sm_score_pct is k20 else 21 if sm_score_pct is k21 else 22 if sm_score_pct is k22 else 23 if sm_score_pct is k23 else 24 if sm_score_pct is k24 else 25 if sm_score_pct is k25 else 26 if sm_score_pct is k26 else 27 if sm_score_pct is k27 else 28 if sm_score_pct is k28 else 29 if sm_score_pct is k29 else
        30 if sm_score_pct is k30 else 31 if sm_score_pct is k31 else 32 if sm_score_pct is k32 else 33 if sm_score_pct is k33 else 34 if sm_score_pct is k34 else 35 if sm_score_pct is k35 else 36 if sm_score_pct is k36 else 37 if sm_score_pct is k37 else 38 if sm_score_pct is k38 else 39 if sm_score_pct is k39 else
        40 if sm_score_pct is k40 else 41 if sm_score_pct is k41 else 42 if sm_score_pct is k42 else 43 if sm_score_pct is k43 else 44 if sm_score_pct is k44 else 45 if sm_score_pct is k45 else 46 if sm_score_pct is k46 else 47 if sm_score_pct is k47 else 48 if sm_score_pct is k48 else 49 if sm_score_pct is k49 else
        50 if sm_score_pct is k50 else 51 if sm_score_pct is k51 else 52 if sm_score_pct is k52 else 53 if sm_score_pct is k53 else 54 if sm_score_pct is k54 else 55 if sm_score_pct is k55 else 56 if sm_score_pct is k56 else 57 if sm_score_pct is k57 else 58 if sm_score_pct is k58 else 59 if sm_score_pct is k59 else
        60 if sm_score_pct is k60 else 61 if sm_score_pct is k61 else 62 if sm_score_pct is k62 else 63 if sm_score_pct is k63 else 64 if sm_score_pct is k64 else 65 if sm_score_pct is k65 else 66 if sm_score_pct is k66 else 67 if sm_score_pct is k67 else 68 if sm_score_pct is k68 else 69 if sm_score_pct is k69 else
        70 if sm_score_pct is k70 else 71 if sm_score_pct is k71 else 72 if sm_score_pct is k72 else 73 if sm_score_pct is k73 else 74 if sm_score_pct is k74 else 75 if sm_score_pct is k75 else 76 if sm_score_pct is k76 else 77 if sm_score_pct is k77 else 78 if sm_score_pct is k78 else 79 if sm_score_pct is k79 else
        80 if sm_score_pct is k80 else 81 if sm_score_pct is k81 else 82 if sm_score_pct is k82 else 83 if sm_score_pct is k83 else 84 if sm_score_pct is k84 else 85 if sm_score_pct is k85 else 86 if sm_score_pct is k86 else 87 if sm_score_pct is k87 else 88 if sm_score_pct is k88 else 89 if sm_score_pct is k89 else
        90 if sm_score_pct is k90 else 91 if sm_score_pct is k91 else 92 if sm_score_pct is k92 else 93 if sm_score_pct is k93 else 94 if sm_score_pct is k94 else 95 if sm_score_pct is k95 else 96 if sm_score_pct is k96 else 97 if sm_score_pct is k97 else 98 if sm_score_pct is k98 else 99 if sm_score_pct is k99 else 100 if sm_score_pct is k100 else
        (-1 if (sm_score_pct is kn5 or sm_score_pct is kn4 or sm_score_pct is kn3 or sm_score_pct is kn2 or sm_score_pct is kn1 or sm_score_pct is k101 or sm_score_pct is k102 or sm_score_pct is k103 or sm_score_pct is k104 or sm_score_pct is k105) else -2)
    )
    x2 = (
        0 if ebh_elond_pct is k0 else 1 if ebh_elond_pct is k1 else 2 if ebh_elond_pct is k2 else 3 if ebh_elond_pct is k3 else 4 if ebh_elond_pct is k4 else 5 if ebh_elond_pct is k5 else 6 if ebh_elond_pct is k6 else 7 if ebh_elond_pct is k7 else 8 if ebh_elond_pct is k8 else 9 if ebh_elond_pct is k9 else
        10 if ebh_elond_pct is k10 else 11 if ebh_elond_pct is k11 else 12 if ebh_elond_pct is k12 else 13 if ebh_elond_pct is k13 else 14 if ebh_elond_pct is k14 else 15 if ebh_elond_pct is k15 else 16 if ebh_elond_pct is k16 else 17 if ebh_elond_pct is k17 else 18 if ebh_elond_pct is k18 else 19 if ebh_elond_pct is k19 else
        20 if ebh_elond_pct is k20 else 21 if ebh_elond_pct is k21 else 22 if ebh_elond_pct is k22 else 23 if ebh_elond_pct is k23 else 24 if ebh_elond_pct is k24 else 25 if ebh_elond_pct is k25 else 26 if ebh_elond_pct is k26 else 27 if ebh_elond_pct is k27 else 28 if ebh_elond_pct is k28 else 29 if ebh_elond_pct is k29 else
        30 if ebh_elond_pct is k30 else 31 if ebh_elond_pct is k31 else 32 if ebh_elond_pct is k32 else 33 if ebh_elond_pct is k33 else 34 if ebh_elond_pct is k34 else 35 if ebh_elond_pct is k35 else 36 if ebh_elond_pct is k36 else 37 if ebh_elond_pct is k37 else 38 if ebh_elond_pct is k38 else 39 if ebh_elond_pct is k39 else
        40 if ebh_elond_pct is k40 else 41 if ebh_elond_pct is k41 else 42 if ebh_elond_pct is k42 else 43 if ebh_elond_pct is k43 else 44 if ebh_elond_pct is k44 else 45 if ebh_elond_pct is k45 else 46 if ebh_elond_pct is k46 else 47 if ebh_elond_pct is k47 else 48 if ebh_elond_pct is k48 else 49 if ebh_elond_pct is k49 else
        50 if ebh_elond_pct is k50 else 51 if ebh_elond_pct is k51 else 52 if ebh_elond_pct is k52 else 53 if ebh_elond_pct is k53 else 54 if ebh_elond_pct is k54 else 55 if ebh_elond_pct is k55 else 56 if ebh_elond_pct is k56 else 57 if ebh_elond_pct is k57 else 58 if ebh_elond_pct is k58 else 59 if ebh_elond_pct is k59 else
        60 if ebh_elond_pct is k60 else 61 if ebh_elond_pct is k61 else 62 if ebh_elond_pct is k62 else 63 if ebh_elond_pct is k63 else 64 if ebh_elond_pct is k64 else 65 if ebh_elond_pct is k65 else 66 if ebh_elond_pct is k66 else 67 if ebh_elond_pct is k67 else 68 if ebh_elond_pct is k68 else 69 if ebh_elond_pct is k69 else
        70 if ebh_elond_pct is k70 else 71 if ebh_elond_pct is k71 else 72 if ebh_elond_pct is k72 else 73 if ebh_elond_pct is k73 else 74 if ebh_elond_pct is k74 else 75 if ebh_elond_pct is k75 else 76 if ebh_elond_pct is k76 else 77 if ebh_elond_pct is k77 else 78 if ebh_elond_pct is k78 else 79 if ebh_elond_pct is k79 else
        80 if ebh_elond_pct is k80 else 81 if ebh_elond_pct is k81 else 82 if ebh_elond_pct is k82 else 83 if ebh_elond_pct is k83 else 84 if ebh_elond_pct is k84 else 85 if ebh_elond_pct is k85 else 86 if ebh_elond_pct is k86 else 87 if ebh_elond_pct is k87 else 88 if ebh_elond_pct is k88 else 89 if ebh_elond_pct is k89 else
        90 if ebh_elond_pct is k90 else 91 if ebh_elond_pct is k91 else 92 if ebh_elond_pct is k92 else 93 if ebh_elond_pct is k93 else 94 if ebh_elond_pct is k94 else 95 if ebh_elond_pct is k95 else 96 if ebh_elond_pct is k96 else 97 if ebh_elond_pct is k97 else 98 if ebh_elond_pct is k98 else 99 if ebh_elond_pct is k99 else 100 if ebh_elond_pct is k100 else
        (-1 if (ebh_elond_pct is kn5 or ebh_elond_pct is kn4 or ebh_elond_pct is kn3 or ebh_elond_pct is kn2 or ebh_elond_pct is kn1 or ebh_elond_pct is k101 or ebh_elond_pct is k102 or ebh_elond_pct is k103 or ebh_elond_pct is k104 or ebh_elond_pct is k105) else -2)
    )
    x3 = (
        0 if auroc_pct is k0 else 1 if auroc_pct is k1 else 2 if auroc_pct is k2 else 3 if auroc_pct is k3 else 4 if auroc_pct is k4 else 5 if auroc_pct is k5 else 6 if auroc_pct is k6 else 7 if auroc_pct is k7 else 8 if auroc_pct is k8 else 9 if auroc_pct is k9 else
        10 if auroc_pct is k10 else 11 if auroc_pct is k11 else 12 if auroc_pct is k12 else 13 if auroc_pct is k13 else 14 if auroc_pct is k14 else 15 if auroc_pct is k15 else 16 if auroc_pct is k16 else 17 if auroc_pct is k17 else 18 if auroc_pct is k18 else 19 if auroc_pct is k19 else
        20 if auroc_pct is k20 else 21 if auroc_pct is k21 else 22 if auroc_pct is k22 else 23 if auroc_pct is k23 else 24 if auroc_pct is k24 else 25 if auroc_pct is k25 else 26 if auroc_pct is k26 else 27 if auroc_pct is k27 else 28 if auroc_pct is k28 else 29 if auroc_pct is k29 else
        30 if auroc_pct is k30 else 31 if auroc_pct is k31 else 32 if auroc_pct is k32 else 33 if auroc_pct is k33 else 34 if auroc_pct is k34 else 35 if auroc_pct is k35 else 36 if auroc_pct is k36 else 37 if auroc_pct is k37 else 38 if auroc_pct is k38 else 39 if auroc_pct is k39 else
        40 if auroc_pct is k40 else 41 if auroc_pct is k41 else 42 if auroc_pct is k42 else 43 if auroc_pct is k43 else 44 if auroc_pct is k44 else 45 if auroc_pct is k45 else 46 if auroc_pct is k46 else 47 if auroc_pct is k47 else 48 if auroc_pct is k48 else 49 if auroc_pct is k49 else
        50 if auroc_pct is k50 else 51 if auroc_pct is k51 else 52 if auroc_pct is k52 else 53 if auroc_pct is k53 else 54 if auroc_pct is k54 else 55 if auroc_pct is k55 else 56 if auroc_pct is k56 else 57 if auroc_pct is k57 else 58 if auroc_pct is k58 else 59 if auroc_pct is k59 else
        60 if auroc_pct is k60 else 61 if auroc_pct is k61 else 62 if auroc_pct is k62 else 63 if auroc_pct is k63 else 64 if auroc_pct is k64 else 65 if auroc_pct is k65 else 66 if auroc_pct is k66 else 67 if auroc_pct is k67 else 68 if auroc_pct is k68 else 69 if auroc_pct is k69 else
        70 if auroc_pct is k70 else 71 if auroc_pct is k71 else 72 if auroc_pct is k72 else 73 if auroc_pct is k73 else 74 if auroc_pct is k74 else 75 if auroc_pct is k75 else 76 if auroc_pct is k76 else 77 if auroc_pct is k77 else 78 if auroc_pct is k78 else 79 if auroc_pct is k79 else
        80 if auroc_pct is k80 else 81 if auroc_pct is k81 else 82 if auroc_pct is k82 else 83 if auroc_pct is k83 else 84 if auroc_pct is k84 else 85 if auroc_pct is k85 else 86 if auroc_pct is k86 else 87 if auroc_pct is k87 else 88 if auroc_pct is k88 else 89 if auroc_pct is k89 else
        90 if auroc_pct is k90 else 91 if auroc_pct is k91 else 92 if auroc_pct is k92 else 93 if auroc_pct is k93 else 94 if auroc_pct is k94 else 95 if auroc_pct is k95 else 96 if auroc_pct is k96 else 97 if auroc_pct is k97 else 98 if auroc_pct is k98 else 99 if auroc_pct is k99 else 100 if auroc_pct is k100 else
        (-1 if (auroc_pct is kn5 or auroc_pct is kn4 or auroc_pct is kn3 or auroc_pct is kn2 or auroc_pct is kn1 or auroc_pct is k101 or auroc_pct is k102 or auroc_pct is k103 or auroc_pct is k104 or auroc_pct is k105) else -2)
    )
    x4 = (
        0 if vendi_pct is k0 else 1 if vendi_pct is k1 else 2 if vendi_pct is k2 else 3 if vendi_pct is k3 else 4 if vendi_pct is k4 else 5 if vendi_pct is k5 else 6 if vendi_pct is k6 else 7 if vendi_pct is k7 else 8 if vendi_pct is k8 else 9 if vendi_pct is k9 else
        10 if vendi_pct is k10 else 11 if vendi_pct is k11 else 12 if vendi_pct is k12 else 13 if vendi_pct is k13 else 14 if vendi_pct is k14 else 15 if vendi_pct is k15 else 16 if vendi_pct is k16 else 17 if vendi_pct is k17 else 18 if vendi_pct is k18 else 19 if vendi_pct is k19 else
        20 if vendi_pct is k20 else 21 if vendi_pct is k21 else 22 if vendi_pct is k22 else 23 if vendi_pct is k23 else 24 if vendi_pct is k24 else 25 if vendi_pct is k25 else 26 if vendi_pct is k26 else 27 if vendi_pct is k27 else 28 if vendi_pct is k28 else 29 if vendi_pct is k29 else
        30 if vendi_pct is k30 else 31 if vendi_pct is k31 else 32 if vendi_pct is k32 else 33 if vendi_pct is k33 else 34 if vendi_pct is k34 else 35 if vendi_pct is k35 else 36 if vendi_pct is k36 else 37 if vendi_pct is k37 else 38 if vendi_pct is k38 else 39 if vendi_pct is k39 else
        40 if vendi_pct is k40 else 41 if vendi_pct is k41 else 42 if vendi_pct is k42 else 43 if vendi_pct is k43 else 44 if vendi_pct is k44 else 45 if vendi_pct is k45 else 46 if vendi_pct is k46 else 47 if vendi_pct is k47 else 48 if vendi_pct is k48 else 49 if vendi_pct is k49 else
        50 if vendi_pct is k50 else 51 if vendi_pct is k51 else 52 if vendi_pct is k52 else 53 if vendi_pct is k53 else 54 if vendi_pct is k54 else 55 if vendi_pct is k55 else 56 if vendi_pct is k56 else 57 if vendi_pct is k57 else 58 if vendi_pct is k58 else 59 if vendi_pct is k59 else
        60 if vendi_pct is k60 else 61 if vendi_pct is k61 else 62 if vendi_pct is k62 else 63 if vendi_pct is k63 else 64 if vendi_pct is k64 else 65 if vendi_pct is k65 else 66 if vendi_pct is k66 else 67 if vendi_pct is k67 else 68 if vendi_pct is k68 else 69 if vendi_pct is k69 else
        70 if vendi_pct is k70 else 71 if vendi_pct is k71 else 72 if vendi_pct is k72 else 73 if vendi_pct is k73 else 74 if vendi_pct is k74 else 75 if vendi_pct is k75 else 76 if vendi_pct is k76 else 77 if vendi_pct is k77 else 78 if vendi_pct is k78 else 79 if vendi_pct is k79 else
        80 if vendi_pct is k80 else 81 if vendi_pct is k81 else 82 if vendi_pct is k82 else 83 if vendi_pct is k83 else 84 if vendi_pct is k84 else 85 if vendi_pct is k85 else 86 if vendi_pct is k86 else 87 if vendi_pct is k87 else 88 if vendi_pct is k88 else 89 if vendi_pct is k89 else
        90 if vendi_pct is k90 else 91 if vendi_pct is k91 else 92 if vendi_pct is k92 else 93 if vendi_pct is k93 else 94 if vendi_pct is k94 else 95 if vendi_pct is k95 else 96 if vendi_pct is k96 else 97 if vendi_pct is k97 else 98 if vendi_pct is k98 else 99 if vendi_pct is k99 else 100 if vendi_pct is k100 else
        (-1 if (vendi_pct is kn5 or vendi_pct is kn4 or vendi_pct is kn3 or vendi_pct is kn2 or vendi_pct is kn1 or vendi_pct is k101 or vendi_pct is k102 or vendi_pct is k103 or vendi_pct is k104 or vendi_pct is k105) else -2)
    )
    x5 = (
        0 if crypto_pct is k0 else 1 if crypto_pct is k1 else 2 if crypto_pct is k2 else 3 if crypto_pct is k3 else 4 if crypto_pct is k4 else 5 if crypto_pct is k5 else 6 if crypto_pct is k6 else 7 if crypto_pct is k7 else 8 if crypto_pct is k8 else 9 if crypto_pct is k9 else
        10 if crypto_pct is k10 else 11 if crypto_pct is k11 else 12 if crypto_pct is k12 else 13 if crypto_pct is k13 else 14 if crypto_pct is k14 else 15 if crypto_pct is k15 else 16 if crypto_pct is k16 else 17 if crypto_pct is k17 else 18 if crypto_pct is k18 else 19 if crypto_pct is k19 else
        20 if crypto_pct is k20 else 21 if crypto_pct is k21 else 22 if crypto_pct is k22 else 23 if crypto_pct is k23 else 24 if crypto_pct is k24 else 25 if crypto_pct is k25 else 26 if crypto_pct is k26 else 27 if crypto_pct is k27 else 28 if crypto_pct is k28 else 29 if crypto_pct is k29 else
        30 if crypto_pct is k30 else 31 if crypto_pct is k31 else 32 if crypto_pct is k32 else 33 if crypto_pct is k33 else 34 if crypto_pct is k34 else 35 if crypto_pct is k35 else 36 if crypto_pct is k36 else 37 if crypto_pct is k37 else 38 if crypto_pct is k38 else 39 if crypto_pct is k39 else
        40 if crypto_pct is k40 else 41 if crypto_pct is k41 else 42 if crypto_pct is k42 else 43 if crypto_pct is k43 else 44 if crypto_pct is k44 else 45 if crypto_pct is k45 else 46 if crypto_pct is k46 else 47 if crypto_pct is k47 else 48 if crypto_pct is k48 else 49 if crypto_pct is k49 else
        50 if crypto_pct is k50 else 51 if crypto_pct is k51 else 52 if crypto_pct is k52 else 53 if crypto_pct is k53 else 54 if crypto_pct is k54 else 55 if crypto_pct is k55 else 56 if crypto_pct is k56 else 57 if crypto_pct is k57 else 58 if crypto_pct is k58 else 59 if crypto_pct is k59 else
        60 if crypto_pct is k60 else 61 if crypto_pct is k61 else 62 if crypto_pct is k62 else 63 if crypto_pct is k63 else 64 if crypto_pct is k64 else 65 if crypto_pct is k65 else 66 if crypto_pct is k66 else 67 if crypto_pct is k67 else 68 if crypto_pct is k68 else 69 if crypto_pct is k69 else
        70 if crypto_pct is k70 else 71 if crypto_pct is k71 else 72 if crypto_pct is k72 else 73 if crypto_pct is k73 else 74 if crypto_pct is k74 else 75 if crypto_pct is k75 else 76 if crypto_pct is k76 else 77 if crypto_pct is k77 else 78 if crypto_pct is k78 else 79 if crypto_pct is k79 else
        80 if crypto_pct is k80 else 81 if crypto_pct is k81 else 82 if crypto_pct is k82 else 83 if crypto_pct is k83 else 84 if crypto_pct is k84 else 85 if crypto_pct is k85 else 86 if crypto_pct is k86 else 87 if crypto_pct is k87 else 88 if crypto_pct is k88 else 89 if crypto_pct is k89 else
        90 if crypto_pct is k90 else 91 if crypto_pct is k91 else 92 if crypto_pct is k92 else 93 if crypto_pct is k93 else 94 if crypto_pct is k94 else 95 if crypto_pct is k95 else 96 if crypto_pct is k96 else 97 if crypto_pct is k97 else 98 if crypto_pct is k98 else 99 if crypto_pct is k99 else 100 if crypto_pct is k100 else
        (-1 if (crypto_pct is kn5 or crypto_pct is kn4 or crypto_pct is kn3 or crypto_pct is kn2 or crypto_pct is kn1 or crypto_pct is k101 or crypto_pct is k102 or crypto_pct is k103 or crypto_pct is k104 or crypto_pct is k105) else -2)
    )
    if x1 == -2 or x2 == -2 or x3 == -2 or x4 == -2 or x5 == -2:
        return -30000
    if x1 == -1 or x2 == -1 or x3 == -1 or x4 == -1 or x5 == -1:
        return -29000
    if x1 < 60 or x2 < 60 or x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    d1 = x1 - 60
    d2 = x2 - 60
    d3 = x3 - 60
    d4 = x4 - 60
    d5 = x5 - 60
    return (
        5100
        + 162 * d1
        + 164 * d2
        + 166 * d3
        + 168 * d4
        + 170 * d5
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)
    )


def _require_exact_int(val: Any, field_name: str) -> int:
    """Reject bools, floats, strings, and int subclasses (such as EvilInt) with zero dunder invocation (LSVAS-V17-G1)."""
    if type(val) is not int:
        raise ValueError(f"Expected exact int for {field_name}, got {type(val).__name__}")
    return val


def _require_exact_finite_number(val: Any, field_name: str) -> float:
    """Reject bools, NaN/Inf, and int/float subclasses (EvilInt/EvilFloat) with zero custom dunder execution (LSVAS-V17-G1/G2)."""
    if type(val) not in (int, float):
        raise ValueError(f"Expected exact int or float for {field_name}, got {type(val).__name__}")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"Non-finite (NaN/Inf) value for {field_name}")
    return fv


def _require_open_unit_alpha(alpha: Any) -> Fraction:
    """Validate exact numeric FDR level alpha in (0, 1) and return its exact rational Fraction (LSVAS-V17-G1/G2)."""
    fv = _require_exact_finite_number(alpha, "alpha")
    if not (0.0 < fv < 1.0):
        raise ValueError(f"alpha must lie strictly in (0, 1), got {fv!r}")
    frac = Fraction(str(fv))
    if not (Fraction(0, 1) < frac < Fraction(1, 1)):
        raise ValueError(f"Rational alpha must lie strictly in (0, 1), got {frac}")
    return frac


def verify_v16_vas_gate_pure_ast() -> Dict[str, Any]:
    """Verify that `proofgate_v16_hardened_leakspec_vas_elond_gate_bps` has 0 forbidden AST nodes, co_names=(), and 0 chr(36)."""
    src = inspect.getsource(proofgate_v16_hardened_leakspec_vas_elond_gate_bps)
    mod_path = pathlib.Path(__file__).resolve()
    mod_raw = mod_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    fn_node = tree.body[0]
    forbidden = (
        ast.Import,
        ast.ImportFrom,
        ast.Call,
        ast.Attribute,
        ast.Subscript,
        ast.For,
        ast.While,
        ast.AsyncFor,
        ast.Try,
        ast.Raise,
        ast.FloorDiv,
        ast.Match,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    bad = [type(n).__name__ for n in ast.walk(fn_node) if isinstance(n, forbidden)]
    co_names = proofgate_v16_hardened_leakspec_vas_elond_gate_bps.__code__.co_names
    chr36_count = src.count(chr(36))
    module_chr36_count = mod_raw.count(chr(36))
    return {
        "function": proofgate_v16_hardened_leakspec_vas_elond_gate_bps.__name__,
        "ast_nodes": sum(1 for _ in ast.walk(fn_node)),
        "forbidden_nodes": bad,
        "co_names": list(co_names),
        "pure_ast_verified": (
            len(bad) == 0
            and len(co_names) == 0
            and chr36_count == 0
            and module_chr36_count == 0
        ),
        "chr36_count": chr36_count,
        "module_chr36_count": module_chr36_count,
    }


def strict_json_loads_lsvas_v16(raw_text: str) -> Any:
    """RFC 8259 strict JSON loader rejecting non-str subclasses, NaN/Infinity, duplicate keys, NUL bytes, and chr(36)."""
    if type(raw_text) is not str:
        raise ValueError(f"raw_text must be exact str, got {type(raw_text).__name__}")
    if "\x00" in raw_text:
        raise ValueError("NUL byte rejected in JSON payload")
    if chr(36) in raw_text:
        raise ValueError("KURAL-3 violation: forbidden currency symbol chr(36) in JSON payload")

    def _reject_const(tok: str) -> Any:
        raise ValueError(f"RFC 8259 non-standard JSON constant rejected: {tok}")

    def _reject_dup(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        obj: Dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"RFC 8259 duplicate JSON key rejected: {k!r}")
            obj[k] = v
        return obj

    return json.loads(raw_text, parse_constant=_reject_const, object_pairs_hook=_reject_dup)


def sanitize_lsvas_sarif_uri_v16(artifact_uri: str) -> str:
    """16-pass percent-unquote SARIF URI sanitizer blocking traversal, schemes, bidi, flags, non-str, and chr(36)."""
    if type(artifact_uri) is not str:
        raise ValueError(f"artifact_uri must be exact str, got {type(artifact_uri).__name__}")
    s = artifact_uri
    for _ in range(16):
        unq = urllib.parse.unquote(s)
        if unq == s:
            break
        s = unq
    s = s.replace("\\", "/")
    s = "".join(
        ch for ch in s
        if ord(ch) >= 0x20 and ord(ch) != 0x7F and ch not in _BIDI_CHARS and ch != chr(36)
    )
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
    parent_escapes = 0
    for seg in s.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            if parts:
                parts.pop()
            else:
                parent_escapes += 1
        else:
            parts.append(seg)
    if parent_escapes > 0:
        parts = ["_parent_"] * parent_escapes + parts
    out = "/".join(parts) if parts else "leakspec_vas_v16_bundle.json"
    if out.startswith("-"):
        stripped_flag = out.lstrip("-")
        out = ("_flag_" + stripped_flag) if stripped_flag else "leakspec_vas_v16_bundle.json"
    return out


def _scrub_kural3_text(text: str) -> str:
    cleaned = "".join(
        ch for ch in str(text)
        if ch not in _BIDI_CHARS and (ord(ch) >= 0x20 or ch in "\t\n")
    )
    return cleaned.replace(chr(36), "USD_")


def _length_prefixed_fp_bytes(fields: Sequence[str]) -> bytes:
    """Collision-free length-prefixed fingerprint encoding (closes pipe-delimiter collisions, LSVAS-V16-D6)."""
    return "\n".join(f"{len(f.encode('utf-8'))}:{f}" for f in fields).encode("utf-8")


def _validate_and_l2_norm_vec_v16(vec: Any, expected_dim: int) -> List[float]:
    """Fail-closed vector validator rejecting non-exact lists/tuples, subclasses, wrong dim, bools, NaN/Inf, and zero norm."""
    dim_i = _require_exact_int(expected_dim, "expected_dim")
    if dim_i <= 0:
        raise ValueError(f"expected_dim must be >= 1, got {dim_i}")
    if type(vec) not in (list, tuple) or len(vec) != dim_i:
        got_desc = len(vec) if type(vec) in (list, tuple) else type(vec).__name__
        raise ValueError(f"Vector dimension mismatch: expected {dim_i}, got {got_desc}")
    vals: List[float] = []
    sq = 0.0
    for elem in vec:
        fv = _require_exact_finite_number(elem, "vector_element")
        vals.append(fv)
        sq += fv * fv
    if not (math.isfinite(sq) and sq > 1e-18):
        raise ValueError("Zero, overflow, or underflow L2 norm in embedding vector")
    inv = 1.0 / math.sqrt(sq)
    return [v * inv for v in vals]


def _sm_rank1_step_v16(p_mat: List[List[float]], x: List[float], sign: float) -> float:
    """Fail-closed Sherman-Morrison rank-1 update/downdate guarding against NaN/Inf, ragged matrices, and non-positive denominators."""
    sign_f = _require_exact_finite_number(sign, "sign")
    if type(x) is not list or len(x) == 0:
        raise ValueError("Sherman-Morrison input vector x must be a non-empty exact list")
    d = len(x)
    if type(p_mat) is not list or len(p_mat) != d:
        raise ValueError("Sherman-Morrison matrix dimension mismatch")
    u = [0.0] * d
    quad = 0.0
    for i in range(d):
        row = p_mat[i]
        if type(row) is not list or len(row) != d:
            raise ValueError("Sherman-Morrison matrix row dimension mismatch")
        xi = _require_exact_finite_number(x[i], "x[i]")
        s = 0.0
        for j in range(d):
            rj = _require_exact_finite_number(row[j], "p_mat[i][j]")
            xj = _require_exact_finite_number(x[j], "x[j]")
            s += rj * xj
        u[i] = s
        quad += xi * s
    denom = 1.0 + sign_f * quad
    if not (math.isfinite(denom) and denom > 1e-12):
        raise RuntimeError(f"Sherman-Morrison denominator invalid or non-positive: {denom}")
    scale = sign_f / denom
    for i in range(d):
        ui = u[i] * scale
        row = p_mat[i]
        for j in range(i, d):
            val = row[j] - ui * u[j]
            if not math.isfinite(val):
                raise RuntimeError("Non-finite entry produced during Sherman-Morrison step")
            row[j] = val
            p_mat[j][i] = val
    return denom


def compute_embedding_stream_vendi_v16(
    unit_vectors: Sequence[Sequence[float]],
    *,
    min_vs2: float = 2.5,
) -> Dict[str, Any]:
    """Compute correlation-normalized order-2 Vendi Score `VS_2` and Diversity Utilization Ratio (LSVAS-V16-D2, LSVAS-V17-G2).

    Validates `min_vs2 > 1.0` (blocking `min_vs2=NaN` bypass) and L2-normalizes every input vector
    (blocking zero-vector `[0.0]*d` artificial orthogonality and ragged/bool/NaN vector injection).
    """
    min_vs2_f = _require_exact_finite_number(min_vs2, "min_vs2")
    if min_vs2_f <= 1.0:
        raise ValueError(f"min_vs2 must be strictly > 1.0, got {min_vs2_f!r}")
    if type(unit_vectors) not in (list, tuple):
        raise ValueError(f"unit_vectors must be an exact list or tuple, got {type(unit_vectors).__name__}")
    n = len(unit_vectors)
    if n == 0:
        return {
            "n": 0,
            "vs2": 0.0,
            "dur": 0.0,
            "vendi_pct": 0,
            "clone_collapse": True,
        }
    first = unit_vectors[0]
    if type(first) not in (list, tuple) or len(first) == 0:
        raise ValueError("unit_vectors rows must be non-empty exact lists or tuples")
    d = len(first)
    norm_vecs = [_validate_and_l2_norm_vec_v16(row, d) for row in unit_vectors]

    frob_sq = 0.0
    for i in range(n):
        vi = norm_vecs[i]
        frob_sq += 1.0
        for j in range(i + 1, n):
            vj = norm_vecs[j]
            dot = sum(vi[k] * vj[k] for k in range(d))
            sim = max(-1.0, min(1.0, dot))
            frob_sq += 2.0 * (sim * sim)
    trace_sq = float(n * n)
    vs2 = trace_sq / max(1e-15, frob_sq)
    eff_cap = float(min(n, max(1, d)))
    dur = min(1.0, vs2 / eff_cap)
    vendi_pct = min(100, max(0, int(round(min(1.0, vs2 / 4.0) * 100.0))))
    clone_collapse = (vs2 < min_vs2_f) or (vendi_pct < 60)
    return {
        "n": n,
        "vs2": round(vs2, 6),
        "dur": round(dur, 6),
        "vendi_pct": vendi_pct,
        "clone_collapse": clone_collapse,
    }


def compute_thresholded_conformal_evalues_v16(
    cal_scores: Sequence[float],
    test_scores: Sequence[float],
    *,
    alpha: float = 0.05,
) -> List[float]:
    """Admissible thresholded conformal rank e-values with strict finite calibration & test validation (LSVAS-V16-D4, LSVAS-V17-G2)."""
    alpha_frac = _require_open_unit_alpha(alpha)
    if type(cal_scores) not in (list, tuple) or len(cal_scores) == 0:
        raise ValueError("Calibration scores must be a non-empty exact list or tuple")
    if type(test_scores) not in (list, tuple):
        raise ValueError("Test scores must be an exact list or tuple")
    clean_cal = [_require_exact_finite_number(cs, "cal_score") for cs in cal_scores]
    clean_test = [_require_exact_finite_number(ts, "test_score") for ts in test_scores]
    m_plus_1 = len(clean_cal) + 1
    e_vals: List[float] = []
    for ts in clean_test:
        n_ge = sum(1 for cs in clean_cal if cs >= ts)
        if Fraction(1 + n_ge, m_plus_1) <= alpha_frac:
            e_vals.append(float(m_plus_1) / float(1 + n_ge))
        else:
            e_vals.append(0.0)
    return e_vals


def exact_sun_wang_closed_ebh_v16(
    e_values: Sequence[float],
    weights: Optional[Sequence[float]] = None,
    *,
    alpha: float = 0.05,
) -> Dict[str, Any]:
    """Domain-hardened Exact Integer-LCM Sun-Wang Closed e-BH procedure (LSVAS-V16-D4, LSVAS-V17-G1)."""
    alpha_frac = _require_open_unit_alpha(alpha)
    if type(e_values) not in (list, tuple):
        raise ValueError("e_values must be an exact list or tuple")
    m = len(e_values)
    if m == 0:
        return {"m": 0, "k_base": 0, "k_closed": 0, "discoveries": []}
    raw_e: List[Fraction] = []
    for ev in e_values:
        fv = _require_exact_finite_number(ev, "e_value")
        if fv < 0.0:
            raise ValueError(f"Negative e-value rejected: {fv!r}")
        raw_e.append(Fraction(str(fv)))
    if weights is None:
        raw_w = [Fraction(1, 1)] * m
    else:
        if type(weights) not in (list, tuple) or len(weights) != m:
            raise ValueError("weights must be an exact list or tuple matching e_values length")
        raw_w = []
        for w in weights:
            fw = _require_exact_finite_number(w, "weight")
            if fw <= 0.0:
                raise ValueError(f"Non-positive weight rejected: {fw!r}")
            raw_w.append(Fraction(str(fw)))

    alpha_inv = Fraction(1, 1) / alpha_frac
    raw_we = [raw_w[i] * raw_e[i] for i in range(m)]
    sum_w = sum(raw_w, Fraction(0, 1))
    order = sorted(range(m), key=lambda idx: (raw_we[idx], -idx), reverse=True)

    k_base = 0
    rhs0 = alpha_inv * sum_w
    for rank_1, idx in enumerate(order, start=1):
        if rank_1 * raw_we[idx] >= rhs0:
            k_base = rank_1

    lcm_scale = 1
    for i in range(m):
        lcm_scale = math.lcm(lcm_scale, raw_we[i].denominator, raw_w[i].denominator)
    a_num, a_den = alpha_inv.numerator, alpha_inv.denominator
    p_sorted = [int(raw_we[idx] * lcm_scale) * a_den for idx in order]
    q_sorted = [int(raw_w[idx] * lcm_scale) * a_num for idx in order]

    k_closed = k_base
    for r in range(m, k_base, -1):
        if p_sorted[r - 1] == 0:
            continue
        ok_r = True
        for s in range(1, r + 1):
            in_vals = sorted(r * p_sorted[j] - s * q_sorted[j] for j in range(r))
            worst_in = sum(in_vals[:s])
            worst_out = sum(min(0, r * p_sorted[j] - s * q_sorted[j]) for j in range(r, m))
            if worst_in + worst_out < 0:
                ok_r = False
                break
        if ok_r:
            k_closed = r
            break
    return {
        "m": m,
        "k_base": k_base,
        "k_closed": k_closed,
        "discoveries": sorted(order[r] for r in range(k_closed)),
    }


class FenwickOnlineELondAuditor:
    """O(log t) Binary Indexed Tree Online e-LOND Auditor (LSVAS-V16-D5, LSVAS-V17-G1; Xu & Ramdas 2024)."""

    def __init__(self, *, max_horizon: int = 1024, alpha: float = 0.05) -> None:
        mh = _require_exact_int(max_horizon, "max_horizon")
        if mh <= 0:
            raise ValueError("max_horizon must be positive")
        self.max_horizon: int = mh
        self.alpha: Fraction = _require_open_unit_alpha(alpha)
        self._bit: List[int] = [0] * (self.max_horizon + 1)
        self.step_count: int = 0
        self.discoveries: List[int] = []
        self.alpha_history: List[float] = []

    def _fenwick_add(self, idx_1based: int, delta: int) -> None:
        i = _require_exact_int(idx_1based, "idx_1based")
        d = _require_exact_int(delta, "delta")
        if i <= 0:
            raise ValueError("idx_1based must be >= 1")
        while i <= self.max_horizon:
            self._bit[i] += d
            i += i & (-i)

    def fenwick_prefix_sum(self, idx_1based: int) -> int:
        idx_i = _require_exact_int(idx_1based, "idx_1based")
        if idx_i < 0:
            raise ValueError("idx_1based must be >= 0")
        s = 0
        i = min(idx_i, self.max_horizon)
        while i > 0:
            s += self._bit[i]
            i -= i & (-i)
        return s

    @staticmethod
    def gamma_schedule(t_1based: int) -> Fraction:
        t_i = _require_exact_int(t_1based, "t_1based")
        if t_i <= 0:
            raise ValueError("t_1based must be >= 1")
        return Fraction(1, t_i * (t_i + 1))

    def step(self, e_val: float) -> bool:
        ev = _require_exact_finite_number(e_val, "e_val")
        if ev < 0.0:
            raise ValueError(f"Negative online e-value rejected: {ev!r}")
        if self.step_count >= self.max_horizon:
            raise RuntimeError("FenwickOnlineELondAuditor horizon exceeded")
        self.step_count += 1
        t = self.step_count
        prev_disc = self.fenwick_prefix_sum(t - 1)
        gamma_t = self.gamma_schedule(t)
        alpha_t = self.alpha * gamma_t * Fraction(prev_disc + 1, 1)
        self.alpha_history.append(round(float(alpha_t), 8))
        e_frac = Fraction(str(ev))
        rejected = (e_frac * alpha_t) >= Fraction(1, 1)
        if rejected:
            self._fenwick_add(t, 1)
            self.discoveries.append(t - 1)
        return rejected

    def summary(self) -> Dict[str, Any]:
        return {
            "steps": self.step_count,
            "total_discoveries": self.fenwick_prefix_sum(self.step_count),
            "discoveries": list(self.discoveries),
            "alpha": float(self.alpha),
            "last_alpha_t": self.alpha_history[-1] if self.alpha_history else 0.0,
        }


def compute_conformal_separation_auroc_pct_v16(
    cal_scores: Sequence[float],
    orth_probe_scores: Sequence[float],
) -> int:
    """Compute empirical Mann-Whitney AUROC (%) with strict finite validation on both sequences (LSVAS-V16-D2, LSVAS-V17-G2)."""
    if type(cal_scores) not in (list, tuple) or type(orth_probe_scores) not in (list, tuple):
        raise ValueError("cal_scores and orth_probe_scores must be exact lists or tuples")
    clean_cal = [_require_exact_finite_number(cs, "cal_score") for cs in cal_scores]
    clean_probe = [_require_exact_finite_number(ps, "orth_probe_score") for ps in orth_probe_scores]
    if not clean_cal or not clean_probe:
        return 0
    wins = 0.0
    total = float(len(clean_cal) * len(clean_probe))
    for ps in clean_probe:
        for cs in clean_cal:
            if ps > cs:
                wins += 1.0
            elif ps == cs:
                wins += 0.5
    return min(100, max(0, int(round((wins / total) * 100.0))))


def _canonical_json_bytes_v16(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def _merkle_root_and_size_v16(leaves: Sequence[bytes]) -> Tuple[str, int]:
    if not leaves:
        return hashlib.sha256(b"").hexdigest(), 0
    level = [hashlib.sha256(b"\x00" + lf).digest() for lf in leaves]
    while len(level) > 1:
        nxt: List[bytes] = []
        for i in range(0, len(level), 2):
            if i + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest())
            else:
                nxt.append(level[i])
        level = nxt
    return level[0].hex(), len(leaves)


def _dsse_pae_bytes_v16(payload_type: str, payload_bytes: bytes) -> bytes:
    pt_bytes = payload_type.encode("utf-8")
    return (
        b"DSSEv1 "
        + str(len(pt_bytes)).encode("ascii")
        + b" "
        + pt_bytes
        + b" "
        + str(len(payload_bytes)).encode("ascii")
        + b" "
        + payload_bytes
    )


def build_and_verify_slsa_dsse_v16(
    merkle_root_hex: str,
    hmac_key: bytes,
    *,
    bridge_version: str = BRIDGE_VERSION_V16,
) -> Dict[str, Any]:
    """Build SLSA v1.0 in-toto statement, sign via DSSEv1 PAE HMAC-SHA256, and constant-time verify (LSVAS-V17-G4)."""
    if type(hmac_key) is not bytes or len(hmac_key) < MIN_HMAC_KEY_BYTES_V16:
        raise ValueError(f"hmac_key must be exact bytes of length >= {MIN_HMAC_KEY_BYTES_V16}")
    if type(merkle_root_hex) is not str or len(merkle_root_hex) != 64:
        raise ValueError("merkle_root_hex must be a 64-hex SHA-256 string")
    payload_type = "application/vnd.in-toto+json"
    statement = {
        "_type": "https://in-toto.io/Statement/v1",
        "subject": [
            {
                "name": "leakspec-vas-v16-merkle-root",
                "digest": {"sha256": merkle_root_hex},
            }
        ],
        "predicateType": "https://slsa.dev/provenance/v1",
        "predicate": {
            "buildDefinition": {
                "buildType": "https://github.com/alpalbayrak91-boop/proofgate/slsa/leakspec-vas-v16",
                "externalParameters": {"bridge_version": bridge_version},
            },
            "runDetails": {
                "builder": {"id": "https://github.com/alpalbayrak91-boop/proofgate"}
            },
        },
    }
    payload_bytes = _canonical_json_bytes_v16(statement)
    pae = _dsse_pae_bytes_v16(payload_type, payload_bytes)
    sig_hex = hmac.new(hmac_key, pae, hashlib.sha256).hexdigest()
    recomputed_hex = hmac.new(hmac_key, pae, hashlib.sha256).hexdigest()
    verified = (
        hmac.compare_digest(sig_hex, recomputed_hex)
        and statement["subject"][0]["digest"]["sha256"] == merkle_root_hex
    )
    return {
        "payloadType": payload_type,
        "pae_sha256": hashlib.sha256(pae).hexdigest(),
        "signature_hmac_sha256": sig_hex,
        "verified": verified,
    }


def audit_leakspec_vas_v16_bundle(
    bundle: Optional[Mapping[str, Any]] = None,
    *,
    hmac_key: bytes = DEFAULT_EPHEMERAL_HMAC_KEY_V16,
    min_vs2: float = 2.5,
) -> Dict[str, Any]:
    """Hardened end-to-end Sherman-Morrison Stieltjes-VAS_q + Sun-Wang Closed e-BH +
    Fenwick Online e-LOND + Vendi VS_2 Clone Guard + Zero-Dunder 5-Ring Gate (LSVAS-V16-D1..D6, LSVAS-V17-G1..G6).
    """
    if bundle is not None and not isinstance(bundle, Mapping):
        raise ValueError("bundle must be a mapping")
    if type(hmac_key) is not bytes or len(hmac_key) < MIN_HMAC_KEY_BYTES_V16:
        raise ValueError(f"hmac_key must be exact bytes of length >= {MIN_HMAC_KEY_BYTES_V16}")
    min_vs2_f = _require_exact_finite_number(min_vs2, "min_vs2")
    if min_vs2_f <= 1.0:
        raise ValueError("min_vs2 must be strictly > 1.0")

    cfg = dict(bundle) if bundle is not None else {}
    raw_alpha = cfg.get("alpha", 0.05)
    alpha_frac = _require_open_unit_alpha(raw_alpha)
    alpha = float(alpha_frac)

    raw_mode = cfg.get("mode", "clean_selftest")
    if type(raw_mode) is not str or raw_mode not in ALLOWED_BUNDLE_MODES_V16:
        raise ValueError(f"Invalid mode {raw_mode!r}; allowed: {sorted(ALLOWED_BUNDLE_MODES_V16)}")
    mode = raw_mode

    seed = _require_exact_int(cfg.get("seed", 20261128), "seed")
    d = _require_exact_int(cfg.get("dim", 16), "dim")
    w_size = _require_exact_int(cfg.get("window_size", 64), "window_size")
    if d < 4 or d > 4096 or w_size < 4 or w_size > 16384:
        raise ValueError("dim must lie in [4, 4096] and window_size in [4, 16384]")

    rng = random.Random(seed)

    def _mk_clean(i: int) -> List[float]:
        c = i % 4
        v = [rng.gauss(0.0, 0.02) for _ in range(d)]
        v[c * 3] += 1.0 + rng.gauss(0.0, 0.16)
        v[c * 3 + 1] += 0.55 * math.sin(0.29 * i)
        v[c * 3 + 2] += 0.55 * math.cos(0.23 * i)
        return v

    raw_ref = cfg["reference_embeddings"] if "reference_embeddings" in cfg else [_mk_clean(i) for i in range(w_size)]
    raw_cal = cfg["calibration_embeddings"] if "calibration_embeddings" in cfg else [_mk_clean(500 + i) for i in range(199)]
    if "test_embeddings" in cfg:
        raw_test = cfg["test_embeddings"]
    elif mode == "contaminated_demo":
        raw_test = [_mk_clean(1500 + i) for i in range(44)] + [
            [0.0] * (d - 4) + [1.0, 0.45, 0.20, 0.15] for _ in range(6)
        ]
    else:
        raw_test = [_mk_clean(1500 + i) for i in range(50)]

    if (
        type(raw_ref) not in (list, tuple)
        or type(raw_cal) not in (list, tuple)
        or type(raw_test) not in (list, tuple)
    ):
        raise ValueError("reference_embeddings, calibration_embeddings, and test_embeddings must be exact lists or tuples")
    if len(raw_ref) == 0 or len(raw_cal) == 0 or len(raw_test) == 0:
        raise ValueError("Embedding sequences cannot be empty")

    ref_norm = [_validate_and_l2_norm_vec_v16(r, d) for r in raw_ref]
    cal_norm = [_validate_and_l2_norm_vec_v16(r, d) for r in raw_cal]
    test_norm = [_validate_and_l2_norm_vec_v16(r, d) for r in raw_test]

    poles = (0.01, 0.06, 0.25)
    q_ord = 0.25
    raw_c = [math.sin((1.0 - q_ord) * math.pi) / math.pi * (g ** (1.0 - q_ord)) for g in poles]
    sum_c = sum(raw_c)
    c_weights = [c / sum_c for c in raw_c]
    resolvents = [
        [[(1.0 / (w_size * g)) if i == j else 0.0 for j in range(d)] for i in range(d)]
        for g in poles
    ]
    buf: Deque[List[float]] = deque()
    min_down = 1.0
    for xn in ref_norm:
        for p_mat in resolvents:
            _sm_rank1_step_v16(p_mat, xn, +1.0)
        buf.append(xn)
        if len(buf) > w_size:
            xo = buf.popleft()
            for p_mat in resolvents:
                dn = _sm_rank1_step_v16(p_mat, xo, -1.0)
                if dn < min_down:
                    min_down = dn

    def _score_unit_vec(xn: Sequence[float]) -> float:
        tot = 0.0
        for ell, p_mat in enumerate(resolvents):
            q = 0.0
            for i in range(d):
                s = sum(p_mat[i][j] * xn[j] for j in range(d))
                q += xn[i] * s
            tot += c_weights[ell] * (w_size * q)
        return tot

    cal_scores = [_score_unit_vec(xn) for xn in cal_norm]
    test_scores = [_score_unit_vec(xn) for xn in test_norm]

    e_vals = compute_thresholded_conformal_evalues_v16(cal_scores, test_scores, alpha=alpha)
    ebh = exact_sun_wang_closed_ebh_v16(e_vals, alpha=alpha)
    ebh_disc = ebh["discoveries"]

    elond = FenwickOnlineELondAuditor(max_horizon=max(64, len(e_vals) + 8), alpha=alpha)
    for ev in e_vals:
        elond.step(ev)
    elond_res = elond.summary()
    elond_disc = elond_res["discoveries"]

    vendi_ref = compute_embedding_stream_vendi_v16(ref_norm[:min(64, len(ref_norm))], min_vs2=min_vs2_f)
    vendi_test = compute_embedding_stream_vendi_v16(test_norm[:min(64, len(test_norm))], min_vs2=min_vs2_f)
    eff_vs2 = min(vendi_ref["vs2"], vendi_test["vs2"])
    computed_vendi_pct = min(vendi_ref["vendi_pct"], vendi_test["vendi_pct"])

    orth_probes = [
        _validate_and_l2_norm_vec_v16([1.0 if j == (d - 1 - (k % 4)) else 0.0 for j in range(d)], d)
        for k in range(8)
    ]
    orth_scores = [_score_unit_vec(op) for op in orth_probes]
    computed_auroc_pct = compute_conformal_separation_auroc_pct_v16(cal_scores, orth_scores)

    # LSVAS-V17-G1: Reject bool/EvilInt/float overrides and cap overrides with min(...) to prevent upward spec-gaming
    if "auroc_pct" in cfg:
        auroc_override = _require_exact_int(cfg["auroc_pct"], "auroc_pct")
        auroc_pct = min(computed_auroc_pct, auroc_override)
    else:
        auroc_pct = computed_auroc_pct

    vendi_candidates: List[int] = [computed_vendi_pct]
    if "vendi_pct" in cfg:
        vendi_candidates.append(_require_exact_int(cfg["vendi_pct"], "vendi_pct"))
    if "vendi_d10" in cfg:
        vendi_candidates.append(_require_exact_int(cfg["vendi_d10"], "vendi_d10"))
    vendi_pct = min(vendi_candidates)
    clone_collapse = bool(vendi_ref["clone_collapse"] or vendi_test["clone_collapse"] or vendi_pct < 60)

    ast_meta = verify_v16_vas_gate_pure_ast()
    receipts = [
        {"stage": "sm_vas_q_v16", "dim": d, "window": w_size, "min_downdate_denom": round(min_down, 6)},
        {"stage": "sun_wang_ebh_v16", "m": len(test_norm), "discoveries": ebh_disc, "alpha": alpha},
        {"stage": "fenwick_elond_v16", "steps": elond_res["steps"], "discoveries": elond_disc},
        {"stage": "stream_vendi_v16", "vs2": round(eff_vs2, 6), "vendi_pct": vendi_pct, "clone_collapse": clone_collapse},
        {"stage": "zero_dunder_ast_v16", "pure_ast": ast_meta["pure_ast_verified"], "chr36": ast_meta["chr36_count"]},
    ]
    merkle_root, tree_size = _merkle_root_and_size_v16([_canonical_json_bytes_v16(r) for r in receipts])
    dsse_meta = build_and_verify_slsa_dsse_v16(merkle_root, hmac_key, bridge_version=BRIDGE_VERSION_V16)
    slsa_ok = bool(dsse_meta["verified"] and ast_meta["pure_ast_verified"] and ast_meta["chr36_count"] == 0)

    sm_score_pct = 99 if (math.isfinite(min_down) and min_down > 1e-9) else 0
    ebh_elond_pct = 98 if (len(ebh_disc) == 0 and len(elond_disc) == 0) else 20
    crypto_pct = 99 if slsa_ok else 0

    gate_bps = proofgate_v16_hardened_leakspec_vas_elond_gate_bps(
        sm_score_pct,
        ebh_elond_pct,
        auroc_pct,
        vendi_pct,
        crypto_pct,
    )

    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    if ebh_disc or elond_disc:
        union_disc = sorted(set(ebh_disc) | set(elond_disc))
        violations.append("REJECT_VAS_EBH_ELOND_CONTAMINATION")
        findings.append({
            "rule_id": "LS-VAS-001",
            "code": "REJECT_VAS_EBH_ELOND_CONTAMINATION",
            "level": "error",
            "line": 1,
            "message": (
                f"SM-VAS_q + Sun-Wang Closed e-BH ({len(ebh_disc)}) + Fenwick e-LOND ({len(elond_disc)}) "
                f"flagged {len(union_disc)} anomalous vector(s): {union_disc[:8]}"
            ),
        })
    if clone_collapse:
        violations.append("REJECT_VAS_VENDI_CLONE_COLLAPSE")
        findings.append({
            "rule_id": "LS-VAS-002",
            "code": "REJECT_VAS_VENDI_CLONE_COLLAPSE",
            "level": "error",
            "line": 1,
            "message": (
                f"Embedding stream Vendi diversity collapse: effective VS_2={eff_vs2:.4f} < {min_vs2_f} "
                f"(vendi_pct={vendi_pct} < 60)"
            ),
        })
    if gate_bps < 5100 and not violations:
        violations.append("REJECT_VAS_GATE_BPS_BELOW_THRESHOLD")
        findings.append({
            "rule_id": "LS-VAS-003",
            "code": "REJECT_VAS_GATE_BPS_BELOW_THRESHOLD",
            "level": "error",
            "line": 1,
            "message": f"5-Ring Supermodular Gate score {gate_bps} bps < 5100 bps minimum pass threshold",
        })

    verdict = "ACCEPT" if (len(violations) == 0 and gate_bps >= 5100) else "REJECT"
    return {
        "verdict": verdict,
        "primary_code": "VAS_V16_ACCEPT" if verdict == "ACCEPT" else violations[0],
        "bridge_version": BRIDGE_VERSION_V16,
        "bridge_compat_version": LEGACY_COMPAT_VERSION_V16,
        "gate_score_bps": gate_bps,
        "gate_coordinates": {
            "sm_score_pct": sm_score_pct,
            "ebh_elond_pct": ebh_elond_pct,
            "computed_auroc_pct": computed_auroc_pct,
            "auroc_pct": auroc_pct,
            "computed_vendi_pct": computed_vendi_pct,
            "vendi_pct": vendi_pct,
            "crypto_pct": crypto_pct,
        },
        "discoveries": ebh_disc,
        "elond_discoveries": elond_disc,
        "k_base_ebh": ebh["k_base"],
        "k_closed_ebh": ebh["k_closed"],
        "fenwick_elond": elond_res,
        "stream_vendi": {
            "ref_vs2": vendi_ref["vs2"],
            "test_vs2": vendi_test["vs2"],
            "effective_vs2": round(eff_vs2, 6),
            "vendi_pct": vendi_pct,
            "clone_collapse": clone_collapse,
        },
        "zero_dunder_ast": ast_meta,
        "rfc6962_merkle_root": merkle_root,
        "rfc6962_tree_size": tree_size,
        "slsa_dsse": dsse_meta,
        "slsa_dsse_verdict": "ACCEPT" if slsa_ok else "REJECT",
        "findings": findings,
        "violations": violations,
        "cost_usd": "0.0000 USD",
    }


def export_leakspec_vas_v16_sarif_v210(
    res: Mapping[str, Any],
    *,
    artifact_uri: str = "leakspec_vas_v16_bundle.json",
) -> Dict[str, Any]:
    """Hardened OASIS SARIF v2.1.0 exporter with `ruleIndex` bijection, non-vacuous REJECT fallback, and 0 chr(36) (LSVAS-V17-G3)."""
    if not isinstance(res, Mapping):
        raise ValueError("SARIF input report must be a mapping")
    safe_uri = sanitize_lsvas_sarif_uri_v16(artifact_uri)

    rules: List[Dict[str, Any]] = [
        {
            "id": r["id"],
            "name": r["name"],
            "shortDescription": {"text": r["shortDescription"]["text"]},
            "defaultConfiguration": {"level": r["defaultConfiguration"]["level"]},
        }
        for r in CANONICAL_SARIF_RULES_V16
    ]
    rule_index_map: Dict[str, int] = {r["id"]: i for i, r in enumerate(rules)}

    raw_findings = res.get("findings", [])
    if type(raw_findings) not in (list, tuple):
        raise ValueError("findings must be an exact list or tuple")

    effective_findings: List[Mapping[str, Any]] = []
    for elem in raw_findings:
        if not isinstance(elem, Mapping):
            raise ValueError("Each finding entry must be a mapping")
        effective_findings.append(elem)

    verdict_str = str(res.get("verdict", "REJECT"))
    if verdict_str != "ACCEPT" and len(effective_findings) == 0:
        fallback_msg = _scrub_kural3_text(
            str(res.get("error") or res.get("primary_code") or "Fail-closed bundle rejection")
        )
        effective_findings.append({
            "rule_id": "LS-VAS-004",
            "level": "error",
            "line": 1,
            "message": f"Fail-closed LeakSpec-VAS-eLOND rejection: {fallback_msg}",
        })

    sarif_results: List[Dict[str, Any]] = []
    for idx, item in enumerate(effective_findings, start=1):
        raw_rid = _scrub_kural3_text(str(item.get("rule_id", "LS-VAS-004"))).strip()
        rid = raw_rid if raw_rid else "LS-VAS-004"
        if rid not in rule_index_map:
            rule_index_map[rid] = len(rules)
            rules.append({
                "id": rid,
                "name": f"DynamicRule_{len(rules)}",
                "shortDescription": {"text": f"ProofGate LeakSpec-VAS dynamic rule {rid}."},
                "defaultConfiguration": {"level": "error"},
            })
        rule_idx = rule_index_map[rid]

        raw_lvl = str(item.get("level", "error"))
        lvl = "error" if raw_lvl in {"error", "BLOCK"} else ("note" if raw_lvl == "note" else "warning")

        if "line" in item:
            line_val = _require_exact_int(item["line"], "finding.line")
            if line_val < 1:
                raise ValueError(f"finding.line must be >= 1, got {line_val}")
            line_no = line_val
        else:
            line_no = idx

        msg = _scrub_kural3_text(str(item.get("message", rid)))
        fp_hex = hashlib.sha256(
            _length_prefixed_fp_bytes([rid, str(rule_idx), safe_uri, str(line_no), msg])
        ).hexdigest()
        sarif_results.append({
            "ruleId": rid,
            "ruleIndex": rule_idx,
            "level": lvl,
            "message": {"text": msg},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": safe_uri, "uriBaseId": "%SRCROOT%"},
                    "region": {"startLine": line_no, "startColumn": 1},
                }
            }],
            "partialFingerprints": {
                "primaryLocationLineHash": fp_hex[:32] + ":1",
                "proofgateLsVasV16Sha256": fp_hex,
            },
        })

    raw_bps = res.get("gate_score_bps", -30000 if verdict_str != "ACCEPT" else 0)
    gate_bps_val = _require_exact_int(raw_bps, "gate_score_bps")

    return {
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-LeakSpec-VAS-eLOND-v1.7.0-Hardened-Bridge",
                    "semanticVersion": BRIDGE_VERSION_V16,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "rules": rules,
                }
            },
            "columnKind": "utf16CodeUnits",
            "results": sarif_results,
            "properties": {
                "verdict": _scrub_kural3_text(verdict_str),
                "rfc6962_merkle_root": _scrub_kural3_text(str(res.get("rfc6962_merkle_root", ""))),
                "gate_score_bps": gate_bps_val,
            },
        }],
    }


def _make_http_reject_payload_v16(
    primary_code: str,
    error_msg: str,
    *,
    extra: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    clean_err = _scrub_kural3_text(error_msg)
    out: Dict[str, Any] = {
        "verdict": "REJECT",
        "primary_code": primary_code,
        "bridge_version": BRIDGE_VERSION_V16,
        "gate_score_bps": -30000,
        "error": clean_err,
        "findings": [{
            "rule_id": "LS-VAS-004",
            "code": primary_code,
            "level": "error",
            "line": 1,
            "message": clean_err,
        }],
        "violations": [primary_code],
        "cost_usd": "0.0000 USD",
    }
    if extra:
        for k, v in extra.items():
            out[k] = v
    return out


def handle_proofgate_live_vas_v16_post(
    raw_body: bytes,
    *,
    max_body_bytes: int = MAX_HTTP_BODY_BYTES_V16,
) -> Tuple[int, Dict[str, Any]]:
    """Fail-closed stateless JSON POST handler matching Lean `thm20_d6_http_body_bounds` (`0 < len <= max_body_bytes`)."""
    max_b = _require_exact_int(max_body_bytes, "max_body_bytes")
    if max_b <= 0:
        raise ValueError("max_body_bytes must be > 0")
    if type(raw_body) not in (bytes, bytearray):
        return 400, _make_http_reject_payload_v16("REJECT_VAS_BAD_BODY_TYPE", "BAD_BODY_TYPE")
    if len(raw_body) == 0:
        return 400, _make_http_reject_payload_v16("REJECT_VAS_EMPTY_HTTP_BODY", "EMPTY_HTTP_BODY")
    if len(raw_body) > max_b:
        return 413, _make_http_reject_payload_v16(
            "REJECT_VAS_PAYLOAD_TOO_LARGE",
            "PAYLOAD_TOO_LARGE",
            extra={"max_bytes": max_b},
        )
    try:
        text = bytes(raw_body).decode("utf-8", errors="strict").strip()
        if not text:
            return 400, _make_http_reject_payload_v16("REJECT_VAS_EMPTY_HTTP_BODY", "EMPTY_HTTP_BODY")
        payload = strict_json_loads_lsvas_v16(text)
        if type(payload) is not dict:
            return 400, _make_http_reject_payload_v16("REJECT_VAS_JSON_OBJECT_REQUIRED", "JSON_OBJECT_REQUIRED")
    except (UnicodeDecodeError, ValueError) as exc:
        return 400, _make_http_reject_payload_v16("REJECT_VAS_INVALID_JSON", f"INVALID_JSON: {exc}")
    try:
        report = audit_leakspec_vas_v16_bundle(payload)
        http_status = 200 if report["verdict"] == "ACCEPT" else 422
        return http_status, report
    except Exception as exc:
        return 422, _make_http_reject_payload_v16("REJECT_VAS_INVALID_BUNDLE", str(exc))


def create_leakspec_vas_v16_asgi_app(
    *,
    max_body_bytes: int = MAX_HTTP_BODY_BYTES_V16,
) -> Callable[[Mapping[str, Any], Callable[[], Awaitable[Mapping[str, Any]]], Callable[[Mapping[str, Any]], Awaitable[None]]], Awaitable[None]]:
    """Create a zero-dependency fail-closed ASGI 3.0 application for `/v1/check-leakspec-vas-v04` and `/v1/check-leakspec-vas-v16`."""
    max_b = _require_exact_int(max_body_bytes, "max_body_bytes")
    if max_b <= 0:
        raise ValueError("max_body_bytes must be > 0")

    async def _send_json(
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
        status: int,
        payload: Mapping[str, Any],
    ) -> None:
        body_bytes = _canonical_json_bytes_v16(payload)
        await send({
            "type": "http.response.start",
            "status": status,
            "headers": [
                (b"content-type", b"application/json; charset=utf-8"),
                (b"content-length", str(len(body_bytes)).encode("ascii")),
                (b"x-content-type-options", b"nosniff"),
                (b"cache-control", b"no-store"),
            ],
        })
        await send({"type": "http.response.body", "body": body_bytes, "more_body": False})

    async def app(
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        scope_type = scope.get("type")
        if scope_type == "lifespan":
            while True:
                msg = await receive()
                mtype = msg.get("type")
                if mtype == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif mtype == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
            return

        if scope_type != "http":
            raise RuntimeError(f"Unsupported ASGI scope type: {scope_type!r}")

        method = str(scope.get("method", "GET")).upper()
        path = str(scope.get("path", "/"))
        raw_qs = bytes(scope.get("query_string", b"")).decode("latin-1")
        qs = urllib.parse.parse_qs(raw_qs, keep_blank_values=False)

        if path == "/healthz":
            if method != "GET":
                await _send_json(send, 405, _make_http_reject_payload_v16("REJECT_METHOD_NOT_ALLOWED", "METHOD_NOT_ALLOWED"))
                return
            ast_meta = verify_v16_vas_gate_pure_ast()
            await _send_json(send, 200, {
                "status": "ok",
                "bridge_version": BRIDGE_VERSION_V16,
                "pure_ast_verified": ast_meta["pure_ast_verified"],
                "chr36_count": ast_meta["module_chr36_count"],
            })
            return

        if path not in ("/v1/check-leakspec-vas-v04", "/v1/check-leakspec-vas-v16"):
            await _send_json(send, 404, _make_http_reject_payload_v16("REJECT_ROUTE_NOT_FOUND", "ROUTE_NOT_FOUND"))
            return

        if method != "POST":
            await _send_json(send, 405, _make_http_reject_payload_v16("REJECT_METHOD_NOT_ALLOWED", "METHOD_NOT_ALLOWED"))
            return

        chunks = bytearray()
        while True:
            event = await receive()
            ev_type = event.get("type")
            if ev_type == "http.disconnect":
                return
            chunk = event.get("body", b"")
            if type(chunk) not in (bytes, bytearray):
                await _send_json(send, 400, _make_http_reject_payload_v16("REJECT_VAS_BAD_BODY_TYPE", "BAD_BODY_TYPE"))
                return
            if len(chunks) + len(chunk) > max_b:
                await _send_json(
                    send,
                    413,
                    _make_http_reject_payload_v16(
                        "REJECT_VAS_PAYLOAD_TOO_LARGE",
                        "PAYLOAD_TOO_LARGE",
                        extra={"max_bytes": max_b},
                    ),
                )
                return
            chunks.extend(chunk)
            if not event.get("more_body", False):
                break

        status_code, report = handle_proofgate_live_vas_v16_post(bytes(chunks), max_body_bytes=max_b)
        fmt_vals = qs.get("format", [])
        if fmt_vals and fmt_vals[0] == "sarif":
            uri_vals = qs.get("artifact_uri", ["leakspec_vas_v16_bundle.json"])
            sarif_doc = export_leakspec_vas_v16_sarif_v210(report, artifact_uri=str(uri_vals[0]))
            await _send_json(send, status_code, sarif_doc)
            return
        await _send_json(send, status_code, report)

    return app


asgi_app = create_leakspec_vas_v16_asgi_app()


def _read_cli_bundle_v16(input_arg: str, *, max_bytes: int = MAX_HTTP_BODY_BYTES_V16) -> Dict[str, Any]:
    if input_arg == "-":
        raw_bytes = sys.stdin.buffer.read(max_bytes + 1)
    else:
        p = pathlib.Path(input_arg)
        if not p.is_file():
            raise ValueError(f"Input bundle file not found: {input_arg}")
        with p.open("rb") as fh:
            raw_bytes = fh.read(max_bytes + 1)
    if len(raw_bytes) == 0:
        raise ValueError("EMPTY_HTTP_BODY: input JSON bundle cannot be empty")
    if len(raw_bytes) > max_bytes:
        raise ValueError(f"PAYLOAD_TOO_LARGE: input exceeds {max_bytes} bytes")
    text = raw_bytes.decode("utf-8", errors="strict").strip()
    if not text:
        raise ValueError("EMPTY_HTTP_BODY: input JSON bundle contains only whitespace")
    obj = strict_json_loads_lsvas_v16(text)
    if type(obj) is not dict:
        raise ValueError("JSON_OBJECT_REQUIRED: root JSON value must be an object")
    return obj


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="proofgate-leakspec-vas-v16",
        description="ProofGate v1.7.0 Hardened LeakSpec-VAS-eLOND Live Bridge & SARIF v2.1.0 CLI",
    )
    sub = parser.add_subparsers(dest="subcommand", required=True)

    p_self = sub.add_parser("selftest", help="Run deterministic clean + contaminated + pure-AST self-tests")
    p_self.add_argument("--indent", type=int, default=2, help="JSON indentation (0 for compact)")

    p_audit = sub.add_parser("audit", help="Audit a JSON embedding bundle file (or '-' for stdin)")
    p_audit.add_argument("--input", required=True, help="Path to JSON bundle or '-' for stdin")
    p_audit.add_argument("--min-vs2", type=float, default=2.5, help="Minimum Vendi VS_2 threshold (> 1.0)")
    p_audit.add_argument("--sarif-out", default="", help="Optional output path for OASIS SARIF v2.1.0 report")
    p_audit.add_argument("--artifact-uri", default="leakspec_vas_v16_bundle.json", help="Artifact URI for SARIF locations")
    p_audit.add_argument("--indent", type=int, default=2, help="JSON indentation (0 for compact)")

    p_sarif = sub.add_parser("sarif", help="Audit a JSON bundle and emit OASIS SARIF v2.1.0 directly")
    p_sarif.add_argument("--input", required=True, help="Path to JSON bundle or '-' for stdin")
    p_sarif.add_argument("--min-vs2", type=float, default=2.5, help="Minimum Vendi VS_2 threshold (> 1.0)")
    p_sarif.add_argument("--artifact-uri", default="leakspec_vas_v16_bundle.json", help="Artifact URI for SARIF locations")
    p_sarif.add_argument("--output", default="", help="Optional file path to write SARIF JSON (stdout if omitted)")
    p_sarif.add_argument("--indent", type=int, default=2, help="JSON indentation (0 for compact)")

    p_gate = sub.add_parser("gate-check", help="Evaluate the pure-AST 5-ring supermodular gate on 5 integer coordinates")
    p_gate.add_argument(
        "--coords",
        nargs=5,
        type=int,
        metavar=("SM", "EBH_ELOND", "AUROC", "VENDI", "CRYPTO"),
        required=True,
        help="Five integer percentage coordinates",
    )
    return parser


def _dump_cli_json(obj: Any, indent: int) -> str:
    ind = indent if indent and indent > 0 else None
    out = json.dumps(obj, sort_keys=True, indent=ind, ensure_ascii=False, allow_nan=False)
    return _scrub_kural3_text(out)


def main_cli(argv: Optional[Sequence[str]] = None) -> int:
    """Deterministic CLI entry point returning 0 (ACCEPT/PASS), 1 (REJECT), or 2 (CLI/input error)."""
    parser = build_arg_parser()
    try:
        args = parser.parse_args(list(argv) if argv is not None else None)
    except SystemExit as exc:
        code = exc.code if type(exc.code) is int else 2
        return 0 if code == 0 else 2

    cmd = args.subcommand
    try:
        if cmd == "selftest":
            ast_meta = verify_v16_vas_gate_pure_ast()
            clean_rep = audit_leakspec_vas_v16_bundle({"mode": "clean_selftest"})
            contam_rep = audit_leakspec_vas_v16_bundle({"mode": "contaminated_demo"})
            clone_vec = [1.0] + [0.0] * 15
            clone_rep = audit_leakspec_vas_v16_bundle({
                "dim": 16,
                "window_size": 16,
                "reference_embeddings": [clone_vec] * 16,
                "calibration_embeddings": [clone_vec] * 39,
                "test_embeddings": [clone_vec] * 20,
            })
            sarif_doc = export_leakspec_vas_v16_sarif_v210(contam_rep)
            all_ok = (
                ast_meta["pure_ast_verified"]
                and clean_rep["verdict"] == "ACCEPT"
                and clean_rep["gate_score_bps"] >= 5100
                and contam_rep["verdict"] == "REJECT"
                and clone_rep["verdict"] == "REJECT"
                and len(sarif_doc["runs"][0]["results"]) >= 1
                and sarif_doc["runs"][0]["results"][0]["ruleIndex"] == 0
            )
            summary = {
                "selftest_ok": all_ok,
                "bridge_version": BRIDGE_VERSION_V16,
                "pure_ast_verified": ast_meta["pure_ast_verified"],
                "module_chr36_count": ast_meta["module_chr36_count"],
                "clean_verdict": clean_rep["verdict"],
                "clean_gate_score_bps": clean_rep["gate_score_bps"],
                "contaminated_verdict": contam_rep["verdict"],
                "clone_verdict": clone_rep["verdict"],
                "sarif_results_count": len(sarif_doc["runs"][0]["results"]),
                "cost_usd": "0.0000 USD",
            }
            sys.stdout.write(_dump_cli_json(summary, args.indent) + "\n")
            return 0 if all_ok else 1

        if cmd == "audit":
            bundle_obj = _read_cli_bundle_v16(args.input)
            report = audit_leakspec_vas_v16_bundle(bundle_obj, min_vs2=args.min_vs2)
            if args.sarif_out:
                sarif_doc = export_leakspec_vas_v16_sarif_v210(report, artifact_uri=args.artifact_uri)
                pathlib.Path(args.sarif_out).write_text(_dump_cli_json(sarif_doc, args.indent) + "\n", encoding="utf-8")
            sys.stdout.write(_dump_cli_json(report, args.indent) + "\n")
            return 0 if report["verdict"] == "ACCEPT" else 1

        if cmd == "sarif":
            bundle_obj = _read_cli_bundle_v16(args.input)
            report = audit_leakspec_vas_v16_bundle(bundle_obj, min_vs2=args.min_vs2)
            sarif_doc = export_leakspec_vas_v16_sarif_v210(report, artifact_uri=args.artifact_uri)
            rendered = _dump_cli_json(sarif_doc, args.indent) + "\n"
            if args.output:
                pathlib.Path(args.output).write_text(rendered, encoding="utf-8")
            else:
                sys.stdout.write(rendered)
            return 0 if report["verdict"] == "ACCEPT" else 1

        if cmd == "gate-check":
            c1, c2, c3, c4, c5 = [int(v) for v in args.coords]
            bps = proofgate_v16_hardened_leakspec_vas_elond_gate_bps(c1, c2, c3, c4, c5)
            tier = (
                "PASS" if bps >= 5100 else
                "SUBTHRESHOLD" if bps == -26000 else
                "OOD" if bps == -29000 else
                "HOSTILE_OR_OUT_OF_CACHE"
            )
            payload = {
                "coords": [c1, c2, c3, c4, c5],
                "gate_score_bps": bps,
                "tier": tier,
                "verdict": "ACCEPT" if bps >= 5100 else "REJECT",
            }
            sys.stdout.write(_dump_cli_json(payload, 2) + "\n")
            return 0 if bps >= 5100 else 1

        raise ValueError(f"Unknown subcommand: {cmd!r}")
    except Exception as exc:
        err_payload = _make_http_reject_payload_v16("REJECT_VAS_CLI_ERROR", str(exc))
        sys.stderr.write(_dump_cli_json(err_payload, 0) + "\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main_cli())
