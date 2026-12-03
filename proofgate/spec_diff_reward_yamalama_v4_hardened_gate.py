#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Backward-compatible Turkish/English module alias for SpecDiffRewardHackGate v4.0.0."""
from __future__ import annotations

from .spec_diff_reward_hack_v4_hardened_gate import (
    PROTECTED_CORE_SHADOW_NAMES,
    SPEC_DIFF_V4_VERSION,
    audit_spec_vs_candidate_submission_v4,
    spec_diff_reward_hack_v4_6ring_gate_bps,
)

__all__ = [
    "PROTECTED_CORE_SHADOW_NAMES",
    "SPEC_DIFF_V4_VERSION",
    "audit_spec_vs_candidate_submission_v4",
    "spec_diff_reward_hack_v4_6ring_gate_bps",
]
