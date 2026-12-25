# SPDX-FileCopyrightText: 2026 AlpLab / ProofGate Contributors
# SPDX-License-Identifier: MIT
"""Backward-compatible re-export shim for `proofgate.ast_prescreen_a3`.

Canonical wheel-packaged implementation lives in `proofgate/ast_prescreen_a3.py` so
`pip install proofgate` works without requiring the repository-only `benchmarks/` tree.
"""
from __future__ import annotations

from proofgate.ast_prescreen_a3 import *  # noqa: F401,F403
