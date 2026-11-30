#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""CLI wrapper delegating to `proofgate.lean_deadend_scanner` with standalone sys.path bootstrap."""

from __future__ import annotations

import pathlib
import sys

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from proofgate.lean_deadend_scanner import *  # noqa: E402,F401,F403
from proofgate.lean_deadend_scanner import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main())
