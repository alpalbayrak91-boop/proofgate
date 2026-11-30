#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""CLI entrypoint and re-export wrapper for proofgate.lean_deadend_scanner v2.1.0."""

from __future__ import annotations

import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from proofgate.lean_deadend_scanner import *  # noqa: F401,F403
from proofgate.lean_deadend_scanner import main

if __name__ == "__main__":
    sys.exit(main())
