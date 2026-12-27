#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Executable zero-chr(36) wrapper forwarding directly to scripts/run_lean_syntax_oracle_ci_gate.py."""
from __future__ import annotations

import pathlib
import sys

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR.parent) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR.parent))

from scripts.run_lean_syntax_oracle_ci_gate import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main())
