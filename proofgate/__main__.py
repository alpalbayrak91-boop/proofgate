# SPDX-License-Identifier: MIT
"""Package CLI entrypoint enabling `python3 -m proofgate ...` alongside `python3 -m proofgate.cli ...`."""
from __future__ import annotations

from .cli import main

if __name__ == "__main__":
    raise SystemExit(main())
