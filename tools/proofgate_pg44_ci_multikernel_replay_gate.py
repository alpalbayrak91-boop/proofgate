# SPDX-License-Identifier: MIT
#!/usr/bin/env python3
"""ProofGate PG-44 Hardened 4-Kernel 3-Runtime NDJSON Replay CI Gate (CLI wrapper).

Re-exports the canonical zero-dependency module `proofgate.pg44_multikernel_replay_gate`
covering DR-KONU-PG-44 Traps 1, 2, 3 and hardening vectors H1..H10 (13 SARIF v2.1.0 rules).
"""

from __future__ import annotations

import sys
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from proofgate.pg44_multikernel_replay_gate import (  # noqa: E402, F401
    BANNED_KERNELS,
    DECL_COUNT_REQUIRED_KERNELS,
    DEFAULT_KERNELS,
    DEFAULT_TOOLCHAIN,
    KERNEL_RUNTIMES,
    SARIF_RULES,
    STANDARD_AXIOM_TUPLES,
    STANDARD_AXIOMS,
    build_sarif_v210,
    inspect_ndjson_stream,
    main,
    verify_ndjson_multikernel,
)

if __name__ == "__main__":
    sys.exit(main())
