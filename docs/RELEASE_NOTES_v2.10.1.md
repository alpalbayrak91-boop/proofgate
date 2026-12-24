# ProofGate v2.10.1 Release Notes

Patch release over `v2.10.0` (`9c5e9cd1`) delivering honest static-only labeling across all Lean static entrypoints and fixing first-time-user CLI/documentation friction.

## Highlights
- **PR #156 (`ee08f42`):** Aligns `check-lean-v3` and `check_lean_source()` static-only passes with `STATIC_ACCEPT_NOT_COMPILED` (`evidence_level: "STATIC_ONLY"`, `kernel_checked: false`) and dynamic CLI help version.
- **PR #157 (`89b4112`):**
  - Adds `proofgate --version` / `-V`.
  - Fixes stale `"2.1.0"` in `proofgate --self-test` to report `proofgate.__version__` (`2.10.1`).
  - Emits an actionable `stderr` warning when `check-kernel --receipt-out` writes a `SKIPPED_NO_TOOLCHAIN` receipt without Lean 4.
  - Updates `README.md` Ed25519 receipt and `--oeis-snapshot` quickstarts to be directly copy-pasteable (`Proof.lean`, `--require-toolchain`, `oeis_local.json`).
  - Fixes `tests/test_docs_and_hygiene.py` to check `docs/index.html` dynamically against `proofgate.__version__`.
- **Pages Alignment (`312f9c7`):** Aligns `docs/index.html` version strings.

## Installation
```bash
pip install "proofgate @ git+https://github.com/alpalbayrak91-boop/proofgate@v2.10.1"
```
