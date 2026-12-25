# Zero-Binary Stdlib LRAT & Orbit-Exhaustion Quickstart (`builtin-lrat`)

This directory contains a self-contained, zero-binary example of both standalone LRAT UNSAT proof verification (`proofgate check-lrat`) and end-to-end `UPSTREAM_AND_POLICY_VERIFIED` finite-orbit verification (`proofgate check-orbit`) using ProofGate's pure-Python standard-library LRAT checker (`proofgate.lrat_checker`).

No external C binaries (`lrat-check` or `drat-trim`) and no third-party Python packages are required.

## Mathematical Instance

- Ground set: 4 elements (`x_1..x_4`), valid objects = 2-element subsets (`6` masks).
- Symmetry group: cyclic group `C_4` of order `4` (`2` canonical orbits: `0b0011 = 3` of size `4`, `0b0101 = 5` of size `2`).
- `c4_missing_orbit.cnf` (`p cnf 4 14`): exact missing-orbit Boolean query (`8` cardinality clauses + `6` orbit-member blocking clauses).
- `c4_missing_orbit.lrat`: `9` Pure-RUP addition steps and `1` deletion step deriving the empty clause (`23 0 ...`).

## Commands

```bash
# 1. Standalone DIMACS CNF + LRAT certificate verification (Pure-RUP + exact step pin)
proofgate check-lrat \
  --cnf examples/builtin_lrat_quickstart/c4_missing_orbit.cnf \
  --proof examples/builtin_lrat_quickstart/c4_missing_orbit.lrat \
  --require-pure-rup \
  --expected-add-steps 9

# 2. OASIS SARIF v2.1.0 output for CI / GitHub Code Scanning
proofgate check-lrat \
  --cnf examples/builtin_lrat_quickstart/c4_missing_orbit.cnf \
  --proof examples/builtin_lrat_quickstart/c4_missing_orbit.lrat \
  --require-pure-rup \
  --format sarif

# 3. End-to-end orbit receipt + live stdlib LRAT + trusted upstream pin
proofgate check-orbit --verify \
  --receipt examples/builtin_lrat_quickstart/c4_orbit_builtin_lrat_receipt.json \
  --adapter examples/builtin_lrat_quickstart/c4_orbit_adapter.py \
  --cnf examples/builtin_lrat_quickstart/c4_missing_orbit.cnf \
  --proof examples/builtin_lrat_quickstart/c4_missing_orbit.lrat \
  --require-pure-rup \
  --expected-add-steps 9 \
  --upstream-artifact examples/builtin_lrat_quickstart/c4_upstream_anchor.json
```
