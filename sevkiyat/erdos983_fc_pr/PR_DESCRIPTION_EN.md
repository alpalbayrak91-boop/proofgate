# feat(ErdosProblems/983): prove `erdos_983.variants.upper_bound`

## Summary

Proves `Erdos983.erdos_983.variants.upper_bound` in `FormalConjectures/ErdosProblems/983.lean` without changing any existing definition, theorem signature, docstring, or category tag:

```lean
theorem erdos_983.variants.upper_bound (n : ℕ) :
    f (Nat.primeCounting n + 1) n ≤ 2 * Nat.primeCounting (Nat.sqrt n) + 1
```

## Proof Overview (Erdős–Straus 1970, [Er70b, p. 139, (14)])

Let `m = Nat.primeCounting (Nat.sqrt n)`.

1. **Small regime (`Nat.primeCounting n ≤ 2 * m + 1`):** Follows immediately from `erdos_983.variants.le_primeCounting`.
2. **Large regime (`2 * m + 2 ≤ Nat.primeCounting n`):** Given any `A ⊆ Finset.Icc 1 n` with `A.card = Nat.primeCounting n + 1`, split primes up to `n` into `S0` (primes `≤ √n`, cardinality `m`) and `Plarge` (primes in `(√n, n]`, cardinality `π(n) - m ≥ m + 2`). Every `a ∈ A` has at most one prime factor in `Plarge` (`p * q ≥ (√n + 1)^2 > n` for distinct `p, q > √n`), yielding the disjoint decomposition `A = A0 ∪ ⋃_{p ∈ Plarge} Ap`.
3. Partition `Plarge` into `P2` (`|Ap| ≥ 2`), `P1` (`|Ap| = 1`), and `P0` (`|Ap| = 0`). Double counting gives the exact identity
   `A0.card + ∑ p ∈ P2, ((Ap p).card - 1) = P0.card + m + 1 ≥ m + 1`,
   from which a three-way case split (`m + 1 ≤ P2.card`, `P2.card < m + 1 ≤ P2.card + P1.card`, and `P2.card + P1.card < m + 1`) constructs an explicit prime set `S` of cardinality `2 * m + 1` with `2 * m + 1 < numSmooth A S`.

## Verification

- Verified directly on `fc-upstream` (`leanprover/lean4:v4.33.1`, commit `f743e2f2fdf4331b0f64b6a080fde80458815edc`) with `lake --wfail build +FormalConjectures.ErdosProblems.«983»` (`EXIT=0`, 38.835s, 0 warnings, 0 `sorry`, max line length `<= 100` columns).
- Patch `0001-prove-erdos-983-upper-bound.patch` (14,774 B, SHA-256 `9d9d20cd681db185ffed0b0f04fb2bbe0d2be7b557d309fde2672cf03fa77ca9`) generated deterministically by `sevkiyat/erdos983_fc_pr/build_patch.py` (`git apply --check` `EXIT=0` on both `main` `f743e2f` and `origin/main` `f606af1`).
- `#print axioms Erdos983.erdos_983.variants.upper_bound` inside `FormalConjecturesTest` reports only standard axioms: `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`).
- Standalone Mathlib file `formal/Erdos983UpperBoundMathlib.lean` (SHA-256 `cac094f04c3a6e41420bed8b86fb33804ee0e03de176eeeb4cfb5311461cdc54`) and 4-gate patch meta-auditor `tools/fc_patch_meta_auditor_v1.py` + `formal/Erdos983FcPatchMetaAuditSoundness.lean` (16/16 Pure-Init Lean 4.36.0 `--trust=0 -DwarningAsError=true` theorems, 10/10 `pytest -W error`).

## AI Assistance Disclosure

AI tools (Gemini in AlpLab Bulut v15) assisted with formalization, Lean proof engineering, and independent property-based testing; all proofs were kernel-checked with `lake --wfail build` on Lean 4.33.1 and `--trust=0 -DwarningAsError=true` on Lean 4.36.0.
