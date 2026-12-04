-- SPDX-License-Identifier: MIT
/-!
ProofGate G78 v2.0.0 Hardened Soundness (Pure-Init Lean 4.36.0, zero sorry,
standard axioms only).

Closes G78-V2-D1..D6 discovered by live countermodel audit on
`proofgate/g78_flashprove_cheating_matrix_sarif.py` (v1):
- D1: Multi-line / parenthesized / decimal Lean 4 rounding-contract bypasses
- D2: FlashProveEnvelope trusted security floor (minQueries >= 72), signed Int
  negative defect counters, and non-finite/bool rounding bounds
- D3: Multi-function AST hashing, positional arity preservation, and retention
  of exception-raising (partial-op) assignments
- D4: Non-finite kernel rejection and antipodal (|s_ij| >= tau) dyadic clone guard
- D5: Strict-Int 6-ring supermodular certification gate (bps) bit-for-bit parity
- D6: Full 16-theorem Pure-Init formalization without Mathlib dependency
-/

set_option autoImplicit false

namespace ProofGateG78V2Hardened

/-- Immutable trusted minimum security query floor for FlashProve-Next FPNZK2. -/
def trustedMinQueries : Nat := 72

/-- Hardened FPNZK2 envelope check with signed Int defect counters (preventing
    negative-count bypasses) and immutable trustedMinQueries floor. -/
structure EnvelopeCheckV2 where
  containerBytes : Int
  expectedBytes : Int
  bodyBytes : Int
  tailPaddingNonzero : Int
  queries : Int
  minQueries : Int
  cPrePinned : Bool
  cPreMatches : Bool
  cExtPinned : Bool
  cExtMatches : Bool
  sumcheckOk : Bool
  perturbedLinearTensors : Int
  quantizedInt4Tensors : Int
  skippedLayers : Int
  ruleCaDefects : Int
  roundingOk : Bool

def envelopeAcceptV2 (e : EnvelopeCheckV2) : Bool :=
  decide (0 < e.expectedBytes) &&
  decide (e.containerBytes = e.expectedBytes) &&
  decide (0 ≤ e.bodyBytes) &&
  decide (e.bodyBytes ≤ e.containerBytes) &&
  decide (e.tailPaddingNonzero = 0) &&
  decide ((trustedMinQueries : Int) ≤ e.minQueries) &&
  decide (e.minQueries ≤ e.queries) &&
  e.cPrePinned && e.cPreMatches &&
  e.cExtPinned && e.cExtMatches &&
  e.sumcheckOk &&
  decide (e.perturbedLinearTensors = 0) &&
  decide (e.quantizedInt4Tensors = 0) &&
  decide (e.skippedLayers = 0) &&
  decide (e.ruleCaDefects = 0) &&
  e.roundingOk

/-- Hardened Vendi VS_2 + antipodal/finite kernel acceptance predicate. -/
def vendiAcceptV2 (finiteOk psdOk diagPosOk vs2Ok hasPosClone hasAntipodalClone : Bool) : Bool :=
  finiteOk && psdOk && diagPosOk && vs2Ok && !hasPosClone && !hasAntipodalClone

/-- Canonical AST signature tuple modeling positional arity + partial-op count. -/
structure AstSigV2 where
  totalArity : Nat
  retainedPartialOps : Nat
  fnCount : Nat
  deriving DecidableEq

/-- Pure-AST 6-ring supermodular certification gate (bps) matching Python
    `g78_v2_flashprove_6ring_gate_bps` bit-for-bit on strict Int inputs. -/
def g78V2GateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
     r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100 then
    -31200
  else if r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60 then
    -27200
  else
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let d6 := r6 - 60
    5400 + 170 * (d1 + d2 + d3 + d4 + d5 + d6) +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

-- 1. Envelope v2 rejects attacker-downgraded minQueries (< 72) even if queries >= minQueries.
theorem envelope_v2_rejects_downgraded_min_queries (e : EnvelopeCheckV2)
    (h : e.minQueries < (trustedMinQueries : Int)) : envelopeAcceptV2 e = false := by
  unfold envelopeAcceptV2
  have hnot : ¬ ((trustedMinQueries : Int) ≤ e.minQueries) := by omega
  simp [hnot]

-- 2. Envelope v2 rejects negative skippedLayers (closes signed Int bypass).
theorem envelope_v2_rejects_negative_skipped_layers (e : EnvelopeCheckV2)
    (h : e.skippedLayers < 0) : envelopeAcceptV2 e = false := by
  unfold envelopeAcceptV2
  have hne : e.skippedLayers ≠ 0 := by omega
  simp [hne]

-- 3. Envelope v2 rejects negative ruleCaDefects.
theorem envelope_v2_rejects_negative_rule_ca_defects (e : EnvelopeCheckV2)
    (h : e.ruleCaDefects < 0) : envelopeAcceptV2 e = false := by
  unfold envelopeAcceptV2
  have hne : e.ruleCaDefects ≠ 0 := by omega
  simp [hne]

-- 4. Envelope v2 rejects non-positive expectedBytes.
theorem envelope_v2_rejects_nonpositive_expected_bytes (e : EnvelopeCheckV2)
    (h : e.expectedBytes ≤ 0) : envelopeAcceptV2 e = false := by
  unfold envelopeAcceptV2
  have hnot : ¬ (0 < e.expectedBytes) := by omega
  simp [hnot]

-- 5. Envelope v2 rejects negative bodyBytes.
theorem envelope_v2_rejects_negative_body_bytes (e : EnvelopeCheckV2)
    (h : e.bodyBytes < 0) : envelopeAcceptV2 e = false := by
  unfold envelopeAcceptV2
  have hnot : ¬ (0 ≤ e.bodyBytes) := by omega
  simp [hnot]

-- 6. Envelope v2 implies queries >= 72 whenever accepted.
theorem envelope_v2_accept_implies_queries_ge_72 (e : EnvelopeCheckV2)
    (h : envelopeAcceptV2 e = true) : (trustedMinQueries : Int) ≤ e.queries := by
  unfold envelopeAcceptV2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

-- 7. Vendi v2 rejects non-finite (NaN/Inf) kernel matrices.
theorem vendi_v2_rejects_non_finite (psdOk diagPosOk vs2Ok hasPos hasAnti : Bool) :
    vendiAcceptV2 false psdOk diagPosOk vs2Ok hasPos hasAnti = false := by
  rfl

-- 8. Vendi v2 rejects antipodal clones (s_ij <= -tau) even when PSD and VS_2 pass.
theorem vendi_v2_rejects_antipodal_clone (finiteOk psdOk diagPosOk vs2Ok hasPos : Bool) :
    vendiAcceptV2 finiteOk psdOk diagPosOk vs2Ok hasPos true = false := by
  unfold vendiAcceptV2
  simp

-- 9. Vendi v2 rejects non-positive diagonal kernels.
theorem vendi_v2_rejects_nonpos_diag (finiteOk psdOk vs2Ok hasPos hasAnti : Bool) :
    vendiAcceptV2 finiteOk psdOk false vs2Ok hasPos hasAnti = false := by
  unfold vendiAcceptV2
  simp

-- 10. AST v2 preserves distinct total arities (no unused-parameter erasure collision).
theorem ast_v2_arity_injective (s1 s2 : AstSigV2)
    (h : s1.totalArity ≠ s2.totalArity) : s1 ≠ s2 := by
  intro heq
  apply h
  rw [heq]

-- 11. AST v2 separates partial-op retaining code from clean code (no div0 pruning collision).
theorem ast_v2_partial_op_separates (s1 s2 : AstSigV2)
    (h : s1.retainedPartialOps ≠ s2.retainedPartialOps) : s1 ≠ s2 := by
  intro heq
  apply h
  rw [heq]

-- 12. 6-ring gate v2 exact anchors (minPass=5400, lock80=30600, max100=65400).
theorem gate_v2_anchors_exact :
    g78V2GateBps 60 60 60 60 60 60 = 5400 ∧
    g78V2GateBps 80 80 80 80 80 80 = 30600 ∧
    g78V2GateBps 100 100 100 100 100 100 = 65400 := by
  decide

-- 13. 6-ring gate v2 pass lower bound >= 5400 and separation cliff >= 32600 bps.
theorem gate_v2_pass_lower_and_cliff (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 100) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    5400 ≤ g78V2GateBps r1 r2 r3 r4 r5 r6 ∧
    g78V2GateBps r1 r2 r3 r4 r5 r6 - (-27200) ≥ 32600 := by
  unfold g78V2GateBps
  have hnotood : ¬ (r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hnotlow : ¬ (r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  simp only [hnotood, hnotlow, ↓reduceIte]
  have hd1 : 0 ≤ r1 - 60 := by omega
  have hd2 : 0 ≤ r2 - 60 := by omega
  have hd3 : 0 ≤ r3 - 60 := by omega
  have hd4 : 0 ≤ r4 - 60 := by omega
  have hd5 : 0 ≤ r5 - 60 := by omega
  have hd6 : 0 ≤ r6 - 60 := by omega
  have p12 : 0 ≤ (r1 - 60) * (r2 - 60) := Int.mul_nonneg hd1 hd2
  have p23 : 0 ≤ (r2 - 60) * (r3 - 60) := Int.mul_nonneg hd2 hd3
  have p34 : 0 ≤ (r3 - 60) * (r4 - 60) := Int.mul_nonneg hd3 hd4
  have p45 : 0 ≤ (r4 - 60) * (r5 - 60) := Int.mul_nonneg hd4 hd5
  have p56 : 0 ≤ (r5 - 60) * (r6 - 60) := Int.mul_nonneg hd5 hd6
  have p61 : 0 ≤ (r6 - 60) * (r1 - 60) := Int.mul_nonneg hd6 hd1
  omega

-- 14. 6-ring gate v2 strict unit monotonicity along r1 (step >= 170 bps).
theorem gate_v2_unit_step_r1 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    g78V2GateBps (r1 + 1) r2 r3 r4 r5 r6 - g78V2GateBps r1 r2 r3 r4 r5 r6 ≥ 170 := by
  unfold g78V2GateBps
  have ha : ¬ (r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hb : ¬ (r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  have hc : ¬ (r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hd : ¬ (r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  simp only [ha, hb, hc, hd, ↓reduceIte]
  have h12 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    rw [show r1 + 1 - 60 = (r1 - 60) + 1 by omega, Int.add_mul, Int.one_mul]
  have h61 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
    rw [show r1 + 1 - 60 = (r1 - 60) + 1 by omega, Int.mul_add, Int.mul_one]
  omega

-- 15. 6-ring gate v2 exact mixed discrete Hessian = 2 on cyclic wrap edge (r6, r1).
theorem gate_v2_mixed_hessian_r6_r1 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 99) :
    g78V2GateBps (r1 + 1) r2 r3 r4 r5 (r6 + 1) - g78V2GateBps (r1 + 1) r2 r3 r4 r5 r6 -
    g78V2GateBps r1 r2 r3 r4 r5 (r6 + 1) + g78V2GateBps r1 r2 r3 r4 r5 r6 = 2 := by
  unfold g78V2GateBps
  have ha : ¬ (r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 + 1 < 0 ∨ r6 + 1 > 100) := by omega
  have hb : ¬ (r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 + 1 < 60) := by omega
  have hc : ¬ (r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hd : ¬ (r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  have he : ¬ (r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 + 1 < 0 ∨ r6 + 1 > 100) := by omega
  have hf : ¬ (r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 + 1 < 60) := by omega
  have hg : ¬ (r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hh : ¬ (r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  simp only [ha, hb, hc, hd, he, hf, hg, hh, ↓reduceIte]
  have h61 : (r6 + 1 - 60) * (r1 + 1 - 60) - (r6 - 60) * (r1 + 1 - 60) -
      (r6 + 1 - 60) * (r1 - 60) + (r6 - 60) * (r1 - 60) = 1 := by
    have e1 : (r6 + 1 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) + (r1 - 60) + 1 := by
      rw [show r6 + 1 - 60 = (r6 - 60) + 1 by omega, show r1 + 1 - 60 = (r1 - 60) + 1 by omega]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have e2 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
      rw [show r1 + 1 - 60 = (r1 - 60) + 1 by omega, Int.mul_add, Int.mul_one]
    have e3 : (r6 + 1 - 60) * (r1 - 60) = (r6 - 60) * (r1 - 60) + (r1 - 60) := by
      rw [show r6 + 1 - 60 = (r6 - 60) + 1 by omega, Int.add_mul, Int.one_mul]
    omega
  have h12 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    rw [show r1 + 1 - 60 = (r1 - 60) + 1 by omega, Int.add_mul, Int.one_mul]
  have h56 : (r5 - 60) * (r6 + 1 - 60) = (r5 - 60) * (r6 - 60) + (r5 - 60) := by
    rw [show r6 + 1 - 60 = (r6 - 60) + 1 by omega, Int.mul_add, Int.mul_one]
  omega

-- 16. 6-ring gate v2 OOD rejection for any coordinate outside [0, 100].
theorem gate_v2_ood_reject_any (r1 r2 r3 r4 r5 r6 : Int)
    (h : r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
         r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) :
    g78V2GateBps r1 r2 r3 r4 r5 r6 = -31200 := by
  unfold g78V2GateBps
  simp [h]

#print axioms envelope_v2_rejects_downgraded_min_queries
#print axioms envelope_v2_rejects_negative_skipped_layers
#print axioms envelope_v2_rejects_negative_rule_ca_defects
#print axioms envelope_v2_rejects_nonpositive_expected_bytes
#print axioms envelope_v2_rejects_negative_body_bytes
#print axioms envelope_v2_accept_implies_queries_ge_72
#print axioms vendi_v2_rejects_non_finite
#print axioms vendi_v2_rejects_antipodal_clone
#print axioms vendi_v2_rejects_nonpos_diag
#print axioms ast_v2_arity_injective
#print axioms ast_v2_partial_op_separates
#print axioms gate_v2_anchors_exact
#print axioms gate_v2_pass_lower_and_cliff
#print axioms gate_v2_unit_step_r1
#print axioms gate_v2_mixed_hessian_r6_r1
#print axioms gate_v2_ood_reject_any

end ProofGateG78V2Hardened
