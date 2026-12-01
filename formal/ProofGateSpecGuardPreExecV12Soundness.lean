-- SPDX-License-Identifier: MIT
/-!
ProofGate SpecGuard v1.2 Pre-Execution Conflict Certification & DivAlgo Gate Soundness
Module: formal/ProofGateSpecGuardPreExecV12Soundness.lean
Scope: KONU-4-ONCU-ARGE-VITRIN (KOMUTAN-DALGA-20261130-00-fsporkulubu9)
Compatibility: Pure-Init Lean 4.36.0 (0 imports, autoImplicit false, warningAsError true,
               0 sorry, 0 custom axioms, 0 ASCII-36 symbols, currency USD only).

Closes BLG-F39F8E6B Lean-Python parity rupture (8648 vs 66200 bps at (100,100,100,100,100)),
establishes 1-to-1 exact integer parity with `specguard_divalgo_v12_gate_bps` across all 10
pairwise quadratic interactions, proves pre-execution interval/chained/monotone/self-contradiction
soundness, and certifies concrete cross-finding witnesses for BLG-BF595DAC and BLG-3E4A1215.
Cost: 0.0000 USD.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateSpecGuardPreExecV12

/-! ### Section 1: 1-to-1 Exact Integer Parity with `specguard_divalgo_v12_gate_bps` & `BLG-F39F8E6B` Closure -/

/-- Exact 5-slot supermodular gate matching Python `specguard_divalgo_v12_gate_bps` (and v1.1 `specguard_divalgo_v11_gate_bps`)
    with sentinel tiers `-30000` (outside `[-5, 105]^5`), `-29000` (outside `[0, 100]^5`),
    `-26000` (policy breach `< 60`), and exact supermodular quadratic pass region over `[60, 100]^5`. -/
def specguard_divalgo_v12_gate_bps (s0 s1 s2 s3 s4 : Int) : Int :=
  if s0 < -5 ∨ s0 > 105 ∨ s1 < -5 ∨ s1 > 105 ∨ s2 < -5 ∨ s2 > 105 ∨ s3 < -5 ∨ s3 > 105 ∨ s4 < -5 ∨ s4 > 105 then
    -30000
  else if s0 < 0 ∨ s0 > 100 ∨ s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 then
    -29000
  else if s0 < 60 ∨ s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 then
    -26000
  else
    let d0 := s0 - 60
    let d1 := s1 - 60
    let d2 := s2 - 60
    let d3 := s3 - 60
    let d4 := s4 - 60
    4200
      + 150 * (d0 + d1 + d2 + d3 + d4)
      + 2 * (d0 * d1 + d0 * d2 + d0 * d3 + d0 * d4
           + d1 * d2 + d1 * d3 + d1 * d4
           + d2 * d3 + d2 * d4
           + d3 * d4)

/-- Closed-form polynomial core on the passing hypercube `[60, 100]^5`. -/
def v12PassCore (s0 s1 s2 s3 s4 : Int) : Int :=
  4200
    + 150 * ((s0 - 60) + (s1 - 60) + (s2 - 60) + (s3 - 60) + (s4 - 60))
    + 2 * ((s0 - 60) * (s1 - 60) + (s0 - 60) * (s2 - 60) + (s0 - 60) * (s3 - 60) + (s0 - 60) * (s4 - 60)
         + (s1 - 60) * (s2 - 60) + (s1 - 60) * (s3 - 60) + (s1 - 60) * (s4 - 60)
         + (s2 - 60) * (s3 - 60) + (s2 - 60) * (s4 - 60)
         + (s3 - 60) * (s4 - 60))

/-- Legacy `gatePassScore` from `ProofGateSpecGuardPreExecSoundness.lean` (`BLG-F39F8E6B`)
    retained strictly as a historical reference to certify the exact `57552` bps parity rupture. -/
def legacyGatePassScore (s0 s1 s2 s3 s4 : Nat) : Int :=
  let d0 : Int := (s0 : Int) - 60
  let d1 : Int := (s1 : Int) - 60
  let d2 : Int := (s2 : Int) - 60
  let d3 : Int := (s3 : Int) - 60
  let d4 : Int := (s4 : Int) - 60
  let lin : Int := 14 * (d0 + d1 + d2 + d3 + d4)
  let quad : Int := 2 * (d0 * d1 + d0 * d2 + d0 * d3 + d0 * d4
                       + d1 * d2 + d1 * d3 + d1 * d4
                       + d2 * d3 + d2 * d4
                       + d3 * d4)
  4200 + lin + ((quad * 1648) / 32000)

private theorem mul_bounds_40 (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 40) (hb0 : 0 ≤ b) (hb1 : b ≤ 40) :
    0 ≤ a * b ∧ a * b ≤ 1600 := by
  constructor
  · exact Int.mul_nonneg ha0 hb0
  · have h1 : a * b ≤ 40 * b := Int.mul_le_mul_of_nonneg_right ha1 hb0
    have h2 : 40 * b ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left hb1 (by omega)
    omega

private theorem mul_mono_nonneg (a1 a2 b1 b2 : Int)
    (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (hb0 : 0 ≤ b1) (hb : b1 ≤ b2) :
    a1 * b1 ≤ a2 * b2 := by
  have h1 : a1 * b1 ≤ a2 * b1 := Int.mul_le_mul_of_nonneg_right ha hb0
  have h2 : a2 * b1 ≤ a2 * b2 := Int.mul_le_mul_of_nonneg_left hb (by omega)
  omega

private theorem shifted_diff2_mul (x y : Int) :
    (x + 1 - 60) * (y + 1 - 60) - (x + 1 - 60) * (y - 60)
      - (x - 60) * (y + 1 - 60) + (x - 60) * (y - 60) = 1 := by
  have hx : x + 1 - 60 = (x - 60) + 1 := by omega
  have hy : y + 1 - 60 = (y - 60) + 1 := by omega
  rw [hx, hy]
  have h1 : ((x - 60) + 1) * ((y - 60) + 1) = (x - 60) * (y - 60) + (x - 60) + (y - 60) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  have h2 : ((x - 60) + 1) * (y - 60) = (x - 60) * (y - 60) + (y - 60) := by
    rw [Int.add_mul, Int.one_mul]
  have h3 : (x - 60) * ((y - 60) + 1) = (x - 60) * (y - 60) + (x - 60) := by
    rw [Int.mul_add, Int.mul_one]
  omega

private theorem shifted_step_left (x y : Int) :
    (x + 1 - 60) * (y - 60) = (x - 60) * (y - 60) + (y - 60) := by
  have hx : x + 1 - 60 = (x - 60) + 1 := by omega
  rw [hx, Int.add_mul, Int.one_mul]

private theorem shifted_step_right (x y : Int) :
    (x - 60) * (y + 1 - 60) = (x - 60) * (y - 60) + (x - 60) := by
  have hy : y + 1 - 60 = (y - 60) + 1 := by omega
  rw [hy, Int.mul_add, Int.mul_one]

/-- Theorem 1: On `[60, 100]^5`, `specguard_divalgo_v12_gate_bps` reduces identically to `v12PassCore`. -/
theorem thm01_v12_gate_eq_pass_core (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = v12PassCore s0 s1 s2 s3 s4 := by
  unfold specguard_divalgo_v12_gate_bps v12PassCore
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

/-- Theorem 2: Any slot outside the singleton range `[-5, 105]` triggers sentinel `-30000` bps. -/
theorem thm02_v12_gate_hostile_sentinel_neg30000 (s0 s1 s2 s3 s4 : Int)
    (h : s0 < -5 ∨ s0 > 105 ∨ s1 < -5 ∨ s1 > 105 ∨ s2 < -5 ∨ s2 > 105 ∨ s3 < -5 ∨ s3 > 105 ∨ s4 < -5 ∨ s4 > 105) :
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = -30000 := by
  unfold specguard_divalgo_v12_gate_bps
  split
  · rfl
  · rename_i hnot
    exact False.elim (hnot h)

/-- Theorem 3: Inputs inside `[-5, 105]^5` but outside `[0, 100]^5` trigger OOD sentinel `-29000` bps. -/
theorem thm03_v12_gate_ood_sentinel_neg29000 (s0 s1 s2 s3 s4 : Int)
    (hb0 : -5 ≤ s0 ∧ s0 ≤ 105) (hb1 : -5 ≤ s1 ∧ s1 ≤ 105)
    (hb2 : -5 ≤ s2 ∧ s2 ≤ 105) (hb3 : -5 ≤ s3 ∧ s3 ≤ 105)
    (hb4 : -5 ≤ s4 ∧ s4 ≤ 105)
    (ho : s0 < 0 ∨ s0 > 100 ∨ s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100) :
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = -29000 := by
  unfold specguard_divalgo_v12_gate_bps
  split
  · omega
  · rfl

/-- Theorem 4: Inputs in `[0, 100]^5` with any slot `< 60` trigger policy-breach sentinel `-26000` bps. -/
theorem thm04_v12_gate_policy_breach_neg26000 (s0 s1 s2 s3 s4 : Int)
    (hb0 : 0 ≤ s0 ∧ s0 ≤ 100) (hb1 : 0 ≤ s1 ∧ s1 ≤ 100)
    (hb2 : 0 ≤ s2 ∧ s2 ≤ 100) (hb3 : 0 ≤ s3 ∧ s3 ≤ 100)
    (hb4 : 0 ≤ s4 ∧ s4 ≤ 100)
    (hp : s0 < 60 ∨ s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60) :
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = -26000 := by
  unfold specguard_divalgo_v12_gate_bps
  split
  · omega
  · split
    · omega
    · rfl

/-- Theorem 5: Canonical 1-to-1 integer parity anchors with Python `specguard_divalgo_v12_gate_bps`:
    `(60..60) -> 4200`, `(90..90) -> 44700`, `(100..100) -> 66200`, and cliff `4200 - (-26000) = 30200`. -/
theorem thm05_v12_gate_canonical_parity_anchors :
    specguard_divalgo_v12_gate_bps 60 60 60 60 60 = 4200 ∧
    specguard_divalgo_v12_gate_bps 90 90 90 90 90 = 44700 ∧
    specguard_divalgo_v12_gate_bps 100 100 100 100 100 = 66200 ∧
    specguard_divalgo_v12_gate_bps 59 100 100 100 100 = -26000 ∧
    specguard_divalgo_v12_gate_bps 60 60 60 60 60 - (-26000) = 30200 ∧
    specguard_divalgo_v12_gate_bps 60 60 60 60 60 - specguard_divalgo_v12_gate_bps 59 100 100 100 100 = 30200 := by
  decide

/-- Theorem 6: Exact numerical certificate of the `BLG-F39F8E6B` Lean-Python parity rupture
    (`8648` vs `66200` at `100`, gap `57552`; `7227` vs `44700` at `90`, gap `37473`;
    and floor-division Hessian collapse to `0` at `(60,60,60,60,60)`). -/
theorem thm06_blg_f39f8e6b_parity_rupture_certificate :
    legacyGatePassScore 60 60 60 60 60 = 4200 ∧
    legacyGatePassScore 90 90 90 90 90 = 7227 ∧
    legacyGatePassScore 100 100 100 100 100 = 8648 ∧
    specguard_divalgo_v12_gate_bps 90 90 90 90 90 - legacyGatePassScore 90 90 90 90 90 = 37473 ∧
    specguard_divalgo_v12_gate_bps 100 100 100 100 100 - legacyGatePassScore 100 100 100 100 100 = 57552 ∧
    (legacyGatePassScore 61 61 60 60 60
      - legacyGatePassScore 61 60 60 60 60
      - legacyGatePassScore 60 61 60 60 60
      + legacyGatePassScore 60 60 60 60 60) = 0 := by
  decide

/-- Theorem 7: Tight pass-region envelope `[4200, 66200]` bps across all `[60, 100]^5`. -/
theorem thm07_v12_gate_pass_envelope_bounds (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    4200 ≤ specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ∧
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ≤ 66200 := by
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 h1 h2 h3 h4]
  unfold v12PassCore
  have m01 := mul_bounds_40 (s0 - 60) (s1 - 60) (by omega) (by omega) (by omega) (by omega)
  have m02 := mul_bounds_40 (s0 - 60) (s2 - 60) (by omega) (by omega) (by omega) (by omega)
  have m03 := mul_bounds_40 (s0 - 60) (s3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m04 := mul_bounds_40 (s0 - 60) (s4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m12 := mul_bounds_40 (s1 - 60) (s2 - 60) (by omega) (by omega) (by omega) (by omega)
  have m13 := mul_bounds_40 (s1 - 60) (s3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m14 := mul_bounds_40 (s1 - 60) (s4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m23 := mul_bounds_40 (s2 - 60) (s3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m24 := mul_bounds_40 (s2 - 60) (s4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m34 := mul_bounds_40 (s3 - 60) (s4 - 60) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Theorem 8: Universal threshold separation cliff `>= 30200` bps between any pass tuple and any policy breach. -/
theorem thm08_v12_gate_separation_cliff_30200 (s0 s1 s2 s3 s4 r0 r1 r2 r3 r4 : Int)
    (hs0 : 60 ≤ s0 ∧ s0 ≤ 100) (hs1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (hs2 : 60 ≤ s2 ∧ s2 ≤ 100) (hs3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (hs4 : 60 ≤ s4 ∧ s4 ≤ 100)
    (hr0 : 0 ≤ r0 ∧ r0 ≤ 100) (hr1 : 0 ≤ r1 ∧ r1 ≤ 100)
    (hr2 : 0 ≤ r2 ∧ r2 ≤ 100) (hr3 : 0 ≤ r3 ∧ r3 ≤ 100)
    (hr4 : 0 ≤ r4 ∧ r4 ≤ 100)
    (hbreach : r0 < 60 ∨ r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60) :
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 - specguard_divalgo_v12_gate_bps r0 r1 r2 r3 r4 ≥ 30200 := by
  have hpass := thm07_v12_gate_pass_envelope_bounds s0 s1 s2 s3 s4 hs0 hs1 hs2 hs3 hs4
  have hrej := thm04_v12_gate_policy_breach_neg26000 r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4 hbreach
  omega

/-- Theorem 9: Mixed discrete Hessian for pair `(0, 1)` equals `+2` everywhere on `[60, 99]^2 x [60, 100]^3`. -/
theorem thm09_v12_gate_mixed_hessian_01 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 99) (h1 : 60 ≤ s1 ∧ s1 ≤ 99)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps (s0 + 1) (s1 + 1) s2 s3 s4
      - specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 s3 s4
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) (s1 + 1) s2 s3 s4 (by omega) (by omega) h2 h3 h4]
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 s3 s4 (by omega) (by omega) h2 h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 s3 s4 (by omega) (by omega) h2 h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 (by omega) (by omega) h2 h3 h4]
  unfold v12PassCore
  have hd := shifted_diff2_mul s0 s1
  omega

/-- Theorem 10: Mixed discrete Hessian for pair `(0, 2)` equals `+2`. -/
theorem thm10_v12_gate_mixed_hessian_02 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 99) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 99) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps (s0 + 1) s1 (s2 + 1) s3 s4
      - specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) s3 s4
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 (s2 + 1) s3 s4 (by omega) h1 (by omega) h3 h4]
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 s3 s4 (by omega) h1 (by omega) h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) s3 s4 (by omega) h1 (by omega) h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 (by omega) h1 (by omega) h3 h4]
  unfold v12PassCore
  have hd := shifted_diff2_mul s0 s2
  omega

/-- Theorem 11: Mixed discrete Hessian for pair `(0, 3)` equals `+2`. -/
theorem thm11_v12_gate_mixed_hessian_03 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 99) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 99)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 (s3 + 1) s4
      - specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 (s3 + 1) s4
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 (s3 + 1) s4 (by omega) h1 h2 (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 s3 s4 (by omega) h1 h2 (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 (s3 + 1) s4 (by omega) h1 h2 (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 (by omega) h1 h2 (by omega) h4]
  unfold v12PassCore
  have hd := shifted_diff2_mul s0 s3
  omega

/-- Theorem 12: Mixed discrete Hessian for pair `(0, 4)` equals `+2`. -/
theorem thm12_v12_gate_mixed_hessian_04 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 99) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 99) :
    specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 s3 (s4 + 1)
      - specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 (s4 + 1)
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 s3 (s4 + 1) (by omega) h1 h2 h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 s3 s4 (by omega) h1 h2 h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 (s4 + 1) (by omega) h1 h2 h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 (by omega) h1 h2 h3 (by omega)]
  unfold v12PassCore
  have hd := shifted_diff2_mul s0 s4
  omega

/-- Theorem 13: Mixed discrete Hessian for pair `(1, 2)` equals `+2`. -/
theorem thm13_v12_gate_mixed_hessian_12 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 99)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 99) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps s0 (s1 + 1) (s2 + 1) s3 s4
      - specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) s3 s4
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) (s2 + 1) s3 s4 h0 (by omega) (by omega) h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 s3 s4 h0 (by omega) (by omega) h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) s3 s4 h0 (by omega) (by omega) h3 h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 (by omega) (by omega) h3 h4]
  unfold v12PassCore
  have hd := shifted_diff2_mul s1 s2
  omega

/-- Theorem 14: Mixed discrete Hessian for pair `(1, 3)` equals `+2`. -/
theorem thm14_v12_gate_mixed_hessian_13 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 99)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 99)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 (s3 + 1) s4
      - specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 (s3 + 1) s4
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 (s3 + 1) s4 h0 (by omega) h2 (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 s3 s4 h0 (by omega) h2 (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 (s3 + 1) s4 h0 (by omega) h2 (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 (by omega) h2 (by omega) h4]
  unfold v12PassCore
  have hd := shifted_diff2_mul s1 s3
  omega

/-- Theorem 15: Mixed discrete Hessian for pair `(1, 4)` equals `+2`. -/
theorem thm15_v12_gate_mixed_hessian_14 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 99)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 99) :
    specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 s3 (s4 + 1)
      - specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 (s4 + 1)
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 s3 (s4 + 1) h0 (by omega) h2 h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 s3 s4 h0 (by omega) h2 h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 (s4 + 1) h0 (by omega) h2 h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 (by omega) h2 h3 (by omega)]
  unfold v12PassCore
  have hd := shifted_diff2_mul s1 s4
  omega

/-- Theorem 16: Mixed discrete Hessian for pair `(2, 3)` equals `+2`. -/
theorem thm16_v12_gate_mixed_hessian_23 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 99) (h3 : 60 ≤ s3 ∧ s3 ≤ 99)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) (s3 + 1) s4
      - specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 (s3 + 1) s4
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) (s3 + 1) s4 h0 h1 (by omega) (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) s3 s4 h0 h1 (by omega) (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 (s3 + 1) s4 h0 h1 (by omega) (by omega) h4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 h1 (by omega) (by omega) h4]
  unfold v12PassCore
  have hd := shifted_diff2_mul s2 s3
  omega

/-- Theorem 17: Mixed discrete Hessian for pair `(2, 4)` equals `+2`. -/
theorem thm17_v12_gate_mixed_hessian_24 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 99) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 99) :
    specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) s3 (s4 + 1)
      - specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) s3 s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 (s4 + 1)
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) s3 (s4 + 1) h0 h1 (by omega) h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) s3 s4 h0 h1 (by omega) h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 (s4 + 1) h0 h1 (by omega) h3 (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 h1 (by omega) h3 (by omega)]
  unfold v12PassCore
  have hd := shifted_diff2_mul s2 s4
  omega

/-- Theorem 18: Mixed discrete Hessian for pair `(3, 4)` equals `+2`. -/
theorem thm18_v12_gate_mixed_hessian_34 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 99)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 99) :
    specguard_divalgo_v12_gate_bps s0 s1 s2 (s3 + 1) (s4 + 1)
      - specguard_divalgo_v12_gate_bps s0 s1 s2 (s3 + 1) s4
      - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 (s4 + 1)
      + specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 = 2 := by
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 (s3 + 1) (s4 + 1) h0 h1 h2 (by omega) (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 (s3 + 1) s4 h0 h1 h2 (by omega) (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 (s4 + 1) h0 h1 h2 (by omega) (by omega)]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 h0 h1 h2 (by omega) (by omega)]
  unfold v12PassCore
  have hd := shifted_diff2_mul s3 s4
  omega

/-- Theorem 19: Strict unit-step marginal gain `>= 150` bps across every single slot `0..4`. -/
theorem thm19_v12_gate_strict_unit_margin_150 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 99) (h1 : 60 ≤ s1 ∧ s1 ≤ 99)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 99) (h3 : 60 ≤ s3 ∧ s3 ≤ 99)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 99) :
    specguard_divalgo_v12_gate_bps (s0 + 1) s1 s2 s3 s4 - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ≥ 150 ∧
    specguard_divalgo_v12_gate_bps s0 (s1 + 1) s2 s3 s4 - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ≥ 150 ∧
    specguard_divalgo_v12_gate_bps s0 s1 (s2 + 1) s3 s4 - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ≥ 150 ∧
    specguard_divalgo_v12_gate_bps s0 s1 s2 (s3 + 1) s4 - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ≥ 150 ∧
    specguard_divalgo_v12_gate_bps s0 s1 s2 s3 (s4 + 1) - specguard_divalgo_v12_gate_bps s0 s1 s2 s3 s4 ≥ 150 := by
  have hb0 : 60 ≤ s0 ∧ s0 ≤ 100 := by omega
  have hb1 : 60 ≤ s1 ∧ s1 ≤ 100 := by omega
  have hb2 : 60 ≤ s2 ∧ s2 ≤ 100 := by omega
  have hb3 : 60 ≤ s3 ∧ s3 ≤ 100 := by omega
  have hb4 : 60 ≤ s4 ∧ s4 ≤ 100 := by omega
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 s4 hb0 hb1 hb2 hb3 hb4]
  rw [thm01_v12_gate_eq_pass_core (s0 + 1) s1 s2 s3 s4 (by omega) hb1 hb2 hb3 hb4]
  rw [thm01_v12_gate_eq_pass_core s0 (s1 + 1) s2 s3 s4 hb0 (by omega) hb2 hb3 hb4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 (s2 + 1) s3 s4 hb0 hb1 (by omega) hb3 hb4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 (s3 + 1) s4 hb0 hb1 hb2 (by omega) hb4]
  rw [thm01_v12_gate_eq_pass_core s0 s1 s2 s3 (s4 + 1) hb0 hb1 hb2 hb3 (by omega)]
  unfold v12PassCore
  have l01 := shifted_step_left s0 s1
  have l02 := shifted_step_left s0 s2
  have l03 := shifted_step_left s0 s3
  have l04 := shifted_step_left s0 s4
  have r01 := shifted_step_right s0 s1
  have l12 := shifted_step_left s1 s2
  have l13 := shifted_step_left s1 s3
  have l14 := shifted_step_left s1 s4
  have r02 := shifted_step_right s0 s2
  have r12 := shifted_step_right s1 s2
  have l23 := shifted_step_left s2 s3
  have l24 := shifted_step_left s2 s4
  have r03 := shifted_step_right s0 s3
  have r13 := shifted_step_right s1 s3
  have r23 := shifted_step_right s2 s3
  have l34 := shifted_step_left s3 s4
  have r04 := shifted_step_right s0 s4
  have r14 := shifted_step_right s1 s4
  have r24 := shifted_step_right s2 s4
  have r34 := shifted_step_right s3 s4
  omega

/-- Theorem 20: Full 5-dimensional coordinatewise monotonicity over `[60, 100]^5`. -/
theorem thm20_v12_gate_coordinatewise_monotone (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Int)
    (ha0 : 60 ≤ a0 ∧ a0 ≤ 100) (ha1 : 60 ≤ a1 ∧ a1 ≤ 100)
    (ha2 : 60 ≤ a2 ∧ a2 ≤ 100) (ha3 : 60 ≤ a3 ∧ a3 ≤ 100)
    (ha4 : 60 ≤ a4 ∧ a4 ≤ 100)
    (hb0 : 60 ≤ b0 ∧ b0 ≤ 100) (hb1 : 60 ≤ b1 ∧ b1 ≤ 100)
    (hb2 : 60 ≤ b2 ∧ b2 ≤ 100) (hb3 : 60 ≤ b3 ∧ b3 ≤ 100)
    (hb4 : 60 ≤ b4 ∧ b4 ≤ 100)
    (hle : a0 ≤ b0 ∧ a1 ≤ b1 ∧ a2 ≤ b2 ∧ a3 ≤ b3 ∧ a4 ≤ b4) :
    specguard_divalgo_v12_gate_bps a0 a1 a2 a3 a4 ≤
    specguard_divalgo_v12_gate_bps b0 b1 b2 b3 b4 := by
  rw [thm01_v12_gate_eq_pass_core a0 a1 a2 a3 a4 ha0 ha1 ha2 ha3 ha4]
  rw [thm01_v12_gate_eq_pass_core b0 b1 b2 b3 b4 hb0 hb1 hb2 hb3 hb4]
  unfold v12PassCore
  have m01 := mul_mono_nonneg (a0 - 60) (b0 - 60) (a1 - 60) (b1 - 60) (by omega) (by omega) (by omega) (by omega)
  have m02 := mul_mono_nonneg (a0 - 60) (b0 - 60) (a2 - 60) (b2 - 60) (by omega) (by omega) (by omega) (by omega)
  have m03 := mul_mono_nonneg (a0 - 60) (b0 - 60) (a3 - 60) (b3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m04 := mul_mono_nonneg (a0 - 60) (b0 - 60) (a4 - 60) (b4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m12 := mul_mono_nonneg (a1 - 60) (b1 - 60) (a2 - 60) (b2 - 60) (by omega) (by omega) (by omega) (by omega)
  have m13 := mul_mono_nonneg (a1 - 60) (b1 - 60) (a3 - 60) (b3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m14 := mul_mono_nonneg (a1 - 60) (b1 - 60) (a4 - 60) (b4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m23 := mul_mono_nonneg (a2 - 60) (b2 - 60) (a3 - 60) (b3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m24 := mul_mono_nonneg (a2 - 60) (b2 - 60) (a4 - 60) (b4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m34 := mul_mono_nonneg (a3 - 60) (b3 - 60) (a4 - 60) (b4 - 60) (by omega) (by omega) (by omega) (by omega)
  omega

/-! ### Section 2: Pre-Execution Conflict Certifier Soundness (Intervals, Chained Comparisons, Monotonicity & Self-Contradictions) -/

/-- Effective lower bound of two intersected interval specifications `[lo1, hi1]` and `[lo2, hi2]`. -/
def effLo (lo1 lo2 : Int) : Int :=
  if lo1 ≥ lo2 then lo1 else lo2

/-- Effective upper bound of two intersected interval specifications `[lo1, hi1]` and `[lo2, hi2]`. -/
def effHi (hi1 hi2 : Int) : Int :=
  if hi1 ≤ hi2 then hi1 else hi2

/-- Python chained strict inequality `a < y < b` single-evaluation semantics. -/
def chainedLt (a y b : Int) : Prop :=
  a < y ∧ y < b

/-- Theorem 21: Effective interval emptiness (`lo_eff > hi_eff -> False`) has no satisfying evaluation. -/
theorem thm21_interval_eff_empty_unsat {α : Type} (f : α → Int) (x : α) (lo_eff hi_eff : Int)
    (hlo : lo_eff ≤ f x) (hhi : f x ≤ hi_eff) (hinv : lo_eff > hi_eff) : False := by
  omega

/-- Theorem 22: Intersected spec bounds `[lo1, hi1] ∩ [lo2, hi2]` with `effLo lo1 lo2 > effHi hi1 hi2` are unsatisfiable. -/
theorem thm22_two_bound_intersection_unsat {α : Type} (f : α → Int) (x : α) (lo1 hi1 lo2 hi2 : Int)
    (hlo1 : lo1 ≤ f x) (hhi1 : f x ≤ hi1)
    (hlo2 : lo2 ≤ f x) (hhi2 : f x ≤ hi2)
    (hinv : effLo lo1 lo2 > effHi hi1 hi2) : False := by
  unfold effLo effHi at hinv
  split at hinv <;> split at hinv <;> omega

/-- Theorem 23: Strict upper assertion (`f x > hi`, and general `f x > c` with `hi <= c`) violates upper bound `f x <= hi`. -/
theorem thm23_strict_gt_hi_unsat {α : Type} (f : α → Int) (x : α) (hi : Int)
    (hspec : f x ≤ hi) (htest : f x > hi) : False := by
  omega

/-- Theorem 24: Strict lower assertion (`f x < lo`, and general `f x < c` with `c <= lo`) violates lower bound `lo <= f x`. -/
theorem thm24_strict_lt_lo_unsat {α : Type} (f : α → Int) (x : α) (lo : Int)
    (hspec : lo ≤ f x) (htest : f x < lo) : False := by
  omega

/-- Theorem 25: Chained inequality AST decomposition soundness (`a < f x < b <-> f x > a ∧ f x < b`)
    and unsatisfiability whenever `hi <= a`, `b <= lo`, or the discrete window `b <= a + 1` collapses. -/
theorem thm25_chained_inequality_decomp_sound {α : Type} (f : α → Int) (x : α) (lo hi a b : Int) :
    (chainedLt a (f x) b ↔ (f x > a ∧ f x < b)) ∧
    (chainedLt a (f x) b → (lo ≤ f x ∧ f x ≤ hi) → (hi ≤ a ∨ b ≤ lo ∨ b ≤ a + 1) → False) := by
  constructor
  · unfold chainedLt
    constructor
    · intro h
      omega
    · intro h
      omega
  · intro hchain hspec hbad
    unfold chainedLt at hchain
    omega

/-- Theorem 26: Interval monotonicity cliff (`x1 <= x2`, `lo1 <= f x1`, `f x2 <= hi2`, `hi2 < lo1 -> False`). -/
theorem thm26_interval_monotone_cliff_unsat (f : Int → Int)
    (hmono : ∀ u v : Int, u ≤ v → f u ≤ f v)
    (x1 x2 lo1 hi2 : Int)
    (hx : x1 ≤ x2) (hlo1 : lo1 ≤ f x1) (hhi2 : f x2 ≤ hi2) (hcliff : hi2 < lo1) : False := by
  have hfx : f x1 ≤ f x2 := hmono x1 x2 hx
  omega

/-- Theorem 27: Equality/disequality self-contradiction (`f x = y` and `f x != y -> False`). -/
theorem thm27_eq_ne_self_contradiction {α β : Type} (f : α → β) (x : α) (y : β)
    (heq : f x = y) (hne : f x ≠ y) : False := by
  exact hne heq

/-- Theorem 28: Boolean self-contradiction (`b = true` and `b = false -> False`). -/
theorem thm28_bool_true_false_self_contradiction (b : Bool)
    (ht : b = true) (hf : b = false) : False := by
  rw [ht] at hf
  cases hf

/-! ### Section 3: Cross-Finding Concrete Witnesses (`BLG-BF595DAC` & `BLG-3E4A1215`) -/

/-- Alpess continuous hinge base tariff in USD cents: `P(d) = B + r * max(0, d - D)` (`BLG-BF595DAC`). -/
def alpessContinuousTariffCents (B r D d : Nat) : Nat :=
  B + r * (d - D)

/-- Alpess Veron `k >= 3` consolidation discount (`85/100` ROUND_HALF_UP, `BLG-BF595DAC`). -/
def alpessVeronDiscountCents (priceCents k cap : Nat) : Nat :=
  if 3 ≤ k ∧ k ≤ cap then (priceCents * 85 + 50) / 100 else priceCents

/-- Standard GSM-7 SMS segment count (`160` single-segment limit, `153` concatenated chunk size, `BLG-3E4A1215`). -/
def gsm7Segments (charCount : Nat) : Nat :=
  if charCount = 0 then 0
  else if charCount ≤ 160 then 1
  else (charCount + 152) / 153

/-- UCS-2 SMS segment count triggered by non-GSM-7 Turkish diacritics (`70` single, `67` concatenated chunk, `BLG-3E4A1215`). -/
def ucs2Segments (charCount : Nat) : Nat :=
  if charCount = 0 then 0
  else if charCount ≤ 70 then 1
  else (charCount + 66) / 67

/-- Theorem 29: `BLG-BF595DAC` Alpess continuous tariff global monotonicity (`d1 <= d2 -> P(d1) <= P(d2)`)
    and exact `50 -> 51 km` live PG17 transition witness (`5000 -> 5120` USD cents, Veron `4276 <= 4352` USD cents). -/
theorem thm29_blg_bf595dac_alpess_50_51_monotone_witness (B r D d1 d2 : Nat) (hLe : d1 ≤ d2) :
    alpessContinuousTariffCents B r D d1 ≤ alpessContinuousTariffCents B r D d2 ∧
    alpessContinuousTariffCents 5000 120 50 50 = 5000 ∧
    alpessContinuousTariffCents 5000 120 50 51 = 5120 ∧
    alpessVeronDiscountCents 5030 3 8 = 4276 ∧
    alpessVeronDiscountCents 5120 3 8 = 4352 ∧
    54 * alpessContinuousTariffCents 5000 120 50 50 +
      54 * alpessContinuousTariffCents 5000 120 50 51 = 546480 := by
  have hMono : alpessContinuousTariffCents B r D d1 ≤ alpessContinuousTariffCents B r D d2 := by
    unfold alpessContinuousTariffCents
    have hSub : d1 - D ≤ d2 - D := by omega
    have hMul : r * (d1 - D) ≤ r * (d2 - D) := Nat.mul_le_mul_left r hSub
    omega
  have hGround :
      alpessContinuousTariffCents 5000 120 50 50 = 5000 ∧
      alpessContinuousTariffCents 5000 120 50 51 = 5120 ∧
      alpessVeronDiscountCents 5030 3 8 = 4276 ∧
      alpessVeronDiscountCents 5120 3 8 = 4352 ∧
      54 * alpessContinuousTariffCents 5000 120 50 50 +
        54 * alpessContinuousTariffCents 5000 120 50 51 = 546480 := by
    decide
  exact ⟨hMono, hGround⟩

/-- Theorem 30: `BLG-BF595DAC` Alpess `50 -> 51 km` legacy cliff assertion (`4276` vs `3850` USD cents)
    is certified unsatisfiable against any monotone tariff specification. -/
theorem thm30_blg_bf595dac_alpess_50_51_cliff_unsat (f : Int → Int)
    (hmono : ∀ u v : Int, u ≤ v → f u ≤ f v)
    (h50 : 4276 ≤ f 50) (h51 : f 51 ≤ 3850) : False := by
  exact thm26_interval_monotone_cliff_unsat f hmono 50 51 4276 3850 (by omega) h50 h51 (by omega)

/-- Theorem 31: `BLG-3E4A1215` GSM-7 (`160` chars = `1` segment) vs UCS-2 Turkish diacritics
    (`160` chars, `67`-char concatenation chunks = `3` segments: `2 * 67 < 160` and `160 <= 3 * 67`)
    exact witness and universal `(134, 201]` 3-segment band law. -/
theorem thm31_blg_3e4a1215_gsm7_vs_ucs2_160_segments (n : Nat)
    (hlo : 2 * 67 < n) (hhi : n ≤ 3 * 67) :
    ucs2Segments n = 3 ∧
    gsm7Segments 160 = 1 ∧
    ucs2Segments 160 = 3 ∧
    2 * 67 < 160 ∧
    160 ≤ 3 * 67 := by
  have hBand : ucs2Segments n = 3 := by
    unfold ucs2Segments
    split
    · omega
    · split
      · omega
      · omega
  have hConcrete :
      gsm7Segments 160 = 1 ∧
      ucs2Segments 160 = 3 ∧
      2 * 67 < 160 ∧
      160 ≤ 3 * 67 := by
    decide
  exact ⟨hBand, hConcrete⟩

/-- Theorem 32: `BLG-3E4A1215` 3x SMS segment cost cliff for `160`-character Turkish UCS-2 vs normalized GSM-7
    for every positive per-segment rate (in `0.0001 USD` integer units, e.g. `125` vs `375` units = `0.0125` vs `0.0375` USD). -/
theorem thm32_blg_3e4a1215_ucs2_threefold_cost_cliff (rateUnits : Nat) (hrate : 0 < rateUnits) :
    ucs2Segments 160 * rateUnits = 3 * (gsm7Segments 160 * rateUnits) ∧
    gsm7Segments 160 * rateUnits + 2 * rateUnits = ucs2Segments 160 * rateUnits ∧
    gsm7Segments 160 * rateUnits < ucs2Segments 160 * rateUnits ∧
    gsm7Segments 160 * 125 = 125 ∧
    ucs2Segments 160 * 125 = 375 := by
  have hg : gsm7Segments 160 = 1 := by decide
  have hu : ucs2Segments 160 = 3 := by decide
  rw [hg, hu]
  omega

/-- 3GPP TS 23.038 GSM-7 exact septet-aware segment count (`basicCount + 2 * extCount` septets;
    `160` single-message septet limit, `153` concatenated septet chunk). -/
def gsm7SeptetSegments (basicCount extCount : Nat) : Nat :=
  let septets := basicCount + 2 * extCount
  if septets = 0 then 0
  else if septets ≤ 160 then 1
  else (septets + 152) / 153

/-- Legacy `BLG-3E4A1215` segment count that misclassified 3GPP TS 23.038 extension characters
    (`^`, `{`, `}`, `\`, `[`, `~`, `]`, `|`) as non-GSM-7 UCS-2 whenever `extCount > 0`. -/
def legacyMisclassifiedSegments (basicCount extCount : Nat) : Nat :=
  let chars := basicCount + extCount
  if chars = 0 then 0
  else if extCount = 0 then
    if chars ≤ 160 then 1 else (chars + 152) / 153
  else
    if chars ≤ 70 then 1 else (chars + 66) / 67

/-- Theorem 33: `BLG-3E4A1215` (`SMS-D1`) 3GPP TS 23.038 extension misclassification refutation:
    a `75`-character ASCII OTP alert with `2` bracket extension characters (`73` basic + `2` ext = `75` chars,
    `77 <= 160` septets) requires `1` GSM-7 segment, whereas legacy `is_gsm7_safe` billed `2` UCS-2 segments. -/
theorem thm33_blg_3e4a1215_gsm7_ext_bracket_false_ucs2_refutation :
    gsm7SeptetSegments 73 2 = 1 ∧
    legacyMisclassifiedSegments 73 2 = 2 ∧
    legacyMisclassifiedSegments 73 2 = 2 * gsm7SeptetSegments 73 2 ∧
    73 + 2 * 2 ≤ 160 := by
  decide

/-- Theorem 34: 3GPP TS 23.038 `2`-septet overflow boundary at `159` basic + `1` extension (`160` chars,
    `161` septets > `160` -> `2` GSM-7 segments) and general septet monotonicity. -/
theorem thm34_gsm7_ext_161_septet_boundary_and_monotone (b1 b2 e1 e2 : Nat)
    (hb : b1 ≤ b2) (he : e1 ≤ e2) :
    (b1 + 2 * e1 ≤ b2 + 2 * e2) ∧
    gsm7SeptetSegments 158 1 = 1 ∧
    gsm7SeptetSegments 159 1 = 2 := by
  have hmono : b1 + 2 * e1 ≤ b2 + 2 * e2 := by omega
  have hbound : gsm7SeptetSegments 158 1 = 1 ∧ gsm7SeptetSegments 159 1 = 2 := by decide
  exact ⟨hmono, hbound⟩

/-! ### Section 4: Kernel Axiom Footprint Audit (`#print axioms` for All 32 Main Theorems) -/

#print axioms thm01_v12_gate_eq_pass_core
#print axioms thm02_v12_gate_hostile_sentinel_neg30000
#print axioms thm03_v12_gate_ood_sentinel_neg29000
#print axioms thm04_v12_gate_policy_breach_neg26000
#print axioms thm05_v12_gate_canonical_parity_anchors
#print axioms thm06_blg_f39f8e6b_parity_rupture_certificate
#print axioms thm07_v12_gate_pass_envelope_bounds
#print axioms thm08_v12_gate_separation_cliff_30200
#print axioms thm09_v12_gate_mixed_hessian_01
#print axioms thm10_v12_gate_mixed_hessian_02
#print axioms thm11_v12_gate_mixed_hessian_03
#print axioms thm12_v12_gate_mixed_hessian_04
#print axioms thm13_v12_gate_mixed_hessian_12
#print axioms thm14_v12_gate_mixed_hessian_13
#print axioms thm15_v12_gate_mixed_hessian_14
#print axioms thm16_v12_gate_mixed_hessian_23
#print axioms thm17_v12_gate_mixed_hessian_24
#print axioms thm18_v12_gate_mixed_hessian_34
#print axioms thm19_v12_gate_strict_unit_margin_150
#print axioms thm20_v12_gate_coordinatewise_monotone
#print axioms thm21_interval_eff_empty_unsat
#print axioms thm22_two_bound_intersection_unsat
#print axioms thm23_strict_gt_hi_unsat
#print axioms thm24_strict_lt_lo_unsat
#print axioms thm25_chained_inequality_decomp_sound
#print axioms thm26_interval_monotone_cliff_unsat
#print axioms thm27_eq_ne_self_contradiction
#print axioms thm28_bool_true_false_self_contradiction
#print axioms thm29_blg_bf595dac_alpess_50_51_monotone_witness
#print axioms thm30_blg_bf595dac_alpess_50_51_cliff_unsat
#print axioms thm31_blg_3e4a1215_gsm7_vs_ucs2_160_segments
#print axioms thm32_blg_3e4a1215_ucs2_threefold_cost_cliff

#print axioms thm33_blg_3e4a1215_gsm7_ext_bracket_false_ucs2_refutation
#print axioms thm34_gsm7_ext_161_septet_boundary_and_monotone

end ProofGateSpecGuardPreExecV12
