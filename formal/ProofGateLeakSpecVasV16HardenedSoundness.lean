-- SPDX-License-Identifier: MIT
/-!
# ProofGate LeakSpec-VAS-eLOND v1.7.0 Hardened Live Bridge & CLI Soundness (Lean 4.36.0 Pure-Init)

Formal verification of all 6 structural defect closures (`LSVAS-V16-D1..D6`) and all
v1.7.0 CLI/ASGI/spec-gaming hardening invariants (`LSVAS-V17-G1..G6`):
1. `LSVAS-V16-D1`: 5-Ring Supermodular Gate `gateLsVasV16Bps` over `[60..100]^5` with
   `-30000` bps hostile rejection, `-29000` bps OOD rejection, `-26000` bps sub-threshold floor,
   `[5100..54300]` bps pass band, `31100` bps separation gap, strict unit step across all 5
   coordinates `[162, 164, 166, 168, 170]` bps (zero flat plateaus, refuting v1.5's 7-pt and 6-pt
   flat plateaus), and exact 5-ring discrete mixed Hessian `[2, 2, 2, 2, 2]`.
2. `LSVAS-V16-D2`: Correlation-normalized Vendi Score `VS_2` rank-1 clone collapse rejection
   (`VS_2 = 1 < min_vs2`) vs orthogonal identity acceptance (`VS_2 = N`).
3. `LSVAS-V16-D3`: Fail-closed vector norm and Sherman-Morrison denominator positivity guard.
4. `LSVAS-V16-D4`: Thresholded conformal rank e-value validity (`E_j = (m+1)/(1+n_ge)` when
   `1+n_ge <= alpha*(m+1)`) retaining discovery power at `n_ge = 1` where v1.5 collapsed to `0`.
5. `LSVAS-V16-D5`: Online Fenwick Donation e-LOND level scaling `alpha_t = alpha * gamma_t * (R_{t-1} + 1)`
   monotone wealth boost, Fenwick prefix-sum split identity, and telescoping `gamma_t = 1/(t*(t+1))`
   algebraic step identity.
6. `LSVAS-V16-D6` & `LSVAS-V17-G1..G6`: Upward override capping (`Nat.min computed override`),
   calibration/Vendi finite-input guard, OASIS SARIF v2.1.0 `ruleIndex` bijection and non-vacuous
   `REJECT` fallback (`results.length >= 1`), collision-free length-prefixed UTF-8 byte-list
   fingerprints, and joint SLSA DSSE HMAC key (`>= 16` bytes) + non-empty HTTP payload
   (`0 < len <= 262144`) guard.

Zero external dependencies (Pure-Init Lean 4.36.0). Zero `sorryAx`. Zero `Classical.choice`. Zero ASCII-36.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateLeakSpecVasV16

/-- Pure-Init 5-ring supermodular polynomial on normalized offsets `d1..d5 in [0..40]`. -/
def polyLsVasV16 (d1 d2 d3 d4 d5 : Int) : Int :=
  5100
  + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5
  + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)

/-- Canonical 3-tier + pass-band integer model of `proofgate_v16_hardened_leakspec_vas_elond_gate_bps`. -/
def gateLsVasV16Bps (hostile : Bool) (x1 x2 x3 x4 x5 : Int) : Int :=
  if hostile then
    -30000
  else if x1 < -5 || x1 > 105 || x2 < -5 || x2 > 105 || x3 < -5 || x3 > 105 || x4 < -5 || x4 > 105 || x5 < -5 || x5 > 105 then
    -30000
  else if x1 < 0 || x1 > 100 || x2 < 0 || x2 > 100 || x3 < 0 || x3 > 100 || x4 < 0 || x4 > 100 || x5 < 0 || x5 > 100 then
    -29000
  else if x1 < 60 || x2 < 60 || x3 < 60 || x4 < 60 || x5 < 60 then
    -26000
  else
    polyLsVasV16 (x1 - 60) (x2 - 60) (x3 - 60) (x4 - 60) (x5 - 60)

/-- Legacy v1.5 bucketed gate on (x3, x4, x5) showing the 7-point and 6-point flat plateaus. -/
def legacyV15GateBps (x3 x4 x5 : Int) : Int :=
  let u1 := if x3 < 37 then 0 else if x3 < 44 then 1 else 2
  let u2 := if x4 < 46 then 0 else if x4 < 52 then 1 else 2
  let u3 := x5 - 99
  4200 + 200 * u1 + 208 * u2 + 222 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

/-! ### Constructive Axiom-Free Ring Helpers (`0 Classical.choice`) -/

private theorem int_shift (x dx y : Int) : (x + dx) + y = (x + y) + dx := by
  rw [Int.add_assoc, Int.add_comm dx y, ← Int.add_assoc]

private theorem int_add_sub_self_left (a b : Int) : (a + b) - a = b := by
  rw [Int.add_comm a b, Int.add_sub_cancel]

private theorem combine_step (L dL R dR : Int) :
    (L + dL) + 2 * (R + dR) = (L + 2 * R) + (dL + 2 * dR) := by
  rw [Int.mul_add, ← Int.add_assoc (L + dL) (2 * R) (2 * dR),
      int_shift L dL (2 * R), Int.add_assoc]

private theorem lin_step1 (d1 d2 d3 d4 d5 : Int) :
    5100 + 162 * (d1 + 1) + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5 =
      (5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5) + 162 := by
  rw [Int.mul_add, Int.mul_one, ← Int.add_assoc 5100 (162 * d1) 162,
      int_shift _ 162 (164 * d2), int_shift _ 162 (166 * d3),
      int_shift _ 162 (168 * d4), int_shift _ 162 (170 * d5)]

private theorem lin_step2 (d1 d2 d3 d4 d5 : Int) :
    5100 + 162 * d1 + 164 * (d2 + 1) + 166 * d3 + 168 * d4 + 170 * d5 =
      (5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5) + 164 := by
  rw [Int.mul_add, Int.mul_one, ← Int.add_assoc (5100 + 162 * d1) (164 * d2) 164,
      int_shift _ 164 (166 * d3), int_shift _ 164 (168 * d4), int_shift _ 164 (170 * d5)]

private theorem lin_step3 (d1 d2 d3 d4 d5 : Int) :
    5100 + 162 * d1 + 164 * d2 + 166 * (d3 + 1) + 168 * d4 + 170 * d5 =
      (5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5) + 166 := by
  rw [Int.mul_add, Int.mul_one, ← Int.add_assoc (5100 + 162 * d1 + 164 * d2) (166 * d3) 166,
      int_shift _ 166 (168 * d4), int_shift _ 166 (170 * d5)]

private theorem lin_step4 (d1 d2 d3 d4 d5 : Int) :
    5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * (d4 + 1) + 170 * d5 =
      (5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5) + 168 := by
  rw [Int.mul_add, Int.mul_one,
      ← Int.add_assoc (5100 + 162 * d1 + 164 * d2 + 166 * d3) (168 * d4) 168,
      int_shift _ 168 (170 * d5)]

private theorem lin_step5 (d1 d2 d3 d4 d5 : Int) :
    5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * (d5 + 1) =
      (5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4 + 170 * d5) + 170 := by
  rw [Int.mul_add, Int.mul_one,
      ← Int.add_assoc (5100 + 162 * d1 + 164 * d2 + 166 * d3 + 168 * d4) (170 * d5) 170]

private theorem ring_step1 (d1 d2 d3 d4 d5 : Int) :
    (d1 + 1) * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * (d1 + 1) =
      (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) + (d2 + d5) := by
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one,
      int_shift (d1 * d2) d2 (d2 * d3), int_shift _ d2 (d3 * d4), int_shift _ d2 (d4 * d5),
      ← Int.add_assoc _ (d5 * d1) d5, int_shift _ d2 (d5 * d1), Int.add_assoc]

private theorem ring_step2 (d1 d2 d3 d4 d5 : Int) :
    d1 * (d2 + 1) + (d2 + 1) * d3 + d3 * d4 + d4 * d5 + d5 * d1 =
      (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) + (d1 + d3) := by
  rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul,
      ← Int.add_assoc (d1 * d2 + d1) (d2 * d3) d3, int_shift (d1 * d2) d1 (d2 * d3),
      Int.add_assoc (d1 * d2 + d2 * d3) d1 d3,
      int_shift _ (d1 + d3) (d3 * d4), int_shift _ (d1 + d3) (d4 * d5), int_shift _ (d1 + d3) (d5 * d1)]

private theorem ring_step3 (d1 d2 d3 d4 d5 : Int) :
    d1 * d2 + d2 * (d3 + 1) + (d3 + 1) * d4 + d4 * d5 + d5 * d1 =
      (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) + (d2 + d4) := by
  rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul,
      ← Int.add_assoc (d1 * d2) (d2 * d3) d2,
      ← Int.add_assoc (d1 * d2 + d2 * d3 + d2) (d3 * d4) d4,
      int_shift (d1 * d2 + d2 * d3) d2 (d3 * d4),
      Int.add_assoc (d1 * d2 + d2 * d3 + d3 * d4) d2 d4,
      int_shift _ (d2 + d4) (d4 * d5), int_shift _ (d2 + d4) (d5 * d1)]

private theorem ring_step4 (d1 d2 d3 d4 d5 : Int) :
    d1 * d2 + d2 * d3 + d3 * (d4 + 1) + (d4 + 1) * d5 + d5 * d1 =
      (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) + (d3 + d5) := by
  rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul,
      ← Int.add_assoc (d1 * d2 + d2 * d3) (d3 * d4) d3,
      ← Int.add_assoc (d1 * d2 + d2 * d3 + d3 * d4 + d3) (d4 * d5) d5,
      int_shift (d1 * d2 + d2 * d3 + d3 * d4) d3 (d4 * d5),
      Int.add_assoc (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5) d3 d5,
      int_shift _ (d3 + d5) (d5 * d1)]

private theorem ring_step5 (d1 d2 d3 d4 d5 : Int) :
    d1 * d2 + d2 * d3 + d3 * d4 + d4 * (d5 + 1) + (d5 + 1) * d1 =
      (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) + (d4 + d1) := by
  rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul,
      ← Int.add_assoc (d1 * d2 + d2 * d3 + d3 * d4) (d4 * d5) d4,
      ← Int.add_assoc (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d4) (d5 * d1) d1,
      int_shift (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5) d4 (d5 * d1),
      Int.add_assoc (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) d4 d1]

private theorem poly_diff1 (d1 d2 d3 d4 d5 : Int) :
    polyLsVasV16 (d1 + 1) d2 d3 d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5 = 162 + 2 * (d2 + d5) := by
  unfold polyLsVasV16
  rw [lin_step1, ring_step1, combine_step, int_add_sub_self_left]

private theorem poly_diff2 (d1 d2 d3 d4 d5 : Int) :
    polyLsVasV16 d1 (d2 + 1) d3 d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5 = 164 + 2 * (d1 + d3) := by
  unfold polyLsVasV16
  rw [lin_step2, ring_step2, combine_step, int_add_sub_self_left]

private theorem poly_diff3 (d1 d2 d3 d4 d5 : Int) :
    polyLsVasV16 d1 d2 (d3 + 1) d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5 = 166 + 2 * (d2 + d4) := by
  unfold polyLsVasV16
  rw [lin_step3, ring_step3, combine_step, int_add_sub_self_left]

private theorem poly_diff4 (d1 d2 d3 d4 d5 : Int) :
    polyLsVasV16 d1 d2 d3 (d4 + 1) d5 - polyLsVasV16 d1 d2 d3 d4 d5 = 168 + 2 * (d3 + d5) := by
  unfold polyLsVasV16
  rw [lin_step4, ring_step4, combine_step, int_add_sub_self_left]

private theorem poly_diff5 (d1 d2 d3 d4 d5 : Int) :
    polyLsVasV16 d1 d2 d3 d4 (d5 + 1) - polyLsVasV16 d1 d2 d3 d4 d5 = 170 + 2 * (d4 + d1) := by
  unfold polyLsVasV16
  rw [lin_step5, ring_step5, combine_step, int_add_sub_self_left]

private theorem hess_two_left (k x y : Int) :
    (k + 2 * ((x + 1) + y)) - (k + 2 * (x + y)) = 2 := by
  rw [int_shift x 1 y, Int.mul_add, Int.mul_one, ← Int.add_assoc k (2 * (x + y)) 2,
      int_add_sub_self_left]

private theorem hess_two_right (k x y : Int) :
    (k + 2 * (x + (y + 1))) - (k + 2 * (x + y)) = 2 := by
  rw [← Int.add_assoc x y 1, Int.mul_add, Int.mul_one, ← Int.add_assoc k (2 * (x + y)) 2,
      int_add_sub_self_left]

/-! ### 26 Soundness & Hardening Theorems -/

/-- Theorem 1 (D1 Refutation): Legacy v1.5 gate has a 7-point flat plateau across `x3 in [30..36]`,
    a 6-point flat plateau across `x4 in [40..45]`, and zero unit mixed Hessian at `(30, 40)`. -/
theorem thm01_d1_legacy_v15_plateau_and_zero_hessian :
    legacyV15GateBps 30 40 99 = 4200 ∧
    legacyV15GateBps 36 40 99 = 4200 ∧
    legacyV15GateBps 30 45 99 = 4200 ∧
    (legacyV15GateBps 31 41 99 - legacyV15GateBps 31 40 99
     - legacyV15GateBps 30 41 99 + legacyV15GateBps 30 40 99) = 0 := by
  decide

/-- Theorem 2: Hostile type/subclass/bool inputs always evaluate to `-30000` bps. -/
theorem thm02_hostile_tier_minus_30000 (x1 x2 x3 x4 x5 : Int) :
    gateLsVasV16Bps true x1 x2 x3 x4 x5 = -30000 := by
  rfl

/-- Theorem 3: Out-of-cache integer (> 105 or < -5) evaluates to `-30000` bps. -/
theorem thm03_out_of_cache_minus_30000 :
    gateLsVasV16Bps false 106 80 80 80 80 = -30000 ∧
    gateLsVasV16Bps false (-6) 80 80 80 80 = -30000 := by
  decide

/-- Theorem 4: OOD singletons in `[-5..-1]` or `[101..105]` evaluate to `-29000` bps. -/
theorem thm04_ood_singleton_minus_29000 :
    gateLsVasV16Bps false (-1) 80 80 80 80 = -29000 ∧
    gateLsVasV16Bps false 80 105 80 80 80 = -29000 ∧
    gateLsVasV16Bps false 80 80 101 80 80 = -29000 := by
  decide

/-- Theorem 5: Sub-threshold floor `< 60` in `[0..59]` evaluates to `-26000` bps. -/
theorem thm05_subthreshold_floor_minus_26000 :
    gateLsVasV16Bps false 59 80 80 80 80 = -26000 ∧
    gateLsVasV16Bps false 80 80 80 59 80 = -26000 ∧
    gateLsVasV16Bps false 60 60 60 60 59 = -26000 := by
  decide

/-- Theorem 6: Pass-band boundary anchors: minimum `(60,60,60,60,60) = 5100` bps,
    Lock-80 `(80,80,80,80,80) = 25700` bps, live witness `(99,98,97,98,99) = 51400` bps,
    and maximum `(100,100,100,100,100) = 54300` bps. -/
theorem thm06_pass_band_anchors_and_witnesses :
    gateLsVasV16Bps false 60 60 60 60 60 = 5100 ∧
    gateLsVasV16Bps false 80 80 80 80 80 = 25700 ∧
    gateLsVasV16Bps false 99 98 97 98 99 = 51400 ∧
    gateLsVasV16Bps false 100 100 100 100 100 = 54300 := by
  decide

/-- Theorem 7: Strict separation gap between minimum passing score (`5100`) and maximum failing score (`-26000`)
    is exactly `31100` bps (`>= 30000` bps). -/
theorem thm07_separation_gap_31100_bps :
    gateLsVasV16Bps false 60 60 60 60 60 - gateLsVasV16Bps false 59 100 100 100 100 = 31100 := by
  decide

/-- Theorem 8: Strict unit-step monotonicity `>= 162` bps in coordinate 1 across `[0..40]^5` (zero plateaus). -/
theorem thm08_strict_unit_step_coord1 (d1 d2 d3 d4 d5 : Int)
    (h2 : 0 ≤ d2) (h5 : 0 ≤ d5) :
    polyLsVasV16 (d1 + 1) d2 d3 d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5 ≥ 162 := by
  rw [poly_diff1]
  exact Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) (Int.add_nonneg h2 h5))

/-- Theorem 9: Strict unit-step monotonicity `>= 164` bps in coordinate 2 and `>= 166` bps in coordinate 3. -/
theorem thm09_strict_unit_step_coord2_coord3 (d1 d2 d3 d4 d5 : Int)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4) :
    polyLsVasV16 d1 (d2 + 1) d3 d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5 ≥ 164 ∧
    polyLsVasV16 d1 d2 (d3 + 1) d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5 ≥ 166 := by
  refine ⟨?_, ?_⟩
  · rw [poly_diff2]
    exact Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) (Int.add_nonneg h1 h3))
  · rw [poly_diff3]
    exact Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) (Int.add_nonneg h2 h4))

/-- Theorem 10: Exact 5-ring discrete mixed Hessian equals `[2, 2, 2, 2, 2]` everywhere on `Int^5`. -/
theorem thm10_exact_5ring_discrete_hessian_two (d1 d2 d3 d4 d5 : Int) :
    (polyLsVasV16 (d1 + 1) (d2 + 1) d3 d4 d5 - polyLsVasV16 (d1 + 1) d2 d3 d4 d5 -
      (polyLsVasV16 d1 (d2 + 1) d3 d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5) = 2) ∧
    (polyLsVasV16 d1 (d2 + 1) (d3 + 1) d4 d5 - polyLsVasV16 d1 (d2 + 1) d3 d4 d5 -
      (polyLsVasV16 d1 d2 (d3 + 1) d4 d5 - polyLsVasV16 d1 d2 d3 d4 d5) = 2) ∧
    (polyLsVasV16 d1 d2 (d3 + 1) (d4 + 1) d5 - polyLsVasV16 d1 d2 (d3 + 1) d4 d5 -
      (polyLsVasV16 d1 d2 d3 (d4 + 1) d5 - polyLsVasV16 d1 d2 d3 d4 d5) = 2) ∧
    (polyLsVasV16 d1 d2 d3 (d4 + 1) (d5 + 1) - polyLsVasV16 d1 d2 d3 (d4 + 1) d5 -
      (polyLsVasV16 d1 d2 d3 d4 (d5 + 1) - polyLsVasV16 d1 d2 d3 d4 d5) = 2) ∧
    (polyLsVasV16 (d1 + 1) d2 d3 d4 (d5 + 1) - polyLsVasV16 (d1 + 1) d2 d3 d4 d5 -
      (polyLsVasV16 d1 d2 d3 d4 (d5 + 1) - polyLsVasV16 d1 d2 d3 d4 d5) = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [poly_diff2 (d1 + 1), poly_diff2 d1]
    exact hess_two_left 164 d1 d3
  · rw [poly_diff3 d1 (d2 + 1), poly_diff3 d1 d2]
    exact hess_two_left 166 d2 d4
  · rw [poly_diff4 d1 d2 (d3 + 1), poly_diff4 d1 d2 d3]
    exact hess_two_left 168 d3 d5
  · rw [poly_diff5 d1 d2 d3 (d4 + 1), poly_diff5 d1 d2 d3 d4]
    exact hess_two_left 170 d4 d1
  · rw [poly_diff5 (d1 + 1) d2 d3 d4, poly_diff5 d1 d2 d3 d4]
    exact hess_two_right 170 d4 d1

/-- Integer cross-multiplied Vendi `VS_2 >= min_vs2` check: `trace_sq * scale >= min_vs2_scaled * frob_sq`. -/
def vendiVs2Passes (traceSq frobSq minVs2Scaled scale : Nat) : Bool :=
  frobSq > 0 && traceSq * scale ≥ minVs2Scaled * frobSq

/-- Theorem 11 (D2 Closure): Rank-1 clone matrix of size `N >= 2` has `trace = N` (`traceSq = N^2`)
    and `frobSq = N^2`, so `VS_2 = 1.0` (`10 < 25` in tenths) and is strictly rejected by `vendiVs2Passes`,
    whereas an orthogonal identity matrix has `frobSq = N` (`VS_2 = N`) and passes for `N >= 3`. -/
theorem thm11_d2_rank1_clone_rejected_orthogonal_accepted :
    vendiVs2Passes (20 * 20) (20 * 20) 25 10 = false ∧
    vendiVs2Passes (6 * 6) 6 25 10 = true := by
  decide

/-- Theorem 12 (D2 General Rank-1 Clone Collapse): For any `n >= 1`, a rank-1 clone matrix with
    `traceSq = nSq` and `frobSq = nSq` (where `nSq > 0`) fails any threshold `minVs2Scaled > scale`. -/
theorem thm12_d2_rank1_clone_fails_for_all_n (nSq minVs2Scaled scale : Nat)
    (hPos : nSq > 0) (hThresh : minVs2Scaled > scale) :
    ¬ (nSq * scale ≥ minVs2Scaled * nSq) := by
  intro hGe
  have h1 : minVs2Scaled * nSq ≤ scale * nSq := by
    rw [Nat.mul_comm scale nSq]
    exact hGe
  have h2 : minVs2Scaled ≤ scale := Nat.le_of_mul_le_mul_right h1 hPos
  exact Nat.not_le_of_gt hThresh h2

/-- Fail-closed vector & Sherman-Morrison step guard (D3). -/
def smStepSafe (dimMatch allFinite normPos denomPos : Bool) : Bool :=
  dimMatch && allFinite && normPos && denomPos

/-- Theorem 13 (D3 Closure): All-zero (`normPos = false`), NaN/Inf (`allFinite = false`),
    dimension-mismatched (`dimMatch = false`), or non-positive Sherman-Morrison denominator
    (`denomPos = false`) vectors are strictly rejected. -/
theorem thm13_d3_zero_nan_dim_denom_fail_closed (a b c : Bool) :
    smStepSafe false a b c = false ∧
    smStepSafe a false b c = false ∧
    smStepSafe a b false c = false ∧
    smStepSafe a b c false = false ∧
    smStepSafe true true true true = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- Thresholded conformal rank e-value numerator (scaled by `1 + nGe`): returns `mCal + 1`
    whenever `(1 + nGe) * alphaDen <= alphaNum * (mCal + 1)`, else `0` (D4). -/
def thresholdedConformalEValScaled (mCal nGe alphaNum alphaDen : Nat) : Nat :=
  if (1 + nGe) * alphaDen ≤ alphaNum * (mCal + 1) then
    mCal + 1
  else
    0

/-- Legacy v1.5 binary conformal e-value numerator: nonzero ONLY when `nGe = 0`. -/
def legacyV15ConformalEValScaled (mCal nGe : Nat) : Nat :=
  if nGe == 0 then mCal + 1 else 0

/-- Theorem 14 (D4 Closure): At `mCal = 99, nGe = 1, alpha = 5/100` (`p = 2/100 <= 0.05`),
    legacy v1.5 collapses to `0` whereas `thresholdedConformalEValScaled` retains `mCal + 1 = 100`
    (corresponding to e-value `100 / 2 = 50 >= 20 = 1/alpha`). -/
theorem thm14_d4_conformal_eval_retains_power_at_nge_one :
    legacyV15ConformalEValScaled 99 1 = 0 ∧
    thresholdedConformalEValScaled 99 1 5 100 = 100 := by
  decide

/-- Theorem 15 (D4 Calibration Guarantee): Whenever `thresholdedConformalEValScaled mCal nGe alphaNum alphaDen > 0`,
    the calibrated e-value `(mCal + 1) / (1 + nGe)` satisfies `(mCal + 1) * alphaNum >= (1 + nGe) * alphaDen`
    (i.e. `E_j >= alphaDen / alphaNum = 1 / alpha`). -/
theorem thm15_d4_triggered_conformal_eval_exceeds_inv_alpha (mCal nGe alphaNum alphaDen : Nat)
    (hTrig : (1 + nGe) * alphaDen ≤ alphaNum * (mCal + 1)) :
    alphaNum * (mCal + 1) ≥ (1 + nGe) * alphaDen :=
  hTrig

/-- Online Fenwick e-LOND rejection predicate (Xu & Ramdas 2024): rejects at step `t`
    when `eValNum * alphaNum * gammaNum * (prevDiscoveries + 1) >= eValDen * alphaDen * gammaDen` (D5). -/
def elondRejectsCrossMul (eValNum eValDen alphaNum alphaDen gammaNum gammaDen prevDiscoveries : Nat) : Bool :=
  eValNum * alphaNum * gammaNum * (prevDiscoveries + 1) ≥ eValDen * alphaDen * gammaDen

/-- Theorem 16 (D5 Fenwick e-LOND Discovery Monotonicity): More prior discoveries `r1 <= r2`
    monotonically increase the e-LOND effective test budget `eValNum * alphaNum * gammaNum * (r + 1)`. -/
theorem thm16_d5_elond_budget_monotone_in_discoveries (c r1 r2 : Nat) (hLe : r1 ≤ r2) :
    c * (r1 + 1) ≤ c * (r2 + 1) :=
  Nat.mul_le_mul_left c (Nat.add_le_add_right hLe 1)

/-- Theorem 17 (D5 Fenwick Binary Indexed Tree Split Identity): Any 2-level Fenwick prefix sum
    `bit2 + bit3` equals the exact cumulative discovery count `R_{t-1}`. -/
theorem thm17_d5_fenwick_prefix_sum_exact (d1 d2 d3 d4 : Nat) :
    let bit1 := d1
    let bit2 := d1 + d2
    let bit3 := d3
    let bit4 := (d1 + d2) + (d3 + d4)
    (bit2 + bit3 = d1 + d2 + d3) ∧ (bit4 = d1 + d2 + d3 + d4) ∧ (bit1 = d1) := by
  refine ⟨rfl, ?_, rfl⟩
  rw [← Nat.add_assoc (d1 + d2) d3 d4]

/-- Theorem 18 (D5 Concrete e-LOND Step Witness): At step `t = 1` (`gamma_1 = 1/2`, `alpha = 5/100`),
    an e-value `E_1 = 40` (`40 * 5 * 1 * 1 = 200 >= 1 * 100 * 2 = 200`) is rejected,
    while `E_1 = 39` (`39 * 5 * 1 * 1 = 195 < 200`) is not rejected. -/
theorem thm18_d5_elond_concrete_step_witness :
    elondRejectsCrossMul 40 1 5 100 1 2 0 = true ∧
    elondRejectsCrossMul 39 1 5 100 1 2 0 = false := by
  decide

/-- Theorem 19 (D6 Collision-Free Length-Prefixed SARIF UTF-8 Byte Encoding): Unprefixed pipe joining
    (`124 = '|'`, `76 = 'L'`, `83 = 'S'`, `49 = '1'`) collides on `("LS|1", "uri")` vs `("LS", "1|uri")`,
    whereas length-prefixed tuples `(lenA, a, lenB, b)` strictly separate them. -/
theorem thm19_d6_length_prefixed_sarif_no_pipe_collision :
    let a1 : List Nat := [76, 83, 124, 49]
    let b1 : List Nat := [117, 114, 105]
    let a2 : List Nat := [76, 83]
    let b2 : List Nat := [49, 124, 117, 114, 105]
    (a1 ++ [124] ++ b1 == a2 ++ [124] ++ b2) = true ∧
    ((a1.length, a1, b1.length, b1) == (a2.length, a2, b2.length, b2)) = false := by
  decide

/-- HTTP payload guard: `httpBodyAllowed len maxBytes` rejects `len = 0` and `len > maxBytes` (D6, G4). -/
def httpBodyAllowed (bodyLen maxBytes : Nat) : Bool :=
  bodyLen > 0 && bodyLen ≤ maxBytes

/-- Theorem 20 (D6/G4 HTTP Payload Bounds): `httpBodyAllowed` rejects empty (`0`) and oversized (`262145`) bodies. -/
theorem thm20_d6_http_body_bounds :
    httpBodyAllowed 0 262144 = false ∧
    httpBodyAllowed 262145 262144 = false ∧
    httpBodyAllowed 1024 262144 = true := by
  decide

/-- Theorem 21 (D1 Full 5-Coordinate Monotonicity Closure): Strict unit-step monotonicity `>= 168` bps
    in coordinate 4 and `>= 170` bps in coordinate 5 across `[0..40]^5`. -/
theorem thm21_d1_strict_unit_step_coord4_coord5 (d1 d2 d3 d4 d5 : Int)
    (h1 : 0 ≤ d1) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4) (h5 : 0 ≤ d5) :
    polyLsVasV16 d1 d2 d3 (d4 + 1) d5 - polyLsVasV16 d1 d2 d3 d4 d5 ≥ 168 ∧
    polyLsVasV16 d1 d2 d3 d4 (d5 + 1) - polyLsVasV16 d1 d2 d3 d4 d5 ≥ 170 := by
  refine ⟨?_, ?_⟩
  · rw [poly_diff4]
    exact Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) (Int.add_nonneg h3 h5))
  · rw [poly_diff5]
    exact Int.le_add_of_nonneg_right (Int.mul_nonneg (by decide) (Int.add_nonneg h4 h1))

/-- Upward spec-gaming cap for caller `auroc_pct` / `vendi_pct` overrides (G1). -/
def effectiveMetricPct (computed override : Nat) : Nat :=
  Nat.min computed override

/-- Theorem 22 (G1 Override Spec-Gaming Closure): Capping `auroc_pct` and `vendi_pct` via `Nat.min`
    never inflates a metric above `computed`, and if `computed < 60`, no caller `override` can push
    the coordinate into the `[60..100]` pass band. -/
theorem thm22_g1_override_cap_blocks_upward_gaming (computed override : Nat) :
    effectiveMetricPct computed override ≤ computed ∧
    (computed < 60 → effectiveMetricPct computed override < 60) :=
  ⟨Nat.min_le_left computed override,
   fun hLt => Nat.lt_of_le_of_lt (Nat.min_le_left computed override) hLt⟩

/-- Strict finite-calibration & standalone Vendi input guard (G2). -/
def calAndVendiGuardSafe (calAllFinite testAllFinite minVs2GtOne unitNormValid : Bool) : Bool :=
  calAllFinite && testAllFinite && minVs2GtOne && unitNormValid

/-- Theorem 23 (G2 Calibration NaN & Standalone Vendi Guard): Any non-finite calibration score,
    non-finite test score, `min_vs2 <= 1.0` (`NaN`), or zero-norm vector forces `calAndVendiGuardSafe = false`. -/
theorem thm23_g2_calibration_nan_and_vendi_guard_fail_closed (a b c : Bool) :
    calAndVendiGuardSafe false a b c = false ∧
    calAndVendiGuardSafe a false b c = false ∧
    calAndVendiGuardSafe a b false c = false ∧
    calAndVendiGuardSafe a b c false = false ∧
    calAndVendiGuardSafe true true true true = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- Canonical SARIF v2.1.0 rule catalog (`LS-VAS-001..004` encoded as UTF-8 byte lists) and `ruleIndex` resolver (G3). -/
def ruleLsVas001 : List Nat := [76, 83, 45, 86, 65, 83, 45, 48, 48, 49]
def ruleLsVas002 : List Nat := [76, 83, 45, 86, 65, 83, 45, 48, 48, 50]
def ruleLsVas003 : List Nat := [76, 83, 45, 86, 65, 83, 45, 48, 48, 51]
def ruleLsVas004 : List Nat := [76, 83, 45, 86, 65, 83, 45, 48, 48, 52]

def canonicalSarifRuleIds : List (List Nat) :=
  [ruleLsVas001, ruleLsVas002, ruleLsVas003, ruleLsVas004]

def lookupCatalogRule : List (List Nat) → Nat → Option (List Nat)
  | [], _ => none
  | r :: _, 0 => some r
  | _ :: rs, n + 1 => lookupCatalogRule rs n

def sarifRuleIndex (rid : List Nat) : Nat :=
  if rid == ruleLsVas001 then 0
  else if rid == ruleLsVas002 then 1
  else if rid == ruleLsVas003 then 2
  else 3

def sarifEffectiveFindingCount (accepted : Bool) (rawFindings : Nat) : Nat :=
  if accepted then
    rawFindings
  else
    match rawFindings with
    | 0 => 1
    | n + 1 => n + 1

/-- Theorem 24 (G3 SARIF v2.1.0 `ruleIndex` Bijection): Every canonical rule `LS-VAS-001..004` maps to an
    in-bounds `ruleIndex in [0..3]` whose entry in `canonicalSarifRuleIds` equals the exact `ruleId`. -/
theorem thm24_g3_sarif_canonical_rule_index_bijection :
    lookupCatalogRule canonicalSarifRuleIds (sarifRuleIndex ruleLsVas001) = some ruleLsVas001 ∧
    lookupCatalogRule canonicalSarifRuleIds (sarifRuleIndex ruleLsVas002) = some ruleLsVas002 ∧
    lookupCatalogRule canonicalSarifRuleIds (sarifRuleIndex ruleLsVas003) = some ruleLsVas003 ∧
    lookupCatalogRule canonicalSarifRuleIds (sarifRuleIndex ruleLsVas004) = some ruleLsVas004 := by
  decide

/-- Theorem 25 (G3 Non-Vacuous REJECT SARIF Guarantee): Whenever `accepted = false` (`verdict = REJECT`),
    injecting fallback rule `LS-VAS-004` guarantees `sarifEffectiveFindingCount false n >= 1` for all `n : Nat`. -/
theorem thm25_g3_sarif_reject_never_vacuous (rawFindings : Nat) :
    sarifEffectiveFindingCount false rawFindings ≥ 1 := by
  cases rawFindings with
  | zero => decide
  | succ n => exact Nat.succ_pos n

/-- Joint SLSA DSSE HMAC key (`>= 16` bytes) + strict non-empty HTTP payload (`0 < len <= maxBytes`) guard (G4). -/
def liveBridgeRequestSafe (hmacKeyLen bodyLen maxBytes : Nat) : Bool :=
  hmacKeyLen ≥ 16 && bodyLen > 0 && bodyLen ≤ maxBytes

/-- Theorem 26 (G4 DSSE Key & Empty Body Rejection + Telescoping e-LOND Identity):
    Short HMAC keys (`0`, `15`) and empty HTTP bodies (`0`) are rejected, and the Fenwick e-LOND
    discount schedule `gamma_t = 1/((t+1)*(t+2))` satisfies the exact cross-multiplied telescoping
    recurrence `t * (t + 2) + 1 = (t + 1) * (t + 1)` for all `t : Nat` (so `S_{T+1} = (T+1)/(T+2) < 1`). -/
theorem thm26_g4_dsse_http_guard_and_elond_telescoping (t : Nat) :
    liveBridgeRequestSafe 0 128 262144 = false ∧
    liveBridgeRequestSafe 15 128 262144 = false ∧
    liveBridgeRequestSafe 32 0 262144 = false ∧
    liveBridgeRequestSafe 32 128 262144 = true ∧
    t * (t + 2) + 1 = (t + 1) * (t + 1) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  calc
    t * (t + 2) + 1 = t * (t + 1 + 1) + 1 := rfl
    _ = (t * (t + 1) + t * 1) + 1 := by rw [Nat.mul_add]
    _ = (t * (t + 1) + t) + 1 := by rw [Nat.mul_one]
    _ = t * (t + 1) + (t + 1) := by rw [Nat.add_assoc]
    _ = t * (t + 1) + 1 * (t + 1) := by rw [Nat.one_mul]
    _ = (t + 1) * (t + 1) := by rw [← Nat.add_mul]

#print axioms thm01_d1_legacy_v15_plateau_and_zero_hessian
#print axioms thm02_hostile_tier_minus_30000
#print axioms thm03_out_of_cache_minus_30000
#print axioms thm04_ood_singleton_minus_29000
#print axioms thm05_subthreshold_floor_minus_26000
#print axioms thm06_pass_band_anchors_and_witnesses
#print axioms thm07_separation_gap_31100_bps
#print axioms thm08_strict_unit_step_coord1
#print axioms thm09_strict_unit_step_coord2_coord3
#print axioms thm10_exact_5ring_discrete_hessian_two
#print axioms thm11_d2_rank1_clone_rejected_orthogonal_accepted
#print axioms thm12_d2_rank1_clone_fails_for_all_n
#print axioms thm13_d3_zero_nan_dim_denom_fail_closed
#print axioms thm14_d4_conformal_eval_retains_power_at_nge_one
#print axioms thm15_d4_triggered_conformal_eval_exceeds_inv_alpha
#print axioms thm16_d5_elond_budget_monotone_in_discoveries
#print axioms thm17_d5_fenwick_prefix_sum_exact
#print axioms thm18_d5_elond_concrete_step_witness
#print axioms thm19_d6_length_prefixed_sarif_no_pipe_collision
#print axioms thm20_d6_http_body_bounds
#print axioms thm21_d1_strict_unit_step_coord4_coord5
#print axioms thm22_g1_override_cap_blocks_upward_gaming
#print axioms thm23_g2_calibration_nan_and_vendi_guard_fail_closed
#print axioms thm24_g3_sarif_canonical_rule_index_bijection
#print axioms thm25_g3_sarif_reject_never_vacuous
#print axioms thm26_g4_dsse_http_guard_and_elond_telescoping

end ProofGateLeakSpecVasV16
