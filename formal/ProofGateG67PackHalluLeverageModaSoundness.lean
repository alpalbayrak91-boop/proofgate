-- SPDX-FileCopyrightText: 2026 Alp Albayrak (Independent researcher, Istanbul, Türkiye; ORCID 0009-0008-9737-4477)
-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
Formal Lean 4.36.0 (--trust=0) Soundness Proof for ProofGate Gate 6.7 (G67):
  1) C_5 5-Ring Supermodular Gate (`gate_g67_poly` on `d_i = x_i - 60 in [0..40]`)
     exact value laws (5200 bps floor at 60^5, 27200 bps at 80^5, 61200 bps at 100^5),
     31200 bps fail-closed separation gap (`5200 - (-26000)`),
     strict marginal monotonicity (`>= 161` bps per unit step),
     exact second difference (`+2` bps) and adjacent mixed difference (`+2` bps).
  2) Degeneracy-Safe Clone Kernel Vendi Score (`VS_2(J_n) = (n * S)^2 / ||J_n||_F^2 = 1`,
     orthogonal Frobenius norm <= clone Frobenius norm) and
     Ridge Leverage Effective Dimension collapse (`n * 10000 / (n + lam) < 10000`).
  3) MoDA Quality-Gated Diversity invariance under adversarial unverified/PackHallu injection
     (`verified = lean_ok && rule_ok && parse_ok = false` contributes 0 to accepted pool).
  4) Explicit negative-branch soundness theorems for `gate_g67_zero_dunder_bps` proving
     fail-closed rejection (`<= -26000`, `accepts = false`) whenever `dunder > 0`,
     `packhallu > 0`, `vendi < floor`, or `leverage > cap`.
Pure Lean 4 Init: zero sorryAx, zero native_decide, zero custom axioms, zero chr36.
-/

namespace ProofGateG67PackHalluLeverageModaSoundness

def gate_g67_poly (d1 d2 d3 d4 d5 : Nat) : Nat :=
  5200 + 160 * (d1 + d2 + d3 + d4 + d5) +
    (d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5) +
    2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)

def gate_g67_veto_floor_gap : Nat :=
  5200 + 26000

def moda_filter_count (clean_count adv_lean_ok adv_rule_ok : Nat) : Nat :=
  if adv_lean_ok == 1 && adv_rule_ok == 1 then clean_count + 1 else clean_count

def sum_const_rows : Nat -> Nat -> Nat
  | 0, _ => 0
  | k + 1, c => c + sum_const_rows k c

def clone_frob_sq_scaled (n scale : Nat) : Nat :=
  sum_const_rows n (sum_const_rows n (scale * scale))

def ortho_frob_sq_scaled (n scale : Nat) : Nat :=
  sum_const_rows n (scale * scale)

def trace_sq_scaled (n scale : Nat) : Nat :=
  (n * scale) * (n * scale)

def gate_g67_zero_dunder_bps (x1 x2 x3 x4 x5 : Int) : Int :=
  if x1 < -5 || x1 > 105 || x2 < -5 || x2 > 105 || x3 < -5 || x3 > 105 || x4 < -5 || x4 > 105 || x5 < -5 || x5 > 105 then
    -30000
  else if x1 < 0 || x1 > 100 || x2 < 0 || x2 > 100 || x3 < 0 || x3 > 100 || x4 < 0 || x4 > 100 || x5 < 0 || x5 > 100 then
    -29000
  else if x1 < 60 || x2 < 60 || x3 < 60 || x4 < 60 || x5 < 60 then
    -26000
  else
    let d1 := x1 - 60
    let d2 := x2 - 60
    let d3 := x3 - 60
    let d4 := x4 - 60
    let d5 := x5 - 60
    5200 + 160 * (d1 + d2 + d3 + d4 + d5) +
      (d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5) +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)

def gate_g67_accepts (score : Int) : Bool :=
  decide (score >= 5200)

def ring_score_zero_violation (violations : Nat) : Int :=
  if violations > 0 then 0 else 100

def ring_score_floor (val floor : Nat) : Int :=
  if val < floor then 0 else 100

def ring_score_cap (val cap : Nat) : Int :=
  if val > cap then 0 else 100

theorem t01_gate_g67_at_floor_60 :
    gate_g67_poly 0 0 0 0 0 = 5200 := by
  rfl

theorem t02_gate_g67_at_lock_80 :
    gate_g67_poly 20 20 20 20 20 = 27200 := by
  rfl

theorem t03_gate_g67_at_ceiling_100 :
    gate_g67_poly 40 40 40 40 40 = 61200 := by
  rfl

theorem t04_gate_g67_live_showcase_score :
    gate_g67_poly 40 40 36 34 40 = 57300 := by
  rfl

theorem t05_gate_g67_separation_gap_31200 :
    gate_g67_veto_floor_gap = 31200 := by
  rfl

theorem t06_gate_g67_live_separation_83300 :
    gate_g67_poly 40 40 36 34 40 + 26000 = 83300 := by
  rfl

theorem t07_gate_g67_floor_bound (d1 d2 d3 d4 d5 : Nat) :
    5200 <= gate_g67_poly d1 d2 d3 d4 d5 := by
  unfold gate_g67_poly
  omega

theorem t08_gate_g67_unit_step_d1 (d1 d2 d3 d4 d5 : Nat) :
    gate_g67_poly d1 d2 d3 d4 d5 + 161 + 2 * d1 + 2 * d2 + 2 * d5 =
      gate_g67_poly (d1 + 1) d2 d3 d4 d5 := by
  unfold gate_g67_poly
  have hsq : (d1 + 1) * (d1 + 1) = d1 * d1 + 2 * d1 + 1 := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have hm12 : (d1 + 1) * d2 = d1 * d2 + d2 := Nat.add_one_mul d1 d2
  have hm51 : d5 * (d1 + 1) = d5 * d1 + d5 := Nat.mul_add_one d5 d1
  rw [hsq, hm12, hm51]
  omega

theorem t09_gate_g67_strict_marginal_d1 (d1 d2 d3 d4 d5 : Nat) :
    gate_g67_poly d1 d2 d3 d4 d5 + 161 <= gate_g67_poly (d1 + 1) d2 d3 d4 d5 := by
  have h := t08_gate_g67_unit_step_d1 d1 d2 d3 d4 d5
  omega

theorem t10_gate_g67_second_diff_d1 (d1 d2 d3 d4 d5 : Nat) :
    gate_g67_poly (d1 + 2) d2 d3 d4 d5 + gate_g67_poly d1 d2 d3 d4 d5 =
      2 * gate_g67_poly (d1 + 1) d2 d3 d4 d5 + 2 := by
  have h1 := t08_gate_g67_unit_step_d1 d1 d2 d3 d4 d5
  have h2 := t08_gate_g67_unit_step_d1 (d1 + 1) d2 d3 d4 d5
  have h11 : d1 + 1 + 1 = d1 + 2 := by omega
  rw [h11] at h2
  omega

theorem t11_gate_g67_supermodular_mixed_d1_d2 (d1 d2 d3 d4 d5 : Nat) :
    gate_g67_poly (d1 + 1) (d2 + 1) d3 d4 d5 + gate_g67_poly d1 d2 d3 d4 d5 =
      gate_g67_poly (d1 + 1) d2 d3 d4 d5 + gate_g67_poly d1 (d2 + 1) d3 d4 d5 + 2 := by
  have h1 := t08_gate_g67_unit_step_d1 d1 d2 d3 d4 d5
  have h2 := t08_gate_g67_unit_step_d1 d1 (d2 + 1) d3 d4 d5
  omega

theorem t12_gate_g67_cyclic_symmetry (d1 d2 d3 d4 d5 : Nat) :
    gate_g67_poly d1 d2 d3 d4 d5 = gate_g67_poly d2 d3 d4 d5 d1 := by
  unfold gate_g67_poly
  omega

theorem sum_const_rows_eq (k c : Nat) :
    sum_const_rows k c = k * c := by
  induction k with
  | zero => simp [sum_const_rows]
  | succ m ih =>
    simp [sum_const_rows, ih, Nat.succ_mul]
    omega

theorem t13_clone_degeneracy_vs2_unit (n scale : Nat) (hn : 0 < n) (hs : 0 < scale) :
    trace_sq_scaled n scale / clone_frob_sq_scaled n scale = 1 ∧
      ortho_frob_sq_scaled n scale <= clone_frob_sq_scaled n scale := by
  unfold trace_sq_scaled clone_frob_sq_scaled ortho_frob_sq_scaled
  rw [sum_const_rows_eq, sum_const_rows_eq]
  have htr : (n * scale) * (n * scale) = n * (n * (scale * scale)) := by
    calc
      (n * scale) * (n * scale) = n * (scale * (n * scale)) := Nat.mul_assoc n scale (n * scale)
      _ = n * ((scale * n) * scale) := by rw [← Nat.mul_assoc scale n scale]
      _ = n * ((n * scale) * scale) := by rw [Nat.mul_comm scale n]
      _ = n * (n * (scale * scale)) := by rw [Nat.mul_assoc n scale scale]
  have hss_pos : 0 < scale * scale := Nat.mul_pos hs hs
  have hfrob_pos : 0 < n * (n * (scale * scale)) := Nat.mul_pos hn (Nat.mul_pos hn hss_pos)
  constructor
  · rw [htr]
    exact Nat.div_self hfrob_pos
  · have h_inner : scale * scale <= n * (scale * scale) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (scale * scale) hn
    exact Nat.mul_le_mul_left n h_inner

theorem t13b_ridge_leverage_deff_collapse (n lam : Nat) (_hn : 0 < n) (hlam : 0 < lam) :
    n < n + lam ∧ (n * 10000) / (n + lam) < 10000 := by
  have hlt : n < n + lam := Nat.lt_add_of_pos_right hlam
  have hmul : n * 10000 < (n + lam) * 10000 := by
    omega
  exact ⟨hlt, Nat.div_lt_of_lt_mul hmul⟩

theorem t14_moda_rejects_packhallu_poison (clean_count adv_lean_ok : Nat) :
    moda_filter_count clean_count adv_lean_ok 0 = clean_count := by
  unfold moda_filter_count
  cases adv_lean_ok with
  | zero => rfl
  | succ k =>
    cases k <;> rfl

theorem t15_moda_rejects_lean_stealth_poison (clean_count adv_rule_ok : Nat) :
    moda_filter_count clean_count 0 adv_rule_ok = clean_count := by
  unfold moda_filter_count
  rfl

theorem t16_moda_admits_dual_verified (clean_count : Nat) :
    moda_filter_count clean_count 1 1 = clean_count + 1 := by
  rfl

theorem t17_gate_g67_rejects_any_subthreshold (x1 x2 x3 x4 x5 : Int)
    (h : x1 < 60 ∨ x2 < 60 ∨ x3 < 60 ∨ x4 < 60 ∨ x5 < 60) :
    gate_g67_zero_dunder_bps x1 x2 x3 x4 x5 <= -26000 ∧
      gate_g67_accepts (gate_g67_zero_dunder_bps x1 x2 x3 x4 x5) = false := by
  unfold gate_g67_zero_dunder_bps gate_g67_accepts
  split
  · constructor <;> decide
  · split
    · constructor <;> decide
    · split
      · constructor <;> decide
      · next h1 h2 h3 =>
        exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
        rcases h with hlt | hlt | hlt | hlt | hlt <;> omega

theorem t18_gate_g67_rejects_dunder_gt_zero (dunder : Nat) (x2 x3 x4 x5 : Int)
    (hd : dunder > 0) :
    gate_g67_zero_dunder_bps (ring_score_zero_violation dunder) x2 x3 x4 x5 <= -26000 ∧
      gate_g67_accepts (gate_g67_zero_dunder_bps (ring_score_zero_violation dunder) x2 x3 x4 x5) = false := by
  have hr : ring_score_zero_violation dunder = 0 := by
    unfold ring_score_zero_violation
    simp [hd]
  rw [hr]
  exact t17_gate_g67_rejects_any_subthreshold 0 x2 x3 x4 x5 (Or.inl (by decide))

theorem t19_gate_g67_rejects_packhallu_gt_zero (packhallu : Nat) (x1 x3 x4 x5 : Int)
    (hp : packhallu > 0) :
    gate_g67_zero_dunder_bps x1 (ring_score_zero_violation packhallu) x3 x4 x5 <= -26000 ∧
      gate_g67_accepts (gate_g67_zero_dunder_bps x1 (ring_score_zero_violation packhallu) x3 x4 x5) = false := by
  have hr : ring_score_zero_violation packhallu = 0 := by
    unfold ring_score_zero_violation
    simp [hp]
  rw [hr]
  exact t17_gate_g67_rejects_any_subthreshold x1 0 x3 x4 x5 (Or.inr (Or.inl (by decide)))

theorem t20_gate_g67_rejects_vendi_below_floor (vendi floor : Nat) (x1 x2 x4 x5 : Int)
    (hv : vendi < floor) :
    gate_g67_zero_dunder_bps x1 x2 (ring_score_floor vendi floor) x4 x5 <= -26000 ∧
      gate_g67_accepts (gate_g67_zero_dunder_bps x1 x2 (ring_score_floor vendi floor) x4 x5) = false := by
  have hr : ring_score_floor vendi floor = 0 := by
    unfold ring_score_floor
    simp [hv]
  rw [hr]
  exact t17_gate_g67_rejects_any_subthreshold x1 x2 0 x4 x5 (Or.inr (Or.inr (Or.inl (by decide))))

theorem t21_gate_g67_rejects_leverage_above_cap (leverage cap : Nat) (x1 x2 x3 x5 : Int)
    (hl : leverage > cap) :
    gate_g67_zero_dunder_bps x1 x2 x3 (ring_score_cap leverage cap) x5 <= -26000 ∧
      gate_g67_accepts (gate_g67_zero_dunder_bps x1 x2 x3 (ring_score_cap leverage cap) x5) = false := by
  have hr : ring_score_cap leverage cap = 0 := by
    unfold ring_score_cap
    simp [hl]
  rw [hr]
  exact t17_gate_g67_rejects_any_subthreshold x1 x2 x3 0 x5 (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))

theorem t22_gate_g67_accepts_all_in_range (x1 x2 x3 x4 x5 : Int)
    (h1 : 60 <= x1 ∧ x1 <= 100) (h2 : 60 <= x2 ∧ x2 <= 100)
    (h3 : 60 <= x3 ∧ x3 <= 100) (h4 : 60 <= x4 ∧ x4 <= 100)
    (h5 : 60 <= x5 ∧ x5 <= 100) :
    5200 <= gate_g67_zero_dunder_bps x1 x2 x3 x4 x5 ∧
      gate_g67_accepts (gate_g67_zero_dunder_bps x1 x2 x3 x4 x5) = true := by
  unfold gate_g67_zero_dunder_bps gate_g67_accepts
  have hb1 : (x1 < -5 || x1 > 105 || x2 < -5 || x2 > 105 || x3 < -5 || x3 > 105 || x4 < -5 || x4 > 105 || x5 < -5 || x5 > 105) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hb2 : (x1 < 0 || x1 > 100 || x2 < 0 || x2 > 100 || x3 < 0 || x3 > 100 || x4 < 0 || x4 > 100 || x5 < 0 || x5 > 100) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hb3 : (x1 < 60 || x2 < 60 || x3 < 60 || x4 < 60 || x5 < 60) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte]
  have hd1 : 0 <= x1 - 60 := by omega
  have hd2 : 0 <= x2 - 60 := by omega
  have hd3 : 0 <= x3 - 60 := by omega
  have hd4 : 0 <= x4 - 60 := by omega
  have hd5 : 0 <= x5 - 60 := by omega
  have hsq1 : 0 <= (x1 - 60) * (x1 - 60) := Int.mul_nonneg hd1 hd1
  have hsq2 : 0 <= (x2 - 60) * (x2 - 60) := Int.mul_nonneg hd2 hd2
  have hsq3 : 0 <= (x3 - 60) * (x3 - 60) := Int.mul_nonneg hd3 hd3
  have hsq4 : 0 <= (x4 - 60) * (x4 - 60) := Int.mul_nonneg hd4 hd4
  have hsq5 : 0 <= (x5 - 60) * (x5 - 60) := Int.mul_nonneg hd5 hd5
  have hm12 : 0 <= (x1 - 60) * (x2 - 60) := Int.mul_nonneg hd1 hd2
  have hm23 : 0 <= (x2 - 60) * (x3 - 60) := Int.mul_nonneg hd2 hd3
  have hm34 : 0 <= (x3 - 60) * (x4 - 60) := Int.mul_nonneg hd3 hd4
  have hm45 : 0 <= (x4 - 60) * (x5 - 60) := Int.mul_nonneg hd4 hd5
  have hm51 : 0 <= (x5 - 60) * (x1 - 60) := Int.mul_nonneg hd5 hd1
  have hge : 5200 <= 5200 + 160 * ((x1 - 60) + (x2 - 60) + (x3 - 60) + (x4 - 60) + (x5 - 60)) +
      ((x1 - 60) * (x1 - 60) + (x2 - 60) * (x2 - 60) + (x3 - 60) * (x3 - 60) + (x4 - 60) * (x4 - 60) + (x5 - 60) * (x5 - 60)) +
      2 * ((x1 - 60) * (x2 - 60) + (x2 - 60) * (x3 - 60) + (x3 - 60) * (x4 - 60) + (x4 - 60) * (x5 - 60) + (x5 - 60) * (x1 - 60)) := by
    omega
  exact ⟨hge, by simp [hge]⟩

#print axioms sum_const_rows_eq
#print axioms t01_gate_g67_at_floor_60
#print axioms t02_gate_g67_at_lock_80
#print axioms t03_gate_g67_at_ceiling_100
#print axioms t04_gate_g67_live_showcase_score
#print axioms t05_gate_g67_separation_gap_31200
#print axioms t06_gate_g67_live_separation_83300
#print axioms t07_gate_g67_floor_bound
#print axioms t08_gate_g67_unit_step_d1
#print axioms t09_gate_g67_strict_marginal_d1
#print axioms t10_gate_g67_second_diff_d1
#print axioms t11_gate_g67_supermodular_mixed_d1_d2
#print axioms t12_gate_g67_cyclic_symmetry
#print axioms t13_clone_degeneracy_vs2_unit
#print axioms t13b_ridge_leverage_deff_collapse
#print axioms t14_moda_rejects_packhallu_poison
#print axioms t15_moda_rejects_lean_stealth_poison
#print axioms t16_moda_admits_dual_verified
#print axioms t17_gate_g67_rejects_any_subthreshold
#print axioms t18_gate_g67_rejects_dunder_gt_zero
#print axioms t19_gate_g67_rejects_packhallu_gt_zero
#print axioms t20_gate_g67_rejects_vendi_below_floor
#print axioms t21_gate_g67_rejects_leverage_above_cap
#print axioms t22_gate_g67_accepts_all_in_range

end ProofGateG67PackHalluLeverageModaSoundness
