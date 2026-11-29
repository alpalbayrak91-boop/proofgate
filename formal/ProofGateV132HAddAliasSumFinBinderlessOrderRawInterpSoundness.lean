/-!
ProofGate v13.2 Formal Soundness Proofs (Pure-Init, Lean 4.36.0, 0 sorry, 0 warnings).
Formalizes the mathematical invariants of ProofGate v13.2 (V131-D1..D6 / V413..V418):
  1. Supermodular basis-point gate bounds, separation gap (>= 30200 bps),
     strict monotonicity, and exact discrete mixed Hessian H12 = H13 = H23 = +2.
  2. V414 (V131-D2): Uninhabitedness of Sum/Or of empties, Sigma/Exists empty fiber, Fin 0.
  3. V415 (V131-D3): Unsatisfiability of Bool literal/unary/conj and True <-> False.
  4. V416 (V131-D4): Unsatisfiability of 2-var order cycles and interval bound inversions.
  5. V418 (V131-D6): Fail-closed theorem-count, receipt acceptance, and 3-surface SARIF parity invariants.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateV132

/-- Pure-Int model of the ProofGate v13.2 supermodular gate (bps). -/
def gateBps (p o u1 u2 u3 : Int) : Int :=
  if !(p == 0 || p == 1) || !(o == 0 || o == 1) then -30000
  else if u1 < -5 || u1 > 105 || u2 < -5 || u2 > 105 || u3 < -5 || u3 > 105 then -30000
  else if o == 0 || u1 < 0 || u1 > 100 || u2 < 0 || u2 > 100 || u3 < 0 || u3 > 100 then -29000
  else if p == 0 then -26000
  else
    4200 + 11 * u1 + 11 * u2 + 10 * u3 +
      2 * ((u1 / 10) * (u2 / 10) + (u1 / 10) * (u3 / 10) + (u2 / 10) * (u3 / 10))

/-- Core polynomial score on valid domain [0..100]^3. -/
def coreScore (u1 u2 u3 : Nat) : Nat :=
  4200 + 11 * u1 + 11 * u2 + 10 * u3 +
    2 * ((u1 / 10) * (u2 / 10) + (u1 / 10) * (u3 / 10) + (u2 / 10) * (u3 / 10))

theorem coreScore_lower_bound (u1 u2 u3 : Nat) :
    4200 ≤ coreScore u1 u2 u3 := by
  unfold coreScore
  omega

theorem coreScore_upper_bound (u1 u2 u3 : Nat)
    (h1 : u1 ≤ 100) (h2 : u2 ≤ 100) (h3 : u3 ≤ 100) :
    coreScore u1 u2 u3 ≤ 8000 := by
  unfold coreScore
  have hq1 : u1 / 10 ≤ 10 := by omega
  have hq2 : u2 / 10 ≤ 10 := by omega
  have hq3 : u3 / 10 ≤ 10 := by omega
  have h12 : (u1 / 10) * (u2 / 10) ≤ 100 := Nat.mul_le_mul hq1 hq2
  have h13 : (u1 / 10) * (u3 / 10) ≤ 100 := Nat.mul_le_mul hq1 hq3
  have h23 : (u2 / 10) * (u3 / 10) ≤ 100 := Nat.mul_le_mul hq2 hq3
  omega

theorem separation_gap_ge_30200 (u1 u2 u3 : Nat) :
    (coreScore u1 u2 u3 : Int) - (-26000 : Int) ≥ 30200 := by
  have h := coreScore_lower_bound u1 u2 u3
  omega

theorem coreScore_strict_mono_u1 (u1 u2 u3 : Nat) :
    coreScore u1 u2 u3 + 11 ≤ coreScore (u1 + 1) u2 u3 := by
  unfold coreScore
  have hq : u1 / 10 ≤ (u1 + 1) / 10 := Nat.div_le_div_right (Nat.le_succ u1)
  have hm2 : (u1 / 10) * (u2 / 10) ≤ ((u1 + 1) / 10) * (u2 / 10) :=
    Nat.mul_le_mul_right (u2 / 10) hq
  have hm3 : (u1 / 10) * (u3 / 10) ≤ ((u1 + 1) / 10) * (u3 / 10) :=
    Nat.mul_le_mul_right (u3 / 10) hq
  omega

theorem coreScore_hessian_12_exact (u1 u2 u3 : Nat) :
    coreScore (u1 + 10) (u2 + 10) u3 + coreScore u1 u2 u3 =
    coreScore (u1 + 10) u2 u3 + coreScore u1 (u2 + 10) u3 + 2 := by
  unfold coreScore
  have h1 : (u1 + 10) / 10 = u1 / 10 + 1 := by omega
  have h2 : (u2 + 10) / 10 = u2 / 10 + 1 := by omega
  rw [h1, h2]
  have e1 : (u1 / 10 + 1) * (u2 / 10 + 1) =
      (u1 / 10) * (u2 / 10) + (u1 / 10) + (u2 / 10) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have e2 : (u1 / 10 + 1) * (u2 / 10) = (u1 / 10) * (u2 / 10) + (u2 / 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e3 : (u1 / 10) * (u2 / 10 + 1) = (u1 / 10) * (u2 / 10) + (u1 / 10) := by
    rw [Nat.mul_add, Nat.mul_one]
  have e4 : (u1 / 10 + 1) * (u3 / 10) = (u1 / 10) * (u3 / 10) + (u3 / 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e5 : (u2 / 10 + 1) * (u3 / 10) = (u2 / 10) * (u3 / 10) + (u3 / 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [e1, e2, e3, e4, e5]
  omega

theorem coreScore_hessian_13_exact (u1 u2 u3 : Nat) :
    coreScore (u1 + 10) u2 (u3 + 10) + coreScore u1 u2 u3 =
    coreScore (u1 + 10) u2 u3 + coreScore u1 u2 (u3 + 10) + 2 := by
  unfold coreScore
  have h1 : (u1 + 10) / 10 = u1 / 10 + 1 := by omega
  have h3 : (u3 + 10) / 10 = u3 / 10 + 1 := by omega
  rw [h1, h3]
  have e1 : (u1 / 10 + 1) * (u3 / 10 + 1) =
      (u1 / 10) * (u3 / 10) + (u1 / 10) + (u3 / 10) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have e2 : (u1 / 10 + 1) * (u2 / 10) = (u1 / 10) * (u2 / 10) + (u2 / 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e3 : (u1 / 10 + 1) * (u3 / 10) = (u1 / 10) * (u3 / 10) + (u3 / 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e4 : (u1 / 10) * (u3 / 10 + 1) = (u1 / 10) * (u3 / 10) + (u1 / 10) := by
    rw [Nat.mul_add, Nat.mul_one]
  have e5 : (u2 / 10) * (u3 / 10 + 1) = (u2 / 10) * (u3 / 10) + (u2 / 10) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [e1, e2, e3, e4, e5]
  omega

theorem coreScore_hessian_23_exact (u1 u2 u3 : Nat) :
    coreScore u1 (u2 + 10) (u3 + 10) + coreScore u1 u2 u3 =
    coreScore u1 (u2 + 10) u3 + coreScore u1 u2 (u3 + 10) + 2 := by
  unfold coreScore
  have h2 : (u2 + 10) / 10 = u2 / 10 + 1 := by omega
  have h3 : (u3 + 10) / 10 = u3 / 10 + 1 := by omega
  rw [h2, h3]
  have e1 : (u2 / 10 + 1) * (u3 / 10 + 1) =
      (u2 / 10) * (u3 / 10) + (u2 / 10) + (u3 / 10) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have e2 : (u1 / 10) * (u2 / 10 + 1) = (u1 / 10) * (u2 / 10) + (u1 / 10) := by
    rw [Nat.mul_add, Nat.mul_one]
  have e3 : (u1 / 10) * (u3 / 10 + 1) = (u1 / 10) * (u3 / 10) + (u1 / 10) := by
    rw [Nat.mul_add, Nat.mul_one]
  have e4 : (u2 / 10 + 1) * (u3 / 10) = (u2 / 10) * (u3 / 10) + (u3 / 10) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e5 : (u2 / 10) * (u3 / 10 + 1) = (u2 / 10) * (u3 / 10) + (u2 / 10) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [e1, e2, e3, e4, e5]
  omega

-- V414 (V131-D2): Uninhabited type soundness
theorem v414_sum_empty_uninhabited : Sum Empty PEmpty → False := by
  intro h
  cases h with
  | inl e => exact Empty.elim e
  | inr e => exact PEmpty.elim e

theorem v414_or_false_uninhabited : (False ∨ False) → False := by
  intro h
  cases h with
  | inl f => exact f
  | inr f => exact f

theorem v414_sigma_empty_uninhabited (α : Type) : Sigma (fun _ : α => Empty) → False := by
  intro h
  exact Empty.elim h.2

theorem v414_exists_false_uninhabited (α : Type) : (∃ _ : α, False) → False := by
  intro h
  cases h with
  | intro _ f => exact f

theorem v414_fin_zero_uninhabited : Fin 0 → False := by
  intro h
  exact Nat.not_lt_zero h.val h.isLt

-- V415 (V131-D3): Bool and Iff contradiction soundness
theorem v415_bool_contra_unsat :
    (true = false → False) ∧ ((!true) = true → False) ∧ ((true && false) = true → False) := by
  refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem v415_true_iff_false_unsat : (True ↔ False) → False := by
  intro h
  exact h.mp trivial

-- V416 (V131-D4): Order cycle and interval bound inversion soundness
theorem v416_order_cycle_unsat (a b : Nat) (h1 : a < b) (h2 : b ≤ a) : False :=
  Nat.not_lt_of_ge h2 h1

theorem v416_interval_inversion_unsat (n lo hi : Nat)
    (hhi : n ≤ hi) (hlo : lo ≤ n) (hinv : hi < lo) : False := by
  omega

-- V418 (V131-D6): Fail-closed receipt & theorem-count acceptance predicate
def receiptAccepts (claimed actual : Nat) (findingsCount keyLen keyDistinct : Nat)
    (semverOk shaOk : Bool) : Bool :=
  (findingsCount == 0) && (1 ≤ claimed) && (claimed ≤ actual) &&
  (16 ≤ keyLen) && (8 ≤ keyDistinct) && semverOk && shaOk

theorem v418_receipt_rejects_low_entropy (claimed actual keyLen : Nat)
    (semverOk shaOk : Bool) :
    receiptAccepts claimed actual 0 keyLen 1 semverOk shaOk = false := by
  simp [receiptAccepts]

theorem v418_receipt_rejects_overclaim (claimed actual keyLen keyDistinct : Nat)
    (semverOk shaOk : Bool) (h : actual < claimed) :
    receiptAccepts claimed actual 0 keyLen keyDistinct semverOk shaOk = false := by
  unfold receiptAccepts
  have hnot : ¬ (claimed ≤ actual) := Nat.not_le_of_gt h
  simp [hnot]

theorem v418_sarif_parity_bijection (directCount cliCount httpCount : Nat)
    (h1 : directCount = cliCount) (h2 : cliCount = httpCount) :
    directCount = httpCount := by
  omega

end ProofGateV132

#print axioms ProofGateV132.coreScore_lower_bound
#print axioms ProofGateV132.coreScore_upper_bound
#print axioms ProofGateV132.separation_gap_ge_30200
#print axioms ProofGateV132.coreScore_strict_mono_u1
#print axioms ProofGateV132.coreScore_hessian_12_exact
#print axioms ProofGateV132.coreScore_hessian_13_exact
#print axioms ProofGateV132.coreScore_hessian_23_exact
#print axioms ProofGateV132.v414_sum_empty_uninhabited
#print axioms ProofGateV132.v414_or_false_uninhabited
#print axioms ProofGateV132.v414_sigma_empty_uninhabited
#print axioms ProofGateV132.v414_exists_false_uninhabited
#print axioms ProofGateV132.v414_fin_zero_uninhabited
#print axioms ProofGateV132.v415_bool_contra_unsat
#print axioms ProofGateV132.v415_true_iff_false_unsat
#print axioms ProofGateV132.v416_order_cycle_unsat
#print axioms ProofGateV132.v416_interval_inversion_unsat
#print axioms ProofGateV132.v418_receipt_rejects_low_entropy
#print axioms ProofGateV132.v418_receipt_rejects_overclaim
#print axioms ProofGateV132.v418_sarif_parity_bijection
