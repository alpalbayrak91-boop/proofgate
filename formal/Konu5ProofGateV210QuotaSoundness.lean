set_option autoImplicit false
set_option warningAsError true

/-!
# KONU-5 ProofGate v2.1.0 GitHub Actions Quota, Ceiling Rounding & Marketplace Gate Soundness

Pure-Init Lean 4.36.0 formalization (18 theorems, 0 sorry, 0 Classical.choice, zero chr(36)).
-/

namespace ProofGate.Konu5QuotaV210

def ceilMin (seconds : Nat) : Nat :=
  (seconds + 59) / 60

def jobCostMicroUsd (isPublic isLargerRunner : Bool) (rateMicroUsd seconds : Nat) : Nat :=
  match isPublic with
  | true =>
    match isLargerRunner with
    | false => 0
    | true => rateMicroUsd * ceilMin seconds
  | false => rateMicroUsd * ceilMin seconds

def marketplaceMetadataValid
    (nameNonEmpty : Bool)
    (descLen : Nat)
    (iconValid colorValid modeParity zeroChr36 noControlChars : Bool) : Bool :=
  nameNonEmpty && decide (1 <= descLen) && decide (descLen <= 125) &&
    iconValid && colorValid && modeParity && zeroChr36 && noControlChars

def startupsCreditEligible (hasPartnerAffiliation hasOutsideEquity notPriorRecipient : Bool) : Bool :=
  hasPartnerAffiliation && hasOutsideEquity && notPriorRecipient

theorem ceilMin_zero : ceilMin 0 = 0 := by
  rfl

theorem ceilMin_monotone (a b : Nat) (hab : a <= b) : ceilMin a <= ceilMin b := by
  unfold ceilMin
  exact Nat.div_le_div_right (Nat.add_le_add_right hab 59)

theorem ceilMin_pos_of_pos (s : Nat) (hs : 0 < s) : 1 <= ceilMin s := by
  exact ceilMin_monotone 1 s hs

theorem ceilMin_unit_interval (s : Nat) (hs1 : 0 < s) (hs2 : s <= 60) : ceilMin s = 1 := by
  have hge : 1 <= ceilMin s := ceilMin_pos_of_pos s hs1
  have hle : ceilMin s <= ceilMin 60 := ceilMin_monotone s 60 hs2
  exact Nat.le_antisymm hle hge

theorem ceilMin_boundary_jump : ceilMin 60 = 1 ∧ ceilMin 61 = 2 := by
  exact ⟨rfl, rfl⟩

theorem le_sixty_mul_ceilMin (a : Nat) : a <= 60 * ceilMin a := by
  unfold ceilMin
  have hmod : (a + 59) % 60 < 60 := Nat.mod_lt (a + 59) (by decide)
  have hmod59 : (a + 59) % 60 <= 59 := Nat.le_of_lt_succ hmod
  have hsum : a + 59 <= 60 * ((a + 59) / 60) + 59 :=
    calc
      a + 59 = 60 * ((a + 59) / 60) + (a + 59) % 60 := (Nat.div_add_mod (a + 59) 60).symm
      _ <= 60 * ((a + 59) / 60) + 59 := Nat.add_le_add_left hmod59 (60 * ((a + 59) / 60))
  exact Nat.le_of_add_le_add_right hsum

theorem sixty_mul_add_59_div (k : Nat) : (60 * k + 59) / 60 = k := by
  rw [Nat.add_comm]
  rw [Nat.add_mul_div_left 59 k (by decide : 0 < 60)]
  exact Nat.zero_add k

theorem ceilMin_subadditive (a b : Nat) : ceilMin (a + b) <= ceilMin a + ceilMin b := by
  have ha : a <= 60 * ceilMin a := le_sixty_mul_ceilMin a
  have hb : b <= 60 * ceilMin b := le_sixty_mul_ceilMin b
  have hab : a + b <= 60 * (ceilMin a + ceilMin b) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add ha hb
  have hdiv : (a + b + 59) / 60 <= (60 * (ceilMin a + ceilMin b) + 59) / 60 :=
    Nat.div_le_div_right (Nat.add_le_add_right hab 59)
  rw [sixty_mul_add_59_div (ceilMin a + ceilMin b)] at hdiv
  exact hdiv

theorem ceilMin_batch_three_subadditive (a b c : Nat) :
    ceilMin (a + b + c) <= ceilMin a + ceilMin b + ceilMin c := by
  have h1 : ceilMin (a + b + c) <= ceilMin (a + b) + ceilMin c := ceilMin_subadditive (a + b) c
  have h2 : ceilMin (a + b) + ceilMin c <= (ceilMin a + ceilMin b) + ceilMin c :=
    Nat.add_le_add_right (ceilMin_subadditive a b) (ceilMin c)
  exact Nat.le_trans h1 h2

theorem batch_short_jobs_strict_saving (s1 s2 : Nat)
    (h1 : 0 < s1) (h2 : 0 < s2) (hsum : s1 + s2 <= 60) :
    ceilMin (s1 + s2) < ceilMin s1 + ceilMin s2 := by
  have hpos : 0 < s1 + s2 := Nat.add_pos_left h1 s2
  have hbatch : ceilMin (s1 + s2) = 1 := ceilMin_unit_interval (s1 + s2) hpos hsum
  have hc1 : 1 <= ceilMin s1 := ceilMin_pos_of_pos s1 h1
  have hc2 : 1 <= ceilMin s2 := ceilMin_pos_of_pos s2 h2
  have hsep : 2 <= ceilMin s1 + ceilMin s2 := Nat.add_le_add hc1 hc2
  rw [hbatch]
  exact hsep

theorem slim_runner_triples_free_allowance :
    12000000 / 2000 = 3 * (12000000 / 6000) := by
  rfl

theorem pro_team_slim_vs_standard_minutes :
    18000000 / 2000 = 9000 ∧ 18000000 / 2000 = 3 * (18000000 / 6000) := by
  exact ⟨rfl, rfl⟩

theorem public_standard_runner_zero_cost (rate s : Nat) :
    jobCostMicroUsd true false rate s = 0 := by
  rfl

theorem public_larger_runner_billed (rate s : Nat) (hr : 0 < rate) (hs : 0 < s) :
    0 < jobCostMicroUsd true true rate s := by
  change 0 < rate * ceilMin s
  have hc : 0 < ceilMin s := ceilMin_pos_of_pos s hs
  exact Nat.mul_pos hr hc

theorem private_batching_never_increases_cost (isLarger : Bool) (rate a b : Nat) :
    jobCostMicroUsd false isLarger rate (a + b) <=
      jobCostMicroUsd false isLarger rate a + jobCostMicroUsd false isLarger rate b := by
  change rate * ceilMin (a + b) <= rate * ceilMin a + rate * ceilMin b
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left rate (ceilMin_subadditive a b)

theorem marketplace_rejects_long_description
    (nameOk : Bool) (descLen : Nat) (hlong : 125 < descLen)
    (iconOk colorOk modeOk chr36Ok ctrlOk : Bool) :
    marketplaceMetadataValid nameOk descLen iconOk colorOk modeOk chr36Ok ctrlOk = false := by
  unfold marketplaceMetadataValid
  have hnle : ¬ (descLen <= 125) := Nat.not_le_of_gt hlong
  have hdec : decide (descLen <= 125) = false := decide_eq_false hnle
  rw [hdec]
  cases nameOk <;> cases decide (1 <= descLen) <;> rfl

theorem marketplace_rejects_control_char_injection
    (nameOk : Bool) (descLen : Nat) (iconOk colorOk modeOk chr36Ok : Bool) :
    marketplaceMetadataValid nameOk descLen iconOk colorOk modeOk chr36Ok false = false := by
  unfold marketplaceMetadataValid
  exact Bool.and_false _

theorem startups_credit_disqualified_without_equity
    (hasPartner notPrior : Bool) :
    startupsCreditEligible hasPartner false notPrior = false := by
  unfold startupsCreditEligible
  cases hasPartner <;> rfl

#print axioms ceilMin_zero
#print axioms ceilMin_monotone
#print axioms ceilMin_pos_of_pos
#print axioms ceilMin_unit_interval
#print axioms ceilMin_boundary_jump
#print axioms le_sixty_mul_ceilMin
#print axioms sixty_mul_add_59_div
#print axioms ceilMin_subadditive
#print axioms ceilMin_batch_three_subadditive
#print axioms batch_short_jobs_strict_saving
#print axioms slim_runner_triples_free_allowance
#print axioms pro_team_slim_vs_standard_minutes
#print axioms public_standard_runner_zero_cost
#print axioms public_larger_runner_billed
#print axioms private_batching_never_increases_cost
#print axioms marketplace_rejects_long_description
#print axioms marketplace_rejects_control_char_injection
#print axioms startups_credit_disqualified_without_equity

end ProofGate.Konu5QuotaV210
