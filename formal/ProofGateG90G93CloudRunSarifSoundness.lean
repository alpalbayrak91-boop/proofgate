-- SPDX-License-Identifier: MIT
/-!
ProofGate G90-G93 Cloud Run & GitHub Action SARIF 2.1.0 Bridge Soundness (Lean 4.36.0, Pure Init).
Work Item : IS-K4-PROOFGATE-G90-G93-CLOUDRUN-SARIF-BRIDGE-20261129
Package   : SAAT-keremp309-202611292135 | Topic: KONU-4-ONCU-ARGE-VITRIN
Zero sorryAx, zero external imports, zero chr(36) bytes.
-/

namespace ProofGateG90G93CloudRunSarif

def ciBoolPenalty : Int := -38000
def ciNonIntPenalty : Int := -34000
def ciFloorPenalty : Int := -30000
def ciScoreMin : Int := 8000
def ciScoreLock80 : Int := 36000
def ciScoreMax : Int := 76000

def ciSarifReleaseCore (s0 s1 s2 s3 s4 : Int) : Int :=
  8000 + 220 * ((s0 - 60) + (s1 - 60) + (s2 - 60) + (s3 - 60) + (s4 - 60)) +
    3 * ((s0 - 60) * (s1 - 60) + (s1 - 60) * (s2 - 60) +
         (s2 - 60) * (s3 - 60) + (s3 - 60) * (s4 - 60) + (s4 - 60) * (s0 - 60))

def ciSarifReleaseGate (s0 s1 s2 s3 s4 : Int) : Int :=
  if s0 < 0 ∨ s0 > 100 ∨ s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨
     s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 then
    ciNonIntPenalty
  else if s0 < 60 ∨ s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 then
    ciFloorPenalty
  else
    ciSarifReleaseCore s0 s1 s2 s3 s4

def httpSarifStatus (mergeAllow failOnFindings : Bool) : Nat :=
  if failOnFindings && !mergeAllow then 422 else 200

def cliExitCode (mergeAllow noFailOnBlock : Bool) : Nat :=
  if mergeAllow || noFailOnBlock then 0 else 1

theorem T01_min_corner : ciSarifReleaseGate 60 60 60 60 60 = 8000 := by decide

theorem T02_lock80_corner : ciSarifReleaseGate 80 80 80 80 80 = 36000 := by decide

theorem T03_max_corner : ciSarifReleaseGate 100 100 100 100 100 = 76000 := by decide

private theorem mul_bound_40 (a b : Int) (ha0 : 0 ≤ a) (ha1 : a ≤ 40) (hb0 : 0 ≤ b) (hb1 : b ≤ 40) :
    0 ≤ a * b ∧ a * b ≤ 1600 := by
  constructor
  · exact Int.mul_nonneg ha0 hb0
  · have h1 : a * b ≤ 40 * b := Int.mul_le_mul_of_nonneg_right ha1 hb0
    have h2 : 40 * b ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left hb1 (by omega)
    omega

theorem T04_core_bounds (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    8000 ≤ ciSarifReleaseCore s0 s1 s2 s3 s4 ∧ ciSarifReleaseCore s0 s1 s2 s3 s4 ≤ 76000 := by
  unfold ciSarifReleaseCore
  have m01 := mul_bound_40 (s0 - 60) (s1 - 60) (by omega) (by omega) (by omega) (by omega)
  have m12 := mul_bound_40 (s1 - 60) (s2 - 60) (by omega) (by omega) (by omega) (by omega)
  have m23 := mul_bound_40 (s2 - 60) (s3 - 60) (by omega) (by omega) (by omega) (by omega)
  have m34 := mul_bound_40 (s3 - 60) (s4 - 60) (by omega) (by omega) (by omega) (by omega)
  have m40 := mul_bound_40 (s4 - 60) (s0 - 60) (by omega) (by omega) (by omega) (by omega)
  omega

theorem T05_floor_cliff_ge_38000 (s0 s1 s2 s3 s4 : Int)
    (h0 : 60 ≤ s0 ∧ s0 ≤ 100) (h1 : 60 ≤ s1 ∧ s1 ≤ 100)
    (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) :
    ciSarifReleaseCore s0 s1 s2 s3 s4 - ciFloorPenalty ≥ 38000 := by
  have hb := T04_core_bounds s0 s1 s2 s3 s4 h0 h1 h2 h3 h4
  unfold ciFloorPenalty
  omega

theorem T06_unit_step_ge_220 (s0 s1 s2 s3 s4 : Int)
    (h1 : 60 ≤ s1) (h4 : 60 ≤ s4) :
    ciSarifReleaseCore (s0 + 1) s1 s2 s3 s4 - ciSarifReleaseCore s0 s1 s2 s3 s4 ≥ 220 := by
  unfold ciSarifReleaseCore
  have e1 : (s0 + 1 - 60) * (s1 - 60) = (s0 - 60) * (s1 - 60) + (s1 - 60) := by
    have hs : s0 + 1 - 60 = (s0 - 60) + 1 := by omega
    rw [hs, Int.add_mul, Int.one_mul]
  have e2 : (s4 - 60) * (s0 + 1 - 60) = (s4 - 60) * (s0 - 60) + (s4 - 60) := by
    have hs : s0 + 1 - 60 = (s0 - 60) + 1 := by omega
    rw [hs, Int.mul_add, Int.mul_one]
  omega

theorem T07_cyclic_rotation_inv (s0 s1 s2 s3 s4 : Int) :
    ciSarifReleaseCore s1 s2 s3 s4 s0 = ciSarifReleaseCore s0 s1 s2 s3 s4 := by
  unfold ciSarifReleaseCore
  omega

theorem T08_dihedral_reflection_inv (s0 s1 s2 s3 s4 : Int) :
    ciSarifReleaseCore s4 s3 s2 s1 s0 = ciSarifReleaseCore s0 s1 s2 s3 s4 := by
  unfold ciSarifReleaseCore
  rw [Int.mul_comm (s4 - 60) (s3 - 60), Int.mul_comm (s3 - 60) (s2 - 60),
      Int.mul_comm (s2 - 60) (s1 - 60), Int.mul_comm (s1 - 60) (s0 - 60),
      Int.mul_comm (s0 - 60) (s4 - 60)]
  omega

theorem T09_adj_hessian_eq_3 (s0 s1 s2 s3 s4 : Int) :
    ciSarifReleaseCore (s0 + 1) (s1 + 1) s2 s3 s4
      - ciSarifReleaseCore (s0 + 1) s1 s2 s3 s4
      - ciSarifReleaseCore s0 (s1 + 1) s2 s3 s4
      + ciSarifReleaseCore s0 s1 s2 s3 s4 = 3 := by
  unfold ciSarifReleaseCore
  have hs0 : s0 + 1 - 60 = (s0 - 60) + 1 := by omega
  have hs1 : s1 + 1 - 60 = (s1 - 60) + 1 := by omega
  have h01 : ((s0 - 60) + 1) * ((s1 - 60) + 1) =
      (s0 - 60) * (s1 - 60) + (s0 - 60) + (s1 - 60) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  have h10 : ((s0 - 60) + 1) * (s1 - 60) = (s0 - 60) * (s1 - 60) + (s1 - 60) := by
    rw [Int.add_mul, Int.one_mul]
  have h02 : (s0 - 60) * ((s1 - 60) + 1) = (s0 - 60) * (s1 - 60) + (s0 - 60) := by
    rw [Int.mul_add, Int.mul_one]
  have h12 : ((s1 - 60) + 1) * (s2 - 60) = (s1 - 60) * (s2 - 60) + (s2 - 60) := by
    rw [Int.add_mul, Int.one_mul]
  have h40 : (s4 - 60) * ((s0 - 60) + 1) = (s4 - 60) * (s0 - 60) + (s4 - 60) := by
    rw [Int.mul_add, Int.mul_one]
  rw [hs0, hs1, h01, h10, h02, h12, h40]
  omega

theorem T10_nonadj_hessian_eq_0 (s0 s1 s2 s3 s4 : Int) :
    ciSarifReleaseCore (s0 + 1) s1 (s2 + 1) s3 s4
      - ciSarifReleaseCore (s0 + 1) s1 s2 s3 s4
      - ciSarifReleaseCore s0 s1 (s2 + 1) s3 s4
      + ciSarifReleaseCore s0 s1 s2 s3 s4 = 0 := by
  unfold ciSarifReleaseCore
  have hs0 : s0 + 1 - 60 = (s0 - 60) + 1 := by omega
  have hs2 : s2 + 1 - 60 = (s2 - 60) + 1 := by omega
  have h01 : ((s0 - 60) + 1) * (s1 - 60) = (s0 - 60) * (s1 - 60) + (s1 - 60) := by
    rw [Int.add_mul, Int.one_mul]
  have h12 : (s1 - 60) * ((s2 - 60) + 1) = (s1 - 60) * (s2 - 60) + (s1 - 60) := by
    rw [Int.mul_add, Int.mul_one]
  have h23 : ((s2 - 60) + 1) * (s3 - 60) = (s2 - 60) * (s3 - 60) + (s3 - 60) := by
    rw [Int.add_mul, Int.one_mul]
  have h40 : (s4 - 60) * ((s0 - 60) + 1) = (s4 - 60) * (s0 - 60) + (s4 - 60) := by
    rw [Int.mul_add, Int.mul_one]
  rw [hs0, hs2, h01, h12, h23, h40]
  omega

theorem T11_penalty_strict_separation :
    ciBoolPenalty < ciNonIntPenalty ∧ ciNonIntPenalty < ciFloorPenalty ∧ ciFloorPenalty < ciScoreMin := by
  decide

theorem T12_fail_closed_floor_veto (s0 s1 s2 s3 s4 : Int)
    (hdom : 0 ≤ s0 ∧ s0 ≤ 100 ∧ 0 ≤ s1 ∧ s1 ≤ 100 ∧ 0 ≤ s2 ∧ s2 ≤ 100 ∧
            0 ≤ s3 ∧ s3 ≤ 100 ∧ 0 ≤ s4 ∧ s4 ≤ 100)
    (hfloor : s0 < 60 ∨ s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60) :
    ciSarifReleaseGate s0 s1 s2 s3 s4 = ciFloorPenalty := by
  unfold ciSarifReleaseGate
  have hnot_oob : ¬(s0 < 0 ∨ s0 > 100 ∨ s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨
                    s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100) := by omega
  simp [hnot_oob, hfloor]

theorem T13_http_422_iff_block_and_fail (mergeAllow failOnFindings : Bool) :
    httpSarifStatus mergeAllow failOnFindings = 422 ↔ (failOnFindings = true ∧ mergeAllow = false) := by
  cases mergeAllow <;> cases failOnFindings <;> decide

theorem T14_cli_exit_soundness (mergeAllow : Bool) :
    cliExitCode mergeAllow false = 0 ↔ mergeAllow = true := by
  cases mergeAllow <;> decide

#print axioms T01_min_corner
#print axioms T02_lock80_corner
#print axioms T03_max_corner
#print axioms T04_core_bounds
#print axioms T05_floor_cliff_ge_38000
#print axioms T06_unit_step_ge_220
#print axioms T07_cyclic_rotation_inv
#print axioms T08_dihedral_reflection_inv
#print axioms T09_adj_hessian_eq_3
#print axioms T10_nonadj_hessian_eq_0
#print axioms T11_penalty_strict_separation
#print axioms T12_fail_closed_floor_veto
#print axioms T13_http_422_iff_block_and_fail
#print axioms T14_cli_exit_soundness

end ProofGateG90G93CloudRunSarif
