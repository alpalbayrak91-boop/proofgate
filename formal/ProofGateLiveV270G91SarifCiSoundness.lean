/-!
# ProofGate-Live v2.7.0 + G91 SARIF v2.1.0 CI Bridge Soundness
Package: KOTA-K4-fsporkulub-202611300450
Work Item: IS-K4-PGLIVE-V270-G91-SARIF-CI-20261130
Topic: KONU-4-ONCU-ARGE-VITRIN
Pure-Init Lean 4 (--trust=0 -DwarningAsError=true): 24 public theorems,
0 sorryAx, 0 Classical.choice, 0 Quot.sound, 0 ASCII-36 bytes (USD only).
-/

namespace ProofGateLiveV270G91SarifCi

def BOOL_PENALTY_BPS : Int := -37000
def DOMAIN_PENALTY_BPS : Int := -33000
def FLOOR_PENALTY_BPS : Int := -29500

def cyclic6Core (B L K d0 d1 d2 d3 d4 d5 : Nat) : Nat :=
  B
  + L * (d0 + (d1 + (d2 + (d3 + (d4 + d5)))))
  + K * (d0 * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0)))))

def ciReleaseValidCore (d0 d1 d2 d3 d4 d5 : Nat) : Nat :=
  cyclic6Core 8000 200 2 d0 d1 d2 d3 d4 d5

def v270G91CiRelease6RingGateBps
    (hasBool : Bool) (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if hasBool then
    BOOL_PENALTY_BPS
  else if !(decide (0 <= r0) && decide (r0 <= 100) &&
            decide (0 <= r1) && decide (r1 <= 100) &&
            decide (0 <= r2) && decide (r2 <= 100) &&
            decide (0 <= r3) && decide (r3 <= 100) &&
            decide (0 <= r4) && decide (r4 <= 100) &&
            decide (0 <= r5) && decide (r5 <= 100)) then
    DOMAIN_PENALTY_BPS
  else if !(decide (60 <= r0) && decide (60 <= r1) &&
            decide (60 <= r2) && decide (60 <= r3) &&
            decide (60 <= r4) && decide (60 <= r5)) then
    FLOOR_PENALTY_BPS
  else
    let d0 := (r0 - 60).toNat
    let d1 := (r1 - 60).toNat
    let d2 := (r2 - 60).toNat
    let d3 := (r3 - 60).toNat
    let d4 := (r4 - 60).toNat
    let d5 := (r5 - 60).toNat
    Int.ofNat (ciReleaseValidCore d0 d1 d2 d3 d4 d5)

def githubSarifV210Admissible
    (runs rules results extensions gzipBytes chr36Bytes : Nat) : Bool :=
  Nat.ble 1 runs &&
  Nat.ble runs 20 &&
  Nat.ble rules 25000 &&
  Nat.ble results 25000 &&
  Nat.ble extensions 100 &&
  Nat.ble gzipBytes 10485760 &&
  Nat.beq chr36Bytes 0

private theorem sum6_rot (a b c d e f : Nat) :
    a + (b + (c + (d + (e + f)))) = b + (c + (d + (e + (f + a)))) := by
  rw [Nat.add_comm a (b + (c + (d + (e + f))))]
  repeat rw [Nat.add_assoc]

theorem t01_bool_flag_rejected (r0 r1 r2 r3 r4 r5 : Int) :
    v270G91CiRelease6RingGateBps true r0 r1 r2 r3 r4 r5 = -37000 := rfl

theorem t02_ood_above_100_rejected :
    v270G91CiRelease6RingGateBps false 101 100 100 100 100 100 = -33000 := rfl

theorem t03_ood_negative_rejected :
    v270G91CiRelease6RingGateBps false (-1) 100 100 100 100 100 = -33000 := rfl

theorem t04_noncompensable_floor_r0 :
    v270G91CiRelease6RingGateBps false 59 100 100 100 100 100 = -29500 := rfl

theorem t05_noncompensable_floor_r1 :
    v270G91CiRelease6RingGateBps false 100 59 100 100 100 100 = -29500 := rfl

theorem t06_noncompensable_floor_r2 :
    v270G91CiRelease6RingGateBps false 100 100 59 100 100 100 = -29500 := rfl

theorem t07_noncompensable_floor_r3 :
    v270G91CiRelease6RingGateBps false 100 100 100 59 100 100 = -29500 := rfl

theorem t08_noncompensable_floor_r4 :
    v270G91CiRelease6RingGateBps false 100 100 100 100 59 100 = -29500 := rfl

theorem t09_noncompensable_floor_r5 :
    v270G91CiRelease6RingGateBps false 100 100 100 100 100 59 = -29500 := rfl

theorem t10_floor_min_60_pow_6 :
    v270G91CiRelease6RingGateBps false 60 60 60 60 60 60 = 8000 := rfl

theorem t11_cliff_at_60_eq_37500 :
    v270G91CiRelease6RingGateBps false 60 60 60 60 60 60 -
    v270G91CiRelease6RingGateBps false 59 60 60 60 60 60 = 37500 := rfl

theorem t12_lock_80_pow_6 :
    v270G91CiRelease6RingGateBps false 80 80 80 80 80 80 = 36800 := rfl

theorem t13_ceiling_100_pow_6 :
    v270G91CiRelease6RingGateBps false 100 100 100 100 100 100 = 75200 := rfl

theorem t14_canonical_ci_witness :
    v270G91CiRelease6RingGateBps false 98 100 96 94 95 100 = 69188 := rfl

private theorem cyclic6_rot (B L K d0 d1 d2 d3 d4 d5 : Nat) :
    cyclic6Core B L K d0 d1 d2 d3 d4 d5 =
      cyclic6Core B L K d1 d2 d3 d4 d5 d0 := by
  unfold cyclic6Core
  rw [sum6_rot d0 d1 d2 d3 d4 d5]
  rw [sum6_rot (d0 * d1) (d1 * d2) (d2 * d3) (d3 * d4) (d4 * d5) (d5 * d0)]

theorem t15_cyclic_rotation_invariance (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
      ciReleaseValidCore d1 d2 d3 d4 d5 d0 :=
  cyclic6_rot 8000 200 2 d0 d1 d2 d3 d4 d5

private theorem cyclic6_step_d0 (B L K d0 d1 d2 d3 d4 d5 : Nat) :
    cyclic6Core B L K (d0 + 1) d1 d2 d3 d4 d5 =
      cyclic6Core B L K d0 d1 d2 d3 d4 d5 + (L + K * (d1 + d5)) := by
  unfold cyclic6Core
  let S := d1 + (d2 + (d3 + (d4 + d5)))
  change B + L * ((d0 + 1) + S) + K * ((d0 + 1) * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * (d0 + 1)))))) =
         B + L * (d0 + S) + K * (d0 * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0))))) + (L + K * (d1 + d5))
  have hL : L * ((d0 + 1) + S) = L * (d0 + S) + L := by
    have hs : (d0 + 1) + S = (d0 + S) + 1 := by
      rw [Nat.add_assoc d0 1 S, Nat.add_comm 1 S, ← Nat.add_assoc d0 S 1]
    rw [hs, Nat.mul_add, Nat.mul_one]
  have hK_in : (d0 + 1) * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * (d0 + 1))))) =
      (d0 * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0))))) + (d1 + d5) := by
    rw [Nat.add_mul d0 1 d1, Nat.one_mul d1, Nat.mul_add d5 d0 1, Nat.mul_one d5]
    have hsub : d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + (d5 * d0 + d5)))) =
        (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0)))) + d5 := by
      repeat rw [Nat.add_assoc]
    rw [hsub]
    let U := d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0)))
    rw [Nat.add_assoc (d0 * d1) d1 (U + d5)]
    rw [← Nat.add_assoc d1 U d5, Nat.add_comm d1 U, Nat.add_assoc U d1 d5]
    rw [← Nat.add_assoc (d0 * d1) U (d1 + d5)]
  rw [hL, hK_in, Nat.mul_add K _ (d1 + d5)]
  let A := B + L * (d0 + S)
  let C := K * (d0 * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0)))))
  let D := K * (d1 + d5)
  change (B + (L * (d0 + S) + L)) + (C + D) = (A + C) + (L + D)
  rw [← Nat.add_assoc B (L * (d0 + S)) L]
  change (A + L) + (C + D) = (A + C) + (L + D)
  rw [Nat.add_assoc A L (C + D), ← Nat.add_assoc L C D, Nat.add_comm L C, Nat.add_assoc C L D, ← Nat.add_assoc A C (L + D)]

theorem t16_unit_step_r0_ge_200 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore (d0 + 1) d1 d2 d3 d4 d5 =
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 + (200 + 2 * (d1 + d5)) :=
  cyclic6_step_d0 8000 200 2 d0 d1 d2 d3 d4 d5

private theorem cyclic6_hessian_01 (B L K d0 d1 d2 d3 d4 d5 : Nat) :
    cyclic6Core B L K (d0 + 1) (d1 + 1) d2 d3 d4 d5 +
      cyclic6Core B L K d0 d1 d2 d3 d4 d5 =
    cyclic6Core B L K (d0 + 1) d1 d2 d3 d4 d5 +
      cyclic6Core B L K d0 (d1 + 1) d2 d3 d4 d5 + K := by
  rw [cyclic6_step_d0 B L K d0 (d1 + 1) d2 d3 d4 d5,
      cyclic6_step_d0 B L K d0 d1 d2 d3 d4 d5]
  let X := cyclic6Core B L K d0 (d1 + 1) d2 d3 d4 d5
  let Y := cyclic6Core B L K d0 d1 d2 d3 d4 d5
  have hk : L + K * ((d1 + 1) + d5) = (L + K * (d1 + d5)) + K := by
    have hd : (d1 + 1) + d5 = (d1 + d5) + 1 := by
      rw [Nat.add_assoc d1 1 d5, Nat.add_comm 1 d5, ← Nat.add_assoc d1 d5 1]
    rw [hd, Nat.mul_add K (d1 + d5) 1, Nat.mul_one K, ← Nat.add_assoc L (K * (d1 + d5)) K]
  rw [hk]
  let W := L + K * (d1 + d5)
  change (X + (W + K)) + Y = (Y + W) + X + K
  rw [← Nat.add_assoc X W K, Nat.add_assoc (X + W) K Y, Nat.add_comm K Y, ← Nat.add_assoc (X + W) Y K]
  have hxy : (X + W) + Y = (Y + W) + X := by
    rw [Nat.add_assoc X W Y, Nat.add_comm W Y, ← Nat.add_assoc X Y W, Nat.add_comm X Y, Nat.add_assoc Y X W, Nat.add_comm X W, ← Nat.add_assoc Y W X]
  rw [hxy]

theorem t17_mixed_hessian_r0_r1_eq_2 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore (d0 + 1) (d1 + 1) d2 d3 d4 d5 +
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
    ciReleaseValidCore (d0 + 1) d1 d2 d3 d4 d5 +
      ciReleaseValidCore d0 (d1 + 1) d2 d3 d4 d5 + 2 :=
  cyclic6_hessian_01 8000 200 2 d0 d1 d2 d3 d4 d5

theorem t18_mixed_hessian_r1_r2_eq_2 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore d0 (d1 + 1) (d2 + 1) d3 d4 d5 +
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
    ciReleaseValidCore d0 (d1 + 1) d2 d3 d4 d5 +
      ciReleaseValidCore d0 d1 (d2 + 1) d3 d4 d5 + 2 := by
  rw [t15_cyclic_rotation_invariance d0 (d1 + 1) (d2 + 1) d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 d5,
      t15_cyclic_rotation_invariance d0 (d1 + 1) d2 d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 (d2 + 1) d3 d4 d5]
  exact t17_mixed_hessian_r0_r1_eq_2 d1 d2 d3 d4 d5 d0

theorem t19_mixed_hessian_r2_r3_eq_2 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore d0 d1 (d2 + 1) (d3 + 1) d4 d5 +
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
    ciReleaseValidCore d0 d1 (d2 + 1) d3 d4 d5 +
      ciReleaseValidCore d0 d1 d2 (d3 + 1) d4 d5 + 2 := by
  rw [t15_cyclic_rotation_invariance d0 d1 (d2 + 1) (d3 + 1) d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 (d2 + 1) d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 (d3 + 1) d4 d5]
  exact t18_mixed_hessian_r1_r2_eq_2 d1 d2 d3 d4 d5 d0

theorem t20_mixed_hessian_r3_r4_eq_2 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore d0 d1 d2 (d3 + 1) (d4 + 1) d5 +
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
    ciReleaseValidCore d0 d1 d2 (d3 + 1) d4 d5 +
      ciReleaseValidCore d0 d1 d2 d3 (d4 + 1) d5 + 2 := by
  rw [t15_cyclic_rotation_invariance d0 d1 d2 (d3 + 1) (d4 + 1) d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 (d3 + 1) d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 (d4 + 1) d5]
  exact t19_mixed_hessian_r2_r3_eq_2 d1 d2 d3 d4 d5 d0

theorem t21_mixed_hessian_r4_r5_eq_2 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore d0 d1 d2 d3 (d4 + 1) (d5 + 1) +
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
    ciReleaseValidCore d0 d1 d2 d3 (d4 + 1) d5 +
      ciReleaseValidCore d0 d1 d2 d3 d4 (d5 + 1) + 2 := by
  rw [t15_cyclic_rotation_invariance d0 d1 d2 d3 (d4 + 1) (d5 + 1),
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 (d4 + 1) d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 (d5 + 1)]
  exact t20_mixed_hessian_r3_r4_eq_2 d1 d2 d3 d4 d5 d0

theorem t22_mixed_hessian_r5_r0_eq_2 (d0 d1 d2 d3 d4 d5 : Nat) :
    ciReleaseValidCore (d0 + 1) d1 d2 d3 d4 (d5 + 1) +
      ciReleaseValidCore d0 d1 d2 d3 d4 d5 =
    ciReleaseValidCore (d0 + 1) d1 d2 d3 d4 d5 +
      ciReleaseValidCore d0 d1 d2 d3 d4 (d5 + 1) + 2 := by
  rw [t15_cyclic_rotation_invariance (d0 + 1) d1 d2 d3 d4 (d5 + 1),
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 d5,
      t15_cyclic_rotation_invariance (d0 + 1) d1 d2 d3 d4 d5,
      t15_cyclic_rotation_invariance d0 d1 d2 d3 d4 (d5 + 1)]
  have h := t21_mixed_hessian_r4_r5_eq_2 d1 d2 d3 d4 d5 d0
  rw [Nat.add_comm (ciReleaseValidCore d1 d2 d3 d4 (d5 + 1) d0) (ciReleaseValidCore d1 d2 d3 d4 d5 (d0 + 1))] at h
  exact h

theorem t23_rfc6962_leaf_node_domain_separation (xs ys : List UInt8) :
    ((0 : UInt8) :: xs = (1 : UInt8) :: ys) -> False := by
  intro h
  injection h with h0 _
  cases h0

theorem t24_github_sarif_v210_limits_sound :
    githubSarifV210Admissible 1 12 0 0 4096 0 = true /\
    githubSarifV210Admissible 0 12 0 0 4096 0 = false /\
    githubSarifV210Admissible 21 12 0 0 4096 0 = false /\
    githubSarifV210Admissible 1 12 25001 0 4096 0 = false /\
    githubSarifV210Admissible 1 12 0 0 10485761 0 = false /\
    githubSarifV210Admissible 1 12 0 0 4096 1 = false := by
  decide

#print axioms t01_bool_flag_rejected
#print axioms t02_ood_above_100_rejected
#print axioms t03_ood_negative_rejected
#print axioms t04_noncompensable_floor_r0
#print axioms t05_noncompensable_floor_r1
#print axioms t06_noncompensable_floor_r2
#print axioms t07_noncompensable_floor_r3
#print axioms t08_noncompensable_floor_r4
#print axioms t09_noncompensable_floor_r5
#print axioms t10_floor_min_60_pow_6
#print axioms t11_cliff_at_60_eq_37500
#print axioms t12_lock_80_pow_6
#print axioms t13_ceiling_100_pow_6
#print axioms t14_canonical_ci_witness
#print axioms t15_cyclic_rotation_invariance
#print axioms t16_unit_step_r0_ge_200
#print axioms t17_mixed_hessian_r0_r1_eq_2
#print axioms t18_mixed_hessian_r1_r2_eq_2
#print axioms t19_mixed_hessian_r2_r3_eq_2
#print axioms t20_mixed_hessian_r3_r4_eq_2
#print axioms t21_mixed_hessian_r4_r5_eq_2
#print axioms t22_mixed_hessian_r5_r0_eq_2
#print axioms t23_rfc6962_leaf_node_domain_separation
#print axioms t24_github_sarif_v210_limits_sound

end ProofGateLiveV270G91SarifCi
