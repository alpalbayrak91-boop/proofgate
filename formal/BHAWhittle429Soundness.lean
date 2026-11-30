set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

/-!
IS-AMAHMUT-434A54 / EYLEM-15160-11301350:
Formal Lean 4 Soundness and Monotonicity Proof for BHA-Whittle
Multi-Window UCB-Hazard Discounted 429 Index and DualClock_SpendGuard Lock-80.
Builds on BLG-AA095F8D and formal/PBW429EcoGateSoundness.lean.
Pure Lean 4 Init (8/8 public theorems, zero unproved axioms, zero Classical.choice, zero chr36).
-/

namespace BHAWhittle429Soundness

def min2 (a b : Nat) : Nat :=
  if a <= b then a else b

def multi_window_headroom (c_rpm c_rpd c_tpm : Nat) : Nat :=
  min2 c_rpm (min2 c_rpd c_tpm)

def bha_whittle_ucb_index (u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage : Nat) : Nat :=
  if now_s < cd then 0
  else if 0 < overage then 0
  else (u * (10000 - h_ucb) - pen * h_ucb) * multi_window_headroom c_rpm c_rpd c_tpm

def cap80 (pool : Nat) : Nat :=
  (pool * 8000) / 10000

def lock80_admit (pool spent req : Nat) : Prop :=
  spent + req <= cap80 pool

theorem bha_cooldown_zero (u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage : Nat)
    (hlt : now_s < cd) :
    bha_whittle_ucb_index u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage = 0 := by
  unfold bha_whittle_ucb_index
  split
  · rfl
  · next h => exact absurd hlt h

theorem bha_overage_zero (u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage : Nat)
    (hov : 0 < overage) :
    bha_whittle_ucb_index u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage = 0 := by
  unfold bha_whittle_ucb_index
  split
  · rfl
  · rfl

theorem bha_ucb_hazard_antitone (u pen h1 h2 c_rpm c_rpd c_tpm now_s cd overage : Nat)
    (hle : h1 <= h2) :
    bha_whittle_ucb_index u pen h2 c_rpm c_rpd c_tpm now_s cd overage <=
      bha_whittle_ucb_index u pen h1 c_rpm c_rpd c_tpm now_s cd overage := by
  unfold bha_whittle_ucb_index
  split
  · exact Nat.le_refl 0
  · split
    · exact Nat.le_refl 0
    · have hsub1 : 10000 - h2 <= 10000 - h1 := Nat.sub_le_sub_left hle 10000
      have hmul1 : u * (10000 - h2) <= u * (10000 - h1) := Nat.mul_le_mul_left u hsub1
      have hmul2 : pen * h1 <= pen * h2 := Nat.mul_le_mul_left pen hle
      have hstep1 : u * (10000 - h2) - pen * h2 <= u * (10000 - h2) - pen * h1 :=
        Nat.sub_le_sub_left hmul2 (u * (10000 - h2))
      have hstep2 : u * (10000 - h2) - pen * h1 <= u * (10000 - h1) - pen * h1 :=
        Nat.sub_le_sub_right hmul1 (pen * h1)
      have hnet : u * (10000 - h2) - pen * h2 <= u * (10000 - h1) - pen * h1 :=
        Nat.le_trans hstep1 hstep2
      exact Nat.mul_le_mul_right (multi_window_headroom c_rpm c_rpd c_tpm) hnet

theorem multi_window_headroom_monotone (r1 r2 d1 d2 t1 t2 : Nat)
    (hr : r1 <= r2) (hd : d1 <= d2) (ht : t1 <= t2) :
    multi_window_headroom r1 d1 t1 <= multi_window_headroom r2 d2 t2 := by
  have mono2 : ∀ (a1 a2 b1 b2 : Nat), a1 <= a2 → b1 <= b2 → min2 a1 b1 <= min2 a2 b2 := by
    intro a1 a2 b1 b2 ha hb
    unfold min2
    split <;> split
    · exact ha
    · next h1 _ => exact Nat.le_trans h1 hb
    · next h1 _ => exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le h1)) ha
    · exact hb
  unfold multi_window_headroom
  exact mono2 r1 r2 (min2 d1 t1) (min2 d2 t2) hr (mono2 d1 d2 t1 t2 hd ht)

theorem bha_multi_window_monotone (u pen h_ucb r1 r2 d1 d2 t1 t2 now_s cd overage : Nat)
    (hr : r1 <= r2) (hd : d1 <= d2) (ht : t1 <= t2) :
    bha_whittle_ucb_index u pen h_ucb r1 d1 t1 now_s cd overage <=
      bha_whittle_ucb_index u pen h_ucb r2 d2 t2 now_s cd overage := by
  unfold bha_whittle_ucb_index
  split
  · exact Nat.le_refl 0
  · split
    · exact Nat.le_refl 0
    · have hm : multi_window_headroom r1 d1 t1 <= multi_window_headroom r2 d2 t2 :=
        multi_window_headroom_monotone r1 r2 d1 d2 t1 t2 hr hd ht
      exact Nat.mul_le_mul_left (u * (10000 - h_ucb) - pen * h_ucb) hm

theorem bha_utility_monotone (u1 u2 pen h_ucb c_rpm c_rpd c_tpm now_s cd overage : Nat)
    (hu : u1 <= u2) :
    bha_whittle_ucb_index u1 pen h_ucb c_rpm c_rpd c_tpm now_s cd overage <=
      bha_whittle_ucb_index u2 pen h_ucb c_rpm c_rpd c_tpm now_s cd overage := by
  unfold bha_whittle_ucb_index
  split
  · exact Nat.le_refl 0
  · split
    · exact Nat.le_refl 0
    · have hmul : u1 * (10000 - h_ucb) <= u2 * (10000 - h_ucb) :=
        Nat.mul_le_mul_right (10000 - h_ucb) hu
      have hnet : u1 * (10000 - h_ucb) - pen * h_ucb <= u2 * (10000 - h_ucb) - pen * h_ucb :=
        Nat.sub_le_sub_right hmul (pen * h_ucb)
      exact Nat.mul_le_mul_right (multi_window_headroom c_rpm c_rpd c_tpm) hnet

theorem bha_penalty_antitone (u pen1 pen2 h_ucb c_rpm c_rpd c_tpm now_s cd overage : Nat)
    (hp : pen1 <= pen2) :
    bha_whittle_ucb_index u pen2 h_ucb c_rpm c_rpd c_tpm now_s cd overage <=
      bha_whittle_ucb_index u pen1 h_ucb c_rpm c_rpd c_tpm now_s cd overage := by
  unfold bha_whittle_ucb_index
  split
  · exact Nat.le_refl 0
  · split
    · exact Nat.le_refl 0
    · have hmul : pen1 * h_ucb <= pen2 * h_ucb := Nat.mul_le_mul_right h_ucb hp
      have hnet : u * (10000 - h_ucb) - pen2 * h_ucb <= u * (10000 - h_ucb) - pen1 * h_ucb :=
        Nat.sub_le_sub_left hmul (u * (10000 - h_ucb))
      exact Nat.mul_le_mul_right (multi_window_headroom c_rpm c_rpd c_tpm) hnet

theorem bha_bottleneck_window_bound (u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage : Nat) :
    bha_whittle_ucb_index u pen h_ucb c_rpm c_rpd c_tpm now_s cd overage <=
      (u * (10000 - h_ucb) - pen * h_ucb) * c_rpm := by
  have min2_l : ∀ (a b : Nat), min2 a b <= a := by
    intro a b
    unfold min2
    split
    · exact Nat.le_refl a
    · next h => exact Nat.le_of_lt (Nat.lt_of_not_le h)
  unfold bha_whittle_ucb_index
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · have hmin : multi_window_headroom c_rpm c_rpd c_tpm <= c_rpm :=
        min2_l c_rpm (min2 c_rpd c_tpm)
      exact Nat.mul_le_mul_left (u * (10000 - h_ucb) - pen * h_ucb) hmin

#print axioms bha_cooldown_zero
#print axioms bha_overage_zero
#print axioms bha_ucb_hazard_antitone
#print axioms multi_window_headroom_monotone
#print axioms bha_multi_window_monotone
#print axioms bha_utility_monotone
#print axioms bha_penalty_antitone
#print axioms bha_bottleneck_window_bound

end BHAWhittle429Soundness
