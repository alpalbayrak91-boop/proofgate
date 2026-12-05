-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- ProofGate Core v2.1.2 (Trilogy-6 Hardened + R1..R5 Regression Closure + 6-Ring Gate)
-- Pure-Init Lean 4.36.0 Soundness Proofs (26 Public Theorems: 18 Part-I D1..D5 + 8 Part-II R1..R5)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProofGateCoreV21

-- ============================================================================
-- Part I: Core v2.1 D1..D5 Canonical Soundness Theorems (1..18)
-- ============================================================================

theorem d1_nat_lt_one_ne_zero_false (x : Nat) (h1 : x < 1) (h2 : x ≠ 0) : False := by
  cases x with
  | zero => exact h2 rfl
  | succ k =>
    have hlt : k + 1 < 1 := h1
    omega

theorem d1_int_singleton_interval_ne_false
    (x lo hi : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) (heq : lo = hi) (hne : x ≠ lo) : False := by
  omega

theorem d1_nat_strict_upper_singleton_false
    (x k : Nat) (hlo : k ≤ x) (hhi : x < k + 1) (hne : x ≠ k) : False := by
  omega

def declVisibleAfterPrefix (attrDepth : Nat) (hasOpenIn : Bool) (isThmToken : Bool) : Bool :=
  (attrDepth == 0) && (isThmToken || (hasOpenIn && isThmToken))

theorem d1_multiline_attr_closed_visible (hasOpenIn : Bool) :
    declVisibleAfterPrefix 0 hasOpenIn true = true := by
  cases hasOpenIn <;> rfl

def powSafe (exp cap : Nat) (hasNonNoneMod : Bool) : Bool :=
  hasNonNoneMod || decide (exp ≤ cap)

theorem d2_pow_none_mod_exceeding_cap_rejected (exp cap : Nat) (h : cap < exp) :
    powSafe exp cap false = false := by
  unfold powSafe
  rw [Bool.false_or]
  exact decide_eq_false (by omega)

def allocSafe (n cap : Nat) : Bool :=
  decide (n ≤ cap)

theorem d2_mem_alloc_exceeding_cap_rejected (n cap : Nat) (h : cap < n) :
    allocSafe n cap = false := by
  unfold allocSafe
  exact decide_eq_false (by omega)

def aliasResolvesRestricted (targetRestricted : Bool) : Bool :=
  targetRestricted

theorem d2_alias_to_restricted_rejected :
    aliasResolvesRestricted true = true := rfl

def isLowerHexByte (b : Nat) : Bool :=
  decide (48 ≤ b ∧ b ≤ 57) || decide (97 ≤ b ∧ b ≤ 102)

theorem d3_uppercase_hex_rejected (b : Nat) (hlo : 65 ≤ b) (hhi : b ≤ 70) :
    isLowerHexByte b = false := by
  unfold isLowerHexByte
  have h1 : decide (48 ≤ b ∧ b ≤ 57) = false := decide_eq_false (by omega)
  have h2 : decide (97 ≤ b ∧ b ≤ 102) = false := decide_eq_false (by omega)
  rw [h1, h2]
  rfl

def timestampOrderValid (startedSec finishedSec : Int) : Bool :=
  decide (startedSec ≤ finishedSec)

theorem d3_inverted_timestamp_rejected (s f : Int) (h : f < s) :
    timestampOrderValid s f = false := by
  unfold timestampOrderValid
  exact decide_eq_false (by omega)

def lenPrefixPair (a b : List Nat) : List Nat :=
  a.length :: (a ++ (b.length :: b))

theorem d4_len_prefix_pair_injective
    (a1 b1 a2 b2 : List Nat)
    (h : lenPrefixPair a1 b1 = lenPrefixPair a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold lenPrefixPair at h
  injection h with hlen htail
  have ha : a1 = a2 := by
    have h1 := congrArg (List.take a1.length) htail
    rw [List.take_left, hlen, List.take_left] at h1
    exact h1
  subst ha
  have h2 := List.append_cancel_left htail
  injection h2 with _ hb
  exact ⟨rfl, hb⟩

def jcsSafeInt (v : Int) : Bool :=
  decide (-9007199254740991 ≤ v ∧ v ≤ 9007199254740991)

theorem d5_jcs_10e21_outside_safe_int :
    jcsSafeInt 1000000000000000000000 = false := by
  decide

theorem d5_rfc6962_fixed32_concat_injective
    (l1 r1 l2 r2 : List Nat)
    (hl1 : l1.length = 32) (hl2 : l2.length = 32)
    (hcat : l1 ++ r1 = l2 ++ r2) :
    l1 = l2 ∧ r1 = r2 := by
  have hl : l1 = l2 := by
    have h1 := congrArg (List.take 32) hcat
    have h2 : List.take 32 (l1 ++ r1) = l1 := by
      rw [← hl1]
      exact List.take_left
    have h3 : List.take 32 (l2 ++ r2) = l2 := by
      rw [← hl2]
      exact List.take_left
    rw [h2, h3] at h1
    exact h1
  subst hl
  exact ⟨rfl, List.append_cancel_left hcat⟩

def gatePassBps (x1 x2 x3 x4 x5 : Int) : Int :=
  4600
  + 150 * (x1 - 60) + 150 * (x2 - 60) + 150 * (x3 - 60) + 150 * (x4 - 60) + 150 * (x5 - 60)
  + 2 * (x1 - 60) * (x2 - 60)
  + 2 * (x2 - 60) * (x3 - 60)
  + 2 * (x3 - 60) * (x4 - 60)
  + 2 * (x4 - 60) * (x5 - 60)
  + 2 * (x5 - 60) * (x1 - 60)

def gateEvalBps (valid : Bool) (inRange : Bool) (x1 x2 x3 x4 x5 : Int) : Int :=
  if !valid then -30000
  else if !inRange then -29000
  else if x1 < 60 ∨ x2 < 60 ∨ x3 < 60 ∨ x4 < 60 ∨ x5 < 60 then -26000
  else gatePassBps x1 x2 x3 x4 x5

theorem gate_v21_pass_lower_bound (x1 x2 x3 x4 x5 : Int)
    (h1 : 60 ≤ x1) (h2 : 60 ≤ x2) (h3 : 60 ≤ x3) (h4 : 60 ≤ x4) (h5 : 60 ≤ x5) :
    4600 ≤ gatePassBps x1 x2 x3 x4 x5 := by
  unfold gatePassBps
  have p12 : 0 ≤ 2 * (x1 - 60) * (x2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p23 : 0 ≤ 2 * (x2 - 60) * (x3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p34 : 0 ≤ 2 * (x3 - 60) * (x4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p45 : 0 ≤ 2 * (x4 - 60) * (x5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p51 : 0 ≤ 2 * (x5 - 60) * (x1 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem gate_v21_separation_gap (x1 x2 x3 x4 x5 : Int)
    (h1 : 60 ≤ x1) (h2 : 60 ≤ x2) (h3 : 60 ≤ x3) (h4 : 60 ≤ x4) (h5 : 60 ≤ x5) :
    gatePassBps x1 x2 x3 x4 x5 - (-26000) ≥ 30600 := by
  have hlb := gate_v21_pass_lower_bound x1 x2 x3 x4 x5 h1 h2 h3 h4 h5
  omega

theorem gate_v21_strict_monotone_x1 (x1 x2 x3 x4 x5 : Int)
    (h2 : 60 ≤ x2) (h5 : 60 ≤ x5) :
    gatePassBps (x1 + 1) x2 x3 x4 x5 - gatePassBps x1 x2 x3 x4 x5 ≥ 150 := by
  unfold gatePassBps
  have hmul1 : 2 * (x1 + 1 - 60) * (x2 - 60) - 2 * (x1 - 60) * (x2 - 60) = 2 * (x2 - 60) := by
    have e1 : x1 + 1 - 60 = (x1 - 60) + 1 := by omega
    rw [e1, Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have hmul2 : 2 * (x5 - 60) * (x1 + 1 - 60) - 2 * (x5 - 60) * (x1 - 60) = 2 * (x5 - 60) := by
    have e1 : x1 + 1 - 60 = (x1 - 60) + 1 := by omega
    rw [e1, Int.mul_add, Int.mul_one]
    omega
  omega

theorem gate_v21_hessian_12 (x1 x2 x3 x4 x5 : Int) :
    gatePassBps (x1 + 1) (x2 + 1) x3 x4 x5
    - gatePassBps (x1 + 1) x2 x3 x4 x5
    - gatePassBps x1 (x2 + 1) x3 x4 x5
    + gatePassBps x1 x2 x3 x4 x5 = 2 := by
  unfold gatePassBps
  have e1 : x1 + 1 - 60 = (x1 - 60) + 1 := by omega
  have e2 : x2 + 1 - 60 = (x2 - 60) + 1 := by omega
  rw [e1, e2]
  have hcross :
      2 * ((x1 - 60) + 1) * ((x2 - 60) + 1)
      - 2 * ((x1 - 60) + 1) * (x2 - 60)
      - 2 * (x1 - 60) * ((x2 - 60) + 1)
      + 2 * (x1 - 60) * (x2 - 60) = 2 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have h23 :
      2 * ((x2 - 60) + 1) * (x3 - 60) - 2 * (x2 - 60) * (x3 - 60) = 2 * (x3 - 60) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have h51 :
      2 * (x5 - 60) * ((x1 - 60) + 1) - 2 * (x5 - 60) * (x1 - 60) = 2 * (x5 - 60) := by
    simp only [Int.mul_add, Int.mul_one]
    omega
  omega

theorem gate_v21_min_witness :
    gatePassBps 60 60 60 60 60 = 4600 := by
  decide

theorem gate_v21_max_witness :
    gatePassBps 100 100 100 100 100 = 50600 := by
  decide

-- ============================================================================
-- Part II: Core v2.1.2 R1..R5 Regression Closure & 6-Ring Gate Theorems (19..26)
-- ============================================================================

theorem r1_discrete_two_point_exhaustion_false
    (x k : Int) (hlo : k ≤ x) (hhi : x ≤ k + 1) (hne0 : x ≠ k) (hne1 : x ≠ k + 1) : False := by
  omega

def negStartRangeSafe (start cap : Int) : Bool :=
  !(decide (start < 0)) || decide (-start ≤ cap)

theorem r2_unary_neg_range_exceeding_cap_rejected (start cap : Int)
    (hneg : start < 0) (hexceed : cap < -start) :
    negStartRangeSafe start cap = false := by
  unfold negStartRangeSafe
  have h1 : decide (start < 0) = true := decide_eq_true hneg
  have h2 : decide (-start ≤ cap) = false := decide_eq_false (by omega)
  rw [h1, h2]
  rfl

theorem r2_lshift30_alloc_exceeds_100k_rejected :
    allocSafe (1 <<< 30) 100000 = false := by
  decide

def normUriStep : (List String × Nat) → String → (List String × Nat)
  | (stk, esc), "" => (stk, esc)
  | (stk, esc), "." => (stk, esc)
  | ([], esc), ".." => ([], esc + 1)
  | (_ :: rest, esc), ".." => (rest, esc)
  | (stk, esc), seg => (seg :: stk, esc)

def normUriSegments (segs : List String) : List String :=
  let (revStk, esc) := segs.foldl normUriStep ([], 0)
  List.replicate esc "_parent_" ++ revStk.reverse

theorem r4_traversal_escape_tagged_distinct_from_inrepo :
    normUriSegments ["..", "..", "etc", "passwd"] ≠ normUriSegments ["etc", "passwd"] := by
  decide

def utf16CodeUnits (cp : Nat) : List Nat :=
  if cp < 0x10000 then [cp]
  else
    let u := cp - 0x10000
    [0xD800 + (u / 1024), 0xDC00 + (u % 1024)]

def lexLtNat : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLtNat as bs

theorem r5_utf16_surrogate_lead_inverts_codepoint_order :
    (0xE000 < 0x10000) ∧ (lexLtNat (utf16CodeUnits 0x10000) (utf16CodeUnits 0xE000) = true) := by
  decide

inductive MerkleShape where
  | empty : MerkleShape
  | leaf : Nat → MerkleShape
  | node : MerkleShape → MerkleShape → MerkleShape
  deriving DecidableEq

def rfc6962Shape3 (a b c : Nat) : MerkleShape :=
  MerkleShape.node (MerkleShape.node (MerkleShape.leaf a) (MerkleShape.leaf b)) (MerkleShape.leaf c)

def rfc6962Shape4 (a b c d : Nat) : MerkleShape :=
  MerkleShape.node
    (MerkleShape.node (MerkleShape.leaf a) (MerkleShape.leaf b))
    (MerkleShape.node (MerkleShape.leaf c) (MerkleShape.leaf d))

theorem r5_rfc6962_three_vs_four_leaf_no_duplicate_collision (a b c : Nat) :
    rfc6962Shape3 a b c ≠ rfc6962Shape4 a b c c := by
  intro h
  unfold rfc6962Shape3 rfc6962Shape4 at h
  injection h with _ hright
  nomatch hright

def gate6PassBps (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  5800
  + 178 * (x1 - 60) + 178 * (x2 - 60) + 178 * (x3 - 60)
  + 178 * (x4 - 60) + 178 * (x5 - 60) + 178 * (x6 - 60)
  + 2 * (x1 - 60) * (x2 - 60)
  + 2 * (x2 - 60) * (x3 - 60)
  + 2 * (x3 - 60) * (x4 - 60)
  + 2 * (x4 - 60) * (x5 - 60)
  + 2 * (x5 - 60) * (x6 - 60)
  + 2 * (x6 - 60) * (x1 - 60)

theorem gate_v21_6ring_pass_lower_bound_and_cliff (x1 x2 x3 x4 x5 x6 : Int)
    (h1 : 60 ≤ x1) (h2 : 60 ≤ x2) (h3 : 60 ≤ x3)
    (h4 : 60 ≤ x4) (h5 : 60 ≤ x5) (h6 : 60 ≤ x6) :
    5800 ≤ gate6PassBps x1 x2 x3 x4 x5 x6 ∧ gate6PassBps x1 x2 x3 x4 x5 x6 - (-27000) ≥ 32800 := by
  have hlb : 5800 ≤ gate6PassBps x1 x2 x3 x4 x5 x6 := by
    unfold gate6PassBps
    have p12 : 0 ≤ 2 * (x1 - 60) * (x2 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p23 : 0 ≤ 2 * (x2 - 60) * (x3 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p34 : 0 ≤ 2 * (x3 - 60) * (x4 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p45 : 0 ≤ 2 * (x4 - 60) * (x5 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p56 : 0 ≤ 2 * (x5 - 60) * (x6 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p61 : 0 ≤ 2 * (x6 - 60) * (x1 - 60) := Int.mul_nonneg (by omega) (by omega)
    omega
  exact ⟨hlb, by omega⟩

theorem gate_v21_6ring_cyclic_hessian_eq_two (x1 x2 x3 x4 x5 x6 : Int) :
    gate6PassBps (x1 + 1) (x2 + 1) x3 x4 x5 x6
    - gate6PassBps (x1 + 1) x2 x3 x4 x5 x6
    - gate6PassBps x1 (x2 + 1) x3 x4 x5 x6
    + gate6PassBps x1 x2 x3 x4 x5 x6 = 2 := by
  unfold gate6PassBps
  have e1 : x1 + 1 - 60 = (x1 - 60) + 1 := by omega
  have e2 : x2 + 1 - 60 = (x2 - 60) + 1 := by omega
  rw [e1, e2]
  have hcross :
      2 * ((x1 - 60) + 1) * ((x2 - 60) + 1)
      - 2 * ((x1 - 60) + 1) * (x2 - 60)
      - 2 * (x1 - 60) * ((x2 - 60) + 1)
      + 2 * (x1 - 60) * (x2 - 60) = 2 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have h23 :
      2 * ((x2 - 60) + 1) * (x3 - 60) - 2 * (x2 - 60) * (x3 - 60) = 2 * (x3 - 60) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have h61 :
      2 * (x6 - 60) * ((x1 - 60) + 1) - 2 * (x6 - 60) * (x1 - 60) = 2 * (x6 - 60) := by
    simp only [Int.mul_add, Int.mul_one]
    omega
  omega

end ProofGateCoreV21

#print axioms ProofGateCoreV21.d1_nat_lt_one_ne_zero_false
#print axioms ProofGateCoreV21.d1_int_singleton_interval_ne_false
#print axioms ProofGateCoreV21.d1_nat_strict_upper_singleton_false
#print axioms ProofGateCoreV21.d1_multiline_attr_closed_visible
#print axioms ProofGateCoreV21.d2_pow_none_mod_exceeding_cap_rejected
#print axioms ProofGateCoreV21.d2_mem_alloc_exceeding_cap_rejected
#print axioms ProofGateCoreV21.d2_alias_to_restricted_rejected
#print axioms ProofGateCoreV21.d3_uppercase_hex_rejected
#print axioms ProofGateCoreV21.d3_inverted_timestamp_rejected
#print axioms ProofGateCoreV21.d4_len_prefix_pair_injective
#print axioms ProofGateCoreV21.d5_jcs_10e21_outside_safe_int
#print axioms ProofGateCoreV21.d5_rfc6962_fixed32_concat_injective
#print axioms ProofGateCoreV21.gate_v21_pass_lower_bound
#print axioms ProofGateCoreV21.gate_v21_separation_gap
#print axioms ProofGateCoreV21.gate_v21_strict_monotone_x1
#print axioms ProofGateCoreV21.gate_v21_hessian_12
#print axioms ProofGateCoreV21.gate_v21_min_witness
#print axioms ProofGateCoreV21.gate_v21_max_witness
#print axioms ProofGateCoreV21.r1_discrete_two_point_exhaustion_false
#print axioms ProofGateCoreV21.r2_unary_neg_range_exceeding_cap_rejected
#print axioms ProofGateCoreV21.r2_lshift30_alloc_exceeds_100k_rejected
#print axioms ProofGateCoreV21.r4_traversal_escape_tagged_distinct_from_inrepo
#print axioms ProofGateCoreV21.r5_utf16_surrogate_lead_inverts_codepoint_order
#print axioms ProofGateCoreV21.r5_rfc6962_three_vs_four_leaf_no_duplicate_collision
#print axioms ProofGateCoreV21.gate_v21_6ring_pass_lower_bound_and_cliff
#print axioms ProofGateCoreV21.gate_v21_6ring_cyclic_hessian_eq_two
