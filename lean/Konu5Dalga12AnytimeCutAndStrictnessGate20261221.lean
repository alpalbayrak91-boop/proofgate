-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
-- Konu5Dalga12AnytimeCutAndStrictnessGate20261221.lean
-- Pure-Init Lean 4 (zero external imports, Lean 4.36.0 --trust=0 compatible)
-- Formalizes (1) FrontierOR 2-vCPU Anytime CUT atomic checkpointing and admissible B&B pruning,
-- and (2) ProofGate SF-039 NL-to-Lean inequality strictness and relational canonicalization soundness.

namespace FrontierORAnytimeCut

/-- Anytime checkpoint state tracking whether a valid disk file exists and its objective value. -/
structure CkptState where
  has_file : Bool
  disk_obj : Nat
  deriving Repr

/-- Explicit Pure-Init minimum of two natural numbers. -/
def minNat (a b : Nat) : Nat :=
  if a <= b then a else b

/-- Guarded atomic replacement step.
    Writes cand_obj only when (now + io_cost + margin <= deadline) AND
    either no valid checkpoint exists yet (st.has_file = false) or cand_obj strictly improves st.disk_obj. -/
def atomicStep (now io_cost margin deadline : Nat) (cand_obj : Nat) (st : CkptState) : CkptState :=
  if now + io_cost + margin <= deadline then
    if st.has_file = false ∨ cand_obj < st.disk_obj then
      { has_file := true, disk_obj := cand_obj }
    else
      st
  else
    st

/-- (1) Once a valid checkpoint exists on disk, atomicStep preserves validity even past deadline. -/
theorem atomicStep_preserves_validity
    (now io_cost margin deadline cand_obj : Nat) (st : CkptState)
    (hvalid : st.has_file = true) :
    (atomicStep now io_cost margin deadline cand_obj st).has_file = true := by
  unfold atomicStep
  split
  · split
    · rfl
    · exact hvalid
  · exact hvalid

/-- (2) When a valid checkpoint exists, atomicStep never increases disk_obj. -/
theorem atomicStep_monotone_nonincreasing
    (now io_cost margin deadline cand_obj : Nat) (st : CkptState)
    (hvalid : st.has_file = true) :
    (atomicStep now io_cost margin deadline cand_obj st).disk_obj <= st.disk_obj := by
  unfold atomicStep
  split
  · split
    · rename_i hcond
      cases hcond with
      | inl hfalse =>
        rw [hvalid] at hfalse
        contradiction
      | inr hlt =>
        exact Nat.le_of_lt hlt
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- (3) When within deadline margin and strictly improving, atomicStep writes cand_obj
    and strictly improves upon the prior disk_obj. -/
theorem atomicStep_strict_gain_when_safe
    (now io_cost margin deadline cand_obj : Nat) (st : CkptState)
    (hsafe : now + io_cost + margin <= deadline)
    (hlt : cand_obj < st.disk_obj) :
    (atomicStep now io_cost margin deadline cand_obj st).disk_obj = cand_obj ∧
    (atomicStep now io_cost margin deadline cand_obj st).disk_obj < st.disk_obj := by
  unfold atomicStep
  split
  · split
    · exact ⟨rfl, hlt⟩
    · rename_i hnot
      exact False.elim (hnot (Or.inr hlt))
  · rename_i hnsafe
    exact False.elim (hnsafe hsafe)

/-- (4) When no valid checkpoint exists yet and the write budget is safe, atomicStep records cand_obj. -/
theorem atomicStep_writes_when_empty_and_safe
    (now io_cost margin deadline cand_obj : Nat) (st : CkptState)
    (hempty : st.has_file = false)
    (hsafe : now + io_cost + margin <= deadline) :
    atomicStep now io_cost margin deadline cand_obj st =
      { has_file := true, disk_obj := cand_obj } := by
  unfold atomicStep
  split
  · split
    · rfl
    · rename_i hnot
      exact False.elim (hnot (Or.inl hempty))
  · rename_i hnsafe
    exact False.elim (hnsafe hsafe)

/-- (5) When deadline < now + io_cost + margin, atomicStep leaves st unchanged,
    preventing mid-write SIGKILL truncation. -/
theorem atomicStep_blocks_corrupt_late_write
    (now io_cost margin deadline cand_obj : Nat) (st : CkptState)
    (hlate : deadline < now + io_cost + margin) :
    atomicStep now io_cost margin deadline cand_obj st = st := by
  unfold atomicStep
  split
  · rename_i hsafe
    omega
  · rfl

/-- (6) Two-worker portfolio atomic minimum dominates each single worker and strictly beats w0 when w1 < w0. -/
theorem portfolio2_dominates_single (w0_obj w1_obj : Nat) :
    minNat w0_obj w1_obj <= w0_obj ∧
    minNat w0_obj w1_obj <= w1_obj ∧
    (w1_obj < w0_obj → minNat w0_obj w1_obj < w0_obj) := by
  unfold minNat
  split <;> omega

/-- (7) Two-worker portfolio minimum is symmetric in worker completion order. -/
theorem portfolio2_comm (w0_obj w1_obj : Nat) :
    minNat w0_obj w1_obj = minNat w1_obj w0_obj := by
  unfold minNat
  split <;> split <;> omega

/-- (8) Admissible lower-bound pruning never prunes a global optimum without holding an equal-or-better incumbent. -/
theorem admissible_lb_never_prunes_optimum
    (partial_cost lb opt_total incumbent : Nat)
    (hadm : lb + partial_cost <= opt_total)
    (hprune : incumbent <= partial_cost + lb) :
    incumbent <= opt_total := by
  omega

end FrontierORAnytimeCut


namespace ProofGateStrictnessFidelity

/-- (9) Every integer square is non-negative (constructive Pure-Init proof by cases on Int). -/
theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  cases x with
  | ofNat n =>
    change Int.ofNat 0 <= Int.ofNat (n * n)
    exact Int.ofNat_le.mpr (Nat.zero_le (n * n))
  | negSucc n =>
    change Int.ofNat 0 <= Int.ofNat ((n + 1) * (n + 1))
    exact Int.ofNat_le.mpr (Nat.zero_le ((n + 1) * (n + 1)))

/-- (10) An integer square equals zero if and only if the integer is zero. -/
theorem sq_eq_zero_iff_int (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases x with
    | ofNat n =>
      change Int.ofNat (n * n) = Int.ofNat 0 at h
      have hn : n * n = 0 := Int.ofNat.inj h
      cases Nat.mul_eq_zero.mp hn with
      | inl h0 => exact congrArg Int.ofNat h0
      | inr h0 => exact congrArg Int.ofNat h0
    | negSucc n =>
      change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat 0 at h
      have hn : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      omega
  · intro h
    subst h
    rfl

/-- (11) Exact sum-of-squares algebraic identity for SF-039 over Int. -/
theorem sf039_algebraic_identity (a c : Int) :
    (a * a + c * c + 4 * (1 + c)) - 2 * a * (2 + c) = (a - c - 2) * (a - c - 2) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc]
  simp only [Int.mul_comm c a, Int.mul_comm a 2, Int.mul_comm c 2]
  omega

/-- (12) Faithful weak inequality for SF-039 holds universally over Int. -/
theorem sf039_faithful_le (a c : Int) :
    2 * a * (2 + c) <= a * a + c * c + 4 * (1 + c) := by
  have hid := sf039_algebraic_identity a c
  have hsq := sq_nonneg_int (a - c - 2)
  omega

/-- (13) Unfaithful strict inequality (<) for SF-039 fails along the infinite line a = t + 2, c = t. -/
theorem sf039_unfaithful_lt_false_along_line (t : Int) :
    ¬ (2 * (t + 2) * (2 + t) < (t + 2) * (t + 2) + t * t + 4 * (1 + t)) := by
  have hzero : (t + 2) - t - 2 = 0 := by omega
  have hid := sf039_algebraic_identity (t + 2) t
  rw [hzero, Int.zero_mul] at hid
  omega

/-- (14) Exact equality locus characterization for SF-039: equality holds iff a = c + 2. -/
theorem sf039_equality_locus_iff (a c : Int) :
    2 * a * (2 + c) = a * a + c * c + 4 * (1 + c) ↔ a = c + 2 := by
  constructor
  · intro heq
    have hid := sf039_algebraic_identity a c
    have hsq0 : (a - c - 2) * (a - c - 2) = 0 := by omega
    have h0 : a - c - 2 = 0 := (sq_eq_zero_iff_int (a - c - 2)).mp hsq0
    omega
  · intro heq
    have hzero : a - c - 2 = 0 := by omega
    have hid := sf039_algebraic_identity a c
    rw [hzero, Int.zero_mul] at hid
    omega

/-- Relational operator tags for NL-to-Lean canonicalization soundness checks. -/
inductive RelOp where
  | le
  | lt
  | ge
  | gt
  deriving Repr, DecidableEq

/-- Integer semantics of relational operators. -/
def evalRel : RelOp → Int → Int → Prop
  | .le, a, b => a <= b
  | .lt, a, b => a < b
  | .ge, a, b => a >= b
  | .gt, a, b => a > b

/-- Flipping a relational operator when commuting its operands. -/
def flipOp : RelOp → RelOp
  | .le => .ge
  | .lt => .gt
  | .ge => .le
  | .gt => .lt

/-- (15) Commuted operand canonicalization (B >= A vs A <= B, B > A vs A < B) is exact equivalence. -/
theorem evalRel_flipOp_iff (op : RelOp) (a b : Int) :
    evalRel (flipOp op) b a ↔ evalRel op a b := by
  cases op <;> simp only [flipOp, evalRel] <;> omega

/-- (16) Strict inequality implies weak inequality (unidirectional). -/
theorem lt_implies_le_unidirectional (a b : Int) : a < b → a <= b := by
  intro h
  omega

/-- (17) Weak inequality does not imply strict inequality at any equality point. -/
theorem le_not_implies_lt_at_equality (a : Int) : a <= a ∧ ¬ (a < a) := by
  omega

/-- (18) Over discrete integers, strict inequality a < b is equivalent to a + 1 <= b. -/
theorem discrete_int_lt_iff_add_one_le (a b : Int) : a < b ↔ a + 1 <= b := by
  omega

end ProofGateStrictnessFidelity
