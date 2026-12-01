-- SPDX-License-Identifier: MIT
/-!
# ProofGate RepoReuse v2.2.0 (e2ada67) -> v2.3.0 (16f9e72) -> v2.3.2 (D8a..D14d) Differential Soundness

Pure-Init Lean 4.36.0 formalization proving:
1. D8a..D13 separation between v2.2.0 (`e2ada67`) escapes and v2.3.0 (`16f9e72`) closures.
2. D14a (`modcall:` wildcard module-origin spoofing in `16f9e72`) closure via strict module-origin matching.
3. D14b (constant unary/binary arithmetic dead-branch spoofing in `16f9e72`) closure via constant folding.
4. D14c (`total_cands = 0 -> 1.0` float crash in `16f9e72` line 1241) closure via exact integer `10000` bps.
5. D14d (function-local `from ... import ... as` alias blindness in `16f9e72`) closure via merged alias lookup.
6. D13 UTF-16 SMP surrogate-pair offset monotonicity (`charOffset >= codepointOffset`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateRepoReuseD8D14Differential

/-- Statement model for D8a post-terminator dead-call erasure. -/
inductive Stmt where
  | bodyOp : Nat → Stmt
  | callInc : Nat → Stmt
  | retStmt : Stmt
  deriving DecidableEq, Repr

def isTerm : Stmt → Bool
  | Stmt.retStmt => true
  | _ => false

def pruneAfterTerm : List Stmt → List Stmt
  | [] => []
  | s :: rest => if isTerm s then [s] else s :: pruneAfterTerm rest

def callsOf : List Stmt → List Nat
  | [] => []
  | Stmt.callInc id :: rest => id :: callsOf rest
  | _ :: rest => callsOf rest

/-- Theorem 1 (D8a): v2.2 unpruned scan leaks post-return `incId`; v2.3 pruned scan erases it. -/
theorem thm01_d8a_post_return_separation (pre : List Stmt) (incId : Nat)
    (hno : ∀ s, s ∈ pre → isTerm s = false)
    (hnot : incId ∉ callsOf pre) :
    incId ∈ callsOf (pre ++ [Stmt.retStmt, Stmt.callInc incId]) ∧
    incId ∉ callsOf (pruneAfterTerm (pre ++ [Stmt.retStmt, Stmt.callInc incId])) := by
  induction pre with
  | nil =>
      simp [pruneAfterTerm, isTerm, callsOf]
  | cons hd tl ih =>
      have hhd : isTerm hd = false := hno hd (by simp)
      have htl : ∀ s, s ∈ tl → isTerm s = false := fun s hs => hno s (by simp [hs])
      cases hd with
      | bodyOp v =>
          have hnot_tl : incId ∉ callsOf tl := by simpa [callsOf] using hnot
          have ⟨h1, h2⟩ := ih htl hnot_tl
          simp [pruneAfterTerm, isTerm, callsOf, h1, h2]
      | callInc cid =>
          have hne : incId ≠ cid := by
            intro h; apply hnot; simp [callsOf, h]
          have hnot_tl : incId ∉ callsOf tl := by
            intro hm; apply hnot; simp [callsOf, hm]
          have ⟨h1, h2⟩ := ih htl hnot_tl
          constructor
          · simp [callsOf, h1]
          · simp [pruneAfterTerm, isTerm, callsOf, hne, h2]
      | retStmt =>
          simp [isTerm] at hhd

/-- Theorem 2 (D8b): Unequal integer constants fold `a == b` to `false`, stripping dead-branch calls. -/
def evalConstEq (a b : Int) : Bool := decide (a = b)

def pruneIfBranch (cond : Bool) (thenCalls elseCalls : List Nat) : List Nat :=
  if cond then thenCalls else elseCalls

theorem thm02_d8b_const_neq_strips_then_branch (a b : Int) (hne : a ≠ b)
    (thenCalls elseCalls : List Nat) :
    evalConstEq a b = false ∧
    pruneIfBranch (evalConstEq a b) thenCalls elseCalls = elseCalls := by
  have hf : evalConstEq a b = false := by
    unfold evalConstEq
    exact decide_eq_false hne
  simp [hf, pruneIfBranch]

/-- Theorem 3 (D9): Local receiver `d.get` spoofs v2.2 bare-attr matcher, but fails v2.3 scoped matcher. -/
def v22BareAttrMatches (attrId incId : Nat) : Bool := decide (attrId = incId)

def v23ScopedMatches (isLocalReceiver : Bool) (attrId incId : Nat) : Bool :=
  if isLocalReceiver then false else decide (attrId = incId)

theorem thm03_d9_local_receiver_separation (incId : Nat) :
    v22BareAttrMatches incId incId = true ∧
    v23ScopedMatches true incId incId = false := by
  simp [v22BareAttrMatches, v23ScopedMatches]

/-- Theorem 4 (D10a/b): Multi-dot unwinding + alias lookup preserves target symbol iff equal to `incId`. -/
def unwindChain : List Nat → Nat → Nat
  | [], leaf => leaf
  | _ :: rest, leaf => unwindChain rest leaf

theorem thm04_d10_multidot_unwind_exact (prefixMods : List Nat) (leaf incId : Nat) :
    unwindChain prefixMods leaf = leaf ∧
    (decide (unwindChain prefixMods leaf = incId) = true ↔ leaf = incId) := by
  have hu : unwindChain prefixMods leaf = leaf := by
    induction prefixMods with
    | nil => rfl
    | cons _ tl ih => exact ih
  refine ⟨hu, ?_⟩
  rw [hu]
  simp

/-- Theorem 5 (D14a NEW): v2.3.0 `modcall:` wildcard falsely matches unrelated `impMod ≠ incMod`; v2.3.2 rejects it. -/
def v23WildcardModcallMatch (impMod incMod attrSym incSym : Nat) : Bool :=
  decide (attrSym = incSym) || (decide (impMod = incMod) && decide (attrSym = incSym))

def v232StrictModuleMatch (impMod incMod attrSym incSym : Nat) : Bool :=
  decide (impMod = incMod) && decide (attrSym = incSym)

theorem thm05_d14a_unrelated_import_modcall_separation
    (impMod incMod incSym : Nat) (hmod : impMod ≠ incMod) :
    v23WildcardModcallMatch impMod incMod incSym incSym = true ∧
    v232StrictModuleMatch impMod incMod incSym incSym = false := by
  unfold v23WildcardModcallMatch v232StrictModuleMatch
  have hne : decide (impMod = incMod) = false := decide_eq_false hmod
  simp [hne]

/-- Theorem 6 (D14a Soundness): v2.3.2 strict module match accepts iff both module and symbol match. -/
theorem thm06_d14a_v232_strict_module_match_iff (impMod incMod attrSym incSym : Nat) :
    v232StrictModuleMatch impMod incMod attrSym incSym = true ↔
      (impMod = incMod ∧ attrSym = incSym) := by
  unfold v232StrictModuleMatch
  simp

/-- Theorem 7 (D14b NEW): Constant self-subtraction `n - n` folds to `0` (`false`) for all `n : Int`. -/
def intTruthiness (x : Int) : Bool := decide (x ≠ 0)

theorem thm07_d14b_const_sub_self_folds_false (n : Int) (thenCalls elseCalls : List Nat) :
    intTruthiness (n - n) = false ∧
    pruneIfBranch (intTruthiness (n - n)) thenCalls elseCalls = elseCalls := by
  have hz : n - n = 0 := Int.sub_self n
  simp [hz, intTruthiness, pruneIfBranch]

/-- Theorem 8 (D14b NEW): Unary negation `-(k+1) == (k+1)` folds to `false` for every `k : Nat`. -/
theorem thm08_d14b_unary_neg_neq_pos (k : Nat) (thenCalls elseCalls : List Nat) :
    evalConstEq (-((k + 1 : Nat) : Int)) ((k + 1 : Nat) : Int) = false ∧
    pruneIfBranch (evalConstEq (-((k + 1 : Nat) : Int)) ((k + 1 : Nat) : Int)) thenCalls elseCalls = elseCalls := by
  have hne : (-((k + 1 : Nat) : Int)) ≠ ((k + 1 : Nat) : Int) := by omega
  exact thm02_d8b_const_neq_strips_then_branch _ _ hne thenCalls elseCalls

/-- Theorem 9 (D14c NEW): Empty PR (`totalCands = 0`) integer `reuseRateBps = 10000` avoids `16f9e72` float `-32000` crash. -/
def reuseRateBpsV232 (clean total : Nat) : Nat :=
  if total = 0 then 10000 else (clean * 10000) / total

def gate6RingPass (u1 u2 u3 u4 u5 u6 : Int) : Int :=
  5800 + 172 * (u1 + u2 + u3 + u4 + u5 + u6) +
  2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

theorem thm09_d14c_empty_pr_exact_int_10000_and_59640 (clean : Nat) :
    reuseRateBpsV232 clean 0 = 10000 ∧
    reuseRateBpsV232 clean 0 / 100 = 100 ∧
    gate6RingPass (100 - 60) (80 - 60) (100 - 60) (100 - 60) (100 - 60) (100 - 60) = 59640 := by
  simp [reuseRateBpsV232, gate6RingPass]

/-- Theorem 10 (D14d NEW): Merging function-local import aliases resolves local `from ... import ... as` calls. -/
def lookupAlias (aliasKey : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k = aliasKey then some v else lookupAlias aliasKey rest

theorem thm10_d14d_local_alias_merge_resolves (k target : Nat) (modAliases localRest : List (Nat × Nat)) :
    lookupAlias k (((k, target) :: localRest) ++ modAliases) = some target := by
  simp [lookupAlias]

/-- Theorem 11 (D13): UTF-16 code-unit length with SMP surrogate pairs (`+2` per SMP) strictly exceeds codepoint count when `smp > 0`. -/
def utf16Units (bmp smp : Nat) : Nat := bmp + 2 * smp
def codepointCount (bmp smp : Nat) : Nat := bmp + smp

theorem thm11_d13_utf16_smp_offset_strictly_larger (bmp smp : Nat) (hsmp : 0 < smp) :
    codepointCount bmp smp < utf16Units bmp smp ∧
    utf16Units bmp smp - codepointCount bmp smp = smp := by
  unfold utf16Units codepointCount
  omega

#print axioms thm01_d8a_post_return_separation
#print axioms thm02_d8b_const_neq_strips_then_branch
#print axioms thm03_d9_local_receiver_separation
#print axioms thm04_d10_multidot_unwind_exact
#print axioms thm05_d14a_unrelated_import_modcall_separation
#print axioms thm06_d14a_v232_strict_module_match_iff
#print axioms thm07_d14b_const_sub_self_folds_false
#print axioms thm08_d14b_unary_neg_neq_pos
#print axioms thm09_d14c_empty_pr_exact_int_10000_and_59640
#print axioms thm10_d14d_local_alias_merge_resolves
#print axioms thm11_d13_utf16_smp_offset_strictly_larger

end ProofGateRepoReuseD8D14Differential
