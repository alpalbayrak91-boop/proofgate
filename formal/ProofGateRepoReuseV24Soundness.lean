/-!
# ProofGate RepoReuse AST v2.4.0 Soundness (D14a..D14d & D15a..D15d Closures)

Pure-Init Lean 4.36.0 machine-checked soundness formalization for ProofGate v2.1.0:
1. D14a: Elimination of wildcard `modcall:` module-alias spoofing via strict module-origin matching.
2. D14b: Bounded constant arithmetic (`n - n`, `-k == k`) folding for dead-branch erasure.
3. D14c: Exact integer `10000` bps empty-PR accounting avoiding `PyLong_CheckExact` `-32000` type rejection.
4. D14d: Function-local lazy `from ... import ... as` alias resolution.
5. D15a: Explicit `from <ext> import <sym>` bare-leaf suppression and sequential rebinding invalidation.
6. D15b: PEP 634 `Match` constant-mismatch arm pruning, irrefutable wildcard truncation, and post-return erasure.
7. D15c: Python 3 comprehension lexical-scope isolation and shadowed binder alpha-canonicalization.
8. D15d: Unconditionally terminating `try` block dead-`orelse` erasure and 6-ring supermodular gate invariants.

Zero unproved axioms, zero warnings, zero ASCII-36 bytes.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateRepoReuseV24

/-- Pure-integer 6-ring supermodular certification gate (in basis points). -/
def reporeuseV24GateBps (typeOk : Bool) (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if !typeOk then
    -32000
  else if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
          r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -30000
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -27000
  else
    let u1 := r1 - 60
    let u2 := r2 - 60
    let u3 := r3 - 60
    let u4 := r4 - 60
    let u5 := r5 - 60
    let u6 := r6 - 60
    5800
      + 172 * (u1 + u2 + u3 + u4 + u5 + u6)
      + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def ValidRings6 (r1 r2 r3 r4 r5 r6 : Int) : Prop :=
  60 ≤ r1 ∧ r1 ≤ 100 ∧
  60 ≤ r2 ∧ r2 ≤ 100 ∧
  60 ≤ r3 ∧ r3 ≤ 100 ∧
  60 ≤ r4 ∧ r4 ≤ 100 ∧
  60 ≤ r5 ∧ r5 ≤ 100 ∧
  60 ≤ r6 ∧ r6 ≤ 100

/-- D14a: v2.3.0 wildcard `modcall:` vs v2.4.0 strict module-origin matching. -/
def v23WildcardModcall (impMod incMod attrSym incSym : Nat) : Bool :=
  decide (attrSym = incSym) || (decide (impMod = incMod) && decide (attrSym = incSym))

def v24StrictModMatch (impMod incMod attrSym incSym : Nat) : Bool :=
  decide (impMod = incMod) && decide (attrSym = incSym)

theorem thm01_d14a_wildcard_modcall_spoofs_vs_v24_strict_blocks
    (impMod incMod sym : Nat) (hmod : impMod ≠ incMod) :
    v23WildcardModcall impMod incMod sym sym = true ∧
    v24StrictModMatch impMod incMod sym sym = false := by
  unfold v23WildcardModcall v24StrictModMatch
  have hne : decide (impMod = incMod) = false := decide_eq_false hmod
  simp [hne]

theorem thm02_d14a_v24_strict_mod_match_iff (impMod incMod attrSym incSym : Nat) :
    v24StrictModMatch impMod incMod attrSym incSym = true ↔
      (impMod = incMod ∧ attrSym = incSym) := by
  constructor
  · intro h
    unfold v24StrictModMatch at h
    rw [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  · rintro ⟨hm, hs⟩
    unfold v24StrictModMatch
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hm, decide_eq_true hs⟩

/-- D14b: Constant arithmetic truthiness folding (`n - n = 0`, `-(k+1) != (k+1)`). -/
def intTruthy (x : Int) : Bool := decide (x ≠ 0)
def evalEq (a b : Int) : Bool := decide (a = b)
def pruneCond (cond : Bool) (thenCalls elseCalls : List Nat) : List Nat :=
  if cond then thenCalls else elseCalls

theorem thm03_d14b_const_sub_self_prunes_dead_branch (n : Int) (deadCalls liveCalls : List Nat) :
    intTruthy (n - n) = false ∧
    pruneCond (intTruthy (n - n)) deadCalls liveCalls = liveCalls := by
  have hz : n - n = 0 := Int.sub_self n
  simp [hz, intTruthy, pruneCond]

theorem thm04_d14b_unary_neg_neq_pos_prunes_dead_branch (k : Nat) (deadCalls liveCalls : List Nat) :
    evalEq (-((k + 1 : Nat) : Int)) ((k + 1 : Nat) : Int) = false ∧
    pruneCond (evalEq (-((k + 1 : Nat) : Int)) ((k + 1 : Nat) : Int)) deadCalls liveCalls = liveCalls := by
  have hne : (-((k + 1 : Nat) : Int)) ≠ ((k + 1 : Nat) : Int) := by omega
  have hf : evalEq (-((k + 1 : Nat) : Int)) ((k + 1 : Nat) : Int) = false := by
    unfold evalEq
    exact decide_eq_false hne
  refine ⟨hf, ?_⟩
  unfold pruneCond
  rw [hf]
  rfl

/-- D14c: Exact integer `10000` bps empty-PR accounting avoids `-32000` float type-spoof rejection. -/
def reuseRateBpsV24 (clean total : Nat) : Int :=
  if total = 0 then 10000 else ((clean * 10000) / total : Nat)

theorem thm05_d14c_empty_pr_exact_int_avoids_type_spoof
    (clean : Nat) (r2 : Int) (hr2_lo : 60 ≤ r2) (hr2_hi : r2 ≤ 100) :
    reuseRateBpsV24 clean 0 = 10000 ∧
    reporeuseV24GateBps true (reuseRateBpsV24 clean 0 / 100) 80 100 100 100 100 = 59640 ∧
    reporeuseV24GateBps true (reuseRateBpsV24 clean 0 / 100) r2 100 100 100 100 -
      reporeuseV24GateBps false 0 r2 100 100 100 100 ≥ 85000 := by
  have hrate : reuseRateBpsV24 clean 0 = 10000 := rfl
  have h80 : reporeuseV24GateBps true (10000 / 100) 80 100 100 100 100 = 59640 := by decide
  refine ⟨hrate, ?_, ?_⟩
  · rw [hrate]
    exact h80
  · rw [hrate]
    have hbad : reporeuseV24GateBps false 0 r2 100 100 100 100 = -32000 := rfl
    have hgood : reporeuseV24GateBps true (10000 / 100) r2 100 100 100 100 =
        5800 + 172 * (40 + (r2 - 60) + 40 + 40 + 40 + 40) +
        2 * (40 * (r2 - 60) + (r2 - 60) * 40 + 1600 + 1600 + 1600 + 1600) := by
      unfold reporeuseV24GateBps
      have c1 : ¬ (r2 < 0) := by omega
      have c2 : ¬ (r2 > 100) := by omega
      have s1 : ¬ (r2 < 60) := by omega
      simp [c1, c2, s1]
    rw [hbad, hgood]
    omega

/-- D14d: Function-local lazy import alias lookup overrides outer bindings cleanly. -/
def lookupScopedAlias (key : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k = key then some v else lookupScopedAlias key rest

theorem thm06_d14d_lazy_local_alias_override_resolves
    (k : Nat) (localAliases modAliases : List (Nat × Nat)) :
    (∀ target localTail,
      lookupScopedAlias k (((k, target) :: localTail) ++ modAliases) = some target) ∧
    (lookupScopedAlias k localAliases = none →
      lookupScopedAlias k (localAliases ++ modAliases) = lookupScopedAlias k modAliases) := by
  refine ⟨?_, ?_⟩
  · intro target localTail
    simp [lookupScopedAlias]
  · induction localAliases with
    | nil =>
        intro _
        rfl
    | cons hd tl ih =>
        rcases hd with ⟨k0, v0⟩
        simp only [lookupScopedAlias, List.cons_append]
        split
        · intro hnone
          cases hnone
        · intro hnone
          exact ih hnone

/-- D15a (Part 1): Explicit `from <extMod> import <sym>` bare-leaf suppression blocks external spoofing
    that bypassed both v2.3.0 and v2.3.2 (`targets = [item.name]`). -/
def v232BareLeafMatch (extMod incMod origSym incSym : Nat) : Bool :=
  decide (origSym = incSym) || (decide (extMod = incMod) && decide (origSym = incSym))

def v24ExplicitFromMatch (hasExplicitMod : Bool) (extMod incMod origSym incSym : Nat) : Bool :=
  if hasExplicitMod then
    decide (extMod = incMod) && decide (origSym = incSym)
  else
    decide (origSym = incSym)

theorem thm07_d15a_explicit_from_import_blocks_bare_leaf_spoof
    (extMod incMod sym : Nat) (hext : extMod ≠ incMod) :
    v232BareLeafMatch extMod incMod sym sym = true ∧
    v24ExplicitFromMatch true extMod incMod sym sym = false ∧
    v24ExplicitFromMatch true incMod incMod sym sym = true := by
  unfold v232BareLeafMatch v24ExplicitFromMatch
  have hne : decide (extMod = incMod) = false := decide_eq_false hext
  simp [hne]

/-- D15a (Part 2): Sequential statement rebinding (`ci = lambda: 0`) invalidates any prior import alias `k`. -/
def killRebound (reboundKey : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, v) :: rest =>
      if k = reboundKey then killRebound reboundKey rest
      else (k, v) :: killRebound reboundKey rest

theorem thm08_d15a_sequential_rebind_invalidates_alias
    (k : Nat) (aliases : List (Nat × Nat)) :
    lookupScopedAlias k (killRebound k aliases) = none := by
  induction aliases with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨ak, av⟩
      simp only [killRebound]
      by_cases h : ak = k
      · simp [h, ih]
      · simp [h, lookupScopedAlias, ih]

/-- D15b: PEP 634 `Match` constant-mismatch arm pruning, wildcard truncation, and post-return erasure. -/
def evalMatchConstCase (subj pat : Int) (caseCalls restCalls : List Nat) : List Nat :=
  if subj = pat then caseCalls else restCalls

theorem thm09_d15b_match_const_mismatch_drops_dead_case
    (subj pat : Int) (hne : subj ≠ pat) (caseCalls restCalls : List Nat) :
    evalMatchConstCase subj pat caseCalls restCalls = restCalls := by
  unfold evalMatchConstCase
  simp [hne]

inductive MatchArm where
  | guarded : Bool → List Nat → MatchArm
  | irrefutable : List Nat → MatchArm
  deriving DecidableEq, Repr

def pruneMatchCases : List MatchArm → List Nat
  | [] => []
  | MatchArm.guarded false _ :: rest => pruneMatchCases rest
  | MatchArm.guarded true calls :: rest => calls ++ pruneMatchCases rest
  | MatchArm.irrefutable calls :: _ => calls

theorem thm10_d15b_match_wildcard_and_false_guard_pruning
    (deadGuardCalls liveWildcardCalls postWildcardDeadCalls : List Nat)
    (tailArms : List MatchArm) :
    pruneMatchCases
      (MatchArm.guarded false deadGuardCalls ::
       MatchArm.irrefutable liveWildcardCalls ::
       MatchArm.irrefutable postWildcardDeadCalls :: tailArms) = liveWildcardCalls := by
  rfl

inductive MiniStmt where
  | stepOp : Nat → MiniStmt
  | callSym : Nat → MiniStmt
  | retStmt : MiniStmt
  deriving DecidableEq, Repr

def isMiniTerm : MiniStmt → Bool
  | MiniStmt.retStmt => true
  | _ => false

def pruneTermBlock : List MiniStmt → List MiniStmt
  | [] => []
  | s :: rest => if isMiniTerm s then [s] else s :: pruneTermBlock rest

def callsOfStmts : List MiniStmt → List Nat
  | [] => []
  | MiniStmt.callSym c :: rest => c :: callsOfStmts rest
  | _ :: rest => callsOfStmts rest

theorem thm11_d15b_match_case_post_return_erased (pre : List MiniStmt) (incId : Nat)
    (hno : ∀ s, s ∈ pre → isMiniTerm s = false)
    (hnot : incId ∉ callsOfStmts pre) :
    incId ∉ callsOfStmts (pruneTermBlock (pre ++ [MiniStmt.retStmt, MiniStmt.callSym incId])) := by
  induction pre with
  | nil => simp [pruneTermBlock, isMiniTerm, callsOfStmts]
  | cons hd tl ih =>
      have hhd : isMiniTerm hd = false := hno hd (by simp)
      have htl : ∀ s, s ∈ tl → isMiniTerm s = false := fun s hs => hno s (by simp [hs])
      cases hd with
      | stepOp v =>
          have hnot_tl : incId ∉ callsOfStmts tl := by simpa [callsOfStmts] using hnot
          simp [pruneTermBlock, isMiniTerm, callsOfStmts, ih htl hnot_tl]
      | callSym cid =>
          have hne : incId ≠ cid := by intro heq; apply hnot; simp [callsOfStmts, heq]
          have hnot_tl : incId ∉ callsOfStmts tl := by intro hm; apply hnot; simp [callsOfStmts, hm]
          simp [pruneTermBlock, isMiniTerm, callsOfStmts, hne, ih htl hnot_tl]
      | retStmt => simp [isMiniTerm] at hhd

/-- D15c: Python 3 comprehension scope isolation & shadowed binder alpha-canonicalization. -/
def isLiveOuterCall (sym : Nat) (outerLocals : List Nat) : Bool :=
  decide (sym ∉ outerLocals)

theorem thm12_d15c_comp_target_isolated_from_outer_call
    (sym : Nat) (outerLocals : List Nat) (hnot : sym ∉ outerLocals) :
    isLiveOuterCall sym (sym :: outerLocals) = false ∧
    isLiveOuterCall sym outerLocals = true := by
  unfold isLiveOuterCall
  simp [hnot]

inductive CompExpr where
  | compTargetSlot : CompExpr
  | outerVar : Nat → CompExpr
  | litInt : Int → CompExpr
  | binAdd : CompExpr → CompExpr → CompExpr
  deriving DecidableEq, Repr

def instantiateCompExpr (binderId : Nat) : CompExpr → CompExpr
  | CompExpr.compTargetSlot => CompExpr.outerVar binderId
  | CompExpr.outerVar v => CompExpr.outerVar v
  | CompExpr.litInt c => CompExpr.litInt c
  | CompExpr.binAdd a b => CompExpr.binAdd (instantiateCompExpr binderId a) (instantiateCompExpr binderId b)

def alphaNormCompExpr (binderId : Nat) : CompExpr → CompExpr
  | CompExpr.compTargetSlot => CompExpr.compTargetSlot
  | CompExpr.outerVar v => if v == binderId then CompExpr.compTargetSlot else CompExpr.outerVar v
  | CompExpr.litInt c => CompExpr.litInt c
  | CompExpr.binAdd a b => CompExpr.binAdd (alphaNormCompExpr binderId a) (alphaNormCompExpr binderId b)

def FreeOfBinders (b1 b2 : Nat) : CompExpr → Prop
  | CompExpr.compTargetSlot => True
  | CompExpr.outerVar v => v ≠ b1 ∧ v ≠ b2
  | CompExpr.litInt _ => True
  | CompExpr.binAdd a b => FreeOfBinders b1 b2 a ∧ FreeOfBinders b1 b2 b

theorem thm13_d15c_shadowed_comp_alpha_canonical_invariance
    (tmpl : CompExpr) (b1 b2 : Nat) (hfree : FreeOfBinders b1 b2 tmpl) :
    alphaNormCompExpr b1 (instantiateCompExpr b1 tmpl) =
      alphaNormCompExpr b2 (instantiateCompExpr b2 tmpl) := by
  induction tmpl with
  | compTargetSlot => simp [instantiateCompExpr, alphaNormCompExpr]
  | outerVar v =>
      rcases hfree with ⟨hne1, hne2⟩
      have hb1 : (v == b1) = false := beq_false_of_ne hne1
      have hb2 : (v == b2) = false := beq_false_of_ne hne2
      simp [instantiateCompExpr, alphaNormCompExpr, hb1, hb2]
  | litInt c => simp [instantiateCompExpr, alphaNormCompExpr]
  | binAdd a b iha ihb =>
      rcases hfree with ⟨hfa, hfb⟩
      simp [instantiateCompExpr, alphaNormCompExpr, iha hfa, ihb hfb]

/-- D15d: Unconditionally terminating `try` body erases dead `orelse` calls completely. -/
def pruneTryOrelse (tryAlwaysTerminates : Bool) (tryCalls handlerCalls orelseCalls : List Nat) : List Nat :=
  if tryAlwaysTerminates then tryCalls ++ handlerCalls
  else tryCalls ++ handlerCalls ++ orelseCalls

theorem thm14_d15d_try_always_terminating_erases_orelse
    (tryCalls handlerCalls deadOrelseCalls : List Nat) (incId : Nat)
    (ht : incId ∉ tryCalls) (hh : incId ∉ handlerCalls) :
    incId ∉ pruneTryOrelse true tryCalls handlerCalls (incId :: deadOrelseCalls) := by
  simp [pruneTryOrelse, ht, hh]

/-- 6-Ring Gate v2.4.0 envelope `[5800, 66280]` and `32800` bps separation cliff. -/
theorem thm15_v24_gate_pass_bounds_and_cliff_32800
    (r1 r2 r3 r4 r5 r6 : Int) (hv : ValidRings6 r1 r2 r3 r4 r5 r6)
    (f1 : Int) (hf0 : 0 ≤ f1) (hf59 : f1 < 60) :
    5800 ≤ reporeuseV24GateBps true r1 r2 r3 r4 r5 r6 ∧
    reporeuseV24GateBps true r1 r2 r3 r4 r5 r6 ≤ 66280 ∧
    reporeuseV24GateBps true r1 r2 r3 r4 r5 r6 -
      reporeuseV24GateBps true f1 100 100 100 100 100 ≥ 32800 := by
  rcases hv with ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b⟩
  have hfail : reporeuseV24GateBps true f1 100 100 100 100 100 = -27000 := by
    unfold reporeuseV24GateBps
    have fn1 : ¬ (f1 < 0) := by omega
    have fn2 : ¬ (f1 > 100) := by omega
    simp [fn1, fn2, hf59]
  have hval : reporeuseV24GateBps true r1 r2 r3 r4 r5 r6 =
      5800
      + 172 * ((r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60) + (r6 - 60))
      + 2 * ((r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60) + (r3 - 60) * (r4 - 60) +
             (r4 - 60) * (r5 - 60) + (r5 - 60) * (r6 - 60) + (r6 - 60) * (r1 - 60)) := by
    unfold reporeuseV24GateBps
    have c1 : ¬ (r1 < 0) := by omega
    have c2 : ¬ (r1 > 100) := by omega
    have c3 : ¬ (r2 < 0) := by omega
    have c4 : ¬ (r2 > 100) := by omega
    have c5 : ¬ (r3 < 0) := by omega
    have c6 : ¬ (r3 > 100) := by omega
    have c7 : ¬ (r4 < 0) := by omega
    have c8 : ¬ (r4 > 100) := by omega
    have c9 : ¬ (r5 < 0) := by omega
    have c10 : ¬ (r5 > 100) := by omega
    have c11 : ¬ (r6 < 0) := by omega
    have c12 : ¬ (r6 > 100) := by omega
    have s1 : ¬ (r1 < 60) := by omega
    have s2 : ¬ (r2 < 60) := by omega
    have s3 : ¬ (r3 < 60) := by omega
    have s4 : ¬ (r4 < 60) := by omega
    have s5 : ¬ (r5 < 60) := by omega
    have s6 : ¬ (r6 < 60) := by omega
    simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, s1, s2, s3, s4, s5, s6]
  rw [hval, hfail]
  have p12 : 0 ≤ (r1 - 60) * (r2 - 60) ∧ (r1 - 60) * (r2 - 60) ≤ 1600 :=
    ⟨Int.mul_nonneg (by omega) (by omega), by have := Int.mul_le_mul (by omega : r1 - 60 ≤ 40) (by omega : r2 - 60 ≤ 40) (by omega) (by omega); omega⟩
  have p23 : 0 ≤ (r2 - 60) * (r3 - 60) ∧ (r2 - 60) * (r3 - 60) ≤ 1600 :=
    ⟨Int.mul_nonneg (by omega) (by omega), by have := Int.mul_le_mul (by omega : r2 - 60 ≤ 40) (by omega : r3 - 60 ≤ 40) (by omega) (by omega); omega⟩
  have p34 : 0 ≤ (r3 - 60) * (r4 - 60) ∧ (r3 - 60) * (r4 - 60) ≤ 1600 :=
    ⟨Int.mul_nonneg (by omega) (by omega), by have := Int.mul_le_mul (by omega : r3 - 60 ≤ 40) (by omega : r4 - 60 ≤ 40) (by omega) (by omega); omega⟩
  have p45 : 0 ≤ (r4 - 60) * (r5 - 60) ∧ (r4 - 60) * (r5 - 60) ≤ 1600 :=
    ⟨Int.mul_nonneg (by omega) (by omega), by have := Int.mul_le_mul (by omega : r4 - 60 ≤ 40) (by omega : r5 - 60 ≤ 40) (by omega) (by omega); omega⟩
  have p56 : 0 ≤ (r5 - 60) * (r6 - 60) ∧ (r5 - 60) * (r6 - 60) ≤ 1600 :=
    ⟨Int.mul_nonneg (by omega) (by omega), by have := Int.mul_le_mul (by omega : r5 - 60 ≤ 40) (by omega : r6 - 60 ≤ 40) (by omega) (by omega); omega⟩
  have p61 : 0 ≤ (r6 - 60) * (r1 - 60) ∧ (r6 - 60) * (r1 - 60) ≤ 1600 :=
    ⟨Int.mul_nonneg (by omega) (by omega), by have := Int.mul_le_mul (by omega : r6 - 60 ≤ 40) (by omega : r1 - 60 ≤ 40) (by omega) (by omega); omega⟩
  omega

/-- Live v2.4.0 witness `(100, 100, 100, 100, 96, 100) = 64952` and monotone bonus bound. -/
theorem thm16_v24_live_witness_64952_monotone (bonus : Nat) (hb : bonus ≤ 4) :
    reporeuseV24GateBps true 100 100 100 100 96 100 = 64952 ∧
    reporeuseV24GateBps true 100 100 100 100 (96 + (bonus : Int)) 100 ≥ 64952 := by
  unfold reporeuseV24GateBps
  have hlo : ¬ (96 + (bonus : Int) < 0) := by omega
  have hhi : ¬ (96 + (bonus : Int) > 100) := by omega
  have h60 : ¬ (96 + (bonus : Int) < 60) := by omega
  simp [hlo, hhi, h60]
  omega

#print axioms thm01_d14a_wildcard_modcall_spoofs_vs_v24_strict_blocks
#print axioms thm02_d14a_v24_strict_mod_match_iff
#print axioms thm03_d14b_const_sub_self_prunes_dead_branch
#print axioms thm04_d14b_unary_neg_neq_pos_prunes_dead_branch
#print axioms thm05_d14c_empty_pr_exact_int_avoids_type_spoof
#print axioms thm06_d14d_lazy_local_alias_override_resolves
#print axioms thm07_d15a_explicit_from_import_blocks_bare_leaf_spoof
#print axioms thm08_d15a_sequential_rebind_invalidates_alias
#print axioms thm09_d15b_match_const_mismatch_drops_dead_case
#print axioms thm10_d15b_match_wildcard_and_false_guard_pruning
#print axioms thm11_d15b_match_case_post_return_erased
#print axioms thm12_d15c_comp_target_isolated_from_outer_call
#print axioms thm13_d15c_shadowed_comp_alpha_canonical_invariance
#print axioms thm14_d15d_try_always_terminating_erases_orelse
#print axioms thm15_v24_gate_pass_bounds_and_cliff_32800
#print axioms thm16_v24_live_witness_64952_monotone

end ProofGateRepoReuseV24
