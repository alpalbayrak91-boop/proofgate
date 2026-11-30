-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: Apache-2.0
-- ProofGate Gate 3.1 Hardened (Guillemet-Interp-SecVar-IntDBM-RecDeBruijn-FixpointDCE-RenyiVendi)
-- Pure-Init Lean 4.36.0 Formal Soundness (set_option autoImplicit false, 24 theorems, 0 sorryAx, 0 chr36)

set_option autoImplicit false

namespace ProofGateCompassG31

/-! ## 1. Guillemet & Stack-Based Interpolated-String Lexer Soundness (G30-D1, G31-D1, G32-D2) -/

structure LexState where
  inString : Bool
  blockDepth : Nat
  deriving DecidableEq, Repr

inductive LexEvent where
  | guillemetAtomic
  | rawQuote
  | openBlock
  deriving DecidableEq, Repr

def stepNaive (s : LexState) (e : LexEvent) : LexState :=
  match e with
  | .guillemetAtomic => s
  | .rawQuote => { s with inString := !s.inString }
  | .openBlock => { s with blockDepth := s.blockDepth + 1 }

def stepGuillemetSafe (s : LexState) (e : LexEvent) : LexState :=
  if s.inString || s.blockDepth > 0 then s
  else match e with
  | .guillemetAtomic => s
  | .rawQuote => { s with inString := true }
  | .openBlock => { s with blockDepth := s.blockDepth + 1 }

def axiomVisible (s : LexState) : Bool :=
  (!s.inString) && (s.blockDepth == 0)

/-- T01: Guillemet atomic scan preserves clean lexer state while naive quote/comment corrupts it. -/
theorem g31_t01_guillemet_quote_preserves_state :
    stepGuillemetSafe ⟨false, 0⟩ .guillemetAtomic = ⟨false, 0⟩ ∧
    stepNaive ⟨false, 0⟩ .rawQuote = ⟨true, 0⟩ ∧
    stepNaive ⟨false, 0⟩ .openBlock = ⟨false, 1⟩ := by
  decide

/-- T02: Guillemet-safe lexer keeps subsequent `axiom` declarations visible. -/
theorem g31_t02_guillemet_non_blinding :
    axiomVisible (stepGuillemetSafe ⟨false, 0⟩ .guillemetAtomic) = true ∧
    axiomVisible (stepNaive ⟨false, 0⟩ .rawQuote) = false ∧
    axiomVisible (stepNaive ⟨false, 0⟩ .openBlock) = false := by
  decide

inductive InterpMode where
  | code : InterpMode
  | interpStr : InterpMode
  | interpCode : Nat → InterpMode
  deriving DecidableEq, Repr

inductive InterpToken where
  | openInterp
  | openBrace
  | closeBrace
  | charQuoteLit
  | charBraceLit
  | closeQuote
  deriving DecidableEq, Repr

def stepInterpHardened (m : InterpMode) (tok : InterpToken) : InterpMode :=
  match m, tok with
  | .code, .openInterp => .interpStr
  | .interpStr, .openBrace => .interpCode 1
  | .interpStr, .closeQuote => .code
  | .interpCode d, .charQuoteLit => .interpCode d
  | .interpCode d, .charBraceLit => .interpCode d
  | .interpCode d, .openBrace => .interpCode (d + 1)
  | .interpCode (d + 1), .closeBrace => if d = 0 then .interpStr else .interpCode d
  | other, _ => other

def stepInterpBraceBeforeCharBuggy (m : InterpMode) (tok : InterpToken) : InterpMode :=
  match m, tok with
  | .code, .openInterp => .interpStr
  | .interpStr, .openBrace => .interpCode 1
  | .interpStr, .closeQuote => .code
  | .interpCode d, .charBraceLit => .interpCode (d + 1)
  | .interpCode (d + 1), .closeBrace => if d = 0 then .interpStr else .interpCode d
  | other, _ => other

def runInterpHardened : InterpMode → List InterpToken → InterpMode
  | m, [] => m
  | m, t :: ts => runInterpHardened (stepInterpHardened m t) ts

def runInterpBuggy : InterpMode → List InterpToken → InterpMode
  | m, [] => m
  | m, t :: ts => runInterpBuggy (stepInterpBraceBeforeCharBuggy m t) ts

/-- T03 (G31-D1): `s!"{'\"'}"` and `s!"{'\\\"'}"` return cleanly to `.code`, keeping trailing axioms visible. -/
theorem g31_t03_interp_char_quote_returns_code :
    runInterpHardened .code [.openInterp, .openBrace, .charQuoteLit, .closeBrace, .closeQuote] = .code :=
  rfl

/-- T04 (G31-D1 + G32-D2): `s!"open {'{'}"` and nested `{{x}}` return to `.code` under char-first masking,
    whereas counting `{` before char masking leaves lexer stuck in `.interpCode 1`. -/
theorem g31_t04_interp_char_brace_and_nested_sound :
    runInterpHardened .code [.openInterp, .openBrace, .charBraceLit, .closeBrace, .closeQuote] = .code ∧
    runInterpHardened .code [.openInterp, .openBrace, .openBrace, .closeBrace, .closeBrace, .closeQuote] = .code ∧
    runInterpBuggy .code [.openInterp, .openBrace, .charBraceLit, .closeBrace, .closeQuote] = .interpCode 1 := by
  decide

/-! ## 2. Shadow-Safe Section Variable & Mutual Scope Stack Soundness (G30-D2, G31-D2) -/

structure SecFrame where
  hasFalseVar : Bool
  included : Bool
  deriving DecidableEq, Repr

def activeFalseInherited (stack : List SecFrame) : Bool :=
  stack.any (fun f => f.hasFalseVar && f.included)

/-- T05: Explicit `include` propagates vacuous section variable across frames. -/
theorem g31_t05_secvar_include_propagates_false (rest : List SecFrame) :
    activeFalseInherited (⟨true, true⟩ :: rest) = true := by
  simp [activeFalseInherited]

def shouldInheritVar (explicitInc usedInDecl isVacuous shadowed : Bool) : Bool :=
  explicitInc || ((usedInDecl || isVacuous) && !shadowed)

/-- T06 (G31-D2): Locally shadowed section variable is blocked unless explicitly included,
    while unshadowed compact `(h:False)` vacuity is inherited even without explicit `include`. -/
theorem g31_t06_secvar_shadow_and_compact_vacuity (u v : Bool) :
    shouldInheritVar false u v true = false ∧
    shouldInheritVar false false true false = true ∧
    shouldInheritVar true false false true = true := by
  cases u <;> cases v <;> decide

inductive ScopeKind where
  | ns : Nat → ScopeKind
  | sec : Nat → ScopeKind
  | mutualBlock : ScopeKind
  deriving DecidableEq, Repr

def popBareEnd : List ScopeKind → List ScopeKind
  | [] => []
  | _ :: tl => tl

/-- T07 (G31-D2/D3): Bare `end` closing `mutual` pops `.mutualBlock` while preserving enclosing `namespace`. -/
theorem g31_t07_mutual_end_preserves_namespace (nsId : Nat) (outer : List ScopeKind) :
    popBareEnd (.mutualBlock :: .ns nsId :: outer) = .ns nsId :: outer :=
  rfl

/-! ## 3. Affine Nat Subtraction & Div/Mod Zero-Divisor Soundness (G30-D3, G31-D3) -/

/-- T08 (G31-D3): Guarded affine shift `(n + k) - c` with `c ≤ k` has zero truncation loss. -/
theorem g31_t08_nat_affine_shift_safe (n k c : Nat) (hc : c ≤ k) :
    ((n + k) - c) + c = n + k := by
  omega

/-- T09 (G31-D3): Constructive witness of silent truncation on bare unparenthesized `n - 5` under `n ≤ 3`. -/
theorem g31_t09_bare_nat_sub_underflow_witness :
    ∃ n : Nat, n ≤ 3 ∧ n - 5 = 0 ∧ (n - 5) + 5 ≠ n :=
  ⟨2, by omega, by omega, by omega⟩

/-- T10 (G31-D3): Lean 4 `Nat.mod` by zero (`a % 0 = a`) and `Nat.div` by zero (`a / 0 = 0`) junk-value laws. -/
theorem g31_t10_nat_mod_and_div_zero_junk (a : Nat) :
    a % 0 = a ∧ a / 0 = 0 :=
  ⟨Nat.mod_zero a, Nat.div_zero a⟩

/-- T11 (G31-D3): Saturating hinge `if km ≤ 50 then 6000 else 6000 + 120 * (km - 50)` is underflow-free on `else`. -/
theorem g31_t11_else_branch_negated_guard_safe (km : Nat) (h_not : ¬ (km ≤ 50)) :
    50 < km ∧ (km - 50) + 50 = km := by
  omega

/-! ## 4. Discrete Integer/Nat DBM Tightening & Vacuity Soundness (G30-D4, G31-D4) -/

/-- T12 (G31-D4): Exact discrete integer tightening equivalence `x < y ↔ x + 1 ≤ y`. -/
theorem g31_t12_int_dbm_discrete_tightening_iff (x y : Int) :
    x < y ↔ x + 1 ≤ y := by
  omega

/-- T13 (G31-D4): Discrete integer gap `k < n ∧ n < k + 1` (including `0 < n ∧ n < 1`) is unsatisfiable. -/
theorem g31_t13_int_dbm_discrete_gap_unsat (k n : Int) :
    ¬ (k < n ∧ n < k + 1) := by
  omega

/-- T14 (G31-D4): Full-atom affine bound `k ≤ n ∧ n < k + 1` is satisfiable and forces `n = k` (no substring FP). -/
theorem g31_t14_int_dbm_step_equality_sat (k n : Int) (h : k ≤ n ∧ n < k + 1) :
    n = k := by
  omega

/-- T15 (G31-D4): Negated tautology `¬ True` and `Nat` `< 0` hypotheses are vacuous. -/
theorem g31_t15_not_true_and_nat_neg_vacuous :
    (¬ True → False) ∧ (∀ n : Nat, ¬ (n < 0)) :=
  ⟨fun h => h True.intro, Nat.not_lt_zero⟩

def constEqSat (a b : Int) : Bool := decide (a = b)
def constLtSat (a b : Int) : Bool := decide (a < b)

/-- T16 (G30-D4): Constant contradictions `0 = 1` and `5 < 3` evaluate to `false`. -/
theorem g31_t16_const_contradiction_rejected :
    constEqSat 0 1 = false ∧ constLtSat 5 3 = false ∧ constEqSat 2 2 = true := by
  decide

/-! ## 5. Recursive Nested-Binder De Bruijn Scope Soundness (G30-D5, G31-D5) -/

def dbIndexValid (idx depth : Nat) : Bool :=
  decide (idx < depth)

/-- T17 (G31-D5): Pre-bind `#0` at depth 0 is rejected, inner binder `fun (a : Nat) => #0` at `d + 1` is valid,
    and `#(d + 1)` at `d + 1` is rejected. -/
theorem g31_t17_nested_binder_debruijn_sound (d : Nat) :
    dbIndexValid 0 0 = false ∧
    dbIndexValid 0 (d + 1) = true ∧
    dbIndexValid (d + 1) (d + 1) = false := by
  simp [dbIndexValid]

/-! ## 6. Fixpoint DCE, Exact Renyi qVS_2 & Total-N DUR Soundness (G30-D6, G31-D6) -/

inductive StmtKind where
  | passStmt : StmtKind
  | docStmt : StmtKind
  | ifFalseStmt : StmtKind
  | ifTrueSingle : Nat → StmtKind
  | logicStmt : Nat → StmtKind
  deriving DecidableEq, Repr

def pruneDeadV31 : List StmtKind → List StmtKind
  | [] => []
  | .passStmt :: tl => pruneDeadV31 tl
  | .docStmt :: tl => pruneDeadV31 tl
  | .ifFalseStmt :: tl => pruneDeadV31 tl
  | .ifTrueSingle tag :: tl => .logicStmt tag :: pruneDeadV31 tl
  | .logicStmt tag :: tl => .logicStmt tag :: pruneDeadV31 tl

/-- T18 (G31-D6): Fixpoint dead-code / constant-branch canonicalization is idempotent and collapses clones. -/
theorem g31_t18_fixpoint_dce_idempotent (xs : List StmtKind) :
    pruneDeadV31 (pruneDeadV31 xs) = pruneDeadV31 xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    cases x with
    | passStmt => simpa [pruneDeadV31] using ih
    | docStmt => simpa [pruneDeadV31] using ih
    | ifFalseStmt => simpa [pruneDeadV31] using ih
    | ifTrueSingle tag => simp [pruneDeadV31, ih]
    | logicStmt tag => simp [pruneDeadV31, ih]

/-- Scaled rational cross-multiplication check for exact Renyi `qVS_2([0.8, 0.2]) = 25/17` vs buggy `289/257`. -/
def qvs2Num80_20 : Nat := 100 * 100
def qvs2Den80_20 : Nat := 80 * 80 + 20 * 20

/-- T19 (G31-D6): Exact collision Vendi `qVS_2([0.8, 0.2]) = 25/17` (`10000/6800`) and strictly exceeds
    the G31 double-squared distortion `289/257`. -/
theorem g31_t19_renyi_qvs2_exact_no_double_square :
    qvs2Num80_20 * 17 = qvs2Den80_20 * 25 ∧
    25 * 257 > 289 * 17 := by
  decide

def durBps (vs2Bps pop : Nat) : Nat :=
  if pop == 0 then 0 else vs2Bps / pop

/-- T20 (G30-D6 + G31-D6): Total-population `DUR = VS / N` rejects 10-zero-stub padding (`13` total vs `3` active). -/
theorem g31_t20_total_pop_dur_prevents_zero_padding :
    durBps 30000 13 < 5000 ∧ durBps 30000 3 ≥ 5000 ∧
    (∀ vs2 k n : Nat, vs2 ≤ k → k ≤ n → vs2 ≤ n) := by
  refine ⟨by decide, by decide, ?_⟩
  intro vs2 k n h1 h2
  omega

/-! ## 7. Supermodular 5-Slot Readiness Gate Bounds, Separation & Mixed Hessian -/

def compassG31Gate (sLex sSec sDbm sScope sDur : Int) : Int :=
  if sLex < 0 || sLex > 100 || sSec < 0 || sSec > 100 ||
     sDbm < 0 || sDbm > 100 || sScope < 0 || sScope > 100 ||
     sDur < 0 || sDur > 100 then
    -29000
  else if sLex < 60 || sSec < 60 || sDbm < 60 || sScope < 60 || sDur < 60 then
    -26000
  else
    600 + 10 * (sLex + sSec + sDbm + sScope + sDur)
      + 2 * (sLex * sSec + sScope * sDur) - 6600

/-- T21: Out-of-domain `< 0` or `> 100` inputs are rejected at `-29000` bps. -/
theorem g31_t21_gate_ood_reject (sLex sSec sDbm sScope sDur : Int)
    (h : sLex < 0 ∨ sLex > 100) :
    compassG31Gate sLex sSec sDbm sScope sDur = -29000 := by
  unfold compassG31Gate
  rcases h with h1 | h2
  · have hb : decide (sLex < 0) = true := decide_eq_true h1
    simp [hb]
  · have hb : decide (sLex > 100) = true := decide_eq_true h2
    simp [hb]

/-- T22: Sub-threshold `[0..59]` inputs are rejected at `-26000` bps. -/
theorem g31_t22_gate_floor_reject (sLex sSec sDbm sScope sDur : Int)
    (h1 : 0 ≤ sLex ∧ sLex ≤ 100) (h2 : 0 ≤ sSec ∧ sSec ≤ 100)
    (h3 : 0 ≤ sDbm ∧ sDbm ≤ 100) (h4 : 0 ≤ sScope ∧ sScope ≤ 100)
    (h5 : 0 ≤ sDur ∧ sDur ≤ 100) (hf : sLex < 60) :
    compassG31Gate sLex sSec sDbm sScope sDur = -26000 := by
  unfold compassG31Gate
  have h1a : ¬(sLex < 0) := by omega
  have h1b : ¬(sLex > 100) := by omega
  have h2a : ¬(sSec < 0) := by omega
  have h2b : ¬(sSec > 100) := by omega
  have h3a : ¬(sDbm < 0) := by omega
  have h3b : ¬(sDbm > 100) := by omega
  have h4a : ¬(sScope < 0) := by omega
  have h4b : ¬(sScope > 100) := by omega
  have h5a : ¬(sDur < 0) := by omega
  have h5b : ¬(sDur > 100) := by omega
  simp [h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, hf]

/-- T23: Passing inputs `[60..100]^5` lie in `[11400, 39000]` bps with separation gap `≥ 37400` bps. -/
theorem g31_t23_gate_pass_bounds_and_gap (sLex sSec sDbm sScope sDur : Int)
    (h1 : 60 ≤ sLex ∧ sLex ≤ 100) (h2 : 60 ≤ sSec ∧ sSec ≤ 100)
    (h3 : 60 ≤ sDbm ∧ sDbm ≤ 100) (h4 : 60 ≤ sScope ∧ sScope ≤ 100)
    (h5 : 60 ≤ sDur ∧ sDur ≤ 100) :
    11400 ≤ compassG31Gate sLex sSec sDbm sScope sDur ∧
    compassG31Gate sLex sSec sDbm sScope sDur ≤ 39000 ∧
    compassG31Gate sLex sSec sDbm sScope sDur - (-26000) ≥ 37400 := by
  unfold compassG31Gate
  have hcond1 : ¬(sLex < 0) ∧ ¬(sLex > 100) ∧ ¬(sSec < 0) ∧ ¬(sSec > 100) ∧
                ¬(sDbm < 0) ∧ ¬(sDbm > 100) ∧ ¬(sScope < 0) ∧ ¬(sScope > 100) ∧
                ¬(sDur < 0) ∧ ¬(sDur > 100) := by omega
  have hcond2 : ¬(sLex < 60) ∧ ¬(sSec < 60) ∧ ¬(sDbm < 60) ∧ ¬(sScope < 60) ∧ ¬(sDur < 60) := by omega
  simp [hcond1, hcond2]
  have hp1 : 3600 ≤ sLex * sSec := by
    have hlo1 : 60 * 60 ≤ sLex * 60 := Int.mul_le_mul_of_nonneg_right h1.1 (by omega)
    have hlo2 : sLex * 60 ≤ sLex * sSec := Int.mul_le_mul_of_nonneg_left h2.1 (by omega)
    omega
  have hp2 : sLex * sSec ≤ 10000 := by
    have hhi1 : sLex * sSec ≤ 100 * sSec := Int.mul_le_mul_of_nonneg_right h1.2 (by omega)
    have hhi2 : 100 * sSec ≤ 100 * 100 := Int.mul_le_mul_of_nonneg_left h2.2 (by omega)
    omega
  have hp3 : 3600 ≤ sScope * sDur := by
    have hlo1 : 60 * 60 ≤ sScope * 60 := Int.mul_le_mul_of_nonneg_right h4.1 (by omega)
    have hlo2 : sScope * 60 ≤ sScope * sDur := Int.mul_le_mul_of_nonneg_left h5.1 (by omega)
    omega
  have hp4 : sScope * sDur ≤ 10000 := by
    have hhi1 : sScope * sDur ≤ 100 * sDur := Int.mul_le_mul_of_nonneg_right h4.2 (by omega)
    have hhi2 : 100 * sDur ≤ 100 * 100 := Int.mul_le_mul_of_nonneg_left h5.2 (by omega)
    omega
  omega

/-- T24: Strict monotonicity on `[60..99]` and exact discrete mixed Hessian `= 2` on coupled pairs. -/
theorem g31_t24_gate_monotone_and_exact_mixed_hessian (sLex sSec sDbm sScope sDur : Int)
    (h1 : 60 ≤ sLex ∧ sLex ≤ 99) (h2 : 60 ≤ sSec ∧ sSec ≤ 99)
    (h3 : 60 ≤ sDbm ∧ sDbm ≤ 100) (h4 : 60 ≤ sScope ∧ sScope ≤ 99)
    (h5 : 60 ≤ sDur ∧ sDur ≤ 99) :
    (compassG31Gate (sLex + 1) sSec sDbm sScope sDur >
      compassG31Gate sLex sSec sDbm sScope sDur) ∧
    (compassG31Gate (sLex + 1) (sSec + 1) sDbm sScope sDur
      - compassG31Gate (sLex + 1) sSec sDbm sScope sDur
      - compassG31Gate sLex (sSec + 1) sDbm sScope sDur
      + compassG31Gate sLex sSec sDbm sScope sDur = 2) ∧
    (compassG31Gate sLex sSec sDbm (sScope + 1) (sDur + 1)
      - compassG31Gate sLex sSec sDbm (sScope + 1) sDur
      - compassG31Gate sLex sSec sDbm sScope (sDur + 1)
      + compassG31Gate sLex sSec sDbm sScope sDur = 2) := by
  unfold compassG31Gate
  have hcond :
      ¬(sLex < 0) ∧ ¬(sLex > 100) ∧ ¬(sLex < 60) ∧
      ¬(sLex + 1 < 0) ∧ ¬(sLex + 1 > 100) ∧ ¬(sLex + 1 < 60) ∧
      ¬(sSec < 0) ∧ ¬(sSec > 100) ∧ ¬(sSec < 60) ∧
      ¬(sSec + 1 < 0) ∧ ¬(sSec + 1 > 100) ∧ ¬(sSec + 1 < 60) ∧
      ¬(sDbm < 0) ∧ ¬(sDbm > 100) ∧ ¬(sDbm < 60) ∧
      ¬(sScope < 0) ∧ ¬(sScope > 100) ∧ ¬(sScope < 60) ∧
      ¬(sScope + 1 < 0) ∧ ¬(sScope + 1 > 100) ∧ ¬(sScope + 1 < 60) ∧
      ¬(sDur < 0) ∧ ¬(sDur > 100) ∧ ¬(sDur < 60) ∧
      ¬(sDur + 1 < 0) ∧ ¬(sDur + 1 > 100) ∧ ¬(sDur + 1 < 60) := by omega
  simp [hcond]
  have hm1 : (sLex + 1) * (sSec + 1) = sLex * sSec + sLex + sSec + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have hm2 : (sLex + 1) * sSec = sLex * sSec + sSec := by
    rw [Int.add_mul, Int.one_mul]
  have hm3 : sLex * (sSec + 1) = sLex * sSec + sLex := by
    rw [Int.mul_add, Int.mul_one]
  have hm4 : (sScope + 1) * (sDur + 1) = sScope * sDur + sScope + sDur + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have hm5 : (sScope + 1) * sDur = sScope * sDur + sDur := by
    rw [Int.add_mul, Int.one_mul]
  have hm6 : sScope * (sDur + 1) = sScope * sDur + sScope := by
    rw [Int.mul_add, Int.mul_one]
  refine ⟨by omega, by omega, by omega⟩

end ProofGateCompassG31
