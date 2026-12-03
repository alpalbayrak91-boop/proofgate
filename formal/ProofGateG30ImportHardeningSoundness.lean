-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: Apache-2.0
-- ProofGate Gate 3.0 Import & Hardening v2.4 Soundness (OC-EMI-V591-D0 + G30-D0-HARD-01..06)
-- Pure-Init Lean 4.36.0; 16/16 theorems; 0 sorryAx; 0 chr(36).
set_option autoImplicit false

namespace ProofGateG30ImportHardening

def taintClean : Int := 0
def taintConditional : Int := 1
def taintJunkValue : Int := 2
def taintVacuous : Int := 3
def taintKernelEscape : Int := 4

def g30TaintClean : Int := taintClean
def g30TaintConditional : Int := taintConditional
def g30TaintJunkValue : Int := taintJunkValue
def g30TaintVacuous : Int := taintVacuous
def g30TaintKernelEscape : Int := taintKernelEscape

def latticeJoin (a b : Int) : Int :=
  if a < 0 ∨ a > 4 ∨ b < 0 ∨ b > 4 then
    taintKernelEscape
  else if a >= b then
    a
  else
    b

def g30LatticeJoin (a b : Int) : Int := latticeJoin a b

inductive G30JunkRule where
  | divZero
  | divZeroCompound
  | log
  | logCompound
  | tsum
  | tsumLambda
  | polyZero
  | polyZeroDot
  | natSub
  | natSubZero
  deriving DecidableEq

inductive G30ViolationCode where
  | rejectDivZero
  | rejectLog
  | rejectTsum
  | rejectPolyZero
  | rejectNatSub
  deriving DecidableEq

def ruleToCode : G30JunkRule -> G30ViolationCode
  | .divZero => .rejectDivZero
  | .divZeroCompound => .rejectDivZero
  | .log => .rejectLog
  | .logCompound => .rejectLog
  | .tsum => .rejectTsum
  | .tsumLambda => .rejectTsum
  | .polyZero => .rejectPolyZero
  | .polyZeroDot => .rejectPolyZero
  | .natSub => .rejectNatSub
  | .natSubZero => .rejectNatSub

theorem g30_alias_taint_clean_eq (k : Int) : g30TaintClean + k = taintClean + k := by
  rfl

theorem g30_alias_taint_escape_eq (k : Int) : g30TaintKernelEscape + k = taintKernelEscape + k := by
  rfl

theorem g30_lattice_join_alias_eq (a b : Int) : g30LatticeJoin a b = latticeJoin a b := by
  rfl

theorem lattice_join_comm (a b : Int) : latticeJoin a b = latticeJoin b a := by
  unfold latticeJoin taintKernelEscape
  split <;> split <;> first | omega | (split <;> omega) | (split <;> split <;> omega)

theorem lattice_join_idemp (a : Int) (h0 : 0 <= a) (h4 : a <= 4) : latticeJoin a a = a := by
  unfold latticeJoin taintKernelEscape
  split
  · omega
  · split <;> omega

theorem lattice_join_assoc (a b c : Int) :
    latticeJoin (latticeJoin a b) c = latticeJoin a (latticeJoin b c) := by
  unfold latticeJoin taintKernelEscape
  repeat (first | split | omega)

theorem lattice_join_ood_neg_fail_closed (a b : Int) (ha : a < 0) :
    latticeJoin a b = taintKernelEscape := by
  unfold latticeJoin taintKernelEscape
  split <;> omega

theorem lattice_join_ood_high_fail_closed (a b : Int) (ha : a > 4) :
    latticeJoin a b = taintKernelEscape := by
  unfold latticeJoin taintKernelEscape
  split <;> omega

theorem lattice_join_top_absorbing (a : Int) :
    latticeJoin taintKernelEscape a = taintKernelEscape := by
  unfold latticeJoin taintKernelEscape
  repeat (first | split | omega)

theorem lattice_join_monotone_left (a b c : Int)
    (ha0 : 0 <= a) (hab : a <= b) (hb4 : b <= 4) (hc0 : 0 <= c) (hc4 : c <= 4) :
    latticeJoin a c <= latticeJoin b c := by
  unfold latticeJoin taintKernelEscape
  repeat (first | split | omega)

theorem discrete_strict_tightening_sound (a b : Int) (h : a < b) : a + 1 <= b := by
  omega

theorem mixed_discrete_continuous_tightening_counterexample (scale : Int) (hs : 1 <= scale) :
    ∃ a num den : Int, den > 0 ∧ a * den < num ∧ num < (a + 1) * den := by
  refine ⟨0, scale, 2 * scale, ?_, ?_, ?_⟩ <;> omega

theorem g30_rule_code_no_divzero_false_pos (r : G30JunkRule)
    (h1 : r ≠ G30JunkRule.divZero) (h2 : r ≠ G30JunkRule.divZeroCompound) :
    ruleToCode r ≠ G30ViolationCode.rejectDivZero := by
  cases r <;> simp [ruleToCode] at h1 h2 ⊢

theorem g30_rule_code_divzero_exact (r : G30JunkRule) :
    ruleToCode r = G30ViolationCode.rejectDivZero ↔
      (r = G30JunkRule.divZero ∨ r = G30JunkRule.divZeroCompound) := by
  cases r <;> simp [ruleToCode]

theorem compguard_taint_monotone_propagation (loc dep : Int)
    (h1 : 0 <= loc) (h2 : loc <= 4) (h3 : 0 <= dep) (h4 : dep <= 4) :
    loc <= latticeJoin loc dep ∧ dep <= latticeJoin loc dep := by
  unfold latticeJoin taintKernelEscape
  repeat (first | split | omega)

theorem compguard_quarantine_blocks_contaminated_chain (loc dep : Int)
    (h1 : 0 <= loc) (h2 : loc <= 4) (h3 : taintJunkValue <= dep) (h4 : dep <= 4) :
    taintJunkValue <= latticeJoin loc dep := by
  unfold latticeJoin taintJunkValue taintKernelEscape at *
  repeat (first | split | omega)

#print axioms g30_alias_taint_clean_eq
#print axioms g30_alias_taint_escape_eq
#print axioms g30_lattice_join_alias_eq
#print axioms lattice_join_comm
#print axioms lattice_join_idemp
#print axioms lattice_join_assoc
#print axioms lattice_join_ood_neg_fail_closed
#print axioms lattice_join_ood_high_fail_closed
#print axioms lattice_join_top_absorbing
#print axioms lattice_join_monotone_left
#print axioms discrete_strict_tightening_sound
#print axioms mixed_discrete_continuous_tightening_counterexample
#print axioms g30_rule_code_no_divzero_false_pos
#print axioms g30_rule_code_divzero_exact
#print axioms compguard_taint_monotone_propagation
#print axioms compguard_quarantine_blocks_contaminated_chain

end ProofGateG30ImportHardening
