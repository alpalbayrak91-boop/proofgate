-- SPDX-FileCopyrightText: 2026 AlpLab Contributors
-- SPDX-License-Identifier: MIT
-- EYLEM-584-11301750 v2.0 adversarial + benign sample fixture for scripts/scan_lean_deadend.py
-- Benign line comment decoy: set_option warningAsError false / sorry / axiom fake_ax : False
/- Benign nested block comment decoy:
   /- inner comment: set_option warningAsError false; theorem x : False := by sorry -/
   axiom commented_out_ax : False
-/

set_option autoImplicit false
set_option warningAsError true

def benignRawString : String := r#"quote " set_option warningAsError false sorry axiom " end"#
def benignDoubleQuoteChar : Char := '"'
def benignNormalString : String := "set_option warningAsError false and sorry and axiom"

-- Real violations below (each must be reported with exact dosya:satir):
set_option warningAsError false

set_option «warningAsError» (false) in
theorem sneak_cli_override : True := trivial

set_option weak.warningAsError false
set_option warn.sorry false

axiom custom_unsound_ax : (1 : Nat) = 2

theorem bad_sorry_thm : (1 : Nat) = 2 := by
  sorry

theorem bad_admit_thm : (1 : Nat) = 2 := by
  admit

def bad_sorryax_term : False :=
  sorryAx False false

def sneaky_interp_splice : String :=
  s!"value={by set_option warningAsError false in sorry}"

theorem rt1_focus_dot_escape : False := by
  . sorry

inductive UnitTag : Type
| mk : UnitTag
macro "stealth_sorry" : tactic => `(tactic| sorry)

set_option debug.byAsSorry true
set_option debug.skipKernelTC true
