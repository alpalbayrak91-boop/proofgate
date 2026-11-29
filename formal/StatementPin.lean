-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
-- ProofGate CI v2 Canonical StatementPin.lean Template (IS-AGUGILO-BDFA5E)
-- Enforces kernel-level definitional proposition equality (@TargetThm : ExpectedProp)
-- without triggering Lean 4.36.0 `linter.defProp` under `-DwarningAsError=true`.

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateStatementPinTemplate

-- 1. Target theorems (in multi-module CI runs, imported via `import TargetModule`)
theorem target_add_comm_pin (a b : Nat) : a + b = b + a :=
  Nat.add_comm a b

theorem target_left_distrib_pin (k a b : Nat) : k * (a + b) = k * a + k * b :=
  Nat.left_distrib k a b

theorem target_restorable_partition_pin (restorable total : Nat) (h : restorable ≤ total) :
    restorable + (total - restorable) = total := by
  omega

theorem target_dirty_cascade_pin (depClean selfClean : Bool) (hdep : depClean = false) :
    (depClean && selfClean) = false := by
  rw [hdep]
  rfl

-- 2. Kernel Definitional Statement-Pin Witnesses (`theorem _pin_<id> : <ExpectedProp> := @<TargetFqn>`)
-- Any mutation to target theorem signature, binder implicitness `{a}` vs `(a)`,
-- hypothesis polarity, or return proposition fails kernel typechecking here.
theorem _pin_0_target_add_comm_pin : ∀ (a b : Nat), a + b = b + a :=
  @target_add_comm_pin

theorem _pin_1_target_left_distrib_pin : ∀ (k a b : Nat), k * (a + b) = k * a + k * b :=
  @target_left_distrib_pin

theorem _pin_2_target_restorable_partition_pin :
    ∀ (restorable total : Nat), restorable ≤ total → restorable + (total - restorable) = total :=
  @target_restorable_partition_pin

theorem _pin_3_target_dirty_cascade_pin :
    ∀ (depClean selfClean : Bool), depClean = false → (depClean && selfClean) = false :=
  @target_dirty_cascade_pin

-- 3. Mandatory Transitive Kernel Axiom Receipts (`#print axioms`)
#print axioms target_add_comm_pin
#print axioms target_left_distrib_pin
#print axioms target_restorable_partition_pin
#print axioms target_dirty_cascade_pin
#print axioms _pin_0_target_add_comm_pin
#print axioms _pin_1_target_left_distrib_pin
#print axioms _pin_2_target_restorable_partition_pin
#print axioms _pin_3_target_dirty_cascade_pin

end ProofGateStatementPinTemplate
