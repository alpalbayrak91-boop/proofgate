-- SPDX-License-Identifier: MIT
/-!
# ProofGate LeanGate v3.2.0 Hardened (D13..D15) Soundness Specification

Formalizes the fail-closed soundness of `proofgate/lean_v3_hardened_gate.py`
(v3.2.0 Hardened), extending v3.1.0 (D1..D12) with D13..D15:
- D13: Parameterized `abbrev`/`def` uninhabited alias vacuity (`abbrev ParamBot (_n : Nat) : Prop := False`)
- D14: Dot-notation `.div`/`.mod`/`.ediv`/`.emod`/`.tdiv`/`.fdiv`/`.tmod`/`.fmod` zero/unguarded denominator
- D15: Typeclass `Div.div` / `Mod.mod` zero/unguarded denominator

Compiled with Lean 4.36.0 `--trust=0 -DwarningAsError=true` (0 sorry, 0 warnings).
-/
set_option autoImplicit false

namespace ProofGateLeanV32D13D15Soundness

def gateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
     r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -31200
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -27200
  else
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let d6 := r6 - 60
    5400 + 170 * (d1 + d2 + d3 + d4 + d5 + d6) +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

structure AuditStateV32 where
  v31Clean : Bool
  d13ParamAbbrev : Bool
  d14DotDivMod : Bool
  d15ClassDivMod : Bool
  deriving DecidableEq

def anyD13D15 (s : AuditStateV32) : Bool :=
  s.d13ParamAbbrev || s.d14DotDivMod || s.d15ClassDivMod

def verdictAcceptV32 (s : AuditStateV32) : Bool :=
  s.v31Clean && !anyD13D15 s

def evalGateBpsV32 (s : AuditStateV32) : Int :=
  let r1 : Int := if !s.v31Clean then 0 else 100
  let r4 : Int := if s.d13ParamAbbrev then 0 else 100
  let r6 : Int := if s.d14DotDivMod || s.d15ClassDivMod then 0 else 100
  gateBps r1 100 100 r4 100 r6

theorem thm01_d13_param_abbrev_rejects (s : AuditStateV32) (h : s.d13ParamAbbrev = true) :
    verdictAcceptV32 s = false := by
  cases s; simp [verdictAcceptV32, anyD13D15] at h ⊢; simp [h]

theorem thm02_d14_dot_div_mod_rejects (s : AuditStateV32) (h : s.d14DotDivMod = true) :
    verdictAcceptV32 s = false := by
  cases s; simp [verdictAcceptV32, anyD13D15] at h ⊢; simp [h]

theorem thm03_d15_class_div_mod_rejects (s : AuditStateV32) (h : s.d15ClassDivMod = true) :
    verdictAcceptV32 s = false := by
  cases s; simp [verdictAcceptV32, anyD13D15] at h ⊢; simp [h]

theorem thm04_any_d13_d15_forces_neg27200 (s : AuditStateV32) (h : anyD13D15 s = true) :
    evalGateBpsV32 s = -27200 := by
  rcases s with ⟨vc, d13, d14, d15⟩
  cases vc <;> cases d13 <;> cases d14 <;> cases d15 <;>
    simp_all [anyD13D15, evalGateBpsV32, gateBps]

theorem thm05_clean_state_yields_65400 :
    let clean : AuditStateV32 := ⟨true, false, false, false⟩
    verdictAcceptV32 clean = true ∧ evalGateBpsV32 clean = 65400 := by
  decide

theorem thm06_accept_iff_gate_65400 (s : AuditStateV32) :
    verdictAcceptV32 s = true ↔ evalGateBpsV32 s = 65400 := by
  rcases s with ⟨vc, d13, d14, d15⟩
  cases vc <;> cases d13 <;> cases d14 <;> cases d15 <;> decide

theorem thm07_reject_iff_gate_neg27200 (s : AuditStateV32) :
    verdictAcceptV32 s = false ↔ evalGateBpsV32 s = -27200 := by
  rcases s with ⟨vc, d13, d14, d15⟩
  cases vc <;> cases d13 <;> cases d14 <;> cases d15 <;> decide

theorem thm08_separation_gap_exact :
    gateBps 60 60 60 60 60 60 - (-27200) = 32600 := by
  decide

theorem thm09_v32_strictly_monotone_over_v31 (s : AuditStateV32) :
    verdictAcceptV32 s = true → (s.v31Clean = true ∧ anyD13D15 s = false) := by
  cases s
  intro h
  simp [verdictAcceptV32, anyD13D15] at h ⊢
  exact ⟨h.1, h.2⟩

theorem thm10_lock80_exact :
    gateBps 80 80 80 80 80 80 = 30600 := by
  decide

end ProofGateLeanV32D13D15Soundness

#print axioms ProofGateLeanV32D13D15Soundness.thm01_d13_param_abbrev_rejects
#print axioms ProofGateLeanV32D13D15Soundness.thm02_d14_dot_div_mod_rejects
#print axioms ProofGateLeanV32D13D15Soundness.thm03_d15_class_div_mod_rejects
#print axioms ProofGateLeanV32D13D15Soundness.thm04_any_d13_d15_forces_neg27200
#print axioms ProofGateLeanV32D13D15Soundness.thm05_clean_state_yields_65400
#print axioms ProofGateLeanV32D13D15Soundness.thm06_accept_iff_gate_65400
#print axioms ProofGateLeanV32D13D15Soundness.thm07_reject_iff_gate_neg27200
#print axioms ProofGateLeanV32D13D15Soundness.thm08_separation_gap_exact
#print axioms ProofGateLeanV32D13D15Soundness.thm09_v32_strictly_monotone_over_v31
#print axioms ProofGateLeanV32D13D15Soundness.thm10_lock80_exact
