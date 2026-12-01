-- SPDX-License-Identifier: MIT
/-!
  AlpLab Bulut MCP — KONU-3-LEAN4-META-DENETIM
  ProofGate LeanGate v3.0.0 Hardened Soundness (D1-D6 Closure & 6-Ring Supermodular Gate)
  Pure-Init Lean 4.36.0 (0 imports, set_option autoImplicit false, --trust=0 -DwarningAsError=true,
  0 sorryAx, 18 theorems + 18 #print axioms).
  Package: KOTA-K3-mahokardas-202611281805 | Account: mahokardas1@gmail.com | Cost: 0.0000 USD
-/

set_option autoImplicit false

namespace ProofGateLeanV3Hardened

-- ============================================================================
-- 1. Pure-AST 6-Ring Supermodular Certification Gate (bps)
-- ============================================================================

def inRange (r : Int) : Prop := 0 ≤ r ∧ r ≤ 100

def inPass (r : Int) : Prop := 60 ≤ r ∧ r ≤ 100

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

private def passPoly (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  5400 + 170 * ((r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60) + (r6 - 60)) +
    2 * ((r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60) + (r3 - 60) * (r4 - 60) +
         (r4 - 60) * (r5 - 60) + (r5 - 60) * (r6 - 60) + (r6 - 60) * (r1 - 60))

private theorem gateBps_eq_passPoly (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : inPass r1) (h2 : inPass r2) (h3 : inPass r3)
    (h4 : inPass r4) (h5 : inPass r5) (h6 : inPass r6) :
    gateBps r1 r2 r3 r4 r5 r6 = passPoly r1 r2 r3 r4 r5 r6 := by
  unfold gateBps passPoly inPass at *
  have c1 : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
             r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100) = false := by
    grind
  have c2 : (r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60) = false := by
    grind
  rw [c1, c2]
  rfl

theorem gateBps_ood_fail_closed (r1 r2 r3 r4 r5 r6 : Int)
    (hood : r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
            r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) :
    gateBps r1 r2 r3 r4 r5 r6 = -31200 := by
  unfold gateBps
  have c1 : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
             r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100) = true := by
    grind
  rw [c1]
  rfl

theorem gateBps_sub60_fail_closed (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : inRange r1) (h2 : inRange r2) (h3 : inRange r3)
    (h4 : inRange r4) (h5 : inRange r5) (h6 : inRange r6)
    (hsub : r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) :
    gateBps r1 r2 r3 r4 r5 r6 = -27200 := by
  unfold gateBps inRange at *
  have c1 : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
             r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100) = false := by
    grind
  have c2 : (r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60) = true := by
    grind
  rw [c1, c2]
  rfl

theorem gateBps_pass_floor (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : inPass r1) (h2 : inPass r2) (h3 : inPass r3)
    (h4 : inPass r4) (h5 : inPass r5) (h6 : inPass r6) :
    5400 ≤ gateBps r1 r2 r3 r4 r5 r6 := by
  rw [gateBps_eq_passPoly r1 r2 r3 r4 r5 r6 h1 h2 h3 h4 h5 h6]
  unfold passPoly inPass at *
  have p12 : 0 ≤ (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p23 : 0 ≤ (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p34 : 0 ≤ (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p45 : 0 ≤ (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p56 : 0 ≤ (r5 - 60) * (r6 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p61 : 0 ≤ (r6 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem gateBps_pass_ceiling (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : inPass r1) (h2 : inPass r2) (h3 : inPass r3)
    (h4 : inPass r4) (h5 : inPass r5) (h6 : inPass r6) :
    gateBps r1 r2 r3 r4 r5 r6 ≤ 65400 := by
  rw [gateBps_eq_passPoly r1 r2 r3 r4 r5 r6 h1 h2 h3 h4 h5 h6]
  unfold passPoly inPass at *
  have p12 : (r1 - 60) * (r2 - 60) ≤ 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p23 : (r2 - 60) * (r3 - 60) ≤ 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p34 : (r3 - 60) * (r4 - 60) ≤ 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p45 : (r4 - 60) * (r5 - 60) ≤ 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p56 : (r5 - 60) * (r6 - 60) ≤ 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p61 : (r6 - 60) * (r1 - 60) ≤ 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  omega

theorem gateBps_lock80_exact :
    gateBps 80 80 80 80 80 80 = 30600 := by
  rfl

theorem gateBps_separation_gap (r1 r2 r3 r4 r5 r6 s1 s2 s3 s4 s5 s6 : Int)
    (hp1 : inPass r1) (hp2 : inPass r2) (hp3 : inPass r3)
    (hp4 : inPass r4) (hp5 : inPass r5) (hp6 : inPass r6)
    (hs1 : inRange s1) (hs2 : inRange s2) (hs3 : inRange s3)
    (hs4 : inRange s4) (hs5 : inRange s5) (hs6 : inRange s6)
    (hsub : s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60 ∨ s6 < 60) :
    32600 ≤ gateBps r1 r2 r3 r4 r5 r6 - gateBps s1 s2 s3 s4 s5 s6 := by
  have hlo := gateBps_pass_floor r1 r2 r3 r4 r5 r6 hp1 hp2 hp3 hp4 hp5 hp6
  have hfail := gateBps_sub60_fail_closed s1 s2 s3 s4 s5 s6 hs1 hs2 hs3 hs4 hs5 hs6 hsub
  omega

theorem gateBps_unit_step_r1 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : inPass r2) (h3 : inPass r3)
    (h4 : inPass r4) (h5 : inPass r5) (h6 : inPass r6) :
    170 ≤ gateBps (r1 + 1) r2 r3 r4 r5 r6 - gateBps r1 r2 r3 r4 r5 r6 := by
  have h1a : inPass (r1 + 1) := by unfold inPass; omega
  have h1b : inPass r1 := by unfold inPass; omega
  rw [gateBps_eq_passPoly (r1 + 1) r2 r3 r4 r5 r6 h1a h2 h3 h4 h5 h6]
  rw [gateBps_eq_passPoly r1 r2 r3 r4 r5 r6 h1b h2 h3 h4 h5 h6]
  unfold passPoly inPass at *
  have hdiff : passPoly (r1 + 1) r2 r3 r4 r5 r6 - passPoly r1 r2 r3 r4 r5 r6 =
               170 + 2 * (r2 - 60) + 2 * (r6 - 60) := by
    unfold passPoly; grind
  unfold passPoly at hdiff
  omega

theorem gateBps_mixed_hessian_12 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 99)
    (h3 : inPass r3) (h4 : inPass r4) (h5 : inPass r5) (h6 : inPass r6) :
    gateBps (r1 + 1) (r2 + 1) r3 r4 r5 r6 - gateBps (r1 + 1) r2 r3 r4 r5 r6 -
      gateBps r1 (r2 + 1) r3 r4 r5 r6 + gateBps r1 r2 r3 r4 r5 r6 = 2 := by
  have h1a : inPass (r1 + 1) := by unfold inPass; omega
  have h1b : inPass r1 := by unfold inPass; omega
  have h2a : inPass (r2 + 1) := by unfold inPass; omega
  have h2b : inPass r2 := by unfold inPass; omega
  rw [gateBps_eq_passPoly (r1 + 1) (r2 + 1) r3 r4 r5 r6 h1a h2a h3 h4 h5 h6]
  rw [gateBps_eq_passPoly (r1 + 1) r2 r3 r4 r5 r6 h1a h2b h3 h4 h5 h6]
  rw [gateBps_eq_passPoly r1 (r2 + 1) r3 r4 r5 r6 h1b h2a h3 h4 h5 h6]
  rw [gateBps_eq_passPoly r1 r2 r3 r4 r5 r6 h1b h2b h3 h4 h5 h6]
  unfold passPoly
  grind

theorem gateBps_mixed_hessian_61 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : inPass r2) (h3 : inPass r3)
    (h4 : inPass r4) (h5 : inPass r5) (h6 : 60 ≤ r6 ∧ r6 ≤ 99) :
    gateBps (r1 + 1) r2 r3 r4 r5 (r6 + 1) - gateBps (r1 + 1) r2 r3 r4 r5 r6 -
      gateBps r1 r2 r3 r4 r5 (r6 + 1) + gateBps r1 r2 r3 r4 r5 r6 = 2 := by
  have h1a : inPass (r1 + 1) := by unfold inPass; omega
  have h1b : inPass r1 := by unfold inPass; omega
  have h6a : inPass (r6 + 1) := by unfold inPass; omega
  have h6b : inPass r6 := by unfold inPass; omega
  rw [gateBps_eq_passPoly (r1 + 1) r2 r3 r4 r5 (r6 + 1) h1a h2 h3 h4 h5 h6a]
  rw [gateBps_eq_passPoly (r1 + 1) r2 r3 r4 r5 r6 h1a h2 h3 h4 h5 h6b]
  rw [gateBps_eq_passPoly r1 r2 r3 r4 r5 (r6 + 1) h1b h2 h3 h4 h5 h6a]
  rw [gateBps_eq_passPoly r1 r2 r3 r4 r5 r6 h1b h2 h3 h4 h5 h6b]
  unfold passPoly
  grind

-- ============================================================================
-- 2. D1-D6 Defect-Closure Soundness & Fail-Closed Taint Lattice
-- ============================================================================

def taintJoin (a b : Int) : Int :=
  if a < 0 || a > 4 || b < 0 || b > 4 then 4
  else if a ≥ b then a else b

theorem taintJoin_comm (a b : Int) : taintJoin a b = taintJoin b a := by
  unfold taintJoin
  grind

theorem taintJoin_idem (a : Int) (ha : 0 ≤ a ∧ a ≤ 4) : taintJoin a a = a := by
  unfold taintJoin
  grind

theorem taintJoin_ood_escalates (a b : Int)
    (hood : a < 0 ∨ a > 4 ∨ b < 0 ∨ b > 4) :
    taintJoin a b = 4 := by
  unfold taintJoin
  grind

theorem taintJoin_assoc (a b c : Int)
    (ha : 0 ≤ a ∧ a ≤ 4) (hb : 0 ≤ b ∧ b ≤ 4) (hc : 0 ≤ c ∧ c ≤ 4) :
    taintJoin (taintJoin a b) c = taintJoin a (taintJoin b c) := by
  unfold taintJoin
  grind

def anyDefectFlag (d1 d2 d3 d4 d5 d6 : Bool) : Bool :=
  d1 || d2 || d3 || d4 || d5 || d6

def verdictAccept (baseViolations : Nat) (d1 d2 d3 d4 d5 d6 : Bool) : Bool :=
  (baseViolations == 0) && !(anyDefectFlag d1 d2 d3 d4 d5 d6)

theorem v3_rejects_any_d1_d6 (baseV : Nat) (d1 d2 d3 d4 d5 d6 : Bool)
    (h : d1 = true ∨ d2 = true ∨ d3 = true ∨ d4 = true ∨ d5 = true ∨ d6 = true) :
    verdictAccept baseV d1 d2 d3 d4 d5 d6 = false := by
  unfold verdictAccept anyDefectFlag
  cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> cases d6 <;> simp_all

theorem v3_monotone_stricter_than_v24 (baseV : Nat) (d1 d2 d3 d4 d5 d6 : Bool)
    (hv3 : verdictAccept baseV d1 d2 d3 d4 d5 d6 = true) :
    baseV = 0 ∧ d1 = false ∧ d2 = false ∧ d3 = false ∧ d4 = false ∧ d5 = false ∧ d6 = false := by
  unfold verdictAccept anyDefectFlag at hv3
  cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> cases d6 <;> simp_all

def scopeVacuous (secVac : List Bool) (thmVac : Bool) : Bool :=
  thmVac || secVac.any id

theorem scopeVacuous_inherits_push (v : Bool) (rest : List Bool) (thmVac : Bool)
    (hv : v = true) :
    scopeVacuous (v :: rest) thmVac = true := by
  unfold scopeVacuous
  simp [hv]

def aliasStep (isUninh : Nat -> Bool) (aliasOf : Nat -> Option Nat) (x : Nat) : Bool :=
  isUninh x || match aliasOf x with
    | none => false
    | some y => isUninh y

theorem aliasStep_monotone (isUninh : Nat -> Bool) (aliasOf : Nat -> Option Nat) (x : Nat)
    (hx : isUninh x = true) :
    aliasStep isUninh aliasOf x = true := by
  unfold aliasStep
  simp [hx]

theorem aliasStep_propagates_one_hop (isUninh : Nat -> Bool) (aliasOf : Nat -> Option Nat)
    (x y : Nat) (hlink : aliasOf x = some y) (hy : isUninh y = true) :
    aliasStep isUninh aliasOf x = true := by
  unfold aliasStep
  simp [hlink, hy]

end ProofGateLeanV3Hardened

#print axioms ProofGateLeanV3Hardened.gateBps_ood_fail_closed
#print axioms ProofGateLeanV3Hardened.gateBps_sub60_fail_closed
#print axioms ProofGateLeanV3Hardened.gateBps_pass_floor
#print axioms ProofGateLeanV3Hardened.gateBps_pass_ceiling
#print axioms ProofGateLeanV3Hardened.gateBps_lock80_exact
#print axioms ProofGateLeanV3Hardened.gateBps_separation_gap
#print axioms ProofGateLeanV3Hardened.gateBps_unit_step_r1
#print axioms ProofGateLeanV3Hardened.gateBps_mixed_hessian_12
#print axioms ProofGateLeanV3Hardened.gateBps_mixed_hessian_61
#print axioms ProofGateLeanV3Hardened.taintJoin_comm
#print axioms ProofGateLeanV3Hardened.taintJoin_idem
#print axioms ProofGateLeanV3Hardened.taintJoin_ood_escalates
#print axioms ProofGateLeanV3Hardened.taintJoin_assoc
#print axioms ProofGateLeanV3Hardened.v3_rejects_any_d1_d6
#print axioms ProofGateLeanV3Hardened.v3_monotone_stricter_than_v24
#print axioms ProofGateLeanV3Hardened.scopeVacuous_inherits_push
#print axioms ProofGateLeanV3Hardened.aliasStep_monotone
#print axioms ProofGateLeanV3Hardened.aliasStep_propagates_one_hop
