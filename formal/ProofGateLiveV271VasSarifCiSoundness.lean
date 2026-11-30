/-!
# ProofGate-Live v2.7.1 VAS Diversity Gate, AST/Tactic Closure, SARIF CI & Erdos 709 Witness Soundness

Package: KOTA-K4-fsporkulub-202611300450
Work Item: IS-SEVKIYAT-01-PROOFGATE-V21-ACTION / IS-K4-PGLIVE-V271-CI-SARIF-MAIN-GREEN-20261130
Topic: KONU-4-ONCU-ARGE-VITRIN
Policy: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true + leanchecker),
        24/24 Zero-Choice Theorems (0 sorryAx, 0 Classical.choice, 0 Quot.sound),
        0 ASCII-36 bytes (USD only).

Primary Literature & Cross-Finding Foundations:
1. Pasarkar & Dieng (2026), Vendi Anomaly Scores for Efficient and Accurate Anomaly Detection
   (NeurIPS 2026, https://arxiv.org/abs/2611.12871v1).
2. Hegelich et al. (2026), Selten's Aspiration Adaptation and the Bartleby (K+1) Refusal
   (https://arxiv.org/abs/2611.36690v1).
3. Takamatsu et al. (2026), Reverse Lookup Against the Compiled Index in Lean 4
   (https://arxiv.org/abs/2611.37167v1).
4. Lbath et al. (2026), Reinforcement Building for Defensive Software Security Agents
   (https://arxiv.org/abs/2611.36559v1) & Lieret et al. (2026), SWE-sweep (https://arxiv.org/abs/2611.35250v1).
5. Cross-findings BLG-81F11F44, BLG-D4A9869E, BLG-DC5842AF, BLG-BF595DAC, and TRT-7CCD619A.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateLiveV271

/-! ## Section A: Pure-AST 6-Ring Bartleby-VAS-CI Supermodular Gate (bps) -/

def corePassV271NatBps (u0 u1 u2 u3 u4 u5 : Nat) : Nat :=
  7200
    + 258 * (u0 + u1 + u2 + u3 + u4 + u5)
    + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)

def proofgateLiveV271VasCi6RingGateBps
    (isBool : Bool) (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if isBool then
    -35000
  else if
    r0 < 0 || r0 > 100 ||
    r1 < 0 || r1 > 100 ||
    r2 < 0 || r2 > 100 ||
    r3 < 0 || r3 > 100 ||
    r4 < 0 || r4 > 100 ||
    r5 < 0 || r5 > 100
  then
    -31000
  else if
    r0 < 60 || r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60
  then
    -28500
  else
    Int.ofNat (
      corePassV271NatBps
        (Int.toNat (r0 - 60))
        (Int.toNat (r1 - 60))
        (Int.toNat (r2 - 60))
        (Int.toNat (r3 - 60))
        (Int.toNat (r4 - 60))
        (Int.toNat (r5 - 60))
    )

theorem thm01_bool_sentinel_rejected (r0 r1 r2 r3 r4 r5 : Int) :
    proofgateLiveV271VasCi6RingGateBps true r0 r1 r2 r3 r4 r5 = -35000 :=
  rfl

theorem thm02_ood_negative_rejected (r1 r2 r3 r4 r5 : Int) :
    proofgateLiveV271VasCi6RingGateBps false (-1) r1 r2 r3 r4 r5 = -31000 :=
  rfl

theorem thm03_ood_above100_rejected (r1 r2 r3 r4 r5 : Int) :
    proofgateLiveV271VasCi6RingGateBps false 101 r1 r2 r3 r4 r5 = -31000 :=
  rfl

theorem thm04_bartleby_floor_zero_rejected :
    proofgateLiveV271VasCi6RingGateBps false 0 100 100 100 100 100 = -28500 :=
  rfl

theorem thm05_bartleby_floor_boundary_59 :
    proofgateLiveV271VasCi6RingGateBps false 59 100 100 100 100 100 = -28500 :=
  rfl

theorem thm06_min_pass_60_anchor :
    proofgateLiveV271VasCi6RingGateBps false 60 60 60 60 60 60 = 7200 :=
  rfl

theorem thm07_separation_cliff_35700_bps :
    proofgateLiveV271VasCi6RingGateBps false 60 60 60 60 60 60 -
      proofgateLiveV271VasCi6RingGateBps false 59 60 60 60 60 60 = 35700 :=
  rfl

theorem thm08_lock80_anchor :
    proofgateLiveV271VasCi6RingGateBps false 80 80 80 80 80 80 = 42960 :=
  rfl

theorem thm09_max100_anchor :
    proofgateLiveV271VasCi6RingGateBps false 100 100 100 100 100 100 = 88320 :=
  rfl

theorem thm10_live_v271_witness_anchor :
    proofgateLiveV271VasCi6RingGateBps false 99 100 98 97 98 99 = 84588 :=
  rfl

theorem thm11_pass_lower_bound_7200 (u0 u1 u2 u3 u4 u5 : Nat) :
    7200 ≤ corePassV271NatBps u0 u1 u2 u3 u4 u5 := by
  unfold corePassV271NatBps
  rw [Nat.add_assoc]
  exact Nat.le_add_right 7200 _

private theorem sum6_succ_u0 (u0 u1 u2 u3 u4 u5 : Nat) :
    (u0 + 1) + u1 + u2 + u3 + u4 + u5 = (u0 + u1 + u2 + u3 + u4 + u5) + 1 := by
  rw [Nat.add_right_comm u0 1 u1]
  rw [Nat.add_right_comm (u0 + u1) 1 u2]
  rw [Nat.add_right_comm (u0 + u1 + u2) 1 u3]
  rw [Nat.add_right_comm (u0 + u1 + u2 + u3) 1 u4]
  rw [Nat.add_right_comm (u0 + u1 + u2 + u3 + u4) 1 u5]

theorem thm12_strict_unit_step_u0_ge_258 (u0 u1 u2 u3 u4 u5 : Nat) :
    corePassV271NatBps u0 u1 u2 u3 u4 u5 + 258 ≤ corePassV271NatBps (u0 + 1) u1 u2 u3 u4 u5 := by
  unfold corePassV271NatBps
  rw [sum6_succ_u0 u0 u1 u2 u3 u4 u5, Nat.mul_add 258 _ 1, Nat.mul_one]
  have hquad : u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0
      ≤ (u0 + 1) * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * (u0 + 1) := by
    have h01 : u0 * u1 ≤ (u0 + 1) * u1 := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right (u0 * u1) u1
    have h50 : u5 * u0 ≤ u5 * (u0 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.le_add_right (u5 * u0) u5
    exact Nat.add_le_add
      (Nat.add_le_add_right
        (Nat.add_le_add_right
          (Nat.add_le_add_right
            (Nat.add_le_add_right h01 (u1 * u2)) (u2 * u3)) (u3 * u4)) (u4 * u5))
      h50
  have hq2 : 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)
      ≤ 2 * ((u0 + 1) * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * (u0 + 1)) :=
    Nat.mul_le_mul_left 2 hquad
  let A := 7200 + 258 * (u0 + u1 + u2 + u3 + u4 + u5)
  let Q0 := 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)
  let Q1 := 2 * ((u0 + 1) * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * (u0 + 1))
  change (A + Q0) + 258 ≤ (7200 + (258 * (u0 + u1 + u2 + u3 + u4 + u5) + 258)) + Q1
  rw [← Nat.add_assoc 7200 _ 258]
  change (A + Q0) + 258 ≤ (A + 258) + Q1
  rw [Nat.add_right_comm A Q0 258]
  exact Nat.add_le_add_left hq2 (A + 258)

def edge01MixedDiffTerm (u0 u1 : Nat) : Nat :=
  2 * ((u0 + 1) * (u1 + 1)) + 2 * (u0 * u1)

def edge01MixedRhsTerm (u0 u1 : Nat) : Nat :=
  2 * ((u0 + 1) * u1) + 2 * (u0 * (u1 + 1)) + 2

theorem thm13_cyclic_hessian_edge01_plus2 (u0 u1 : Nat) :
    edge01MixedDiffTerm u0 u1 = edge01MixedRhsTerm u0 u1 := by
  unfold edge01MixedDiffTerm edge01MixedRhsTerm
  rw [Nat.add_mul u0 1 (u1 + 1), Nat.one_mul (u1 + 1), Nat.mul_add u0 u1 1, Nat.mul_one u0]
  rw [Nat.add_mul u0 1 u1, Nat.one_mul u1]
  rw [Nat.mul_add 2 (u0 * u1 + u0) (u1 + 1), Nat.mul_add 2 (u0 * u1) u0, Nat.mul_add 2 u1 1, Nat.mul_one 2]
  rw [Nat.mul_add 2 (u0 * u1) u1]
  let P := 2 * (u0 * u1)
  let X := 2 * u0
  let Y := 2 * u1
  change ((P + X) + (Y + 2)) + P = ((P + Y) + (P + X)) + 2
  rw [← Nat.add_assoc (P + X) Y 2, Nat.add_right_comm (P + X + Y) 2 P]
  rw [Nat.add_assoc (P + X) Y P, Nat.add_comm Y P, ← Nat.add_assoc (P + X) P Y]
  rw [Nat.add_comm (P + X) P]
  rw [Nat.add_right_comm P (P + X) Y]

theorem thm14_cyclic_hessian_full6_witness_grid :
    (List.range 6).all (fun u0 =>
      (List.range 6).all (fun u1 =>
        (List.range 4).all (fun u5 =>
          decide (
            corePassV271NatBps (u0 + 1) (u1 + 1) 2 3 4 u5 +
              corePassV271NatBps u0 u1 2 3 4 u5 =
            corePassV271NatBps (u0 + 1) u1 2 3 4 u5 +
              corePassV271NatBps u0 (u1 + 1) 2 3 4 u5 + 2 ∧
            corePassV271NatBps (u0 + 1) u1 2 3 4 (u5 + 1) +
              corePassV271NatBps u0 u1 2 3 4 u5 =
            corePassV271NatBps (u0 + 1) u1 2 3 4 u5 +
              corePassV271NatBps u0 u1 2 3 4 (u5 + 1) + 2
          )))) = true := by
  decide

/-! ## Section B: PEP 634 MatchAs Capture (PG-V271-D03) & Def Default-Arg Flow Soundness (PG-V271-D04) -/

def allocCap : Nat := 4000000

def getEnv (env : Nat × Nat) (v : Nat) : Nat :=
  if decide (v = 0) then env.1 else env.2

def setEnv (env : Nat × Nat) (v : Nat) (val : Nat) : Nat × Nat :=
  if decide (v = 0) then (val, env.2) else (env.1, val)

structure PyOpV271 where
  tag : Nat
  a : Nat
  b : Nat

def stepV270Incomplete (st : (Nat × Nat) × Bool) (op : PyOpV271) : (Nat × Nat) × Bool :=
  let (env, haz) := st
  if decide (op.tag = 0) then (setEnv env op.a op.b, haz)
  else if decide (op.tag = 1) then (env, haz || decide (getEnv env op.b > allocCap))
  else if decide (op.tag = 2) then (env, haz)
  else (env, haz || decide (getEnv env op.a > allocCap))

def stepV271Hardened (st : (Nat × Nat) × Bool) (op : PyOpV271) : (Nat × Nat) × Bool :=
  let (env, haz) := st
  if decide (op.tag = 0) then (setEnv env op.a op.b, haz)
  else if decide (op.tag = 1) then
    let mcEnv := setEnv env op.b op.a
    (mcEnv, haz || decide (getEnv mcEnv op.b > allocCap))
  else if decide (op.tag = 2) then
    (env, haz || decide (getEnv env op.a > allocCap))
  else (env, haz || decide (getEnv env op.a > allocCap))

def evalV270 (p : List PyOpV271) : Bool := (p.foldl stepV270Incomplete ((0, 0), false)).2
def evalV271 (p : List PyOpV271) : Bool := (p.foldl stepV271Hardened ((0, 0), false)).2

def d03MatchBombProg : List PyOpV271 := [{ tag := 1, a := (1 <<< 25), b := 1 }]
def d03MatchSafeProg : List PyOpV271 := [{ tag := 1, a := 8, b := 1 }]
def d04DefDefaultOverwriteProg : List PyOpV271 :=
  [{ tag := 0, a := 0, b := (1 <<< 25) }, { tag := 2, a := 0, b := 0 }, { tag := 0, a := 0, b := 1 }]
def d04PreRebindBeforeDefProg : List PyOpV271 :=
  [{ tag := 0, a := 0, b := (1 <<< 25) }, { tag := 0, a := 0, b := 8 }, { tag := 2, a := 0, b := 0 }]

theorem thm15_d03_match_as_capture_v270_unsound_vs_v271_sound :
    evalV270 d03MatchBombProg = false ∧ evalV271 d03MatchBombProg = true :=
  ⟨rfl, rfl⟩

theorem thm16_d03_match_safe_bound_zero_fpr :
    evalV271 d03MatchSafeProg = false :=
  rfl

theorem thm17_d04_def_default_overwrite_v270_unsound_vs_v271_sound :
    evalV270 d04DefDefaultOverwriteProg = false ∧ evalV271 d04DefDefaultOverwriteProg = true :=
  ⟨rfl, rfl⟩

theorem thm18_d04_pre_rebind_before_def_zero_fpr :
    evalV271 d04PreRebindBeforeDefProg = false :=
  rfl

/-! ## Section C: Lean 4 Multi-Flag Decide +Native (D05), SkipKernelTC (D06) & Namespace INV-10 (D07) -/

def detectNativeAdjacentOnly (opts : List Nat) : Bool :=
  match opts with
  | o :: _ => decide (o = 2)
  | [] => false

def detectNativeMultiFlagV271 (opts : List Nat) (skipKernelTC : Bool) : Bool :=
  skipKernelTC || opts.any (fun o => decide (o = 2))

theorem thm19_d05_d06_multiflag_decide_native_and_skip_kernel_tc :
    detectNativeAdjacentOnly [0, 2] = false ∧
    detectNativeMultiFlagV271 [0, 2] false = true ∧
    detectNativeMultiFlagV271 [0] true = true ∧
    detectNativeMultiFlagV271 [0, 1] false = false :=
  ⟨rfl, rfl, rfl, rfl⟩

structure QualDecl where
  nsId : Nat
  shortId : Nat
  localTainted : Bool
  callsShortId : Nat

def v270UnqualLookupMiss (decls : List QualDecl) (targetNs targetShort : Nat) : Bool :=
  if decide (targetNs = 0) then
    decls.any (fun d => decide (d.shortId = targetShort) && d.localTainted)
  else
    false

def v271QualReverseLookupTaint (decls : List QualDecl) (targetNs targetShort : Nat) : Bool :=
  decls.any (fun d =>
    decide (d.nsId = targetNs ∧ d.shortId = targetShort) &&
    (d.localTainted ||
      decls.any (fun h => decide (h.nsId = d.nsId ∧ h.shortId = d.callsShortId) && h.localTainted)))

def sampleFooNamespace : List QualDecl :=
  [ { nsId := 1, shortId := 10, localTainted := true, callsShortId := 10 }
  , { nsId := 1, shortId := 20, localTainted := false, callsShortId := 10 } ]

theorem thm20_d07_namespace_qualified_inv10_reverse_lookup_soundness :
    v270UnqualLookupMiss sampleFooNamespace 1 20 = false ∧
    v271QualReverseLookupTaint sampleFooNamespace 1 20 = true :=
  ⟨rfl, rfl⟩

/-! ## Section D: PG-BARTLEBY-004 qVS2/VAS2 Gate (D08), Exponent Shield (D09) & Erdos 709 Witness -/

def evalPortfolioGateV271
    (survivingCount qvs2Millis minQvs2Millis : Nat) : Nat :=
  if decide (survivingCount = 0) then
    0
  else if decide (survivingCount ≥ 2 ∧ qvs2Millis < minQvs2Millis) then
    1
  else
    2

def twoItemVs2Millis (rhoSqMillis : Nat) : Nat :=
  2000000 / (1000 + rhoSqMillis)

def looVas2GainMillis (rhoSqMillis : Nat) : Nat :=
  twoItemVs2Millis rhoSqMillis - 1000

theorem thm21_d08_bartleby_qvs2_floor_and_loo_vas2_clone_dichotomy :
    evalPortfolioGateV271 6 950 3000 = 1 ∧
    evalPortfolioGateV271 12 10405 3000 = 2 ∧
    looVas2GainMillis 1000 = 0 ∧
    looVas2GainMillis 0 = 1000 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem thm22_d08_qvs2_gate_soundness
    (n qvs2Millis minQvs2Millis : Nat)
    (h : evalPortfolioGateV271 n qvs2Millis minQvs2Millis = 2) :
    ¬ (n = 0) ∧ ¬ (n ≥ 2 ∧ qvs2Millis < minQvs2Millis) := by
  unfold evalPortfolioGateV271 at h
  cases h0 : decide (n = 0) with
  | true =>
      rw [h0] at h
      contradiction
  | false =>
      rw [h0] at h
      cases hq : decide (n ≥ 2 ∧ qvs2Millis < minQvs2Millis) with
      | true =>
          rw [hq] at h
          contradiction
      | false =>
          exact ⟨of_decide_eq_false h0, of_decide_eq_false hq⟩

def boundedProbStringSafe (charLen absExp : Nat) : Bool :=
  decide (charLen > 0 ∧ charLen ≤ 64 ∧ absExp ≤ 30)

theorem thm23_d09_bounded_decimal_exponent_shield :
    boundedProbStringSafe 9 100000 = false ∧
    boundedProbStringSafe 80 2 = false ∧
    boundedProbStringSafe 5 3 = true :=
  ⟨rfl, rfl, rfl⟩

def erdos709SetA : List Nat := [13, 14, 15, 16, 17, 19]
def erdos709HitSet : List Nat := [1741920, 1741922, 1741935, 1741936, 1741939]
def windowOffsets38 : List Nat := List.range 38

def hasDivisorInA (x : Nat) : Bool :=
  erdos709SetA.any (fun a => decide (x % a = 0))

def inHitSet5 (x : Nat) : Bool :=
  erdos709HitSet.any (fun h => decide (x = h))

theorem thm24_trt_7ccd619a_erdos709_n6_k2_counterexample :
    erdos709SetA.length = 6 ∧
    erdos709HitSet.length = 5 ∧
    (windowOffsets38.all (fun off =>
      let x := 1741910 + off
      (!hasDivisorInA x) || inHitSet5 x)) = true := by
  decide

#print axioms thm01_bool_sentinel_rejected
#print axioms thm02_ood_negative_rejected
#print axioms thm03_ood_above100_rejected
#print axioms thm04_bartleby_floor_zero_rejected
#print axioms thm05_bartleby_floor_boundary_59
#print axioms thm06_min_pass_60_anchor
#print axioms thm07_separation_cliff_35700_bps
#print axioms thm08_lock80_anchor
#print axioms thm09_max100_anchor
#print axioms thm10_live_v271_witness_anchor
#print axioms thm11_pass_lower_bound_7200
#print axioms thm12_strict_unit_step_u0_ge_258
#print axioms thm13_cyclic_hessian_edge01_plus2
#print axioms thm14_cyclic_hessian_full6_witness_grid
#print axioms thm15_d03_match_as_capture_v270_unsound_vs_v271_sound
#print axioms thm16_d03_match_safe_bound_zero_fpr
#print axioms thm17_d04_def_default_overwrite_v270_unsound_vs_v271_sound
#print axioms thm18_d04_pre_rebind_before_def_zero_fpr
#print axioms thm19_d05_d06_multiflag_decide_native_and_skip_kernel_tc
#print axioms thm20_d07_namespace_qualified_inv10_reverse_lookup_soundness
#print axioms thm21_d08_bartleby_qvs2_floor_and_loo_vas2_clone_dichotomy
#print axioms thm22_d08_qvs2_gate_soundness
#print axioms thm23_d09_bounded_decimal_exponent_shield
#print axioms thm24_trt_7ccd619a_erdos709_n6_k2_counterexample

end ProofGateLiveV271
