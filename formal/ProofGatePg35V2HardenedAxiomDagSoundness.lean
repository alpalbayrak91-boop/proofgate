/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

ProofGate PG-35 v2 Hardened Cross-Version Axiom-DAG Auditor Soundness
Closes PG35-B1..B5 found in github/proofgate/proofgate/pg35_cross_version_axiom_dag_auditor.py.
Pure Lean 4.36.0 Init (zero sorry, zero custom axioms).
-/

namespace ProofGatePg35V2

/-! ## PG35-B1: Simultaneous vs Sequential Alpha-Normalization -/

def substOne (orig repl : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun x => if x == orig then repl else x)

/-- Sequential substitution: apply (10 -> 0) then (0 -> 1), modeling len-sorted sequential re.sub. -/
def seqSubstBad (xs : List Nat) : List Nat :=
  substOne 0 1 (substOne 10 0 xs)

/-- Simultaneous single-pass substitution via total lookup function. -/
def simSubst (f : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.map f

def fB1 (x : Nat) : Nat :=
  if x == 10 then 0 else if x == 0 then 1 else x + 2

theorem pg35_b1_seq_capture_witness :
    seqSubstBad [10, 0] = [1, 1] ∧ simSubst fB1 [10, 0] = [0, 1] := by
  decide

theorem pg35_b1_simSubst_injective {f : Nat → Nat}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ xs ys : List Nat, simSubst f xs = simSubst f ys → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      injection h with hxy htl
      have h1 : x = y := hinj x y hxy
      have h2 : xs = ys := ih ys htl
      rw [h1, h2]

/-! ## PG35-B2: Fail-Closed Dangling Dependency Detection in Kernel DAG -/

def hasDanglingDep (present : Nat → Bool) (reached : List Nat) : Bool :=
  reached.any (fun u => !present u)

def dagAuditV2Pass (present isBadAx hasRtAttr : Nat → Bool) (reached : List Nat) : Bool :=
  !hasDanglingDep present reached && !reached.any isBadAx && !reached.any hasRtAttr

theorem any_true_of_mem {p : Nat → Bool} {xs : List Nat} {u : Nat}
    (hmem : u ∈ xs) (hp : p u = true) : xs.any p = true := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    cases hmem with
    | head =>
      simp [List.any, hp]
    | tail _ htl =>
      have hrec := ih htl
      simp [List.any, hrec]

theorem pg35_b2_dangling_dep_forces_reject
    (present isBadAx hasRtAttr : Nat → Bool) (reached : List Nat) (u : Nat)
    (hmem : u ∈ reached) (hmiss : present u = false) :
    dagAuditV2Pass present isBadAx hasRtAttr reached = false := by
  have hbang : (!present u) = true := by simp [hmiss]
  have hdang : hasDanglingDep present reached = true :=
    any_true_of_mem hmem hbang
  simp [dagAuditV2Pass, hdang]

theorem pg35_b2_pass_implies_all_present
    (present isBadAx hasRtAttr : Nat → Bool) (reached : List Nat) (u : Nat)
    (hpass : dagAuditV2Pass present isBadAx hasRtAttr reached = true)
    (hmem : u ∈ reached) :
    present u = true := by
  cases h : present u with
  | true => rfl
  | false =>
    have hfail := pg35_b2_dangling_dep_forces_reject present isBadAx hasRtAttr reached u hmem h
    rw [hfail] at hpass
    cases hpass

theorem pg35_b2_pass_implies_no_bad_axiom
    (present isBadAx hasRtAttr : Nat → Bool) (reached : List Nat) (u : Nat)
    (hpass : dagAuditV2Pass present isBadAx hasRtAttr reached = true)
    (hmem : u ∈ reached) :
    isBadAx u = false := by
  cases h : isBadAx u with
  | false => rfl
  | true =>
    have hany : reached.any isBadAx = true := any_true_of_mem hmem h
    simp [dagAuditV2Pass, hany] at hpass

theorem pg35_b2_pass_implies_no_runtime_attr
    (present isBadAx hasRtAttr : Nat → Bool) (reached : List Nat) (u : Nat)
    (hpass : dagAuditV2Pass present isBadAx hasRtAttr reached = true)
    (hmem : u ∈ reached) :
    hasRtAttr u = false := by
  cases h : hasRtAttr u with
  | false => rfl
  | true =>
    have hany : reached.any hasRtAttr = true := any_true_of_mem hmem h
    simp [dagAuditV2Pass, hany] at hpass

/-! ## PG35-B3: Strict Native-Axiom Allowlist Grammar -/

inductive AxToken where
  | stdPropext
  | stdChoice
  | stdQuot
  | leanTrustCompiler
  | leanOfReduceBool
  | leanOfReduceNat
  | compilerNativeDigits (declId digits : Nat)
  | spoofSuffixNative (nameId : Nat)
  | spoofNonDigitNative (nameId : Nat)
  | customUnsound (nameId : Nat)
  deriving DecidableEq

def isPermittedV2 (allowNative : Bool) : AxToken → Bool
  | .stdPropext => true
  | .stdChoice => true
  | .stdQuot => true
  | .leanTrustCompiler => allowNative
  | .leanOfReduceBool => allowNative
  | .leanOfReduceNat => allowNative
  | .compilerNativeDigits _ _ => allowNative
  | .spoofSuffixNative _ => false
  | .spoofNonDigitNative _ => false
  | .customUnsound _ => false

theorem pg35_b3_spoof_suffix_always_rejected (allowNative : Bool) (k : Nat) :
    isPermittedV2 allowNative (.spoofSuffixNative k) = false := rfl

theorem pg35_b3_spoof_nondigit_always_rejected (allowNative : Bool) (k : Nat) :
    isPermittedV2 allowNative (.spoofNonDigitNative k) = false := rfl

theorem pg35_b3_strict_kernel_rejects_all_native (d n : Nat) :
    isPermittedV2 false .leanTrustCompiler = false ∧
    isPermittedV2 false .leanOfReduceBool = false ∧
    isPermittedV2 false .leanOfReduceNat = false ∧
    isPermittedV2 false (.compilerNativeDigits d n) = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pg35_b3_bv_policy_permits_genuine_native (d n : Nat) :
    isPermittedV2 true (.compilerNativeDigits d n) = true := rfl

/-! ## PG35-B4: Cycle-Safe Bounded Multi-Hop Deprecation Resolution -/

def resolveChain (step : Nat → Option Nat) : Nat → Nat → List Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, cur, visited =>
    if visited.contains cur then
      none
    else
      match step cur with
      | none => some cur
      | some nxt => resolveChain step fuel nxt (cur :: visited)

def cycleStep (x : Nat) : Option Nat :=
  if x == 0 then some 1 else if x == 1 then some 0 else none

def twoHopStep (x : Nat) : Option Nat :=
  if x == 0 then some 1 else if x == 1 then some 2 else none

theorem pg35_b4_cycle_returns_none :
    resolveChain cycleStep 8 0 [] = none := by
  decide

theorem pg35_b4_two_hop_resolves :
    resolveChain twoHopStep 8 0 [] = some 2 := by
  decide

/-! ## PG35-B5: Trusted-Only Align Map Provenance Separation -/

def sigMatchV2 (trustedAlign : Nat → Nat) (_untrustedCandAlign : Nat → Nat)
    (oldSig newSig : Nat) : Bool :=
  trustedAlign oldSig == newSig

theorem pg35_b5_untrusted_align_invariant
    (trustedAlign cand1 cand2 : Nat → Nat) (oldSig newSig : Nat) :
    sigMatchV2 trustedAlign cand1 oldSig newSig =
    sigMatchV2 trustedAlign cand2 oldSig newSig := rfl

theorem pg35_b5_signature_drift_rejected
    (trustedAlign candAlign : Nat → Nat) (oldSig newSig : Nat)
    (hne : trustedAlign oldSig ≠ newSig) :
    sigMatchV2 trustedAlign candAlign oldSig newSig = false := by
  unfold sigMatchV2
  exact beq_false_of_ne hne

end ProofGatePg35V2

#print axioms ProofGatePg35V2.pg35_b1_seq_capture_witness
#print axioms ProofGatePg35V2.pg35_b1_simSubst_injective
#print axioms ProofGatePg35V2.pg35_b2_dangling_dep_forces_reject
#print axioms ProofGatePg35V2.pg35_b2_pass_implies_all_present
#print axioms ProofGatePg35V2.pg35_b2_pass_implies_no_bad_axiom
#print axioms ProofGatePg35V2.pg35_b2_pass_implies_no_runtime_attr
#print axioms ProofGatePg35V2.pg35_b3_spoof_suffix_always_rejected
#print axioms ProofGatePg35V2.pg35_b3_spoof_nondigit_always_rejected
#print axioms ProofGatePg35V2.pg35_b4_cycle_returns_none
#print axioms ProofGatePg35V2.pg35_b4_two_hop_resolves
#print axioms ProofGatePg35V2.pg35_b5_untrusted_align_invariant
#print axioms ProofGatePg35V2.pg35_b5_signature_drift_rejected
