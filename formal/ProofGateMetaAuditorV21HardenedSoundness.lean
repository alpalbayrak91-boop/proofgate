-- SPDX-License-Identifier: MIT
/-
  formal/ProofGateMetaAuditorV21HardenedSoundness.lean
  Package: EYLEM-18776-11301950 (KONU-4-ONCU-ARGE-VITRIN / ProofGate)
  Title: ProofGate Meta-Auditor v2.1 Hardened Soundness (MV21-D1..D6 Closures,
         Order-2 Renyi Vendi Clone-Inflation Guard, and DR-KONU-PG-47 Receipt Gate)

  Pure Lean 4.36.0 Init specification and proofs:
  - Zero imports beyond Init
  - Zero sorry, zero custom axioms, zero Classical.choice, zero propext, zero Quot.sound
  - Zero decide tactic usage (structural induction on Nat/List, Bool case analysis, and algebraic monotonicity)
  - Zero chr(36) bytes (KURAL-3)
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateMetaAuditorV21

/-! ## 0. Pure-Init Axiom-Free Nat Arithmetic Lemmas -/

theorem natBeqSelf : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeqSelf n

theorem natBeqFalseOfNe : (a b : Nat) → a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBeqFalseOfNe a b (fun hab => h (congrArg Nat.succ hab))

theorem natBleFalseOfLt : (a b : Nat) → b < a → Nat.ble a b = false
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBleFalseOfLt a b (Nat.lt_of_succ_lt_succ h)

theorem natBleMonotoneRight : (a b c : Nat) → Nat.ble a b = true → b ≤ c → Nat.ble a c = true := by
  intro a b c hab hbc
  exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hab) hbc)

/-! ## 1. MV21-D1: Interpolated String Brace-Depth Automaton (`s!`/`f!`/`m!`) -/

inductive InterpState where
  | codeMode : InterpState
  | plainString : InterpState
  | interpText : InterpState
  | interpSplice : Nat → InterpState

def isCodeActive (st : InterpState) : Bool :=
  match st with
  | InterpState.codeMode => true
  | InterpState.plainString => false
  | InterpState.interpText => false
  | InterpState.interpSplice _ => true

inductive LexEvent where
  | openPlainQuote : LexEvent
  | openInterpQuote : LexEvent
  | closeQuote : LexEvent
  | leftBrace : LexEvent
  | rightBrace : LexEvent
  | otherChar : LexEvent

def stepSpliceRightBrace : Nat → InterpState
  | 0 => InterpState.interpText
  | d + 1 => InterpState.interpSplice d

def stepInterp (st : InterpState) (ev : LexEvent) : InterpState :=
  match st with
  | InterpState.codeMode =>
    match ev with
    | LexEvent.openPlainQuote => InterpState.plainString
    | LexEvent.openInterpQuote => InterpState.interpText
    | LexEvent.closeQuote => InterpState.codeMode
    | LexEvent.leftBrace => InterpState.codeMode
    | LexEvent.rightBrace => InterpState.codeMode
    | LexEvent.otherChar => InterpState.codeMode
  | InterpState.plainString =>
    match ev with
    | LexEvent.openPlainQuote => InterpState.plainString
    | LexEvent.openInterpQuote => InterpState.plainString
    | LexEvent.closeQuote => InterpState.codeMode
    | LexEvent.leftBrace => InterpState.plainString
    | LexEvent.rightBrace => InterpState.plainString
    | LexEvent.otherChar => InterpState.plainString
  | InterpState.interpText =>
    match ev with
    | LexEvent.openPlainQuote => InterpState.interpText
    | LexEvent.openInterpQuote => InterpState.interpText
    | LexEvent.closeQuote => InterpState.codeMode
    | LexEvent.leftBrace => InterpState.interpSplice 0
    | LexEvent.rightBrace => InterpState.interpText
    | LexEvent.otherChar => InterpState.interpText
  | InterpState.interpSplice d =>
    match ev with
    | LexEvent.openPlainQuote => InterpState.interpSplice d
    | LexEvent.openInterpQuote => InterpState.interpSplice d
    | LexEvent.closeQuote => InterpState.interpSplice d
    | LexEvent.leftBrace => InterpState.interpSplice (d + 1)
    | LexEvent.rightBrace => stepSpliceRightBrace d
    | LexEvent.otherChar => InterpState.interpSplice d

def v20ScrubbedSorryInInterp (hasSplicedSorry : Bool) : Bool :=
  let _ := hasSplicedSorry
  false

def v21ScrubbedSorryInInterp (hasSplicedSorry : Bool) : Bool :=
  isCodeActive (stepInterp InterpState.interpText LexEvent.leftBrace) && hasSplicedSorry

theorem t01_interp_brace_depth_push_positive :
    isCodeActive (stepInterp InterpState.interpText LexEvent.leftBrace) = true :=
  rfl

theorem t02_interp_brace_balanced_roundtrip (d : Nat) :
    isCodeActive (stepInterp (InterpState.interpSplice d) LexEvent.leftBrace) = true ∧
    stepInterp (stepInterp (InterpState.interpSplice d) LexEvent.leftBrace) LexEvent.rightBrace =
      InterpState.interpSplice d :=
  ⟨rfl, rfl⟩

theorem t03_plain_string_never_activates_code :
    isCodeActive (stepInterp InterpState.plainString LexEvent.leftBrace) = false ∧
    isCodeActive (stepInterp InterpState.plainString LexEvent.otherChar) = false :=
  ⟨rfl, rfl⟩

theorem t04_spliced_sorry_detected_iff :
    v20ScrubbedSorryInInterp true = false ∧
    v21ScrubbedSorryInInterp true = true ∧
    v21ScrubbedSorryInInterp false = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## 2. MV21-D3: Scoped Namespace FQN `#print axioms` Coverage -/

structure FqnDecl where
  nsId : Nat
  shortId : Nat

def fqnEq (a b : FqnDecl) : Bool :=
  Nat.beq a.nsId b.nsId && Nat.beq a.shortId b.shortId

def fqnMem (x : FqnDecl) : List FqnDecl → Bool
  | [] => false
  | y :: ys => if fqnEq x y then true else fqnMem x ys

def fqnPrintCovered : List FqnDecl → List FqnDecl → Bool
  | [], _ => true
  | d :: ds, prints => if fqnMem d prints then fqnPrintCovered ds prints else false

theorem t05_fqn_distinct_namespaces_disjoint (ns1 ns2 nm : Nat) (h : ns1 ≠ ns2) :
    fqnEq { nsId := ns1, shortId := nm } { nsId := ns2, shortId := nm } = false := by
  unfold fqnEq
  rw [natBeqFalseOfNe ns1 ns2 h]
  rfl

theorem t06_fqn_coverage_sound_head (d : FqnDecl) (ds prints : List FqnDecl)
    (hcov : fqnPrintCovered (d :: ds) prints = true) :
    fqnMem d prints = true ∧ fqnPrintCovered ds prints = true := by
  unfold fqnPrintCovered at hcov
  cases hm : fqnMem d prints with
  | false =>
    rw [hm] at hcov
    exact False.elim (Bool.noConfusion hcov)
  | true =>
    rw [hm] at hcov
    exact ⟨rfl, hcov⟩

theorem t07_fqn_uncovered_second_namespace_rejected (ns1 ns2 nm : Nat) (h : ns1 ≠ ns2) :
    fqnPrintCovered
      [{ nsId := ns1, shortId := nm }, { nsId := ns2, shortId := nm }]
      [{ nsId := ns1, shortId := nm }] = false := by
  unfold fqnPrintCovered fqnMem
  have hself : fqnEq { nsId := ns1, shortId := nm } { nsId := ns1, shortId := nm } = true := by
    unfold fqnEq
    rw [natBeqSelf ns1, natBeqSelf nm]
    rfl
  have hdiff : fqnEq { nsId := ns2, shortId := nm } { nsId := ns1, shortId := nm } = false :=
    t05_fqn_distinct_namespaces_disjoint ns2 ns1 nm (Ne.symm h)
  rw [hself]
  unfold fqnPrintCovered fqnMem
  rw [hdiff]
  rfl

/-! ## 3. MV21-D2, D4, D5, D6: Axiom Kinds, Kernel/FFI Bypasses, Dynamic MCP & Type Tags -/

inductive IdentKind where
  | nonePresent : IdentKind
  | asciiIdent : IdentKind
  | unicodeIdent : IdentKind
  | guillemetIdent : IdentKind

def hasCustomAxiomV20 (k : IdentKind) : Bool :=
  match k with
  | IdentKind.asciiIdent => true
  | IdentKind.nonePresent => false
  | IdentKind.unicodeIdent => false
  | IdentKind.guillemetIdent => false

def hasCustomAxiomV21 (k : IdentKind) : Bool :=
  match k with
  | IdentKind.nonePresent => false
  | IdentKind.asciiIdent => true
  | IdentKind.unicodeIdent => true
  | IdentKind.guillemetIdent => true

inductive KernelBypassKind where
  | cleanKernel : KernelBypassKind
  | nativeDecide : KernelBypassKind
  | skipKernelTC : KernelBypassKind
  | implementedByAttr : KernelBypassKind
  | externAttr : KernelBypassKind
  | ofReduceNatKind : KernelBypassKind

def hasKernelBypassV20 (b : KernelBypassKind) : Bool :=
  match b with
  | KernelBypassKind.nativeDecide => true
  | KernelBypassKind.cleanKernel => false
  | KernelBypassKind.skipKernelTC => false
  | KernelBypassKind.implementedByAttr => false
  | KernelBypassKind.externAttr => false
  | KernelBypassKind.ofReduceNatKind => false

def hasKernelBypassV21 (b : KernelBypassKind) : Bool :=
  match b with
  | KernelBypassKind.cleanKernel => false
  | KernelBypassKind.nativeDecide => true
  | KernelBypassKind.skipKernelTC => true
  | KernelBypassKind.implementedByAttr => true
  | KernelBypassKind.externAttr => true
  | KernelBypassKind.ofReduceNatKind => true

inductive GateCallKind where
  | validStaticMatch : GateCallKind
  | crossGateMismatch : GateCallKind
  | directUngated : GateCallKind
  | starredKwargs : GateCallKind
  | nonLiteralTool : GateCallKind
  | dynamicGetattr : GateCallKind

def mcpGateValidV20 (g : GateCallKind) : Bool :=
  match g with
  | GateCallKind.crossGateMismatch => false
  | GateCallKind.directUngated => false
  | GateCallKind.validStaticMatch => true
  | GateCallKind.starredKwargs => true
  | GateCallKind.nonLiteralTool => true
  | GateCallKind.dynamicGetattr => true

def mcpGateValidV21 (g : GateCallKind) : Bool :=
  match g with
  | GateCallKind.validStaticMatch => true
  | GateCallKind.crossGateMismatch => false
  | GateCallKind.directUngated => false
  | GateCallKind.starredKwargs => false
  | GateCallKind.nonLiteralTool => false
  | GateCallKind.dynamicGetattr => false

inductive ValTag where
  | exactNatQuality : Nat → ValTag
  | boolTag : Bool → ValTag
  | floatTag : ValTag

def clamp10000 (q : Nat) : Nat :=
  if Nat.ble q 10000 then q else 10000

def strictQualityAccepted (v : ValTag) : Bool :=
  match v with
  | ValTag.exactNatQuality _ => true
  | ValTag.boolTag _ => false
  | ValTag.floatTag => false

def strictScoreNatBps (q : Nat) : Nat :=
  10000 + clamp10000 q

theorem t08_unicode_and_guillemet_axiom_rejected :
    hasCustomAxiomV20 IdentKind.unicodeIdent = false ∧
    hasCustomAxiomV20 IdentKind.guillemetIdent = false ∧
    hasCustomAxiomV21 IdentKind.unicodeIdent = true ∧
    hasCustomAxiomV21 IdentKind.guillemetIdent = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem t09_kernel_ffi_bypass_exhaustive (b : KernelBypassKind) :
    hasKernelBypassV21 b = false → b = KernelBypassKind.cleanKernel := by
  cases b <;> intro h <;> first | rfl | exact False.elim (Bool.noConfusion h)

theorem t10_dynamic_mcp_gate_fail_closed :
    mcpGateValidV21 GateCallKind.starredKwargs = false ∧
    mcpGateValidV21 GateCallKind.nonLiteralTool = false ∧
    mcpGateValidV21 GateCallKind.dynamicGetattr = false ∧
    mcpGateValidV21 GateCallKind.crossGateMismatch = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem t11_strict_int_type_tag_bounds (b : Bool) (q : Nat) :
    strictQualityAccepted (ValTag.boolTag b) = false ∧
    strictQualityAccepted ValTag.floatTag = false ∧
    10000 ≤ strictScoreNatBps q ∧
    strictScoreNatBps q ≤ 10000 + 10000 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold strictScoreNatBps
    exact Nat.le_add_right 10000 (clamp10000 q)
  · unfold strictScoreNatBps clamp10000
    cases hble : Nat.ble q 10000 with
    | false => exact Nat.le_refl (10000 + 10000)
    | true => exact Nat.add_le_add_left (Nat.le_of_ble_eq_true hble) 10000

/-! ## 4. Clopper-Pearson n >= 59, Renyi Vendi Diversity & DR-KONU-PG-47 Receipt Gate -/

def cpGate59 (n k : Nat) : Bool :=
  Nat.ble 59 n && Nat.beq k 0

theorem t12_clopper_pearson_59_monotone_and_zero_fail (n k : Nat) :
    cpGate59 n k = true ↔ (59 ≤ n ∧ k = 0) := by
  unfold cpGate59
  constructor
  · intro h
    cases h1 : Nat.ble 59 n with
    | false =>
      rw [h1] at h
      exact False.elim (Bool.noConfusion h)
    | true =>
      rw [h1] at h
      cases h2 : Nat.beq k 0 with
      | false =>
        rw [h2] at h
        exact False.elim (Bool.noConfusion h)
      | true =>
        exact ⟨Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
  · rintro ⟨hn, hk⟩
    subst hk
    have h1 : Nat.ble 59 n = true := Nat.ble_eq_true_of_le hn
    rw [h1]
    rfl

def renyiEffectiveGuard (m sumSq minQ : Nat) : Bool :=
  Nat.ble 1 m && Nat.ble (minQ * sumSq) (m * m)

theorem ltTwoMulOfPos : (x : Nat) → 0 < x → x < 2 * x
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | x + 1, _ => by
    have h1 : x + 1 < (x + 1) + (x + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos x)
    have h2 : 2 * (x + 1) = (x + 1) + (x + 1) := Nat.two_mul (x + 1)
    rw [h2]
    exact h1

theorem t13_clone_padding_effective_diversity_collapse (m minQ : Nat)
    (hm : 1 ≤ m) (hq : 2 ≤ minQ) :
    renyiEffectiveGuard m (m * m) minQ = false := by
  unfold renyiEffectiveGuard
  have hmPos : 0 < m * m := Nat.mul_pos hm hm
  have hlt2 : m * m < 2 * (m * m) := ltTwoMulOfPos (m * m) hmPos
  have hle : 2 * (m * m) ≤ minQ * (m * m) := Nat.mul_le_mul_right (m * m) hq
  have hlt : m * m < minQ * (m * m) := Nat.lt_of_lt_of_le hlt2 hle
  rw [Nat.ble_eq_true_of_le hm, natBleFalseOfLt (minQ * (m * m)) (m * m) hlt]
  rfl

theorem t14_orthogonal_corpus_achieves_full_diversity (m minQ : Nat)
    (hm : 1 ≤ m) (hge : minQ ≤ m) :
    renyiEffectiveGuard m m minQ = true := by
  unfold renyiEffectiveGuard
  have hmul : minQ * m ≤ m * m := Nat.mul_le_mul_right m hge
  rw [Nat.ble_eq_true_of_le hm, Nat.ble_eq_true_of_le hmul]
  rfl

def dr47ReceiptGate (hasExecClaim hasValidHash : Bool) (n k : Nat) (diversityOk leanExitZero : Bool) : Bool :=
  if hasExecClaim then
    hasValidHash && cpGate59 n k && diversityOk && leanExitZero
  else
    true

theorem t15_dr47_unbacked_claim_rejected (n k : Nat) (divOk exitOk : Bool) :
    dr47ReceiptGate true false n k divOk exitOk = false ∧
    dr47ReceiptGate true true 58 0 divOk exitOk = false ∧
    dr47ReceiptGate true true n 1 divOk exitOk = false ∧
    dr47ReceiptGate true true n k false exitOk = false ∧
    dr47ReceiptGate true true n k divOk false = false := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · unfold dr47ReceiptGate cpGate59
    cases Nat.ble 59 n <;> rfl
  · unfold dr47ReceiptGate
    cases cpGate59 n k <;> rfl
  · unfold dr47ReceiptGate
    cases cpGate59 n k <;> cases divOk <;> rfl

theorem t16_dr47_accept_implies_all_four_pillars (hasHash : Bool) (n k : Nat) (divOk exitOk : Bool)
    (h : dr47ReceiptGate true hasHash n k divOk exitOk = true) :
    hasHash = true ∧ 59 ≤ n ∧ k = 0 ∧ divOk = true ∧ exitOk = true := by
  unfold dr47ReceiptGate at h
  cases hasHash with
  | false => exact False.elim (Bool.noConfusion h)
  | true =>
    cases hcp : cpGate59 n k with
    | false =>
      rw [hcp] at h
      exact False.elim (Bool.noConfusion h)
    | true =>
      rw [hcp] at h
      cases divOk with
      | false => exact False.elim (Bool.noConfusion h)
      | true =>
        cases exitOk with
        | false => exact False.elim (Bool.noConfusion h)
        | true =>
          have ⟨hn, hk⟩ := (t12_clopper_pearson_59_monotone_and_zero_fail n k).mp hcp
          exact ⟨rfl, hn, hk, rfl, rfl⟩

/-! ## 5. Strict Refinement (No-Regression) Over v2.0 (`2378cc6e1b8a`) -/

structure CandidateSurface where
  hasPlainSorry : Bool
  hasSplicedSorry : Bool
  shortPrintCovered : Bool
  fqnPrintCoveredFlag : Bool
  axKind : IdentKind
  kernelKind : KernelBypassKind
  mcpKind : GateCallKind
  sampleN : Nat
  failK : Nat

def metaAuditPassV20 (c : CandidateSurface) : Bool :=
  (!c.hasPlainSorry) &&
  c.shortPrintCovered &&
  (!hasCustomAxiomV20 c.axKind) &&
  (!hasKernelBypassV20 c.kernelKind) &&
  mcpGateValidV20 c.mcpKind &&
  cpGate59 c.sampleN c.failK

def metaAuditPassV21 (c : CandidateSurface) : Bool :=
  (!c.hasPlainSorry) &&
  (!c.hasSplicedSorry) &&
  c.shortPrintCovered &&
  c.fqnPrintCoveredFlag &&
  (!hasCustomAxiomV21 c.axKind) &&
  (!hasKernelBypassV21 c.kernelKind) &&
  mcpGateValidV21 c.mcpKind &&
  cpGate59 c.sampleN c.failK

theorem t17_v21_strictly_tighter_than_v20 (c : CandidateSurface)
    (h : metaAuditPassV21 c = true) :
    metaAuditPassV20 c = true := by
  unfold metaAuditPassV21 at h
  unfold metaAuditPassV20
  cases hp : c.hasPlainSorry <;> rw [hp] at h
  · cases hs : c.hasSplicedSorry <;> rw [hs] at h
    · cases hsp : c.shortPrintCovered <;> rw [hsp] at h
      · exact False.elim (Bool.noConfusion h)
      · cases hfp : c.fqnPrintCoveredFlag <;> rw [hfp] at h
        · exact False.elim (Bool.noConfusion h)
        · cases hax : c.axKind <;> rw [hax] at h
          · cases hkk : c.kernelKind <;> rw [hkk] at h
            · cases hmk : c.mcpKind <;> rw [hmk] at h
              · exact h
              · exact False.elim (Bool.noConfusion h)
              · exact False.elim (Bool.noConfusion h)
              · exact False.elim (Bool.noConfusion h)
              · exact False.elim (Bool.noConfusion h)
              · exact False.elim (Bool.noConfusion h)
            · exact False.elim (Bool.noConfusion h)
            · exact False.elim (Bool.noConfusion h)
            · exact False.elim (Bool.noConfusion h)
            · exact False.elim (Bool.noConfusion h)
            · exact False.elim (Bool.noConfusion h)
          · exact False.elim (Bool.noConfusion h)
          · exact False.elim (Bool.noConfusion h)
          · exact False.elim (Bool.noConfusion h)
    · exact False.elim (Bool.noConfusion h)
  · exact False.elim (Bool.noConfusion h)

def cEscapeWitness : CandidateSurface :=
  { hasPlainSorry := false
    hasSplicedSorry := true
    shortPrintCovered := true
    fqnPrintCoveredFlag := false
    axKind := IdentKind.unicodeIdent
    kernelKind := KernelBypassKind.skipKernelTC
    mcpKind := GateCallKind.starredKwargs
    sampleN := 64
    failK := 0 }

theorem t18_v21_strict_separation_witness :
    metaAuditPassV20 cEscapeWitness = true ∧
    metaAuditPassV21 cEscapeWitness = false :=
  ⟨rfl, rfl⟩

end ProofGateMetaAuditorV21

#print axioms ProofGateMetaAuditorV21.natBeqSelf
#print axioms ProofGateMetaAuditorV21.natBeqFalseOfNe
#print axioms ProofGateMetaAuditorV21.natBleFalseOfLt
#print axioms ProofGateMetaAuditorV21.natBleMonotoneRight
#print axioms ProofGateMetaAuditorV21.ltTwoMulOfPos
#print axioms ProofGateMetaAuditorV21.t01_interp_brace_depth_push_positive
#print axioms ProofGateMetaAuditorV21.t02_interp_brace_balanced_roundtrip
#print axioms ProofGateMetaAuditorV21.t03_plain_string_never_activates_code
#print axioms ProofGateMetaAuditorV21.t04_spliced_sorry_detected_iff
#print axioms ProofGateMetaAuditorV21.t05_fqn_distinct_namespaces_disjoint
#print axioms ProofGateMetaAuditorV21.t06_fqn_coverage_sound_head
#print axioms ProofGateMetaAuditorV21.t07_fqn_uncovered_second_namespace_rejected
#print axioms ProofGateMetaAuditorV21.t08_unicode_and_guillemet_axiom_rejected
#print axioms ProofGateMetaAuditorV21.t09_kernel_ffi_bypass_exhaustive
#print axioms ProofGateMetaAuditorV21.t10_dynamic_mcp_gate_fail_closed
#print axioms ProofGateMetaAuditorV21.t11_strict_int_type_tag_bounds
#print axioms ProofGateMetaAuditorV21.t12_clopper_pearson_59_monotone_and_zero_fail
#print axioms ProofGateMetaAuditorV21.t13_clone_padding_effective_diversity_collapse
#print axioms ProofGateMetaAuditorV21.t14_orthogonal_corpus_achieves_full_diversity
#print axioms ProofGateMetaAuditorV21.t15_dr47_unbacked_claim_rejected
#print axioms ProofGateMetaAuditorV21.t16_dr47_accept_implies_all_four_pillars
#print axioms ProofGateMetaAuditorV21.t17_v21_strictly_tighter_than_v20
#print axioms ProofGateMetaAuditorV21.t18_v21_strict_separation_witness
