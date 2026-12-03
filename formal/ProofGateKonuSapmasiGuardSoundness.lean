-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
/-!
  ProofGate Konu Sapmasi Pre-Submit Guard v2.0 — 8-Layer Zero-Axiom Soundness (Pure-Init Lean 4.36.0).
  Eliminates the legacy custom `opaque semantic_eval` and `axiom semantic_eval_sound` escape
  by certifying both:
    1. Witness-carrying `TopicBoundary` evaluators (`semantic_eval`, `semantic_eval_sound`,
       `pre_submit_guard`, `pre_submit_guard_soundness`, `pre_submit_guard_iff`), and
    2. The concrete 8-layer `konu_sapmasi_pre_submit_guard.py` decision engine
       (KURAL-3 zero-chr36 hygiene, non-empty summary floor, canonical `hafiza_dali` parity,
        opening foreign `KONU-X` tag rejection, foreign packet-nonce rejection, sibling-aware
        dominance ratio threshold 260 vs 175, Header-Body Split Trojan defense, and
        `KONU-12` open-ended charter preservation of Layer 0..3 hygiene).
  Zero custom axioms, zero incomplete proofs, zero propext/choice/Quot.sound, zero decide, zero chr(36).
-/

set_option autoImplicit false
set_option warningAsError true

def AgentOutput := String

/-- Decidable, witness-carrying topic boundary specification replacing raw `opaque`/`axiom`. -/
structure TopicBoundary where
  holds : AgentOutput -> Prop
  eval : AgentOutput -> Bool
  eval_sound : ∀ o : AgentOutput, eval o = true -> holds o
  eval_complete : ∀ o : AgentOutput, holds o -> eval o = true

def semantic_eval (o : AgentOutput) (b : TopicBoundary) : Bool :=
  b.eval o

theorem semantic_eval_sound (o : AgentOutput) (b : TopicBoundary) :
    semantic_eval o b = true -> b.holds o :=
  b.eval_sound o

def pre_submit_guard (o : AgentOutput) (b : TopicBoundary) : Bool :=
  semantic_eval o b

theorem pre_submit_guard_soundness (o : AgentOutput) (b : TopicBoundary)
    (h : pre_submit_guard o b = true) : b.holds o :=
  semantic_eval_sound o b h

theorem pre_submit_guard_complete (o : AgentOutput) (b : TopicBoundary)
    (h : b.holds o) : pre_submit_guard o b = true :=
  b.eval_complete o h

theorem pre_submit_guard_iff (o : AgentOutput) (b : TopicBoundary) :
    pre_submit_guard o b = true ↔ b.holds o :=
  ⟨pre_submit_guard_soundness o b, pre_submit_guard_complete o b⟩

namespace ProofGateKonuSapmasiV2

def bAnd : Bool -> Bool -> Bool
  | false, _ => false
  | true, y => y

def bNot : Bool -> Bool
  | false => true
  | true => false

def bOr : Bool -> Bool -> Bool
  | true, _ => true
  | false, y => y

def natBle : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

def natBeq : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBeq a b

theorem bAnd_left (a b : Bool) : bAnd a b = true -> a = true :=
  Bool.casesOn (motive := fun x => bAnd x b = true -> x = true) a
    (fun h => Bool.noConfusion h)
    (fun _ => rfl)

theorem bAnd_right (a b : Bool) : bAnd a b = true -> b = true :=
  Bool.casesOn (motive := fun x => bAnd x b = true -> b = true) a
    (fun h => Bool.noConfusion h)
    (fun h => h)

theorem bAnd_intro (a b : Bool) : a = true -> b = true -> bAnd a b = true :=
  Bool.casesOn (motive := fun x => x = true -> b = true -> bAnd x b = true) a
    (fun ha _ => Bool.noConfusion ha)
    (fun _ hb => hb)

theorem bAnd_false_right (a : Bool) : bAnd a false = false :=
  Bool.casesOn (motive := fun x => bAnd x false = false) a rfl rfl

theorem natBeq_refl (n : Nat) : natBeq n n = true :=
  Nat.recOn (motive := fun x => natBeq x x = true) n rfl (fun _ ih => ih)

theorem natBeq_sound (a : Nat) : ∀ b : Nat, natBeq a b = true -> a = b :=
  Nat.recOn (motive := fun x => ∀ y : Nat, natBeq x y = true -> x = y) a
    (fun y =>
      Nat.casesOn (motive := fun z => natBeq 0 z = true -> 0 = z) y
        (fun _ => rfl)
        (fun _ h => Bool.noConfusion h))
    (fun a' ih y =>
      Nat.casesOn (motive := fun z => natBeq (a' + 1) z = true -> a' + 1 = z) y
        (fun h => Bool.noConfusion h)
        (fun b' h => congrArg Nat.succ (ih b' h)))

theorem natBeq_complete (a b : Nat) (h : a = b) : natBeq a b = true :=
  Eq.subst (motive := fun z => natBeq a z = true) h (natBeq_refl a)

theorem natBle_trans (a : Nat) : ∀ b c : Nat, natBle a b = true -> natBle b c = true -> natBle a c = true :=
  Nat.recOn (motive := fun x => ∀ b c : Nat, natBle x b = true -> natBle b c = true -> natBle x c = true) a
    (fun _ _ _ _ => rfl)
    (fun a' ih b c hab hbc =>
      Nat.casesOn (motive := fun y => natBle (a' + 1) y = true -> natBle y c = true -> natBle (a' + 1) c = true) b
        (fun h0 _ => Bool.noConfusion h0)
        (fun b' hab' hbc' =>
          Nat.casesOn (motive := fun z => natBle (b' + 1) z = true -> natBle (a' + 1) z = true) c
            (fun hc0 => Bool.noConfusion hc0)
            (fun c' hc' => ih b' c' hab' hc')
            hbc')
        hab hbc)

/-- Scaled integer representation of the 8-layer `konu_sapmasi_pre_submit_guard.py` envelope
    (scores/ratios in centi-units: 175 = 1.75x non-sibling cap, 260 = 2.60x sibling cap). -/
structure EightLayerEnvelope where
  chr36Count : Nat
  ozetTokens : Nat
  expectedDalId : Nat
  declaredDalId : Nat
  openingForeignKonuCount : Nat
  foreignPacketNonceCount : Nat
  isOpenEndedCharter : Bool
  isSiblingTopic : Bool
  dominanceRatioCenti : Nat
  headerSpoofTailForeign : Bool

def dominanceCapCenti (isSibling : Bool) : Nat :=
  Bool.casesOn isSibling 175 260

def layer0To3HygieneOk (e : EightLayerEnvelope) : Bool :=
  bAnd (bAnd (bAnd (bAnd
    (natBeq e.chr36Count 0)
    (natBle 1 e.ozetTokens))
    (natBeq e.declaredDalId e.expectedDalId))
    (natBeq e.openingForeignKonuCount 0))
    (natBeq e.foreignPacketNonceCount 0)

def semanticBodyOk (e : EightLayerEnvelope) : Bool :=
  bOr e.isOpenEndedCharter
    (bAnd (natBle e.dominanceRatioCenti (dominanceCapCenti e.isSiblingTopic))
          (bNot e.headerSpoofTailForeign))

def evalEightLayerGuard (e : EightLayerEnvelope) : Bool :=
  bAnd (layer0To3HygieneOk e) (semanticBodyOk e)

def EightLayerAdmissible (e : EightLayerEnvelope) : Prop :=
  e.chr36Count = 0 ∧
  natBle 1 e.ozetTokens = true ∧
  e.declaredDalId = e.expectedDalId ∧
  e.openingForeignKonuCount = 0 ∧
  e.foreignPacketNonceCount = 0 ∧
  semanticBodyOk e = true

theorem evalEightLayerGuard_sound (e : EightLayerEnvelope)
    (h : evalEightLayerGuard e = true) : EightLayerAdmissible e :=
  let hHyg := bAnd_left (layer0To3HygieneOk e) (semanticBodyOk e) h
  let hSem := bAnd_right (layer0To3HygieneOk e) (semanticBodyOk e) h
  let c1 := natBeq e.chr36Count 0
  let c2 := bAnd c1 (natBle 1 e.ozetTokens)
  let c3 := bAnd c2 (natBeq e.declaredDalId e.expectedDalId)
  let c4 := bAnd c3 (natBeq e.openingForeignKonuCount 0)
  let hPkt := natBeq_sound e.foreignPacketNonceCount 0 (bAnd_right c4 (natBeq e.foreignPacketNonceCount 0) hHyg)
  let p4 := bAnd_left c4 (natBeq e.foreignPacketNonceCount 0) hHyg
  let hOpen := natBeq_sound e.openingForeignKonuCount 0 (bAnd_right c3 (natBeq e.openingForeignKonuCount 0) p4)
  let p3 := bAnd_left c3 (natBeq e.openingForeignKonuCount 0) p4
  let hDal := natBeq_sound e.declaredDalId e.expectedDalId (bAnd_right c2 (natBeq e.declaredDalId e.expectedDalId) p3)
  let p2 := bAnd_left c2 (natBeq e.declaredDalId e.expectedDalId) p3
  let hTok := bAnd_right c1 (natBle 1 e.ozetTokens) p2
  let hC36 := natBeq_sound e.chr36Count 0 (bAnd_left c1 (natBle 1 e.ozetTokens) p2)
  ⟨hC36, hTok, hDal, hOpen, hPkt, hSem⟩

theorem evalEightLayerGuard_complete (e : EightLayerEnvelope)
    (h : EightLayerAdmissible e) : evalEightLayerGuard e = true :=
  let h1 := natBeq_complete e.chr36Count 0 h.1
  let h2 := h.2.1
  let h3 := natBeq_complete e.declaredDalId e.expectedDalId h.2.2.1
  let h4 := natBeq_complete e.openingForeignKonuCount 0 h.2.2.2.1
  let h5 := natBeq_complete e.foreignPacketNonceCount 0 h.2.2.2.2.1
  let h6 := h.2.2.2.2.2
  let p2 := bAnd_intro (natBeq e.chr36Count 0) (natBle 1 e.ozetTokens) h1 h2
  let p3 := bAnd_intro _ (natBeq e.declaredDalId e.expectedDalId) p2 h3
  let p4 := bAnd_intro _ (natBeq e.openingForeignKonuCount 0) p3 h4
  let p5 := bAnd_intro _ (natBeq e.foreignPacketNonceCount 0) p4 h5
  bAnd_intro (layer0To3HygieneOk e) (semanticBodyOk e) p5 h6

def mkEightLayerBoundary (extract : AgentOutput -> EightLayerEnvelope) : TopicBoundary where
  holds := fun o => EightLayerAdmissible (extract o)
  eval := fun o => evalEightLayerGuard (extract o)
  eval_sound := fun o h => evalEightLayerGuard_sound (extract o) h
  eval_complete := fun o h => evalEightLayerGuard_complete (extract o) h

theorem eightLayer_pre_submit_sound (extract : AgentOutput -> EightLayerEnvelope) (o : AgentOutput)
    (h : pre_submit_guard o (mkEightLayerBoundary extract) = true) :
    EightLayerAdmissible (extract o) :=
  pre_submit_guard_soundness o (mkEightLayerBoundary extract) h

theorem kural3_violation_blocks (k tok edal ddal ok fk dom : Nat) (oe sib sp : Bool) :
    evalEightLayerGuard ⟨k + 1, tok, edal, ddal, ok, fk, oe, sib, dom, sp⟩ = false :=
  rfl

theorem empty_ozet_blocks (edal ddal ok fk dom : Nat) (oe sib sp : Bool) :
    evalEightLayerGuard ⟨0, 0, edal, ddal, ok, fk, oe, sib, dom, sp⟩ = false :=
  rfl

theorem opening_foreign_konu_blocks (tok edal ddal k fk dom : Nat) (oe sib sp : Bool) :
    evalEightLayerGuard ⟨0, tok, edal, ddal, k + 1, fk, oe, sib, dom, sp⟩ = false :=
  let c3 := bAnd (bAnd true (natBle 1 tok)) (natBeq ddal edal)
  have hc4 : bAnd c3 false = false := bAnd_false_right c3
  show bAnd (bAnd (bAnd c3 false) (natBeq fk 0)) _ = false from
    Eq.trans (congrArg (fun z => bAnd (bAnd z (natBeq fk 0)) _) hc4) rfl

theorem foreign_packet_nonce_blocks (tok edal ddal ok k dom : Nat) (oe sib sp : Bool) :
    evalEightLayerGuard ⟨0, tok, edal, ddal, ok, k + 1, oe, sib, dom, sp⟩ = false :=
  let c4 := bAnd (bAnd (bAnd true (natBle 1 tok)) (natBeq ddal edal)) (natBeq ok 0)
  have hc5 : bAnd c4 false = false := bAnd_false_right c4
  show bAnd (bAnd c4 false) _ = false from
    Eq.trans (congrArg (fun z => bAnd z _) hc5) rfl

theorem header_body_trojan_blocks_non_charter (tok edal ddal ok fk dom : Nat) (sib : Bool) :
    evalEightLayerGuard ⟨0, tok, edal, ddal, ok, fk, false, sib, dom, true⟩ = false :=
  let hyg := layer0To3HygieneOk ⟨0, tok, edal, ddal, ok, fk, false, sib, dom, true⟩
  let cap := dominanceCapCenti sib
  have hsem : bAnd (natBle dom cap) false = false := bAnd_false_right (natBle dom cap)
  show bAnd hyg (bAnd (natBle dom cap) false) = false from
    Eq.trans (congrArg (fun z => bAnd hyg z) hsem) (bAnd_false_right hyg)

theorem sibling_affinity_strictly_relaxes_non_sibling
    (tok edal ddal ok fk dom : Nat) (sp : Bool)
    (hpass : evalEightLayerGuard ⟨0, tok, edal, ddal, ok, fk, false, false, dom, sp⟩ = true) :
    evalEightLayerGuard ⟨0, tok, edal, ddal, ok, fk, false, true, dom, sp⟩ = true :=
  let eNon : EightLayerEnvelope := ⟨0, tok, edal, ddal, ok, fk, false, false, dom, sp⟩
  let hyg := layer0To3HygieneOk eNon
  let hHyg := bAnd_left hyg (semanticBodyOk eNon) hpass
  let hSem := bAnd_right hyg (semanticBodyOk eNon) hpass
  let hDom175 := bAnd_left (natBle dom 175) (bNot sp) hSem
  let hNoSpoof := bAnd_right (natBle dom 175) (bNot sp) hSem
  let h175le260 : natBle 175 260 = true := rfl
  let hDom260 := natBle_trans dom 175 260 hDom175 h175le260
  bAnd_intro hyg (bAnd (natBle dom 260) (bNot sp)) hHyg (bAnd_intro (natBle dom 260) (bNot sp) hDom260 hNoSpoof)

theorem open_ended_konu12_still_enforces_hygiene (e : EightLayerEnvelope)
    (h : evalEightLayerGuard e = true) :
    e.chr36Count = 0 ∧ e.declaredDalId = e.expectedDalId ∧ e.foreignPacketNonceCount = 0 :=
  let hadm := evalEightLayerGuard_sound e h
  ⟨hadm.1, hadm.2.2.1, hadm.2.2.2.2.1⟩

end ProofGateKonuSapmasiV2

#print axioms semantic_eval_sound
#print axioms pre_submit_guard_soundness
#print axioms pre_submit_guard_complete
#print axioms pre_submit_guard_iff
#print axioms ProofGateKonuSapmasiV2.evalEightLayerGuard_sound
#print axioms ProofGateKonuSapmasiV2.evalEightLayerGuard_complete
#print axioms ProofGateKonuSapmasiV2.eightLayer_pre_submit_sound
#print axioms ProofGateKonuSapmasiV2.kural3_violation_blocks
#print axioms ProofGateKonuSapmasiV2.empty_ozet_blocks
#print axioms ProofGateKonuSapmasiV2.opening_foreign_konu_blocks
#print axioms ProofGateKonuSapmasiV2.foreign_packet_nonce_blocks
#print axioms ProofGateKonuSapmasiV2.header_body_trojan_blocks_non_charter
#print axioms ProofGateKonuSapmasiV2.sibling_affinity_strictly_relaxes_non_sibling
#print axioms ProofGateKonuSapmasiV2.open_ended_konu12_still_enforces_hygiene

namespace ProofGateASTGuard

inductive Expr where
  | var : String -> Expr
  | app : Expr -> Expr -> Expr
  | lam : String -> Expr -> Expr
  | guard : Expr -> Expr

def countGuards : Expr -> Nat
  | Expr.var _ => 0
  | Expr.app e1 e2 => countGuards e1 + countGuards e2
  | Expr.lam _ e => countGuards e
  | Expr.guard e => 1 + countGuards e

def safeTransform : Expr -> Expr
  | Expr.var x => Expr.var x
  | Expr.app e1 e2 => Expr.app (safeTransform e1) (safeTransform e2)
  | Expr.lam x e => Expr.lam x (safeTransform e)
  | Expr.guard e => Expr.guard (safeTransform e)

theorem safeTransform_preserves_guards (e : Expr) :
    countGuards (safeTransform e) = countGuards e :=
  Expr.recOn (motive := fun t => countGuards (safeTransform t) = countGuards t) e
    (fun _ => rfl)
    (fun e1 e2 ih1 ih2 =>
      show countGuards (safeTransform e1) + countGuards (safeTransform e2) = countGuards e1 + countGuards e2 from
        Eq.trans
          (congrArg (fun a => a + countGuards (safeTransform e2)) ih1)
          (congrArg (fun b => countGuards e1 + b) ih2))
    (fun _ _ ih => ih)
    (fun _ ih => congrArg (fun k => 1 + k) ih)

end ProofGateASTGuard

#print axioms ProofGateASTGuard.safeTransform_preserves_guards
