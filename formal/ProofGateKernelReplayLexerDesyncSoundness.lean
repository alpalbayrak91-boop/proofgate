-- SPDX-License-Identifier: MIT
/-!
# ProofGate Kernel-Replay Lexer-Desync & Command-Prefix Soundness (Pure-Init Lean 4.36.0)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Formalizes the MASA-4 COI=0 referee audit of `BLG-2300EB41` (`replay_lean_kernel`):
1. Char-blind string stripping (`buggyScan`) enters string mode on `'"'`, masking live `axiom`
   declarations between paired `'"'` literals (`E4`), whereas Char-aware lexing (`canonicalScan`)
   preserves every live code token following a Char literal.
2. Line-anchor-only `axiom` detection misses command prefixes (`open ... in`, `@[simp]`,
   `variable ... in`, guillemet identifiers `E1, E2, E3, E5`), whereas reserved-keyword
   scanning over `canonicalScan` detects `Tok.kwAxiom` after every live prefix.
3. Non-inner-quote `#print axioms` parsing fails on primed/guillemet declaration names
   (`t'`, `«t'»`), whereas delimiter-anchored extraction recovers the exact axiom list.
4. Dual-layer native-trust checking (lexed source trust token OR `.olean` `_native.ax`
   constant-table symbol) blocks silent `decide +native` (`E6`) even without `#print axioms`.
5. Master soundness theorem (`hardenedReplayVerdict_accept_sound`): if the hardened replay
   gate returns `accept`, then `leanRc = 0`, `checkerRc = 0`, `unterminatedLexer = 0`,
   no live `kwAxiom`, `sorry`, source trust token, unsafe attribute, metaprogramming `addDecl`,
   or `.olean` `_native` auxiliary axiom exists, and every printed axiom belongs to
   `{propext, Classical.choice, Quot.sound}`.

Pure-Init Lean 4.36.0: zero `sorry`, zero `decide`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.KernelReplayHardening

inductive Tok where
  | charDquote : Tok
  | strLit     : Tok
  | comment    : Tok
  | newline    : Tok
  | prefixCmd  : Tok
  | kwAxiom    : Tok
  | benignId   : Tok

inductive AxiomTag where
  | propext         : AxiomTag
  | classicalChoice : AxiomTag
  | quotSound       : AxiomTag
  | incompleteTag   : AxiomTag
  | kernelTrust     : AxiomTag
  | customAxiom     : AxiomTag

inductive ReplayVerdict where
  | accept : ReplayVerdict
  | reject : ReplayVerdict

def isAllowedStandardAxiom : AxiomTag → Bool
  | AxiomTag.propext         => true
  | AxiomTag.classicalChoice => true
  | AxiomTag.quotSound       => true
  | _                        => false

def buggyScanAux : Bool → List Tok → List Tok
  | _,     []                     => []
  | false, Tok.charDquote :: rest => Tok.benignId :: buggyScanAux true rest
  | true,  Tok.charDquote :: rest => Tok.benignId :: buggyScanAux false rest
  | true,  Tok.newline    :: rest => Tok.newline  :: buggyScanAux true rest
  | true,  _              :: rest => buggyScanAux true rest
  | false, Tok.strLit     :: rest => buggyScanAux false rest
  | false, Tok.comment    :: rest => buggyScanAux false rest
  | false, t              :: rest => t :: buggyScanAux false rest

def buggyScan (xs : List Tok) : List Tok := buggyScanAux false xs

def canonicalScan : List Tok → List Tok
  | []                     => []
  | Tok.charDquote :: rest => Tok.benignId :: canonicalScan rest
  | Tok.strLit     :: rest => canonicalScan rest
  | Tok.comment    :: rest => canonicalScan rest
  | t              :: rest => t :: canonicalScan rest

def containsKwAxiom : List Tok → Bool
  | []                => false
  | Tok.kwAxiom :: _  => true
  | _           :: xs => containsKwAxiom xs

def lineAnchorAxiomAux : Bool → List Tok → Bool
  | _,    []                     => false
  | true, Tok.kwAxiom    :: _    => true
  | _,    Tok.newline    :: rest => lineAnchorAxiomAux true rest
  | _,    _              :: rest => lineAnchorAxiomAux false rest

def lineAnchorAxiom (xs : List Tok) : Bool := lineAnchorAxiomAux true xs

def e4Stream : List Tok :=
  [Tok.charDquote, Tok.newline, Tok.kwAxiom, Tok.newline, Tok.charDquote]

theorem buggy_stripper_desyncs_on_e4 :
    containsKwAxiom (buggyScan e4Stream) = false ∧
    containsKwAxiom (canonicalScan e4Stream) = true :=
  ⟨rfl, rfl⟩

theorem canonicalScan_preserves_after_charDquote (xs : List Tok) :
    containsKwAxiom (canonicalScan (Tok.charDquote :: xs)) = containsKwAxiom (canonicalScan xs) :=
  rfl

theorem containsKwAxiom_append_right (ys zs : List Tok)
    (hz : containsKwAxiom zs = true) :
    containsKwAxiom (ys ++ zs) = true := by
  induction ys with
  | nil => exact hz
  | cons y tl ih =>
    cases y with
    | charDquote => exact ih
    | strLit     => exact ih
    | comment    => exact ih
    | newline    => exact ih
    | prefixCmd  => exact ih
    | kwAxiom    => rfl
    | benignId   => exact ih

theorem canonicalScan_catches_prefixed_axiom (pfx rest : List Tok) :
    containsKwAxiom (canonicalScan (pfx ++ Tok.kwAxiom :: rest)) = true := by
  induction pfx with
  | nil => rfl
  | cons t tl ih =>
    cases t with
    | charDquote => exact ih
    | strLit     => exact ih
    | comment    => exact ih
    | newline    => exact ih
    | prefixCmd  => exact ih
    | kwAxiom    => rfl
    | benignId   => exact ih

theorem lineAnchor_blind_on_prefixed_axiom :
    lineAnchorAxiom [Tok.prefixCmd, Tok.kwAxiom] = false :=
  rfl

structure PrintAxiomsLine where
  hasInnerApostrophe : Bool
  axioms             : List AxiomTag

def legacyNoInnerQuoteParse (ln : PrintAxiomsLine) : Option (List AxiomTag) :=
  if ln.hasInnerApostrophe then none else some ln.axioms

def delimiterAnchoredParse (ln : PrintAxiomsLine) : Option (List AxiomTag) :=
  some ln.axioms

theorem primed_decl_evades_legacy_but_caught_by_anchored (axs : List AxiomTag) :
    legacyNoInnerQuoteParse { hasInnerApostrophe := true, axioms := axs } = none ∧
    delimiterAnchoredParse { hasInnerApostrophe := true, axioms := axs } = some axs :=
  ⟨rfl, rfl⟩

structure ReplayArtifact where
  leanRc             : Nat
  checkerRc          : Nat
  unterminatedLexer  : Nat
  tokens             : List Tok
  hasSorryToken      : Bool
  hasSourceTrustTok  : Bool
  hasUnsafeAttr      : Bool
  hasMetaprogAddDecl : Bool
  hasOleanNativeAux  : Bool
  printedAxioms      : List AxiomTag

def allPrintedAllowed : List AxiomTag → Bool
  | []      => true
  | a :: as => isAllowedStandardAxiom a && allPrintedAllowed as

theorem allPrintedAllowed_iff (axs : List AxiomTag) :
    allPrintedAllowed axs = true ↔ ∀ a, a ∈ axs → isAllowedStandardAxiom a = true := by
  induction axs with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; rfl
  | cons hd tl ih =>
    constructor
    · intro h a hmem
      have hand : isAllowedStandardAxiom hd = true ∧ allPrintedAllowed tl = true :=
        Bool.and_eq_true_iff.mp h
      cases hmem with
      | head => exact hand.1
      | tail _ hm => exact ih.mp hand.2 a hm
    · intro hall
      exact Bool.and_eq_true_iff.mpr
        ⟨hall hd (List.Mem.head tl), ih.mpr (fun a hm => hall a (List.Mem.tail hd hm))⟩

def hardenedGatePass (art : ReplayArtifact) : Bool :=
  (art.leanRc == 0) &&
  (art.checkerRc == 0) &&
  (art.unterminatedLexer == 0) &&
  !(containsKwAxiom (canonicalScan art.tokens)) &&
  !art.hasSorryToken &&
  !art.hasSourceTrustTok &&
  !art.hasUnsafeAttr &&
  !art.hasMetaprogAddDecl &&
  !art.hasOleanNativeAux &&
  allPrintedAllowed art.printedAxioms

def hardenedReplayVerdict (art : ReplayArtifact) : ReplayVerdict :=
  match hardenedGatePass art with
  | true  => ReplayVerdict.accept
  | false => ReplayVerdict.reject

theorem hardenedGatePass_eq_true_of_accept (art : ReplayArtifact)
    (hacc : hardenedReplayVerdict art = ReplayVerdict.accept) :
    hardenedGatePass art = true := by
  unfold hardenedReplayVerdict at hacc
  cases h : hardenedGatePass art with
  | true => rfl
  | false => rw [h] at hacc; cases hacc

theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true  => cases h

theorem hardenedReplayVerdict_accept_sound (art : ReplayArtifact)
    (hacc : hardenedReplayVerdict art = ReplayVerdict.accept) :
    art.leanRc = 0 ∧
    art.checkerRc = 0 ∧
    art.unterminatedLexer = 0 ∧
    containsKwAxiom (canonicalScan art.tokens) = false ∧
    art.hasSorryToken = false ∧
    art.hasSourceTrustTok = false ∧
    art.hasUnsafeAttr = false ∧
    art.hasMetaprogAddDecl = false ∧
    art.hasOleanNativeAux = false ∧
    (∀ a, a ∈ art.printedAxioms → isAllowedStandardAxiom a = true) := by
  have hp := hardenedGatePass_eq_true_of_accept art hacc
  unfold hardenedGatePass at hp
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h10⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h9⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h8⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h7⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h6⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h5⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h4⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp, h3⟩
  rcases Bool.and_eq_true_iff.mp hp with ⟨h1, h2⟩
  exact ⟨Nat.eq_of_beq_eq_true h1,
         Nat.eq_of_beq_eq_true h2,
         Nat.eq_of_beq_eq_true h3,
         eq_false_of_not_eq_true h4,
         eq_false_of_not_eq_true h5,
         eq_false_of_not_eq_true h6,
         eq_false_of_not_eq_true h7,
         eq_false_of_not_eq_true h8,
         eq_false_of_not_eq_true h9,
         (allPrintedAllowed_iff art.printedAxioms).mp h10⟩

theorem silent_decide_plus_native_rejected (art : ReplayArtifact)
    (ho : art.hasOleanNativeAux = true) :
    hardenedReplayVerdict art = ReplayVerdict.reject := by
  unfold hardenedReplayVerdict hardenedGatePass
  rw [ho]
  cases (art.leanRc == 0 &&
    art.checkerRc == 0 &&
    art.unterminatedLexer == 0 &&
    !containsKwAxiom (canonicalScan art.tokens) &&
    !art.hasSorryToken &&
    !art.hasSourceTrustTok &&
    !art.hasUnsafeAttr &&
    !art.hasMetaprogAddDecl) <;> rfl

theorem prefixed_or_char_masked_axiom_rejected (pfx rest : List Tok) (art : ReplayArtifact)
    (htok : art.tokens = pfx ++ Tok.kwAxiom :: rest) :
    hardenedReplayVerdict art = ReplayVerdict.reject := by
  unfold hardenedReplayVerdict hardenedGatePass
  rw [htok, canonicalScan_catches_prefixed_axiom]
  cases (art.leanRc == 0 && art.checkerRc == 0 && art.unterminatedLexer == 0) <;> rfl

#print axioms buggy_stripper_desyncs_on_e4
#print axioms canonicalScan_preserves_after_charDquote
#print axioms containsKwAxiom_append_right
#print axioms canonicalScan_catches_prefixed_axiom
#print axioms lineAnchor_blind_on_prefixed_axiom
#print axioms primed_decl_evades_legacy_but_caught_by_anchored
#print axioms allPrintedAllowed_iff
#print axioms eq_false_of_not_eq_true
#print axioms hardenedGatePass_eq_true_of_accept
#print axioms hardenedReplayVerdict_accept_sound
#print axioms silent_decide_plus_native_rejected
#print axioms prefixed_or_char_masked_axiom_rejected

end ProofGate.KernelReplayHardening
