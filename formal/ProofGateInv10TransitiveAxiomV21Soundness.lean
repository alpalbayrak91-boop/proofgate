set_option autoImplicit false
set_option warningAsError true

/-!
# ProofGate v2.1 INV-10 Transitive Axiom & SLSA/Merkle Gate Soundness

Pure-Init Lean 4.36.0 formalization (0 sorry, 0 Classical.choice, zero chr(36)).
-/

namespace ProofGate.Inv10V21

inductive AxiomKind where
  | propext
  | classicalChoice
  | quotSound
  | unprovedHole
  | compilerBoolTrust
  | compilerTrust
  | custom (tag : Nat)
  deriving DecidableEq, Repr

def isStandardAxiom : AxiomKind -> Bool
  | .propext => true
  | .classicalChoice => true
  | .quotSound => true
  | .unprovedHole => false
  | .compilerBoolTrust => false
  | .compilerTrust => false
  | .custom _ => false

def isCleanAxiomList (xs : List AxiomKind) : Bool :=
  xs.all isStandardAxiom

def collectTransitiveAxioms
    (adj : Nat -> List Nat)
    (direct : Nat -> List AxiomKind)
    (fuel : Nat)
    (node : Nat) : List AxiomKind :=
  match fuel with
  | 0 => direct node
  | fuel' + 1 =>
    direct node ++ (adj node).flatMap (collectTransitiveAxioms adj direct fuel')

def inv10GateAccept
    (adj : Nat -> List Nat)
    (direct : Nat -> List AxiomKind)
    (fuel : Nat)
    (root : Nat) : Bool :=
  isCleanAxiomList (collectTransitiveAxioms adj direct fuel root)

def v21ReleaseGateAccept
    (inv10Ok slsaMatch merkleMatch zeroChr36 : Bool) : Bool :=
  inv10Ok && slsaMatch && merkleMatch && zeroChr36

theorem standard_axioms_are_clean :
    isStandardAxiom .propext = true ∧
    isStandardAxiom .classicalChoice = true ∧
    isStandardAxiom .quotSound = true := by
  exact ⟨rfl, rfl, rfl⟩

theorem unproved_hole_axiom_rejected : isStandardAxiom .unprovedHole = false := by
  rfl

theorem compiler_trust_axioms_rejected :
    isStandardAxiom .compilerBoolTrust = false ∧
    isStandardAxiom .compilerTrust = false := by
  exact ⟨rfl, rfl⟩

theorem custom_axiom_rejected (tag : Nat) :
    isStandardAxiom (.custom tag) = false := by
  rfl

theorem clean_append_iff (xs ys : List AxiomKind) :
    isCleanAxiomList (xs ++ ys) = (isCleanAxiomList xs && isCleanAxiomList ys) := by
  unfold isCleanAxiomList
  exact List.all_append

theorem nonstandard_member_vetoes_list (xs : List AxiomKind) (ax : AxiomKind)
    (hmem : ax ∈ xs) (hbad : isStandardAxiom ax = false) :
    isCleanAxiomList xs = false := by
  unfold isCleanAxiomList
  cases h : xs.all isStandardAxiom with
  | false => rfl
  | true =>
    have htrue := List.all_eq_true.mp h ax hmem
    rw [hbad] at htrue
    contradiction

theorem direct_nonstandard_vetoes_inv10
    (adj : Nat -> List Nat)
    (direct : Nat -> List AxiomKind)
    (fuel root : Nat)
    (ax : AxiomKind)
    (hmem : ax ∈ direct root)
    (hbad : isStandardAxiom ax = false) :
    inv10GateAccept adj direct fuel root = false := by
  unfold inv10GateAccept
  cases fuel with
  | zero =>
    exact nonstandard_member_vetoes_list (direct root) ax hmem hbad
  | succ fuel' =>
    have hmem' : ax ∈ collectTransitiveAxioms adj direct (fuel' + 1) root := by
      simp [collectTransitiveAxioms, hmem]
    exact nonstandard_member_vetoes_list _ ax hmem' hbad

theorem child_nonstandard_vetoes_inv10
    (adj : Nat -> List Nat)
    (direct : Nat -> List AxiomKind)
    (fuel root child : Nat)
    (ax : AxiomKind)
    (hedge : child ∈ adj root)
    (hmem : ax ∈ collectTransitiveAxioms adj direct fuel child)
    (hbad : isStandardAxiom ax = false) :
    inv10GateAccept adj direct (fuel + 1) root = false := by
  unfold inv10GateAccept
  have hmem' : ax ∈ collectTransitiveAxioms adj direct (fuel + 1) root := by
    simp only [collectTransitiveAxioms, List.mem_append, List.mem_flatMap]
    right
    exact ⟨child, hedge, hmem⟩
  exact nonstandard_member_vetoes_list _ ax hmem' hbad

theorem v21_release_gate_failclosed_inv10
    (slsaMatch merkleMatch zeroChr36 : Bool) :
    v21ReleaseGateAccept false slsaMatch merkleMatch zeroChr36 = false := by
  rfl

theorem v21_release_gate_failclosed_slsa
    (inv10Ok merkleMatch zeroChr36 : Bool) :
    v21ReleaseGateAccept inv10Ok false merkleMatch zeroChr36 = false := by
  cases inv10Ok <;> rfl

theorem v21_release_gate_failclosed_merkle
    (inv10Ok slsaMatch zeroChr36 : Bool) :
    v21ReleaseGateAccept inv10Ok slsaMatch false zeroChr36 = false := by
  cases inv10Ok <;> cases slsaMatch <;> rfl

theorem v21_release_gate_failclosed_chr36
    (inv10Ok slsaMatch merkleMatch : Bool) :
    v21ReleaseGateAccept inv10Ok slsaMatch merkleMatch false = false := by
  cases inv10Ok <;> cases slsaMatch <;> cases merkleMatch <;> rfl

theorem v21_release_gate_accept_iff
    (inv10Ok slsaMatch merkleMatch zeroChr36 : Bool) :
    v21ReleaseGateAccept inv10Ok slsaMatch merkleMatch zeroChr36 = true ↔
      (inv10Ok = true ∧ slsaMatch = true ∧ merkleMatch = true ∧ zeroChr36 = true) := by
  cases inv10Ok <;> cases slsaMatch <;> cases merkleMatch <;> cases zeroChr36 <;> simp [v21ReleaseGateAccept]

#print axioms standard_axioms_are_clean
#print axioms unproved_hole_axiom_rejected
#print axioms compiler_trust_axioms_rejected
#print axioms custom_axiom_rejected
#print axioms clean_append_iff
#print axioms nonstandard_member_vetoes_list
#print axioms direct_nonstandard_vetoes_inv10
#print axioms child_nonstandard_vetoes_inv10
#print axioms v21_release_gate_failclosed_inv10
#print axioms v21_release_gate_failclosed_slsa
#print axioms v21_release_gate_failclosed_merkle
#print axioms v21_release_gate_failclosed_chr36
#print axioms v21_release_gate_accept_iff

end ProofGate.Inv10V21
