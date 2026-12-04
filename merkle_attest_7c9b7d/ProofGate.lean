-- SPDX-License-Identifier: MIT
namespace ProofGate

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

structure ProofStep (H : Type) where
  side : Side
  sibling : H
  deriving DecidableEq, Repr

inductive MerkleTree (H : Type) where
  | leaf (h : H)
  | node (l r : MerkleTree H)
  deriving DecidableEq, Repr

def MerkleTree.root {H : Type} (combine : H → H → H) : MerkleTree H → H
  | .leaf h => h
  | .node l r => combine (l.root combine) (r.root combine)

def evalStep {H : Type} (combine : H → H → H) (acc : H) (step : ProofStep H) : H :=
  match step.side with
  | .left  => combine step.sibling acc
  | .right => combine acc step.sibling

def evalPath {H : Type} (combine : H → H → H) (leafHash : H) (path : List (ProofStep H)) : H :=
  path.foldl (evalStep combine) leafHash

inductive ValidPath {H : Type} (combine : H → H → H) :
    MerkleTree H → H → List (ProofStep H) → Prop where
  | leaf (h : H) : ValidPath combine (.leaf h) h []
  | goLeft {l r : MerkleTree H} {h : H} {p : List (ProofStep H)} :
      ValidPath combine l h p →
      ValidPath combine (.node l r) h (p ++ [⟨.right, r.root combine⟩])
  | goRight {l r : MerkleTree H} {h : H} {p : List (ProofStep H)} :
      ValidPath combine r h p →
      ValidPath combine (.node l r) h (p ++ [⟨.left, l.root combine⟩])

theorem merkle_path_root_eq {H : Type} (combine : H → H → H)
    {t : MerkleTree H} {h : H} {p : List (ProofStep H)}
    (hp : ValidPath combine t h p) :
    evalPath combine h p = t.root combine := by
  induction hp with
  | leaf h =>
    rfl
  | goLeft _ ih =>
    simp only [evalPath, List.foldl_append, List.foldl_cons, List.foldl_nil, evalStep, MerkleTree.root]
    unfold evalPath at ih
    rw [ih]
  | goRight _ ih =>
    simp only [evalPath, List.foldl_append, List.foldl_cons, List.foldl_nil, evalStep, MerkleTree.root]
    unfold evalPath at ih
    rw [ih]

def CollisionResistant {H : Type} (combine : H → H → H) : Prop :=
  ∀ a₁ b₁ a₂ b₂, combine a₁ b₁ = combine a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

theorem merkle_path_tamper_detect {H : Type} (combine : H → H → H)
    (hcr : CollisionResistant combine)
    {t : MerkleTree H} {h h' : H} {p : List (ProofStep H)}
    (hp : ValidPath combine t h p) (hne : h' ≠ h) :
    evalPath combine h' p ≠ t.root combine := by
  induction hp with
  | leaf h =>
    exact hne
  | goLeft _ ih =>
    intro heq
    simp only [evalPath, List.foldl_append, List.foldl_cons, List.foldl_nil, evalStep, MerkleTree.root] at heq
    have ⟨hleft, _⟩ := hcr _ _ _ _ heq
    exact ih hne hleft
  | goRight _ ih =>
    intro heq
    simp only [evalPath, List.foldl_append, List.foldl_cons, List.foldl_nil, evalStep, MerkleTree.root] at heq
    have ⟨_, hright⟩ := hcr _ _ _ _ heq
    exact ih hne hright

def threeArtifactTree {H : Type} (hWeights hManifest hPrompt : H) : MerkleTree H :=
  .node (.node (.leaf hWeights) (.leaf hManifest)) (.leaf hPrompt)

theorem weights_path_valid {H : Type} (combine : H → H → H) (w m p : H) :
    ValidPath combine (threeArtifactTree w m p) w [⟨.right, m⟩, ⟨.right, p⟩] := by
  have h1 : ValidPath combine (.node (.leaf w) (.leaf m)) w [⟨.right, m⟩] :=
    ValidPath.goLeft (r := .leaf m) (ValidPath.leaf (combine := combine) w)
  exact ValidPath.goLeft (r := .leaf p) h1

theorem manifest_path_valid {H : Type} (combine : H → H → H) (w m p : H) :
    ValidPath combine (threeArtifactTree w m p) m [⟨.left, w⟩, ⟨.right, p⟩] := by
  have h1 : ValidPath combine (.node (.leaf w) (.leaf m)) m [⟨.left, w⟩] :=
    ValidPath.goRight (l := .leaf w) (ValidPath.leaf (combine := combine) m)
  exact ValidPath.goLeft (r := .leaf p) h1

theorem prompt_path_valid {H : Type} (combine : H → H → H) (w m p : H) :
    ValidPath combine (threeArtifactTree w m p) p [⟨.left, combine w m⟩] := by
  exact ValidPath.goRight (l := .node (.leaf w) (.leaf m)) (ValidPath.leaf (combine := combine) p)

theorem three_artifact_weights_root_eq {H : Type} (combine : H → H → H) (w m p : H) :
    evalPath combine w [⟨.right, m⟩, ⟨.right, p⟩] = (threeArtifactTree w m p).root combine :=
  merkle_path_root_eq combine (weights_path_valid combine w m p)

theorem three_artifact_manifest_root_eq {H : Type} (combine : H → H → H) (w m p : H) :
    evalPath combine m [⟨.left, w⟩, ⟨.right, p⟩] = (threeArtifactTree w m p).root combine :=
  merkle_path_root_eq combine (manifest_path_valid combine w m p)

theorem three_artifact_prompt_root_eq {H : Type} (combine : H → H → H) (w m p : H) :
    evalPath combine p [⟨.left, combine w m⟩] = (threeArtifactTree w m p).root combine :=
  merkle_path_root_eq combine (prompt_path_valid combine w m p)

def demoCombine (a b : String) : String :=
  s!"H01({a}|{b})"

def sampleWeights : String := "leaf_weights_sha256_demo"
def sampleManifest : String := "leaf_manifest_sha256_demo"
def samplePrompt : String := "leaf_prompt_sha256_demo"
def tamperedWeights : String := "leaf_weights_sha256_TAMPERED"

def sampleTree : MerkleTree String :=
  threeArtifactTree sampleWeights sampleManifest samplePrompt

def sampleRoot : String :=
  sampleTree.root demoCombine

def verifyPathBool {H : Type} [DecidableEq H]
    (combine : H → H → H) (leafHash : H) (path : List (ProofStep H)) (expectedRoot : H) : Bool :=
  evalPath combine leafHash path == expectedRoot

#eval verifyPathBool demoCombine sampleWeights [⟨.right, sampleManifest⟩, ⟨.right, samplePrompt⟩] sampleRoot
#eval verifyPathBool demoCombine sampleManifest [⟨.left, sampleWeights⟩, ⟨.right, samplePrompt⟩] sampleRoot
#eval verifyPathBool demoCombine samplePrompt [⟨.left, demoCombine sampleWeights sampleManifest⟩] sampleRoot
#eval verifyPathBool demoCombine tamperedWeights [⟨.right, sampleManifest⟩, ⟨.right, samplePrompt⟩] sampleRoot

#print axioms merkle_path_root_eq
#print axioms merkle_path_tamper_detect
#print axioms three_artifact_weights_root_eq
#print axioms three_artifact_manifest_root_eq
#print axioms three_artifact_prompt_root_eq

end ProofGate
