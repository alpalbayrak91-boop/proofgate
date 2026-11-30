set_option autoImplicit false

namespace ProofGateMerkleEd25519

abbrev Digest := List Nat

def leafTag : Nat := 0
def nodeTag : Nat := 1

def leafPreimage (payload : List Nat) : List Nat :=
  leafTag :: payload

def nodePreimage (l r : Digest) : List Nat :=
  nodeTag :: (l ++ r)

def CollisionFree (H : List Nat → Digest) : Prop :=
  ∀ x y : List Nat, H x = H y → x = y

def FixedLen (H : List Nat → Digest) (len : Nat) : Prop :=
  ∀ x : List Nat, (H x).length = len

theorem list_append_eq_of_length_eq {α : Type} :
    ∀ {l1 l2 r1 r2 : List α},
      l1.length = l2.length → l1 ++ r1 = l2 ++ r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by cases hlen
  | [], _ :: _, _, _, hlen, _ => by cases hlen
  | a :: as, b :: bs, r1, r2, hlen, h => by
      injection h with hab htail
      injection hlen with hlen'
      have ⟨hl, hr⟩ := list_append_eq_of_length_eq hlen' htail
      exact ⟨by rw [hab, hl], hr⟩

/-- Theorem 1: RFC 6962 / RFC 9162 domain separation prevents leaf/internal second-preimage confusion. -/
theorem domain_separation_sound
    (H : List Nat → Digest) (hCF : CollisionFree H)
    (payload : List Nat) (l r : Digest) :
    H (leafPreimage payload) ≠ H (nodePreimage l r) := by
  intro heq
  have hpre : leafPreimage payload = nodePreimage l r := hCF _ _ heq
  unfold leafPreimage nodePreimage leafTag nodeTag at hpre
  cases hpre

/-- Theorem 2: Fixed-length collision-free internal node hashing is injective in both children. -/
theorem node_hash_injective_fixed_len
    (H : List Nat → Digest) (hCF : CollisionFree H)
    (l1 l2 r1 r2 : Digest) (hlen : l1.length = l2.length)
    (heq : H (nodePreimage l1 r1) = H (nodePreimage l2 r2)) :
    l1 = l2 ∧ r1 = r2 := by
  have hpre : nodePreimage l1 r1 = nodePreimage l2 r2 := hCF _ _ heq
  unfold nodePreimage at hpre
  injection hpre with _ happ
  exact list_append_eq_of_length_eq hlen happ

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

structure ProofStep where
  side : Side
  sibling : Digest
  deriving DecidableEq, Repr

inductive MerkleTree where
  | leaf (payload : List Nat)
  | node (l r : MerkleTree)
  deriving Repr

def MerkleTree.root (H : List Nat → Digest) : MerkleTree → Digest
  | .leaf payload => H (leafPreimage payload)
  | .node l r => H (nodePreimage (l.root H) (r.root H))

def evalPath (H : List Nat → Digest) : Digest → List ProofStep → Digest
  | acc, [] => acc
  | acc, step :: rest =>
      let next := match step.side with
        | .right => H (nodePreimage acc step.sibling)
        | .left  => H (nodePreimage step.sibling acc)
      evalPath H next rest

def verifyInclusion (H : List Nat → Digest) (payload : List Nat)
    (path : List ProofStep) (expectedRoot : Digest) : Prop :=
  evalPath H (H (leafPreimage payload)) path = expectedRoot

/-- Theorem 3: Path evaluation composes cleanly under list append. -/
theorem merkle_path_append (H : List Nat → Digest) (acc : Digest)
    (p1 p2 : List ProofStep) :
    evalPath H acc (p1 ++ p2) = evalPath H (evalPath H acc p1) p2 := by
  induction p1 generalizing acc with
  | nil => rfl
  | cons step rest ih =>
      simp [evalPath, ih]

inductive TreePos where
  | here
  | goLeft (p : TreePos)
  | goRight (p : TreePos)
  deriving DecidableEq, Repr

def getLeaf? : MerkleTree → TreePos → Option (List Nat)
  | .leaf payload, .here => some payload
  | .node l _, .goLeft p => getLeaf? l p
  | .node _ r, .goRight p => getLeaf? r p
  | _, _ => none

def buildPath? (H : List Nat → Digest) : MerkleTree → TreePos → Option (List ProofStep)
  | .leaf _, .here => some []
  | .node l r, .goLeft p =>
      match buildPath? H l p with
      | some sub => some (sub ++ [{ side := .right, sibling := r.root H }])
      | none => none
  | .node l r, .goRight p =>
      match buildPath? H r p with
      | some sub => some (sub ++ [{ side := .left, sibling := l.root H }])
      | none => none
  | _, _ => none

/-- Theorem 4: Universal Merkle inclusion completeness for any tree and valid leaf position. -/
theorem merkle_leaf_completeness (H : List Nat → Digest) :
    ∀ (t : MerkleTree) (pos : TreePos) (payload : List Nat) (path : List ProofStep),
      getLeaf? t pos = some payload →
      buildPath? H t pos = some path →
      verifyInclusion H payload path (t.root H)
  | .leaf p, .here, payload, path, hleaf, hpath => by
      injection hleaf with hp
      injection hpath with hpa
      subst hp
      subst hpa
      rfl
  | .node l r, .goLeft p, payload, path, hleaf, hpath => by
      simp only [getLeaf?] at hleaf
      simp only [buildPath?] at hpath
      cases hsub : buildPath? H l p with
      | none => simp [hsub] at hpath
      | some sub =>
          simp [hsub] at hpath
          subst hpath
          have ih := merkle_leaf_completeness H l p payload sub hleaf hsub
          unfold verifyInclusion at ih ⊢
          rw [merkle_path_append, ih]
          rfl
  | .node l r, .goRight p, payload, path, hleaf, hpath => by
      simp only [getLeaf?] at hleaf
      simp only [buildPath?] at hpath
      cases hsub : buildPath? H r p with
      | none => simp [hsub] at hpath
      | some sub =>
          simp [hsub] at hpath
          subst hpath
          have ih := merkle_leaf_completeness H r p payload sub hleaf hsub
          unfold verifyInclusion at ih ⊢
          rw [merkle_path_append, ih]
          rfl
  | .leaf _, .goLeft _, _, _, hleaf, _ => by cases hleaf
  | .leaf _, .goRight _, _, _, hleaf, _ => by cases hleaf
  | .node _ _, .here, _, _, hleaf, _ => by cases hleaf

def PathWellFormed (len : Nat) (path : List ProofStep) : Prop :=
  ∀ step, step ∈ path → step.sibling.length = len

theorem evalPath_injective_acc
    (H : List Nat → Digest) (hCF : CollisionFree H) (len : Nat) (hLen : FixedLen H len) :
    ∀ (path : List ProofStep) (a1 a2 : Digest),
      a1.length = len →
      a2.length = len →
      PathWellFormed len path →
      evalPath H a1 path = evalPath H a2 path →
      a1 = a2
  | [], a1, a2, _, _, _, heq => heq
  | step :: rest, a1, a2, ha1, ha2, hwf, heq => by
      have hrestWf : PathWellFormed len rest := fun s hs => hwf s (List.Mem.tail _ hs)
      cases hside : step.side with
      | right =>
          simp only [evalPath, hside] at heq
          have hnext : H (nodePreimage a1 step.sibling) = H (nodePreimage a2 step.sibling) :=
            evalPath_injective_acc H hCF len hLen rest _ _ (hLen _) (hLen _) hrestWf heq
          have ⟨h1, _⟩ := node_hash_injective_fixed_len H hCF a1 a2 step.sibling step.sibling
            (ha1.trans ha2.symm) hnext
          exact h1
      | left =>
          simp only [evalPath, hside] at heq
          have hnext : H (nodePreimage step.sibling a1) = H (nodePreimage step.sibling a2) :=
            evalPath_injective_acc H hCF len hLen rest _ _ (hLen _) (hLen _) hrestWf heq
          have ⟨_, h2⟩ := node_hash_injective_fixed_len H hCF step.sibling step.sibling a1 a2
            rfl hnext
          exact h2

/-- Theorem 5: Universal Merkle inclusion path soundness (binding) under collision-free 32-byte SHA-256. -/
theorem merkle_path_soundness_binding
    (H : List Nat → Digest) (hCF : CollisionFree H) (hLen : FixedLen H 32)
    (path : List ProofStep) (hwf : PathWellFormed 32 path)
    (p1 p2 : List Nat) (root : Digest)
    (h1 : verifyInclusion H p1 path root)
    (h2 : verifyInclusion H p2 path root) :
    p1 = p2 := by
  unfold verifyInclusion at h1 h2
  have hleafEq : H (leafPreimage p1) = H (leafPreimage p2) :=
    evalPath_injective_acc H hCF 32 hLen path _ _ (hLen _) (hLen _) hwf (h1.trans h2.symm)
  have hpre : leafPreimage p1 = leafPreimage p2 := hCF _ _ hleafEq
  unfold leafPreimage at hpre
  injection hpre

/-- Theorem 6: Any sibling tamper at the head of a well-formed path changes the computed root. -/
theorem merkle_sibling_tamper_breaks_root
    (H : List Nat → Digest) (hCF : CollisionFree H) (hLen : FixedLen H 32)
    (acc s1 s2 : Digest) (d : Side) (rest : List ProofStep)
    (hs1 : s1.length = 32) (hs2 : s2.length = 32)
    (hwf : PathWellFormed 32 rest) (hne : s1 ≠ s2) :
    evalPath H acc ({ side := d, sibling := s1 } :: rest) ≠
    evalPath H acc ({ side := d, sibling := s2 } :: rest) := by
  intro heq
  cases d with
  | right =>
      simp only [evalPath] at heq
      have hnext : H (nodePreimage acc s1) = H (nodePreimage acc s2) :=
        evalPath_injective_acc H hCF 32 hLen rest _ _ (hLen _) (hLen _) hwf heq
      have ⟨_, hs⟩ := node_hash_injective_fixed_len H hCF acc acc s1 s2 rfl hnext
      exact hne hs
  | left =>
      simp only [evalPath] at heq
      have hnext : H (nodePreimage s1 acc) = H (nodePreimage s2 acc) :=
        evalPath_injective_acc H hCF 32 hLen rest _ _ (hLen _) (hLen _) hwf heq
      have ⟨hs, _⟩ := node_hash_injective_fixed_len H hCF s1 s2 acc acc (hs1.trans hs2.symm) hnext
      exact hne hs

/-! ## Ed25519 Verification & Strict RFC 8032 Guard Formalization -/

structure EdGroup (G : Type) where
  zero : G
  add : G → G → G
  smul : Nat → G → G
  add_comm : ∀ x y : G, add x y = add y x
  add_assoc : ∀ x y z : G, add (add x y) z = add x (add y z)
  smul_add : ∀ (a b : Nat) (P : G), smul (a + b) P = add (smul a P) (smul b P)
  smul_mul : ∀ (a b : Nat) (P : G), smul (a * b) P = smul a (smul b P)
  smul_zero_point : ∀ (k : Nat), smul k zero = zero

/-- RFC 8032 Ed25519 base point subgroup order L. -/
def Ed25519OrderL : Nat :=
  2 ^ 252 + 27742317777372353535851937790883648493

def canonicalS (s : Nat) : Prop :=
  s < Ed25519OrderL

def ed25519VerifyEq {G : Type} (grp : EdGroup G) (B A R : G) (s k : Nat) : Prop :=
  grp.smul s B = grp.add R (grp.smul k A)

def ed25519VerifyStrict {G : Type} (grp : EdGroup G) (B A R : G) (s k : Nat) : Prop :=
  A ≠ grp.zero ∧ canonicalS s ∧ ed25519VerifyEq grp B A R s k

/-- Theorem 7: Universal completeness of Ed25519 algebraic verification `[S]B = R + [k]A`. -/
theorem ed25519_honest_signature_completeness {G : Type} (grp : EdGroup G)
    (B : G) (a r k : Nat) :
    ed25519VerifyEq grp B (grp.smul a B) (grp.smul r B) (r + k * a) k := by
  unfold ed25519VerifyEq
  rw [grp.smul_add, grp.smul_mul]

/-- Theorem 8: RFC 8032 canonical scalar check rejects malleable signatures `S' = S + L`. -/
theorem ed25519_malleable_s_plus_L_rejected {G : Type} (grp : EdGroup G)
    (B A R : G) (s k : Nat) :
    ¬ ed25519VerifyStrict grp B A R (s + Ed25519OrderL) k := by
  intro ⟨_, hcan, _⟩
  unfold canonicalS at hcan
  exact Nat.not_lt.mpr (Nat.le_add_left Ed25519OrderL s) hcan

/-- Theorem 9: Strict Ed25519 guard rejects identity/small-order public key `A = 0`. -/
theorem ed25519_identity_pubkey_rejected {G : Type} (grp : EdGroup G)
    (B R : G) (s k : Nat) :
    ¬ ed25519VerifyStrict grp B grp.zero R s k := by
  intro ⟨hne, _, _⟩
  exact hne rfl

/-- Theorem 10: End-to-end Signed Tree Head + Merkle Inclusion Attestation Binding. -/
theorem signed_merkle_attestation_binding
    {PK Sig : Type}
    (H : List Nat → Digest) (hCF : CollisionFree H) (hLen : FixedLen H 32)
    (verifySTH : PK → Digest → Sig → Prop)
    (hSigBind : ∀ pk r1 r2 sig, verifySTH pk r1 sig → verifySTH pk r2 sig → r1 = r2)
    (pk : PK) (sig : Sig) (r1 r2 : Digest)
    (path : List ProofStep) (hwf : PathWellFormed 32 path)
    (payload1 payload2 : List Nat)
    (hSTH1 : verifySTH pk r1 sig) (hSTH2 : verifySTH pk r2 sig)
    (hInc1 : verifyInclusion H payload1 path r1)
    (hInc2 : verifyInclusion H payload2 path r2) :
    payload1 = payload2 := by
  have hr : r1 = r2 := hSigBind pk r1 r2 sig hSTH1 hSTH2
  subst hr
  exact merkle_path_soundness_binding H hCF hLen path hwf payload1 payload2 r1 hInc1 hInc2

#print axioms domain_separation_sound
#print axioms node_hash_injective_fixed_len
#print axioms merkle_path_append
#print axioms merkle_leaf_completeness
#print axioms merkle_path_soundness_binding
#print axioms merkle_sibling_tamper_breaks_root
#print axioms ed25519_honest_signature_completeness
#print axioms ed25519_malleable_s_plus_L_rejected
#print axioms ed25519_identity_pubkey_rejected
#print axioms signed_merkle_attestation_binding

end ProofGateMerkleEd25519
