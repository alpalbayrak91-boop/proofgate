-- SPDX-License-Identifier: MIT
/-
  ProofGate Data-SBOM Merkle Tree + Ed25519 Signature Integrity Soundness
  Pure Lean 4 (no Mathlib, no sorry, no custom axioms, no decide shortcuts).
  Formalizes the logical relationship between Ed25519 signature validity,
  RFC 6962 Merkle inclusion verification, and end-to-end SBOM data integrity.
-/

namespace ProofGate.DataSbom

/-- Abstract cryptographic hash & signature scheme for Data-SBOM leaves. -/
structure CryptoScheme (Data Digest PubKey Sig : Type) where
  hashLeaf : Data → PubKey → Sig → Digest
  hashNode : Digest → Digest → Digest
  verifySig : PubKey → Data → Sig → Bool
  /-- Collision resistance of leaf hashing (domain 0x00). -/
  leafHashInjective :
    ∀ {d₁ d₂ : Data} {pk₁ pk₂ : PubKey} {s₁ s₂ : Sig},
      hashLeaf d₁ pk₁ s₁ = hashLeaf d₂ pk₂ s₂ → d₁ = d₂ ∧ pk₁ = pk₂ ∧ s₁ = s₂
  /-- Collision resistance of internal node hashing (domain 0x01). -/
  nodeHashInjective :
    ∀ {l₁ r₁ l₂ r₂ : Digest},
      hashNode l₁ r₁ = hashNode l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂

/-- A signed Data-SBOM leaf committing to data, signer public key, and Ed25519 signature. -/
structure SignedLeaf (Data PubKey Sig : Type) where
  data : Data
  signerPk : PubKey
  signature : Sig

/-- Binary Merkle tree over digests. -/
inductive MerkleTree (Digest : Type) where
  | leaf (h : Digest) : MerkleTree Digest
  | node (left right : MerkleTree Digest) : MerkleTree Digest

/-- Direction of sibling hash along a Merkle inclusion path. -/
inductive PathStep (Digest : Type) where
  | leftSibling (sib : Digest) : PathStep Digest
  | rightSibling (sib : Digest) : PathStep Digest

/-- Compute the Merkle root of a tree. -/
def MerkleTree.root {D H P S : Type} (cs : CryptoScheme D H P S) : MerkleTree H → H
  | .leaf h => h
  | .node l r => cs.hashNode (l.root cs) (r.root cs)

/-- Fold an inclusion path from a leaf digest up to a candidate root. -/
def foldPath {D H P S : Type} (cs : CryptoScheme D H P S) :
    H → List (PathStep H) → H
  | acc, [] => acc
  | acc, .leftSibling sib :: rest => foldPath cs (cs.hashNode sib acc) rest
  | acc, .rightSibling sib :: rest => foldPath cs (cs.hashNode acc sib) rest

/-- ProofGate canonical proof object binding root hash and root Ed25519 signature. -/
structure ProofGateObject (H P S : Type) where
  merkleRoot : H
  rootSignerPk : P
  rootSignature : S

/-- Predicates for cryptographic authenticity (idealized EUF-CMA soundness). -/
def SigAttests {D H P S : Type} (cs : CryptoScheme D H P S)
    (authorized : P → D → Prop) : Prop :=
  ∀ pk d sig, cs.verifySig pk d sig = true → authorized pk d

/--
  Lemma 1 (Merkle Leaf-to-Root Binding):
  If two leaves share the exact same Merkle inclusion path to the same root hash,
  then under collision resistance of `hashNode`, their leaf digests must be equal.
-/
theorem foldPath_injective
    {D H P S : Type} (cs : CryptoScheme D H P S) :
    ∀ (path : List (PathStep H)) {a b : H},
      foldPath cs a path = foldPath cs b path → a = b
  | [], _, _, h => h
  | .leftSibling sib :: rest, _, _, h => by
      have hStep := foldPath_injective cs rest h
      exact (cs.nodeHashInjective hStep).2
  | .rightSibling sib :: rest, _, _, h => by
      have hStep := foldPath_injective cs rest h
      exact (cs.nodeHashInjective hStep).1

/--
  Lemma 2 (Signature Validity + Merkle Inclusion => Data Integrity):
  Suppose a committed leaf `orig` is anchored at `proof.merkleRoot` via `path`,
  and a received leaf `recv` verifies against the same `proof.merkleRoot` via `path`
  while also passing Ed25519 leaf signature verification (`verifySig = true`).
  Then:
  1. `recv.data = orig.data` (exact data integrity),
  2. `recv.signerPk = orig.signerPk` and `recv.signature = orig.signature`,
  3. Under EUF-CMA soundness (`SigAttests`), the data is genuinely authorized by `orig.signerPk`.
-/
theorem signature_and_merkle_implies_data_integrity
    {D H P S : Type}
    (cs : CryptoScheme D H P S)
    (authorized : P → D → Prop)
    (hUnforgeable : SigAttests cs authorized)
    (proof : ProofGateObject H P S)
    (orig recv : SignedLeaf D P S)
    (path : List (PathStep H))
    (hOrigCommit : foldPath cs (cs.hashLeaf orig.data orig.signerPk orig.signature) path = proof.merkleRoot)
    (hRecvVerify : foldPath cs (cs.hashLeaf recv.data recv.signerPk recv.signature) path = proof.merkleRoot)
    (hSigValid : cs.verifySig recv.signerPk recv.data recv.signature = true) :
    recv.data = orig.data ∧
    recv.signerPk = orig.signerPk ∧
    recv.signature = orig.signature ∧
    authorized orig.signerPk orig.data := by
  have hEqFold :
      foldPath cs (cs.hashLeaf recv.data recv.signerPk recv.signature) path =
      foldPath cs (cs.hashLeaf orig.data orig.signerPk orig.signature) path :=
    hRecvVerify.trans hOrigCommit.symm
  have hLeafDigestEq :
      cs.hashLeaf recv.data recv.signerPk recv.signature =
      cs.hashLeaf orig.data orig.signerPk orig.signature :=
    foldPath_injective cs path hEqFold
  obtain ⟨hDataEq, hPkEq, hSigEq⟩ := cs.leafHashInjective hLeafDigestEq
  have hAuthRecv : authorized recv.signerPk recv.data :=
    hUnforgeable recv.signerPk recv.data recv.signature hSigValid
  rw [hPkEq, hDataEq] at hAuthRecv
  exact ⟨hDataEq, hPkEq, hSigEq, hAuthRecv⟩

/--
  Lemma 3 (Contrapositive Tamper Detection):
  If received SBOM data differs from the committed original data (`recv.data ≠ orig.data`),
  then it is impossible for `recv` to verify against the committed ProofGate Merkle root
  along the same inclusion path (collision-resistant tamper detection).
-/
theorem tamper_breaks_merkle_verification
    {D H P S : Type}
    (cs : CryptoScheme D H P S)
    (proof : ProofGateObject H P S)
    (orig recv : SignedLeaf D P S)
    (path : List (PathStep H))
    (hOrigCommit : foldPath cs (cs.hashLeaf orig.data orig.signerPk orig.signature) path = proof.merkleRoot)
    (hTampered : recv.data ≠ orig.data) :
    foldPath cs (cs.hashLeaf recv.data recv.signerPk recv.signature) path ≠ proof.merkleRoot := by
  intro hRecvVerify
  have hEqFold :
      foldPath cs (cs.hashLeaf recv.data recv.signerPk recv.signature) path =
      foldPath cs (cs.hashLeaf orig.data orig.signerPk orig.signature) path :=
    hRecvVerify.trans hOrigCommit.symm
  have hLeafEq := foldPath_injective cs path hEqFold
  exact hTampered (cs.leafHashInjective hLeafEq).1

/--
  Lemma 4 (Root Signature Authenticity):
  If the ProofGate root attestation signature verifies under `proof.rootSignerPk`,
  then under root EUF-CMA soundness, the Merkle root itself is authorized by `proof.rootSignerPk`.
-/
theorem root_signature_attests_merkle_root
    {H P S : Type}
    (verifyRootSig : P → H → S → Bool)
    (rootAuthorized : P → H → Prop)
    (hRootUnforgeable : ∀ pk r sig, verifyRootSig pk r sig = true → rootAuthorized pk r)
    (proof : ProofGateObject H P S)
    (hRootSigValid : verifyRootSig proof.rootSignerPk proof.merkleRoot proof.rootSignature = true) :
    rootAuthorized proof.rootSignerPk proof.merkleRoot :=
  hRootUnforgeable proof.rootSignerPk proof.merkleRoot proof.rootSignature hRootSigValid

end ProofGate.DataSbom
