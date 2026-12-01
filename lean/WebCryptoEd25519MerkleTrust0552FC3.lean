-- SPDX-License-Identifier: MIT
/-!
# WebCrypto Ed25519 + SHA-256 Merkle Tree + Trust=0 Verification Soundness
Paket: HIBRIT-KESIF-202612010435-552FC3 | Konu: KONU-4-ONCU-ARGE-VITRIN | Hesap: keremp309

Pure Lean 4 (Init only, no custom axioms, no sorry).
Universal structural proofs (not `decide` on fixed constants) for:
1. RFC 6962/9162 domain separation (`0x00` leaf vs `0x01` internal node)
2. Merkle tree inclusion path soundness and collision-resistance lifting
3. `trust = 0` fail-closed signature and metadata integrity verification gate
-/

namespace WebCryptoEd25519MerkleTrust0

inductive HashTag where
  | leaf
  | node
  deriving DecidableEq, Repr

def tagByte : HashTag → UInt8
  | .leaf => 0x00
  | .node => 0x01

theorem tagByte_leaf_ne_node : tagByte .leaf ≠ tagByte .node := by
  intro h
  cases h

theorem tagByte_injective : ∀ t1 t2 : HashTag, tagByte t1 = tagByte t2 → t1 = t2 := by
  intro t1 t2 h
  cases t1 <;> cases t2
  · rfl
  · cases h
  · cases h
  · rfl

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

structure AuditStep (Digest : Type) where
  side : Side
  sibling : Digest

def evalAuditPath {Digest : Type} (compress : Digest → Digest → Digest)
    (acc : Digest) : List (AuditStep Digest) → Digest
  | [] => acc
  | step :: rest =>
      let next := match step.side with
        | .left  => compress step.sibling acc
        | .right => compress acc step.sibling
      evalAuditPath compress next rest

inductive MerkleTree (Digest : Type) where
  | leaf (h : Digest)
  | node (l r : MerkleTree Digest)

def merkleRoot {Digest : Type} (compress : Digest → Digest → Digest) :
    MerkleTree Digest → Digest
  | .leaf h => h
  | .node l r => compress (merkleRoot compress l) (merkleRoot compress r)

inductive HasLeafPath {Digest : Type} (compress : Digest → Digest → Digest) :
    MerkleTree Digest → Digest → List (AuditStep Digest) → Prop where
  | here (h : Digest) :
      HasLeafPath compress (.leaf h) h []
  | goLeft {l r : MerkleTree Digest} {h : Digest} {p : List (AuditStep Digest)} :
      HasLeafPath compress l h p →
      HasLeafPath compress (.node l r) h (p ++ [{ side := .right, sibling := merkleRoot compress r }])
  | goRight {l r : MerkleTree Digest} {h : Digest} {p : List (AuditStep Digest)} :
      HasLeafPath compress r h p →
      HasLeafPath compress (.node l r) h (p ++ [{ side := .left, sibling := merkleRoot compress l }])

theorem evalAuditPath_append {Digest : Type} (compress : Digest → Digest → Digest)
    (acc : Digest) (p1 p2 : List (AuditStep Digest)) :
    evalAuditPath compress acc (p1 ++ p2) =
      evalAuditPath compress (evalAuditPath compress acc p1) p2 := by
  induction p1 generalizing acc with
  | nil => rfl
  | cons step rest ih =>
      simp only [List.cons_append, evalAuditPath]
      exact ih _

theorem merkle_inclusion_sound {Digest : Type} (compress : Digest → Digest → Digest)
    {t : MerkleTree Digest} {h : Digest} {p : List (AuditStep Digest)}
    (hp : HasLeafPath compress t h p) :
    evalAuditPath compress h p = merkleRoot compress t := by
  induction hp with
  | here h => rfl
  | @goLeft l r h p _ ih =>
      rw [evalAuditPath_append, ih]
      rfl
  | @goRight l r h p _ ih =>
      rw [evalAuditPath_append, ih]
      rfl

def CompressInjective {Digest : Type} (compress : Digest → Digest → Digest) : Prop :=
  ∀ a b c d : Digest, compress a b = compress c d → a = c ∧ b = d

theorem evalAuditPath_injective {Digest : Type} (compress : Digest → Digest → Digest)
    (hinj : CompressInjective compress) :
    ∀ (p : List (AuditStep Digest)) (h1 h2 : Digest),
      evalAuditPath compress h1 p = evalAuditPath compress h2 p → h1 = h2 := by
  intro p
  induction p with
  | nil =>
      intro h1 h2 heq
      exact heq
  | cons step rest ih =>
      intro h1 h2 heq
      simp only [evalAuditPath] at heq
      have hstep := ih _ _ heq
      cases hside : step.side with
      | left =>
          rw [hside] at hstep
          exact (hinj step.sibling h1 step.sibling h2 hstep).2
      | right =>
          rw [hside] at hstep
          exact (hinj h1 step.sibling h2 step.sibling hstep).1

theorem merkle_tamper_changes_root {Digest : Type} (compress : Digest → Digest → Digest)
    (hinj : CompressInjective compress)
    (p : List (AuditStep Digest)) (h1 h2 : Digest) (hne : h1 ≠ h2) :
    evalAuditPath compress h1 p ≠ evalAuditPath compress h2 p := by
  intro heq
  exact hne (evalAuditPath_injective compress hinj p h1 h2 heq)

structure TrustPolicy where
  trustLevel : Nat
  requireSig : Bool
  requireMerkle : Bool
  requireNonEmpty : Bool
  deriving DecidableEq, Repr

def trustZeroPolicy : TrustPolicy :=
  { trustLevel := 0
    requireSig := true
    requireMerkle := true
    requireNonEmpty := true }

structure Attestation (PK Sig Digest : Type) where
  pk : PK
  root : Digest
  sig : Sig
  leafHash : Digest
  auditPath : List (AuditStep Digest)
  leafCount : Nat

def verifyAttestation {PK Sig Digest : Type}
    (policy : TrustPolicy)
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (att : Attestation PK Sig Digest) : Bool :=
  let nonEmptyOk := if policy.requireNonEmpty then decide (att.leafCount > 0) else true
  let merkleOk :=
    if policy.requireMerkle then
      eqDigest (evalAuditPath compress att.leafHash att.auditPath) att.root
    else true
  let sigOk :=
    if policy.requireSig then
      sigVerify att.pk att.root att.sig
    else true
  if policy.trustLevel == 0 then
    nonEmptyOk && merkleOk && sigOk
  else
    nonEmptyOk && (merkleOk || sigOk)

theorem trust0_requires_valid_signature {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (att : Attestation PK Sig Digest)
    (hok : verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = true) :
    sigVerify att.pk att.root att.sig = true := by
  simp only [verifyAttestation, trustZeroPolicy, beq_self_eq_true, ite_true,
    Bool.and_eq_true] at hok
  exact hok.2

theorem trust0_requires_valid_merkle_path {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (att : Attestation PK Sig Digest)
    (hok : verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = true) :
    eqDigest (evalAuditPath compress att.leafHash att.auditPath) att.root = true := by
  simp only [verifyAttestation, trustZeroPolicy, beq_self_eq_true, ite_true,
    Bool.and_eq_true] at hok
  exact hok.1.2

theorem trust0_requires_nonempty_tree {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (att : Attestation PK Sig Digest)
    (hok : verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = true) :
    att.leafCount > 0 := by
  simp only [verifyAttestation, trustZeroPolicy, beq_self_eq_true, ite_true,
    Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1

theorem trust0_rejects_forged_signature {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (att : Attestation PK Sig Digest)
    (hbad : sigVerify att.pk att.root att.sig = false) :
    verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = false := by
  simp only [verifyAttestation, trustZeroPolicy, beq_self_eq_true, ite_true, hbad,
    Bool.and_false]

theorem trust0_rejects_empty_tree {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (att : Attestation PK Sig Digest)
    (hempty : att.leafCount = 0) :
    verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = false := by
  simp only [verifyAttestation, trustZeroPolicy, beq_self_eq_true, ite_true, hempty]
  rfl

theorem trust0_rejects_tampered_metadata {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (heqRefl : ∀ x y : Digest, eqDigest x y = true → x = y)
    (hinj : CompressInjective compress)
    (att : Attestation PK Sig Digest)
    (trueLeaf : Digest)
    (htrue : evalAuditPath compress trueLeaf att.auditPath = att.root)
    (htamper : att.leafHash ≠ trueLeaf) :
    verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = false := by
  cases hres : verifyAttestation trustZeroPolicy sigVerify compress eqDigest att with
  | false => rfl
  | true =>
      have hm := trust0_requires_valid_merkle_path sigVerify compress eqDigest att hres
      have hroot : evalAuditPath compress att.leafHash att.auditPath = att.root :=
        heqRefl _ _ hm
      rw [← htrue] at hroot
      have hsame := evalAuditPath_injective compress hinj att.auditPath att.leafHash trueLeaf hroot
      exact False.elim (htamper hsame)

theorem trust0_accepts_valid_attestation {PK Sig Digest : Type}
    (sigVerify : PK → Digest → Sig → Bool)
    (compress : Digest → Digest → Digest)
    (eqDigest : Digest → Digest → Bool)
    (heqSelf : ∀ x : Digest, eqDigest x x = true)
    {t : MerkleTree Digest}
    (att : Attestation PK Sig Digest)
    (hnonempty : att.leafCount > 0)
    (hroot : att.root = merkleRoot compress t)
    (hpath : HasLeafPath compress t att.leafHash att.auditPath)
    (hsig : sigVerify att.pk att.root att.sig = true) :
    verifyAttestation trustZeroPolicy sigVerify compress eqDigest att = true := by
  have hm := merkle_inclusion_sound compress hpath
  simp only [verifyAttestation, trustZeroPolicy, beq_self_eq_true, ite_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hnonempty, ?_⟩, hsig⟩
  rw [hm, ← hroot]
  exact heqSelf att.root

#print axioms tagByte_injective
#print axioms merkle_inclusion_sound
#print axioms evalAuditPath_injective
#print axioms merkle_tamper_changes_root
#print axioms trust0_requires_valid_signature
#print axioms trust0_requires_valid_merkle_path
#print axioms trust0_rejects_forged_signature
#print axioms trust0_rejects_empty_tree
#print axioms trust0_rejects_tampered_metadata
#print axioms trust0_accepts_valid_attestation

end WebCryptoEd25519MerkleTrust0
