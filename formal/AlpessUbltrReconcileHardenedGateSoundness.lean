-- SPDX-License-Identifier: MIT
/-
  AlpessUbltrReconcileHardenedGateSoundness.lean
  Pure-Init Constructive Lean 4.36.0 Formal Verification for EYLEM-15365-12021350
  Topic: KONU-4-ONCU-ARGE-VITRIN x KONU-8-ALPESS-PLATFORM
  Target: alpess/alpess_ubltr_reconcile.py (_decode_and_guard_xml -> parse_xml_hardened,
          _extract_party_tax_id -> validate_party_tax_id, _guard_ubl_xsw_surface,
          _extract_sbdh_party_vkn, and build_canonical_escrow_split)
  Zero imports, zero incomplete proofs, zero custom axioms, zero Classical.choice.
  Currency Policy: Strictly integer micro_usd arithmetic (zero chr(36)).
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpessUbltrReconcileHardenedGate

/-- Boolean-reflective minimum avoiding `propext` from `Decidable` `if-then-else`. -/
def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem natMin_le_left (a b : Nat) : natMin a b <= a := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false =>
      have hGt : b < a := Nat.lt_of_not_le (fun hLe => by
        have hTrue : Nat.ble a b = true := Nat.ble_eq_true_of_le hLe
        rw [h] at hTrue
        contradiction)
      exact Nat.le_of_lt hGt

theorem natMin_eq_left {a b : Nat} (hLe : a <= b) : natMin a b = a := by
  unfold natMin
  rw [Nat.ble_eq_true_of_le hLe]

theorem addSubOfLe : ∀ {a b : Nat}, a <= b -> a + (b - a) = b
  | 0, b, _ => by
      rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => by
      have hPred : a <= b := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
      exact congrArg Nat.succ (addSubOfLe hPred)

/-- Canonical 5-bucket escrow allocation in integer micro_usd. -/
structure EscrowSplit where
  fee : Nat
  shortage : Nat
  sla : Nat
  reserve : Nat
  payout : Nat
  deriving Repr, DecidableEq

/-- Exact integer mirror of `build_canonical_escrow_split` in `alpess_ubltr_reconcile.py`. -/
def buildCanonicalSplit (escrow feeReq shortageReq slaReq reserveReq : Nat) : EscrowSplit :=
  let f := natMin escrow feeReq
  let rem1 := escrow - f
  let sh := natMin rem1 shortageReq
  let rem2 := rem1 - sh
  let sl := natMin rem2 slaReq
  let rem3 := rem2 - sl
  let rs := natMin rem3 reserveReq
  let payout := rem3 - rs
  { fee := f, shortage := sh, sla := sl, reserve := rs, payout := payout }

/-- THEOREM 1: Constructive proof of exact 5-way micro-USD escrow conservation (zero axioms). -/
theorem canonical_split_conserves_escrow
    (escrow feeReq shortageReq slaReq reserveReq : Nat) :
    let s := buildCanonicalSplit escrow feeReq shortageReq slaReq reserveReq
    s.fee + s.shortage + s.sla + s.reserve + s.payout = escrow := by
  dsimp [buildCanonicalSplit]
  let f := natMin escrow feeReq
  let rem1 := escrow - f
  let sh := natMin rem1 shortageReq
  let rem2 := rem1 - sh
  let sl := natMin rem2 slaReq
  let rem3 := rem2 - sl
  let rs := natMin rem3 reserveReq
  have h4 : rs + (rem3 - rs) = rem3 := addSubOfLe (natMin_le_left rem3 reserveReq)
  have h3 : sl + rem3 = rem2 := addSubOfLe (natMin_le_left rem2 slaReq)
  have h2 : sh + rem2 = rem1 := addSubOfLe (natMin_le_left rem1 shortageReq)
  have h1 : f + rem1 = escrow := addSubOfLe (natMin_le_left escrow feeReq)
  calc
    (((f + sh) + sl) + rs) + (rem3 - rs)
        = ((f + sh) + sl) + (rs + (rem3 - rs)) := Nat.add_assoc ((f + sh) + sl) rs (rem3 - rs)
    _   = ((f + sh) + sl) + rem3 := congrArg (((f + sh) + sl) + ·) h4
    _   = (f + sh) + (sl + rem3) := Nat.add_assoc (f + sh) sl rem3
    _   = (f + sh) + rem2 := congrArg ((f + sh) + ·) h3
    _   = f + (sh + rem2) := Nat.add_assoc f sh rem2
    _   = f + rem1 := congrArg (f + ·) h2
    _   = escrow := h1

/-- THEOREM 2: Constructive proof that critical hold (`escrow <= reserveReq`)
    guarantees `carrier_payout_micro_usd = 0`. -/
theorem critical_hold_locks_zero_carrier_payout
    (escrow feeReq shortageReq slaReq reserveReq : Nat)
    (hHold : escrow <= reserveReq) :
    (buildCanonicalSplit escrow feeReq shortageReq slaReq reserveReq).payout = 0 := by
  dsimp [buildCanonicalSplit]
  let f := natMin escrow feeReq
  let rem1 := escrow - f
  let sh := natMin rem1 shortageReq
  let rem2 := rem1 - sh
  let sl := natMin rem2 slaReq
  let rem3 := rem2 - sl
  have hSub3 : rem3 <= rem2 := Nat.sub_le rem2 sl
  have hSub2 : rem2 <= rem1 := Nat.sub_le rem1 sh
  have hSub1 : rem1 <= escrow := Nat.sub_le escrow f
  have hRem3Le : rem3 <= reserveReq :=
    Nat.le_trans hSub3 (Nat.le_trans hSub2 (Nat.le_trans hSub1 hHold))
  have hMin : natMin rem3 reserveReq = rem3 := natMin_eq_left hRem3Le
  calc
    rem3 - natMin rem3 reserveReq
        = rem3 - rem3 := congrArg (rem3 - ·) hMin
    _   = 0 := Nat.sub_self rem3

/-- Root-relative XML child namespace verifier modeling `_guard_ubl_xsw_surface`.
    Namespace ID `0` models `xmlns=""` (empty namespace); positive IDs model OASIS UBL 2.1 URIs. -/
def validChildNamespace (rootNs : Nat) (allowed : Nat -> Bool) (childNs : Nat) : Bool :=
  match rootNs with
  | 0 =>
      match childNs with
      | 0 => true
      | k + 1 => allowed (k + 1)
  | _ + 1 =>
      match childNs with
      | 0 => false
      | k + 1 => allowed (k + 1)

def allChildrenValidNs (rootNs : Nat) (allowed : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | c :: cs => validChildNamespace rootNs allowed c && allChildrenValidNs rootNs allowed cs

/-- THEOREM 3: In any namespaced UBL-TR 2.1 document (`rootNs = r + 1`),
    if `allChildrenValidNs` accepts a descendant namespace list `nsList`,
    no element in `nsList` can carry the undeclared `0` (`xmlns=""`) namespace. -/
theorem xsw_namespaced_root_forbids_empty_xmlns
    (r : Nat) (allowed : Nat -> Bool) (nsList : List Nat)
    (hOk : allChildrenValidNs (r + 1) allowed nsList = true) :
    ∀ c : Nat, c ∈ nsList -> c ≠ 0 := by
  induction nsList with
  | nil =>
      intro c hMem
      nomatch hMem
  | cons hd tl ih =>
      intro c hMem
      dsimp [allChildrenValidNs] at hOk
      cases hHd : validChildNamespace (r + 1) allowed hd with
      | false =>
          rw [hHd] at hOk
          contradiction
      | true =>
          rw [hHd, Bool.true_and] at hOk
          cases hMem with
          | head =>
              intro hZero
              subst hZero
              dsimp [validChildNamespace] at hHd
              contradiction
          | tail _ hInTl =>
              exact ih hOk c hInTl

/-- Deterministic outcome model of `_extract_party_tax_id`. -/
inductive PartyTaxOutcome where
  | absent : PartyTaxOutcome
  | accepted : Nat -> PartyTaxOutcome
  | rejectedSecurity : PartyTaxOutcome
  | rejectedTaxId : PartyTaxOutcome
  | rejectedCardinality : PartyTaxOutcome
  | rejectedSchemeMismatch : PartyTaxOutcome
  deriving Repr, DecidableEq

def extractPartyIdList : List (Bool × Nat) -> PartyTaxOutcome
  | [] => .absent
  | [(true, tid)] => .accepted tid
  | [(false, _)] => .rejectedTaxId
  | (false, _) :: _ :: _ => .rejectedTaxId
  | (true, _) :: c2 :: rest =>
      match (c2 :: rest).all Prod.fst with
      | true => .rejectedCardinality
      | false => .rejectedTaxId

def extractPartyTaxHardened
    (mixedWrapper : Bool)
    (entries : List (Bool × Nat))
    (taxSchemeEntry : Option (Bool × Nat)) : PartyTaxOutcome :=
  if mixedWrapper then
    .rejectedSecurity
  else
    match extractPartyIdList entries, taxSchemeEntry with
    | .rejectedTaxId, _ => .rejectedTaxId
    | .rejectedCardinality, _ => .rejectedCardinality
    | .rejectedSecurity, _ => .rejectedSecurity
    | .rejectedSchemeMismatch, _ => .rejectedSchemeMismatch
    | .absent, none => .absent
    | .absent, some (true, cid) => .accepted cid
    | .absent, some (false, _) => .rejectedTaxId
    | .accepted tid, none => .accepted tid
    | .accepted _, some (false, _) => .rejectedTaxId
    | .accepted tid, some (true, cid) =>
        if Nat.beq tid cid then .accepted tid else .rejectedSchemeMismatch

/-- THEOREM 4: Mixed party wrapper (`mixedWrapper = true`) can never produce `.accepted`. -/
theorem mixed_party_wrapper_never_accepted
    (entries : List (Bool × Nat)) (pts : Option (Bool × Nat)) (tid : Nat) :
    extractPartyTaxHardened true entries pts ≠ .accepted tid := by
  intro h
  dsimp [extractPartyTaxHardened] at h
  contradiction

/-- THEOREM 5: Multi-ID XSW shadowing (`entries = c1 :: c2 :: rest`) can never produce `.accepted`. -/
theorem duplicate_party_identification_never_accepted
    (mixed : Bool) (c1 c2 : Bool × Nat) (rest : List (Bool × Nat))
    (pts : Option (Bool × Nat)) (tid : Nat) :
    extractPartyTaxHardened mixed (c1 :: c2 :: rest) pts ≠ .accepted tid := by
  cases mixed with
  | true =>
      exact mixed_party_wrapper_never_accepted (c1 :: c2 :: rest) pts tid
  | false =>
      intro h
      dsimp [extractPartyTaxHardened] at h
      cases c1 with
      | mk b1 v1 =>
          cases b1 with
          | false =>
              dsimp [extractPartyIdList] at h
              contradiction
          | true =>
              dsimp [extractPartyIdList] at h
              cases hAll : (c2.fst && rest.all Prod.fst) with
              | true =>
                  rw [hAll] at h
                  contradiction
              | false =>
                  rw [hAll] at h
                  contradiction

/-- THEOREM 6: Whenever both `PartyIdentification` and `PartyTaxScheme` are present and
    `extractPartyTaxHardened` accepts `tid`, both fields passed `validate_party_tax_id`
    and declared the exact same tax identifier `tid = cid`. -/
theorem accepted_with_tax_scheme_implies_validated_equality
    (mixed : Bool) (bPid bPts : Bool) (vPid vPts tid : Nat)
    (hAcc : extractPartyTaxHardened mixed [(bPid, vPid)] (some (bPts, vPts)) = .accepted tid) :
    mixed = false ∧ bPid = true ∧ bPts = true ∧ vPid = tid ∧ vPts = tid := by
  cases mixed with
  | true =>
      dsimp [extractPartyTaxHardened] at hAcc
      contradiction
  | false =>
      cases bPid with
      | false =>
          dsimp [extractPartyTaxHardened, extractPartyIdList] at hAcc
          contradiction
      | true =>
          cases bPts with
          | false =>
              dsimp [extractPartyTaxHardened, extractPartyIdList] at hAcc
              contradiction
          | true =>
              dsimp [extractPartyTaxHardened, extractPartyIdList] at hAcc
              cases hEq : Nat.beq vPid vPts with
              | false =>
                  rw [hEq] at hAcc
                  contradiction
              | true =>
                  rw [hEq] at hAcc
                  injection hAcc with hTid
                  have hSame : vPid = vPts := Nat.eq_of_beq_eq_true hEq
                  exact ⟨rfl, rfl, rfl, hTid, Eq.trans (Eq.symm hSame) hTid⟩

/-- Fail-closed SBDH `<sh:Identifier>` URN VKN/TCKN extractor:
    `none` = hard `UBLTaxIdError` abort;
    `some none` = non-tax mailbox URN;
    `some (some vkn)` = verified 10/11-digit VKN/TCKN. -/
def extractSbdhUrnTaxId (urnDigits : Option (Bool × Nat)) : Option (Option Nat) :=
  match urnDigits with
  | none => some none
  | some (true, vkn) => some (some vkn)
  | some (false, _) => none

/-- THEOREM 7: Any corrupted 10/11-digit VKN/TCKN inside an SBDH URN (`some (false, raw)`)
    deterministically aborts (`= none`) and never silently degrades to `some none`. -/
theorem sbdh_urn_invalid_checksum_fails_closed (raw : Nat) :
    extractSbdhUrnTaxId (some (false, raw)) = none ∧
    extractSbdhUrnTaxId (some (false, raw)) ≠ some none :=
  ⟨rfl, fun h => nomatch h⟩

/-- THEOREM 8: Singleton-guarded list lookup equivalence (`xs.length <= 1` -> `head? = reverse.head?`). -/
theorem singleton_guarded_first_eq_last {α : Type} (xs : List α) (hLe : xs.length <= 1) :
    xs.head? = xs.reverse.head? := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: tail =>
      have hGe2 : 2 <= tail.length + 2 := Nat.le_add_left 2 tail.length
      have hBad : 2 <= 1 := Nat.le_trans hGe2 hLe
      exact False.elim (Nat.not_succ_le_self 1 hBad)

/-- End-to-end hardened UBL-TR 3-way reconciliation settlement gate. -/
def guardedThreeWaySettlement
    (expatOk : Bool) (r : Nat) (allowedNs : Nat -> Bool) (nsList : List Nat)
    (supOut cusOut carOut : PartyTaxOutcome)
    (sbdhUrn : Option (Bool × Nat))
    (escrow feeReq shortageReq slaReq reserveReq : Nat) : Option EscrowSplit :=
  match expatOk, allChildrenValidNs (r + 1) allowedNs nsList, extractSbdhUrnTaxId sbdhUrn with
  | true, true, some _ =>
      match supOut, cusOut, carOut with
      | .accepted _, .accepted _, .accepted _ =>
          some (buildCanonicalSplit escrow feeReq shortageReq slaReq reserveReq)
      | _, _, _ => none
  | _, _, _ => none

/-- THEOREM 9: End-to-end soundness of `guardedThreeWaySettlement`. -/
theorem guarded_three_way_settlement_soundness
    (expatOk : Bool) (r : Nat) (allowedNs : Nat -> Bool) (nsList : List Nat)
    (supOut cusOut carOut : PartyTaxOutcome)
    (sbdhUrn : Option (Bool × Nat))
    (escrow feeReq shortageReq slaReq reserveReq : Nat)
    (split : EscrowSplit)
    (hSome : guardedThreeWaySettlement expatOk r allowedNs nsList supOut cusOut carOut sbdhUrn
               escrow feeReq shortageReq slaReq reserveReq = some split) :
    expatOk = true ∧
    (∀ c : Nat, c ∈ nsList -> c ≠ 0) ∧
    (∀ raw : Nat, sbdhUrn ≠ some (false, raw)) ∧
    (split.fee + split.shortage + split.sla + split.reserve + split.payout = escrow) := by
  unfold guardedThreeWaySettlement at hSome
  cases expatOk with
  | false => contradiction
  | true =>
      cases hNs : allChildrenValidNs (r + 1) allowedNs nsList with
      | false =>
          rw [hNs] at hSome
          contradiction
      | true =>
          rw [hNs] at hSome
          cases sbdhUrn with
          | none =>
              dsimp [extractSbdhUrnTaxId] at hSome
              cases supOut <;> cases cusOut <;> cases carOut <;> try contradiction
              injection hSome with hSp
              subst hSp
              exact ⟨
                rfl,
                xsw_namespaced_root_forbids_empty_xmlns r allowedNs nsList hNs,
                (fun (raw : Nat) (hEq : (none : Option (Bool × Nat)) = some (false, raw)) => by contradiction),
                canonical_split_conserves_escrow escrow feeReq shortageReq slaReq reserveReq
              ⟩
          | some pair =>
              cases pair with
              | mk chk vkn =>
                  cases chk with
                  | false =>
                      dsimp [extractSbdhUrnTaxId] at hSome
                      contradiction
                  | true =>
                      dsimp [extractSbdhUrnTaxId] at hSome
                      cases supOut <;> cases cusOut <;> cases carOut <;> try contradiction
                      injection hSome with hSp
                      subst hSp
                      exact ⟨
                        rfl,
                        xsw_namespaced_root_forbids_empty_xmlns r allowedNs nsList hNs,
                        fun _ hEq => by
                          injection hEq with hPair
                          injection hPair with hBool _
                          contradiction,
                        canonical_split_conserves_escrow escrow feeReq shortageReq slaReq reserveReq
                      ⟩

#print axioms canonical_split_conserves_escrow
#print axioms critical_hold_locks_zero_carrier_payout
#print axioms xsw_namespaced_root_forbids_empty_xmlns
#print axioms mixed_party_wrapper_never_accepted
#print axioms duplicate_party_identification_never_accepted
#print axioms accepted_with_tax_scheme_implies_validated_equality
#print axioms sbdh_urn_invalid_checksum_fails_closed
#print axioms singleton_guarded_first_eq_last
#print axioms guarded_three_way_settlement_soundness

end AlpessUbltrReconcileHardenedGate
