-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateUniversalFormalReplayGate

structure FileAudit where
  isPureInit : Bool
  kernelTrust0 : Bool
  hasIncompleteAx : Bool
  hasBoolEscapeAx : Bool
  hasCompilerEscapeAx : Bool
  leancheckerOk : Bool
  ascii36Zero : Bool
  deriving Repr, DecidableEq

def fileGatePass (a : FileAudit) : Bool :=
  if a.isPureInit then
    a.kernelTrust0 && (!a.hasIncompleteAx) && (!a.hasBoolEscapeAx) && (!a.hasCompilerEscapeAx) &&
      a.leancheckerOk && a.ascii36Zero
  else
    true

def universalReplayPass (files : List FileAudit) : Bool :=
  (!files.isEmpty) && (files.any (fun f => f.isPureInit)) && (files.all fileGatePass)

def allowlistReplayPass (allowlist : List Nat) (files : List (Nat × FileAudit)) : Bool :=
  files.all (fun entry => if allowlist.contains entry.1 then fileGatePass entry.2 else true)

structure AxiomTaint where
  incompleteAx : Bool
  boolEscapeAx : Bool
  compilerEscapeAx : Bool
  deriving Repr, DecidableEq

def taintJoin (a b : AxiomTaint) : AxiomTaint :=
  { incompleteAx := a.incompleteAx || b.incompleteAx
    boolEscapeAx := a.boolEscapeAx || b.boolEscapeAx
    compilerEscapeAx := a.compilerEscapeAx || b.compilerEscapeAx }

def isZeroTaint (t : AxiomTaint) : Bool :=
  (!t.incompleteAx) && (!t.boolEscapeAx) && (!t.compilerEscapeAx)

def importVisibleAtDepth (commentDepth : Nat) (inString : Bool) (tokIsImport : Bool) : Bool :=
  (commentDepth == 0) && (!inString) && tokIsImport

theorem allowlist_blindspot_witness :
    let bad : FileAudit :=
      { isPureInit := true, kernelTrust0 := true, hasIncompleteAx := true,
        hasBoolEscapeAx := false, hasCompilerEscapeAx := false,
        leancheckerOk := true, ascii36Zero := true }
    let good : FileAudit :=
      { isPureInit := true, kernelTrust0 := true, hasIncompleteAx := false,
        hasBoolEscapeAx := false, hasCompilerEscapeAx := false,
        leancheckerOk := true, ascii36Zero := true }
    allowlistReplayPass [0] [(0, good), (1, bad)] = true ∧
      universalReplayPass [good, bad] = false := by
  simp [allowlistReplayPass, universalReplayPass, fileGatePass]
#print axioms allowlist_blindspot_witness

theorem empty_dir_fails_closed :
    universalReplayPass [] = false := rfl
#print axioms empty_dir_fails_closed

theorem external_only_dir_fails_closed (extFile : FileAudit) (h : extFile.isPureInit = false) :
    universalReplayPass [extFile] = false := by
  simp [universalReplayPass, h]
#print axioms external_only_dir_fails_closed

theorem fileGatePass_iff_pure_sound (a : FileAudit) (hp : a.isPureInit = true) :
    fileGatePass a = true ↔
      (a.kernelTrust0 = true ∧ a.hasIncompleteAx = false ∧ a.hasBoolEscapeAx = false ∧
       a.hasCompilerEscapeAx = false ∧ a.leancheckerOk = true ∧ a.ascii36Zero = true) := by
  unfold fileGatePass
  simp [hp, Bool.and_eq_true, and_assoc]
#print axioms fileGatePass_iff_pure_sound

theorem universal_replay_completeness (files : List FileAudit)
    (hpass : universalReplayPass files = true) (a : FileAudit) (hmem : a ∈ files)
    (hp : a.isPureInit = true) :
    a.kernelTrust0 = true ∧ a.hasIncompleteAx = false ∧ a.hasBoolEscapeAx = false ∧
      a.hasCompilerEscapeAx = false ∧ a.leancheckerOk = true ∧ a.ascii36Zero = true := by
  unfold universalReplayPass at hpass
  simp only [Bool.and_eq_true, List.all_eq_true] at hpass
  have hfa : fileGatePass a = true := hpass.2 a hmem
  exact (fileGatePass_iff_pure_sound a hp).mp hfa
#print axioms universal_replay_completeness

theorem universal_replay_rejects_incompleteAx (files : List FileAudit) (a : FileAudit)
    (hmem : a ∈ files) (hp : a.isPureInit = true) (hs : a.hasIncompleteAx = true) :
    universalReplayPass files = false := by
  cases h : universalReplayPass files with
  | false => rfl
  | true =>
    have hc := universal_replay_completeness files h a hmem hp
    rw [hc.2.1] at hs
    cases hs
#print axioms universal_replay_rejects_incompleteAx

theorem universal_replay_rejects_boolEscapeAx (files : List FileAudit) (a : FileAudit)
    (hmem : a ∈ files) (hp : a.isPureInit = true) (hr : a.hasBoolEscapeAx = true) :
    universalReplayPass files = false := by
  cases h : universalReplayPass files with
  | false => rfl
  | true =>
    have hc := universal_replay_completeness files h a hmem hp
    rw [hc.2.2.1] at hr
    cases hr
#print axioms universal_replay_rejects_boolEscapeAx

theorem universal_replay_rejects_compilerEscapeAx (files : List FileAudit) (a : FileAudit)
    (hmem : a ∈ files) (hp : a.isPureInit = true) (ht : a.hasCompilerEscapeAx = true) :
    universalReplayPass files = false := by
  cases h : universalReplayPass files with
  | false => rfl
  | true =>
    have hc := universal_replay_completeness files h a hmem hp
    rw [hc.2.2.2.1] at ht
    cases ht
#print axioms universal_replay_rejects_compilerEscapeAx

theorem nested_comment_import_non_interference (d : Nat) (inStr tok : Bool) (hd : 1 ≤ d) :
    importVisibleAtDepth d inStr tok = false := by
  unfold importVisibleAtDepth
  have hne : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [hne]
#print axioms nested_comment_import_non_interference

theorem string_literal_import_non_interference (d : Nat) (tok : Bool) :
    importVisibleAtDepth d true tok = false := by
  unfold importVisibleAtDepth
  simp
#print axioms string_literal_import_non_interference

theorem taintJoin_comm (a b : AxiomTaint) : taintJoin a b = taintJoin b a := by
  cases a; cases b
  simp [taintJoin, Bool.or_comm]
#print axioms taintJoin_comm

theorem taintJoin_idem (a : AxiomTaint) : taintJoin a a = a := by
  cases a
  simp [taintJoin]
#print axioms taintJoin_idem

theorem taintJoin_assoc (a b c : AxiomTaint) :
    taintJoin (taintJoin a b) c = taintJoin a (taintJoin b c) := by
  cases a; cases b; cases c
  simp [taintJoin, Bool.or_assoc]
#print axioms taintJoin_assoc

theorem isZeroTaint_join_iff (a b : AxiomTaint) :
    isZeroTaint (taintJoin a b) = true ↔ (isZeroTaint a = true ∧ isZeroTaint b = true) := by
  cases a with
  | mk sa ra ta =>
    cases b with
    | mk sb rb tb =>
      cases sa <;> cases ra <;> cases ta <;> cases sb <;> cases rb <;> cases tb <;>
        simp [isZeroTaint, taintJoin]
#print axioms isZeroTaint_join_iff

end ProofGateUniversalFormalReplayGate
