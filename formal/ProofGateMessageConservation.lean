-- formal/ProofGateMessageConservation.lean
-- KONU-3-LEAN4-META-DENETIM | IS-APARSKA-A24EBD | Paket: SAAT-parska97-202611300320
-- Pure Lean 4.36.0 (Init only, --trust=0 -DwarningAsError=true, 0 sorry, 0 custom axioms, 0 chr(36))
-- Formalizes MAHO-RECON DLQ Message Conservation and Hardened AST Meta-Auditor v1.2 Pass/Fail Gate Soundness.

namespace ProofGate.MessageConservation

structure AuditMessage where
  msgId : Nat
  isFaithful : Bool
  defectCount : Nat
  costMicroUsd : Nat
  deriving DecidableEq, Repr

structure AstConservationSpec where
  hasAcceptedSummand : Bool
  hasDlqSummand : Bool
  usesUnguardedNatSub : Bool
  hasVacuousEmptyQueueHyp : Bool
  deriving DecidableEq, Repr

def checkAstConservationGate (spec : AstConservationSpec) : Bool :=
  spec.hasAcceptedSummand &&
  spec.hasDlqSummand &&
  (!spec.usesUnguardedNatSub) &&
  (!spec.hasVacuousEmptyQueueHyp)

structure HardenedAstConservationSpec where
  base : AstConservationSpec
  hasHomogeneousSummandUnits : Bool
  hasSingleQueueTarget : Bool
  hasOrthogonalNonLiteralSummands : Bool
  hasUnpartitionedTotalAnchor : Bool
  hasConservationEqualityGoal : Bool
  deriving DecidableEq, Repr

def checkHardenedAstConservationGate (hspec : HardenedAstConservationSpec) : Bool :=
  checkAstConservationGate hspec.base &&
  hspec.hasHomogeneousSummandUnits &&
  hspec.hasSingleQueueTarget &&
  hspec.hasOrthogonalNonLiteralSummands &&
  hspec.hasUnpartitionedTotalAnchor &&
  hspec.hasConservationEqualityGoal

def isMessageValid (m : AuditMessage) : Bool :=
  m.isFaithful && (m.defectCount == 0)

def processQueue : List AuditMessage → List AuditMessage × List AuditMessage
  | [] => ([], [])
  | m :: ms =>
    let res := processQueue ms
    match isMessageValid m with
    | true => (m :: res.1, res.2)
    | false => (res.1, m :: res.2)

def sumMicroUsd : List AuditMessage → Nat
  | [] => 0
  | m :: ms => m.costMicroUsd + sumMicroUsd ms

def verifyPipelineConservation
    (totalCount acceptedCount dlqCount : Nat)
    (totalMicroUsd acceptedMicroUsd dlqMicroUsd : Nat) : Bool :=
  (acceptedCount + dlqCount == totalCount) &&
  (acceptedMicroUsd + dlqMicroUsd == totalMicroUsd)

def verifyConfusionMatrixConservation (n tp fn tn fp : Nat) : Bool :=
  tp + fn + tn + fp == n

theorem t01_message_count_conservation (q : List AuditMessage) :
    (processQueue q).1.length + (processQueue q).2.length = q.length := by
  induction q with
  | nil => rfl
  | cons m ms ih =>
    dsimp [processQueue]
    cases isMessageValid m <;> simp only [List.length_cons] <;> omega

theorem t02_micro_usd_cost_conservation (q : List AuditMessage) :
    sumMicroUsd (processQueue q).1 + sumMicroUsd (processQueue q).2 = sumMicroUsd q := by
  induction q with
  | nil => rfl
  | cons m ms ih =>
    dsimp [processQueue]
    cases isMessageValid m <;> simp only [sumMicroUsd] <;> omega

theorem t03_process_queue_satisfies_pipeline_gate (q : List AuditMessage) :
    verifyPipelineConservation
      q.length (processQueue q).1.length (processQueue q).2.length
      (sumMicroUsd q) (sumMicroUsd (processQueue q).1) (sumMicroUsd (processQueue q).2) = true := by
  unfold verifyPipelineConservation
  have hc : ((processQueue q).1.length + (processQueue q).2.length == q.length) = true :=
    beq_iff_eq.mpr (t01_message_count_conservation q)
  have hu : (sumMicroUsd (processQueue q).1 + sumMicroUsd (processQueue q).2 == sumMicroUsd q) = true :=
    beq_iff_eq.mpr (t02_micro_usd_cost_conservation q)
  rw [hc, hu]
  rfl

theorem t04_pipeline_gate_rejects_count_mismatch
    (total acc dlq totUsd accUsd dlqUsd : Nat)
    (hMismatch : acc + dlq ≠ total) :
    verifyPipelineConservation total acc dlq totUsd accUsd dlqUsd = false := by
  unfold verifyPipelineConservation
  have hbeq : (acc + dlq == total) = false := beq_false_of_ne hMismatch
  rw [hbeq]
  rfl

theorem t05_pipeline_gate_rejects_usd_mismatch
    (total acc dlq totUsd accUsd dlqUsd : Nat)
    (hUsdMismatch : accUsd + dlqUsd ≠ totUsd) :
    verifyPipelineConservation total acc dlq totUsd accUsd dlqUsd = false := by
  unfold verifyPipelineConservation
  have hbeq : (accUsd + dlqUsd == totUsd) = false := beq_false_of_ne hUsdMismatch
  rw [hbeq, Bool.and_false]

theorem t06_pipeline_gate_soundness
    (total acc dlq totUsd accUsd dlqUsd : Nat)
    (hPass : verifyPipelineConservation total acc dlq totUsd accUsd dlqUsd = true) :
    acc + dlq = total ∧ accUsd + dlqUsd = totUsd := by
  unfold verifyPipelineConservation at hPass
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hPass
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩

theorem t07_ast_gate_rejects_missing_dlq_summand (spec : AstConservationSpec)
    (hNoDlq : spec.hasDlqSummand = false) :
    checkAstConservationGate spec = false := by
  unfold checkAstConservationGate
  rw [hNoDlq, Bool.and_false, Bool.false_and, Bool.false_and]

theorem t08_ast_gate_rejects_unguarded_nat_sub (spec : AstConservationSpec)
    (hSub : spec.usesUnguardedNatSub = true) :
    checkAstConservationGate spec = false := by
  unfold checkAstConservationGate
  rw [hSub]
  cases spec.hasAcceptedSummand <;> cases spec.hasDlqSummand <;> rfl

theorem t09_ast_gate_rejects_vacuous_empty_queue (spec : AstConservationSpec)
    (hVac : spec.hasVacuousEmptyQueueHyp = true) :
    checkAstConservationGate spec = false := by
  unfold checkAstConservationGate
  rw [hVac]
  cases spec.hasAcceptedSummand <;> cases spec.hasDlqSummand <;> cases spec.usesUnguardedNatSub <;> rfl

theorem t10_ast_gate_sound_and_complete (spec : AstConservationSpec) :
    checkAstConservationGate spec = true ↔
      (spec.hasAcceptedSummand = true ∧
       spec.hasDlqSummand = true ∧
       spec.usesUnguardedNatSub = false ∧
       spec.hasVacuousEmptyQueueHyp = false) := by
  unfold checkAstConservationGate
  cases spec.hasAcceptedSummand <;>
  cases spec.hasDlqSummand <;>
  cases spec.usesUnguardedNatSub <;>
  cases spec.hasVacuousEmptyQueueHyp <;>
  decide

theorem t11_defective_head_increases_dlq_length
    (m : AuditMessage) (ms : List AuditMessage)
    (hDef : m.defectCount > 0) :
    (processQueue (m :: ms)).2.length = (processQueue ms).2.length + 1 ∧
    (processQueue (m :: ms)).1.length = (processQueue ms).1.length := by
  have hne : (m.defectCount == 0) = false := by
    apply beq_false_of_ne
    omega
  have hval : isMessageValid m = false := by
    unfold isMessageValid
    rw [hne, Bool.and_false]
  dsimp [processQueue]
  rw [hval]
  exact ⟨rfl, rfl⟩

theorem t12_confusion_matrix_conservation_iff (n tp fn tn fp : Nat) :
    verifyConfusionMatrixConservation n tp fn tn fp = true ↔
      tp + fn + tn + fp = n := by
  unfold verifyConfusionMatrixConservation
  exact beq_iff_eq

theorem t13_ast_gate_rejects_cross_metric_mismatch (hspec : HardenedAstConservationSpec)
    (hUnit : hspec.hasHomogeneousSummandUnits = false) :
    checkHardenedAstConservationGate hspec = false := by
  unfold checkHardenedAstConservationGate
  rw [hUnit, Bool.and_false, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and]

theorem t14_ast_gate_rejects_cross_queue_spoof (hspec : HardenedAstConservationSpec)
    (hQueue : hspec.hasSingleQueueTarget = false) :
    checkHardenedAstConservationGate hspec = false := by
  unfold checkHardenedAstConservationGate
  rw [hQueue, Bool.and_false, Bool.false_and, Bool.false_and, Bool.false_and]

theorem t15_ast_gate_rejects_merged_or_literal_summand (hspec : HardenedAstConservationSpec)
    (hOrth : hspec.hasOrthogonalNonLiteralSummands = false) :
    checkHardenedAstConservationGate hspec = false := by
  unfold checkHardenedAstConservationGate
  rw [hOrth, Bool.and_false, Bool.false_and, Bool.false_and]

theorem t16_ast_gate_rejects_reflexive_or_vacuous_goal (hspec : HardenedAstConservationSpec)
    (hBad : hspec.hasUnpartitionedTotalAnchor = false ∨ hspec.hasConservationEqualityGoal = false) :
    checkHardenedAstConservationGate hspec = false := by
  unfold checkHardenedAstConservationGate
  cases hBad with
  | inl hAnchor =>
    rw [hAnchor, Bool.and_false, Bool.false_and]
  | inr hEq =>
    rw [hEq, Bool.and_false]

theorem t17_hardened_ast_gate_sound_and_complete (hspec : HardenedAstConservationSpec) :
    checkHardenedAstConservationGate hspec = true ↔
      (checkAstConservationGate hspec.base = true ∧
       hspec.hasHomogeneousSummandUnits = true ∧
       hspec.hasSingleQueueTarget = true ∧
       hspec.hasOrthogonalNonLiteralSummands = true ∧
       hspec.hasUnpartitionedTotalAnchor = true ∧
       hspec.hasConservationEqualityGoal = true) := by
  unfold checkHardenedAstConservationGate
  cases checkAstConservationGate hspec.base <;>
  cases hspec.hasHomogeneousSummandUnits <;>
  cases hspec.hasSingleQueueTarget <;>
  cases hspec.hasOrthogonalNonLiteralSummands <;>
  cases hspec.hasUnpartitionedTotalAnchor <;>
  cases hspec.hasConservationEqualityGoal <;>
  decide

theorem t18_multi_batch_pipeline_conservation_additive
    (tot1 acc1 dlq1 usd1 ausd1 dusd1 : Nat)
    (tot2 acc2 dlq2 usd2 ausd2 dusd2 : Nat)
    (h1 : verifyPipelineConservation tot1 acc1 dlq1 usd1 ausd1 dusd1 = true)
    (h2 : verifyPipelineConservation tot2 acc2 dlq2 usd2 ausd2 dusd2 = true) :
    verifyPipelineConservation
      (tot1 + tot2) (acc1 + acc2) (dlq1 + dlq2)
      (usd1 + usd2) (ausd1 + ausd2) (dusd1 + dusd2) = true := by
  have ⟨hc1, hu1⟩ := t06_pipeline_gate_soundness tot1 acc1 dlq1 usd1 ausd1 dusd1 h1
  have ⟨hc2, hu2⟩ := t06_pipeline_gate_soundness tot2 acc2 dlq2 usd2 ausd2 dusd2 h2
  unfold verifyPipelineConservation
  have hc12 : ((acc1 + acc2) + (dlq1 + dlq2) == tot1 + tot2) = true := by
    apply beq_iff_eq.mpr
    omega
  have hu12 : ((ausd1 + ausd2) + (dusd1 + dusd2) == usd1 + usd2) = true := by
    apply beq_iff_eq.mpr
    omega
  rw [hc12, hu12]
  rfl

#print axioms t01_message_count_conservation
#print axioms t02_micro_usd_cost_conservation
#print axioms t03_process_queue_satisfies_pipeline_gate
#print axioms t04_pipeline_gate_rejects_count_mismatch
#print axioms t05_pipeline_gate_rejects_usd_mismatch
#print axioms t06_pipeline_gate_soundness
#print axioms t07_ast_gate_rejects_missing_dlq_summand
#print axioms t08_ast_gate_rejects_unguarded_nat_sub
#print axioms t09_ast_gate_rejects_vacuous_empty_queue
#print axioms t10_ast_gate_sound_and_complete
#print axioms t11_defective_head_increases_dlq_length
#print axioms t12_confusion_matrix_conservation_iff
#print axioms t13_ast_gate_rejects_cross_metric_mismatch
#print axioms t14_ast_gate_rejects_cross_queue_spoof
#print axioms t15_ast_gate_rejects_merged_or_literal_summand
#print axioms t16_ast_gate_rejects_reflexive_or_vacuous_goal
#print axioms t17_hardened_ast_gate_sound_and_complete
#print axioms t18_multi_batch_pipeline_conservation_additive

end ProofGate.MessageConservation
