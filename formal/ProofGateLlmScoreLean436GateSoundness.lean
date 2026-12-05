-- SPDX-License-Identifier: MIT
-- ProofGate EYLEM-2020-12011550 + IS-BLG-6889E9EC (PG-LLM-AX-WRAP-01):
-- Mandatory Lean 4.36.0 Gate over LLM/Heuristic Scores
-- Pure-Init Lean 4.36.0 soundness specification (--trust=0, -DwarningAsError=true, no sorry).

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateLlmScoreLean436Gate

/-- Strict version floor: Lean >= 4.36.0. -/
def leanVersionOk (major minor : Nat) : Bool :=
  (4 < major) || ((major == 4) && (36 <= minor))

/-- Mandatory Lean 4.36.0 kernel gate predicate. -/
def lean436KernelGate
    (leanVerified : Bool)
    (trustLevel : Nat)
    (warningAsError : Bool)
    (sorryCount : Nat)
    (hasNonstandardAxiom : Bool)
    (major minor : Nat) : Bool :=
  leanVerified
    && (trustLevel == 0)
    && warningAsError
    && (sorryCount == 0)
    && (!hasNonstandardAxiom)
    && leanVersionOk major minor

/-- Combined ProofGate approval predicate: LLM/heuristic scores AND mandatory Lean 4.36.0 gate. -/
def gateApprove
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps : Nat)
    (leanVerified : Bool)
    (trustLevel : Nat)
    (warningAsError : Bool)
    (sorryCount : Nat)
    (hasNonstandardAxiom : Bool)
    (major minor : Nat) : Bool :=
  (minLlmBps <= llmScoreBps)
    && (minHeurBps <= heuristicScoreBps)
    && lean436KernelGate leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor

/-- PG-LLM-AX-WRAP-01 strict gate: also rejects any unparsed/truncated `#print axioms` block. -/
def gateApproveStrict
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps : Nat)
    (leanVerified : Bool)
    (trustLevel : Nat)
    (warningAsError : Bool)
    (sorryCount : Nat)
    (hasNonstandardAxiom : Bool)
    (major minor : Nat)
    (unparsedAxiomBlocks : Nat) : Bool :=
  gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
    leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor
    && (unparsedAxiomBlocks == 0)

theorem llm_score_alone_never_approves
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor : Nat)
    (warningAsError hasNonstandardAxiom : Bool) :
    gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      false trustLevel warningAsError sorryCount hasNonstandardAxiom major minor = false := by
  simp [gateApprove, lean436KernelGate]

theorem nonzero_trust_always_rejects
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor : Nat)
    (leanVerified warningAsError hasNonstandardAxiom : Bool)
    (hTrust : trustLevel ≠ 0) :
    gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor = false := by
  have hEq : (trustLevel == 0) = false := beq_false_of_ne hTrust
  simp [gateApprove, lean436KernelGate, hEq]

theorem warning_as_error_false_always_rejects
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor : Nat)
    (leanVerified hasNonstandardAxiom : Bool) :
    gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      leanVerified trustLevel false sorryCount hasNonstandardAxiom major minor = false := by
  simp [gateApprove, lean436KernelGate]

theorem sorry_nonzero_always_rejects
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor : Nat)
    (leanVerified warningAsError hasNonstandardAxiom : Bool)
    (hSorry : sorryCount ≠ 0) :
    gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor = false := by
  have hEq : (sorryCount == 0) = false := beq_false_of_ne hSorry
  simp [gateApprove, lean436KernelGate, hEq]

theorem nonstandard_axiom_always_rejects
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor : Nat)
    (leanVerified warningAsError : Bool) :
    gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      leanVerified trustLevel warningAsError sorryCount true major minor = false := by
  simp [gateApprove, lean436KernelGate]

theorem below_lean_436_minor_always_rejects
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount minor : Nat)
    (leanVerified warningAsError hasNonstandardAxiom : Bool)
    (hMinor : minor < 36) :
    gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom 4 minor = false := by
  have hNotLe : ¬ (36 ≤ minor) := Nat.not_le_of_gt hMinor
  have hDec : decide (36 ≤ minor) = false := decide_eq_false hNotLe
  simp [gateApprove, lean436KernelGate, leanVersionOk, hDec]

theorem approve_implies_all_lean436_invariants
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor : Nat)
    (leanVerified warningAsError hasNonstandardAxiom : Bool)
    (hOk :
      gateApprove llmScoreBps heuristicScoreBps minLlmBps minHeurBps
        leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor = true) :
    leanVerified = true
      ∧ trustLevel = 0
      ∧ warningAsError = true
      ∧ sorryCount = 0
      ∧ hasNonstandardAxiom = false := by
  simp_all [gateApprove, lean436KernelGate]

theorem unparsed_axioms_block_always_rejects
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor unparsed : Nat)
    (leanVerified warningAsError hasNonstandardAxiom : Bool)
    (hUnparsed : unparsed ≠ 0) :
    gateApproveStrict llmScoreBps heuristicScoreBps minLlmBps minHeurBps
      leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor unparsed = false := by
  have hEq : (unparsed == 0) = false := beq_false_of_ne hUnparsed
  simp [gateApproveStrict, hEq]

theorem strict_approve_implies_zero_unparsed_blocks
    (llmScoreBps heuristicScoreBps minLlmBps minHeurBps trustLevel sorryCount major minor unparsed : Nat)
    (leanVerified warningAsError hasNonstandardAxiom : Bool)
    (hOk :
      gateApproveStrict llmScoreBps heuristicScoreBps minLlmBps minHeurBps
        leanVerified trustLevel warningAsError sorryCount hasNonstandardAxiom major minor unparsed = true) :
    unparsed = 0
      ∧ leanVerified = true
      ∧ trustLevel = 0
      ∧ warningAsError = true
      ∧ sorryCount = 0
      ∧ hasNonstandardAxiom = false := by
  simp_all [gateApproveStrict, gateApprove, lean436KernelGate]

theorem clean_lean436_witness_approves :
    gateApprove 9800 9500 8000 8000 true 0 true 0 false 4 36 = true := by
  rfl

end ProofGateLlmScoreLean436Gate

#print axioms ProofGateLlmScoreLean436Gate.llm_score_alone_never_approves
#print axioms ProofGateLlmScoreLean436Gate.nonzero_trust_always_rejects
#print axioms ProofGateLlmScoreLean436Gate.warning_as_error_false_always_rejects
#print axioms ProofGateLlmScoreLean436Gate.sorry_nonzero_always_rejects
#print axioms ProofGateLlmScoreLean436Gate.nonstandard_axiom_always_rejects
#print axioms ProofGateLlmScoreLean436Gate.below_lean_436_minor_always_rejects
#print axioms ProofGateLlmScoreLean436Gate.approve_implies_all_lean436_invariants
#print axioms ProofGateLlmScoreLean436Gate.unparsed_axioms_block_always_rejects
#print axioms ProofGateLlmScoreLean436Gate.strict_approve_implies_zero_unparsed_blocks
#print axioms ProofGateLlmScoreLean436Gate.clean_lean436_witness_approves
