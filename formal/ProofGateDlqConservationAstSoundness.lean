/-!
# ProofGate DLQ Message Conservation AST Soundness (Lean 4.36.0, Pure Init)

Formal verification of:
1. Message conservation invariant: `inCount = acked + dlqEnqueued + inFlight`
2. Zero silent drop equivalence: `dropped = 0`
3. Bounded retry invariant: `retries <= maxRetries`
4. Fail-closed `preflight_audit_submission` decision gate & SARIF 2.1.0 zero-finding soundness

Pure Init kernel-checked proofs only; zero placeholders, zero custom axioms, zero chr(36).
-/

namespace ProofGateDlqConservationAst

structure DlqState where
  inCount : Nat
  acked : Nat
  dlqEnqueued : Nat
  inFlight : Nat
  dropped : Nat
  retries : Nat
  maxRetries : Nat
  deriving DecidableEq, Repr

def DlqState.empty (maxRetries : Nat) : DlqState :=
  { inCount := 0, acked := 0, dlqEnqueued := 0, inFlight := 0, dropped := 0, retries := 0, maxRetries := maxRetries }

def DlqState.totalAccounted (s : DlqState) : Nat :=
  s.acked + s.dlqEnqueued + s.inFlight

def DlqState.conserved (s : DlqState) : Prop :=
  s.inCount = s.acked + s.dlqEnqueued + s.inFlight

def DlqState.zeroDrop (s : DlqState) : Prop :=
  s.dropped = 0

def DlqState.retryBounded (s : DlqState) : Prop :=
  s.retries ≤ s.maxRetries

def DlqState.balanceWithDrop (s : DlqState) : Prop :=
  s.inCount = s.totalAccounted + s.dropped

def stepIngest (s : DlqState) : DlqState :=
  { s with inCount := s.inCount + 1, inFlight := s.inFlight + 1 }

def stepAck (s : DlqState) : DlqState :=
  { s with acked := s.acked + 1, inFlight := s.inFlight - 1 }

def stepRouteDlq (s : DlqState) : DlqState :=
  { s with dlqEnqueued := s.dlqEnqueued + 1, inFlight := s.inFlight - 1 }

def stepRetry (s : DlqState) : DlqState :=
  { s with retries := s.retries + 1 }

def stepSilentDrop (s : DlqState) : DlqState :=
  { s with inFlight := s.inFlight - 1, dropped := s.dropped + 1 }

inductive DlqRule where
  | silentDropExcept
  | ackBeforePersist
  | unboundedRetry
  | boolAsCount
  | missingDlqRoute
  | syntaxOrChr36
  deriving DecidableEq, Repr

structure AstAuditSummary where
  violations : List DlqRule
  parseOk : Bool
  chr36Count : Nat
  conservationOk : Bool
  retryBoundedOk : Bool
  deriving DecidableEq, Repr

inductive GateVerdict where
  | allow
  | block
  deriving DecidableEq, Repr

def preflightGate (a : AstAuditSummary) : GateVerdict :=
  if a.parseOk && (a.chr36Count == 0) && a.violations.isEmpty && a.conservationOk && a.retryBoundedOk then
    GateVerdict.allow
  else
    GateVerdict.block

def sarifFindingCount (a : AstAuditSummary) : Nat :=
  a.violations.length

-- 1..4: Initial state invariants
theorem init_conserved (m : Nat) : (DlqState.empty m).conserved := by
  simp [DlqState.empty, DlqState.conserved]

theorem init_zero_drop (m : Nat) : (DlqState.empty m).zeroDrop := by
  simp [DlqState.empty, DlqState.zeroDrop]

theorem init_retry_bounded (m : Nat) : (DlqState.empty m).retryBounded := by
  simp [DlqState.empty, DlqState.retryBounded]

theorem init_balance_with_drop (m : Nat) : (DlqState.empty m).balanceWithDrop := by
  simp [DlqState.empty, DlqState.balanceWithDrop, DlqState.totalAccounted]

-- 5..8: Conservation and zero-drop equivalence
theorem conserved_iff_zero_drop (s : DlqState) (hb : s.balanceWithDrop) :
    s.conserved ↔ s.zeroDrop := by
  unfold DlqState.balanceWithDrop DlqState.totalAccounted DlqState.conserved DlqState.zeroDrop at *
  omega

theorem conserved_implies_zero_drop (s : DlqState) (hb : s.balanceWithDrop) (hc : s.conserved) :
    s.dropped = 0 := by
  exact (conserved_iff_zero_drop s hb).mp hc

theorem zero_drop_implies_conserved (s : DlqState) (hb : s.balanceWithDrop) (hz : s.zeroDrop) :
    s.conserved := by
  exact (conserved_iff_zero_drop s hb).mpr hz

theorem positive_drop_breaks_conservation (s : DlqState) (hb : s.balanceWithDrop) (hd : s.dropped > 0) :
    ¬ s.conserved := by
  intro hc
  have hz := conserved_implies_zero_drop s hb hc
  omega

-- 9..11: Ingest transitions
theorem stepIngest_preserves_conserved (s : DlqState) (hc : s.conserved) :
    (stepIngest s).conserved := by
  unfold stepIngest DlqState.conserved at *
  simp only
  omega

theorem stepIngest_preserves_zero_drop (s : DlqState) (hz : s.zeroDrop) :
    (stepIngest s).zeroDrop := by
  exact hz

theorem stepIngest_preserves_retry_bounded (s : DlqState) (hr : s.retryBounded) :
    (stepIngest s).retryBounded := by
  exact hr

-- 12..14: Ack transitions
theorem stepAck_preserves_conserved (s : DlqState) (hc : s.conserved) (hf : s.inFlight ≥ 1) :
    (stepAck s).conserved := by
  unfold stepAck DlqState.conserved at *
  simp only
  omega

theorem stepAck_preserves_zero_drop (s : DlqState) (hz : s.zeroDrop) :
    (stepAck s).zeroDrop := by
  exact hz

theorem stepAck_increases_acked (s : DlqState) :
    (stepAck s).acked = s.acked + 1 := rfl

-- 15..17: DLQ routing transitions
theorem stepRouteDlq_preserves_conserved (s : DlqState) (hc : s.conserved) (hf : s.inFlight ≥ 1) :
    (stepRouteDlq s).conserved := by
  unfold stepRouteDlq DlqState.conserved at *
  simp only
  omega

theorem stepRouteDlq_preserves_zero_drop (s : DlqState) (hz : s.zeroDrop) :
    (stepRouteDlq s).zeroDrop := by
  exact hz

theorem stepRouteDlq_increases_dlq (s : DlqState) :
    (stepRouteDlq s).dlqEnqueued = s.dlqEnqueued + 1 := rfl

-- 18..20: Retry transitions and bounds
theorem stepRetry_preserves_conserved (s : DlqState) (hc : s.conserved) :
    (stepRetry s).conserved := by
  exact hc

theorem stepRetry_preserves_bound (s : DlqState) (hlt : s.retries < s.maxRetries) :
    (stepRetry s).retryBounded := by
  unfold stepRetry DlqState.retryBounded
  simp only
  omega

theorem stepRetry_overflow_breaks_bound (s : DlqState) (heq : s.retries = s.maxRetries) :
    ¬ (stepRetry s).retryBounded := by
  unfold stepRetry DlqState.retryBounded
  simp only
  omega

-- 21..23: Silent drop breaks conservation
theorem stepSilentDrop_breaks_conserved (s : DlqState) (hc : s.conserved) (hf : s.inFlight ≥ 1) :
    ¬ (stepSilentDrop s).conserved := by
  unfold stepSilentDrop DlqState.conserved at *
  simp only
  omega

theorem stepSilentDrop_breaks_zero_drop (s : DlqState) :
    ¬ (stepSilentDrop s).zeroDrop := by
  unfold stepSilentDrop DlqState.zeroDrop
  simp only
  omega

theorem stepSilentDrop_preserves_balance_with_drop (s : DlqState) (hb : s.balanceWithDrop) (hf : s.inFlight ≥ 1) :
    (stepSilentDrop s).balanceWithDrop := by
  unfold stepSilentDrop DlqState.balanceWithDrop DlqState.totalAccounted at *
  simp only
  omega

-- 24..27: Conservation bounds & drained queue identity
theorem drained_conservation (s : DlqState) (hc : s.conserved) (hf : s.inFlight = 0) :
    s.inCount = s.acked + s.dlqEnqueued := by
  unfold DlqState.conserved at hc
  omega

theorem acked_le_inCount (s : DlqState) (hc : s.conserved) :
    s.acked ≤ s.inCount := by
  unfold DlqState.conserved at hc
  omega

theorem dlq_le_inCount (s : DlqState) (hc : s.conserved) :
    s.dlqEnqueued ≤ s.inCount := by
  unfold DlqState.conserved at hc
  omega

theorem inFlight_le_inCount (s : DlqState) (hc : s.conserved) :
    s.inFlight ≤ s.inCount := by
  unfold DlqState.conserved at hc
  omega

-- 28..36: Fail-closed preflight decision gate & SARIF soundness
theorem preflight_allow_iff (a : AstAuditSummary) :
    preflightGate a = GateVerdict.allow ↔
      a.parseOk = true ∧ a.chr36Count = 0 ∧ a.violations = [] ∧ a.conservationOk = true ∧ a.retryBoundedOk = true := by
  unfold preflightGate
  cases hp : a.parseOk <;> cases hc : a.conservationOk <;> cases hr : a.retryBoundedOk <;> cases hv : a.violations
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · by_cases h0 : a.chr36Count = 0
    · simp [h0]
    · simp [h0]
  · simp

theorem preflight_fail_closed_parse_error (a : AstAuditSummary) (h : a.parseOk = false) :
    preflightGate a = GateVerdict.block := by
  unfold preflightGate
  simp [h]

theorem preflight_fail_closed_chr36 (a : AstAuditSummary) (h : a.chr36Count > 0) :
    preflightGate a = GateVerdict.block := by
  unfold preflightGate
  have hne : (a.chr36Count == 0) = false := by
    cases hbeq : (a.chr36Count == 0) with
    | false => rfl
    | true =>
      have heq : a.chr36Count = 0 := beq_iff_eq.mp hbeq
      omega
  simp [hne]

theorem preflight_fail_closed_nonempty_violations (a : AstAuditSummary) (h : a.violations ≠ []) :
    preflightGate a = GateVerdict.block := by
  unfold preflightGate
  cases hv : a.violations with
  | nil => exact False.elim (h hv)
  | cons hd tl => simp

theorem preflight_fail_closed_conservation_breach (a : AstAuditSummary) (h : a.conservationOk = false) :
    preflightGate a = GateVerdict.block := by
  unfold preflightGate
  simp [h]

theorem preflight_fail_closed_retry_unbounded (a : AstAuditSummary) (h : a.retryBoundedOk = false) :
    preflightGate a = GateVerdict.block := by
  unfold preflightGate
  simp [h]

theorem preflight_allow_implies_zero_sarif_findings (a : AstAuditSummary) (h : preflightGate a = GateVerdict.allow) :
    sarifFindingCount a = 0 := by
  have ⟨_, _, hv, _, _⟩ := (preflight_allow_iff a).mp h
  simp [sarifFindingCount, hv]

theorem preflight_rule_violation_blocks (a : AstAuditSummary) (r : DlqRule) (hmem : r ∈ a.violations) :
    preflightGate a = GateVerdict.block := by
  apply preflight_fail_closed_nonempty_violations
  intro hnil
  rw [hnil] at hmem
  cases hmem

theorem preflight_verdict_dichotomy (a : AstAuditSummary) :
    preflightGate a = GateVerdict.allow ∨ preflightGate a = GateVerdict.block := by
  unfold preflightGate
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

end ProofGateDlqConservationAst
