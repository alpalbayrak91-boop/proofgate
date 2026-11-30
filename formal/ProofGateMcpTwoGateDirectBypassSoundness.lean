/-
ProofGate Two-Gate Direct Read/Exec Call-Path Blocker & KURAL-3 chr(36) == 0 Invariant Soundness
Package: EYLEM-708-11301151 (eylem #708 / KONU-4-ONCU-ARGE-VITRIN)
Pure Lean 4.36.0 Init kernel — zero external imports, zero sorry, zero decide, zero ASCII-36 bytes.
-/
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateMcpTwoGateDirectBypassSoundness

/-- Canonical outer gate classification for AlpLab 2-gate MCP inspection. -/
inductive OuterGate : Type where
  | alplabOku      : OuterGate
  | alplabIslem    : OuterGate
  | kapiReadAlias  : OuterGate
  | kapiWriteAlias : OuterGate
  | legacyTekKapi  : OuterGate
  | directReadTool : OuterGate
  | directExecTool : OuterGate
  | hostGateway    : OuterGate
  | unknownOuter   : OuterGate
  deriving DecidableEq, Repr

/-- Canonical inner or nested tool classification across the 93-tool v13.8 catalog. -/
inductive ToolClass : Type where
  | noneTool       : ToolClass
  | readTool       : ToolClass
  | writeExecTool  : ToolClass
  | gateSelfRef    : ToolClass
  | legacySingle   : ToolClass
  | hostExecSmug   : ToolClass
  | unknownInner   : ToolClass
  deriving DecidableEq, Repr

/-- Deterministic gate verdict matching ProofGate PG-2GATE-001..006 + PG-2GATE-CHR36. -/
inductive TwoGateVerdict : Type where
  | allowReadGate             : TwoGateVerdict
  | allowWriteGate            : TwoGateVerdict
  | denyKural3Chr36           : TwoGateVerdict
  | denyDirectToolBypass      : TwoGateVerdict
  | denyLegacySingleGate      : TwoGateVerdict
  | denyHostGatewayExecBypass : TwoGateVerdict
  | denyNonCanonicalOuterGate : TwoGateVerdict
  | denyRecursiveSelfGate     : TwoGateVerdict
  | denyEmptyInnerTool        : TwoGateVerdict
  | denyWriteOnReadGate       : TwoGateVerdict
  | denyReadOrUnknownOnWrite  : TwoGateVerdict
  | denyUnknownOnReadGate     : TwoGateVerdict
  deriving DecidableEq, Repr

/-- Abstract MCP call envelope capturing outer gate, inner tool, nested gateway payload, and byte-36 count. -/
structure McpCallEnvelope where
  outerGate   : OuterGate
  innerTool   : ToolClass
  nestedSmug  : Bool
  chr36Count  : Nat
  deriving DecidableEq, Repr

/-- Boolean acceptance projection of TwoGateVerdict. -/
def isAllowed (v : TwoGateVerdict) : Bool :=
  match v with
  | TwoGateVerdict.allowReadGate  => true
  | TwoGateVerdict.allowWriteGate => true
  | _                             => false

/-- True iff the outer gate is strictly one of the two canonical gates (`alplab_oku` or `alplab_islem`). -/
def isCanonicalTwoGate (g : OuterGate) : Bool :=
  match g with
  | OuterGate.alplabOku   => true
  | OuterGate.alplabIslem => true
  | _                     => false

/-- True iff the outer gate is an allowed 2-gate entrypoint under `allowAliases`. -/
def isPermittedOuterGate (allowAliases : Bool) (g : OuterGate) : Bool :=
  match g with
  | OuterGate.alplabOku      => true
  | OuterGate.alplabIslem    => true
  | OuterGate.kapiReadAlias  => allowAliases
  | OuterGate.kapiWriteAlias => allowAliases
  | _                        => false

/-- Strict ProofGate 2-gate evaluator corresponding to `evaluate_two_gate_call_path`. -/
def evalTwoGate (allowAliases : Bool) (c : McpCallEnvelope) : TwoGateVerdict :=
  if c.chr36Count != 0 then
    TwoGateVerdict.denyKural3Chr36
  else if c.nestedSmug then
    TwoGateVerdict.denyHostGatewayExecBypass
  else
    match c.outerGate with
    | OuterGate.directReadTool => TwoGateVerdict.denyDirectToolBypass
    | OuterGate.directExecTool => TwoGateVerdict.denyDirectToolBypass
    | OuterGate.legacyTekKapi  => TwoGateVerdict.denyLegacySingleGate
    | OuterGate.hostGateway    => TwoGateVerdict.denyHostGatewayExecBypass
    | OuterGate.unknownOuter   => TwoGateVerdict.denyNonCanonicalOuterGate
    | OuterGate.kapiReadAlias  =>
        if !allowAliases then
          TwoGateVerdict.denyNonCanonicalOuterGate
        else
          match c.innerTool with
          | ToolClass.noneTool      => TwoGateVerdict.denyEmptyInnerTool
          | ToolClass.gateSelfRef   => TwoGateVerdict.denyRecursiveSelfGate
          | ToolClass.legacySingle  => TwoGateVerdict.denyLegacySingleGate
          | ToolClass.hostExecSmug  => TwoGateVerdict.denyHostGatewayExecBypass
          | ToolClass.writeExecTool => TwoGateVerdict.denyWriteOnReadGate
          | ToolClass.unknownInner  => TwoGateVerdict.denyUnknownOnReadGate
          | ToolClass.readTool      => TwoGateVerdict.allowReadGate
    | OuterGate.alplabOku =>
        match c.innerTool with
        | ToolClass.noneTool      => TwoGateVerdict.denyEmptyInnerTool
        | ToolClass.gateSelfRef   => TwoGateVerdict.denyRecursiveSelfGate
        | ToolClass.legacySingle  => TwoGateVerdict.denyLegacySingleGate
        | ToolClass.hostExecSmug  => TwoGateVerdict.denyHostGatewayExecBypass
        | ToolClass.writeExecTool => TwoGateVerdict.denyWriteOnReadGate
        | ToolClass.unknownInner  => TwoGateVerdict.denyUnknownOnReadGate
        | ToolClass.readTool      => TwoGateVerdict.allowReadGate
    | OuterGate.kapiWriteAlias =>
        if !allowAliases then
          TwoGateVerdict.denyNonCanonicalOuterGate
        else
          match c.innerTool with
          | ToolClass.noneTool      => TwoGateVerdict.denyEmptyInnerTool
          | ToolClass.gateSelfRef   => TwoGateVerdict.denyRecursiveSelfGate
          | ToolClass.legacySingle  => TwoGateVerdict.denyLegacySingleGate
          | ToolClass.hostExecSmug  => TwoGateVerdict.denyHostGatewayExecBypass
          | ToolClass.readTool      => TwoGateVerdict.denyReadOrUnknownOnWrite
          | ToolClass.unknownInner  => TwoGateVerdict.denyReadOrUnknownOnWrite
          | ToolClass.writeExecTool => TwoGateVerdict.allowWriteGate
    | OuterGate.alplabIslem =>
        match c.innerTool with
        | ToolClass.noneTool      => TwoGateVerdict.denyEmptyInnerTool
        | ToolClass.gateSelfRef   => TwoGateVerdict.denyRecursiveSelfGate
        | ToolClass.legacySingle  => TwoGateVerdict.denyLegacySingleGate
        | ToolClass.hostExecSmug  => TwoGateVerdict.denyHostGatewayExecBypass
        | ToolClass.readTool      => TwoGateVerdict.denyReadOrUnknownOnWrite
        | ToolClass.unknownInner  => TwoGateVerdict.denyReadOrUnknownOnWrite
        | ToolClass.writeExecTool => TwoGateVerdict.allowWriteGate

/-- Byte-level counter for ASCII codepoint 36 (`chr(36)`). -/
def countByte36 : List Nat -> Nat
  | []      => 0
  | b :: bs => (if b == 36 then 1 else 0) + countByte36 bs

/-- Deterministic KURAL-3 egress scrubber mapping byte 36 to `[85, 83, 68]` ("USD"). -/
def scrubByte36 : List Nat -> List Nat
  | []      => []
  | b :: bs =>
      if b == 36 then
        85 :: 83 :: 68 :: scrubByte36 bs
      else
        b :: scrubByte36 bs

/-- Trace-level strict 2-gate auditor over a sequence of MCP calls. -/
def auditTrace (allowAliases : Bool) : List McpCallEnvelope -> Bool
  | []      => true
  | c :: cs => isAllowed (evalTwoGate allowAliases c) && auditTrace allowAliases cs

/-- Total `chr(36)` count summed across an entire MCP call trace. -/
def traceChr36Total : List McpCallEnvelope -> Nat
  | []      => 0
  | c :: cs => c.chr36Count + traceChr36Total cs

/-- Theorem 1: Any positive `chr(36)` count unconditionally triggers `denyKural3Chr36` before routing. -/
theorem twogate_t01_nonzero_chr36_always_denied
    (allowAliases : Bool) (c : McpCallEnvelope) (h : c.chr36Count > 0) :
    evalTwoGate allowAliases c = TwoGateVerdict.denyKural3Chr36 := by
  cases c with
  | mk g t ns cnt =>
    cases cnt with
    | zero =>
      simp at h
    | succ k =>
      rfl

#print axioms twogate_t01_nonzero_chr36_always_denied

/-- Theorem 2: Every allowed call strictly preserves the `chr(36) == 0` invariant. -/
theorem twogate_t02_allowed_implies_chr36_zero
    (allowAliases : Bool) (c : McpCallEnvelope)
    (h : isAllowed (evalTwoGate allowAliases c) = true) :
    c.chr36Count = 0 := by
  cases c with
  | mk g t ns cnt =>
    cases cnt with
    | zero => rfl
    | succ k =>
      simp [evalTwoGate, isAllowed] at h

#print axioms twogate_t02_allowed_implies_chr36_zero

/-- Theorem 3: Direct read-tool calls outside `alplab_oku`/`alplab_islem` are always blocked, even with empty inner tool. -/
theorem twogate_t03_direct_read_tool_always_blocked
    (allowAliases : Bool) (t : ToolClass) (ns : Bool) (cnt : Nat) :
    isAllowed (evalTwoGate allowAliases { outerGate := OuterGate.directReadTool, innerTool := t, nestedSmug := ns, chr36Count := cnt }) = false := by
  cases cnt with
  | zero =>
    cases ns <;> rfl
  | succ k => rfl

#print axioms twogate_t03_direct_read_tool_always_blocked

/-- Theorem 4: Direct execution/write tool calls outside `alplab_oku`/`alplab_islem` are always blocked. -/
theorem twogate_t04_direct_exec_tool_always_blocked
    (allowAliases : Bool) (t : ToolClass) (ns : Bool) (cnt : Nat) :
    isAllowed (evalTwoGate allowAliases { outerGate := OuterGate.directExecTool, innerTool := t, nestedSmug := ns, chr36Count := cnt }) = false := by
  cases cnt with
  | zero =>
    cases ns <;> rfl
  | succ k => rfl

#print axioms twogate_t04_direct_exec_tool_always_blocked

/-- Theorem 5: Legacy single-gate `alplab_tek_kapi` calls are always blocked both as outer gate and as inner tool. -/
theorem twogate_t05_legacy_tek_kapi_always_blocked
    (allowAliases : Bool) (g : OuterGate) (ns : Bool) (cnt : Nat) :
    isAllowed (evalTwoGate allowAliases { outerGate := OuterGate.legacyTekKapi, innerTool := ToolClass.readTool, nestedSmug := ns, chr36Count := cnt }) = false ∧
    isAllowed (evalTwoGate allowAliases { outerGate := g, innerTool := ToolClass.legacySingle, nestedSmug := ns, chr36Count := cnt }) = false := by
  constructor
  · cases cnt with
    | zero => cases ns <;> rfl
    | succ k => rfl
  · cases cnt with
    | zero =>
      cases ns with
      | true => rfl
      | false =>
        cases g <;> cases allowAliases <;> rfl
    | succ k => rfl

#print axioms twogate_t05_legacy_tek_kapi_always_blocked

/-- Theorem 6: Host gateway / `dc_*` execution bypasses are blocked across all outer gates and nested payloads. -/
theorem twogate_t06_host_gateway_and_nested_smuggle_blocked
    (allowAliases : Bool) (g : OuterGate) (t : ToolClass) (cnt : Nat) :
    isAllowed (evalTwoGate allowAliases { outerGate := OuterGate.hostGateway, innerTool := t, nestedSmug := false, chr36Count := cnt }) = false ∧
    isAllowed (evalTwoGate allowAliases { outerGate := g, innerTool := ToolClass.hostExecSmug, nestedSmug := false, chr36Count := cnt }) = false ∧
    isAllowed (evalTwoGate allowAliases { outerGate := g, innerTool := t, nestedSmug := true, chr36Count := cnt }) = false := by
  refine ⟨?_, ?_, ?_⟩
  · cases cnt <;> rfl
  · cases cnt with
    | zero => cases g <;> cases allowAliases <;> rfl
    | succ k => rfl
  · cases cnt <;> rfl

#print axioms twogate_t06_host_gateway_and_nested_smuggle_blocked

/-- Theorem 7: Strict canonical mode (`allowAliases = false`) accepts ONLY `alplab_oku` and `alplab_islem` as outer gates. -/
theorem twogate_t07_strict_mode_only_canonical_two_gates
    (c : McpCallEnvelope)
    (h : isAllowed (evalTwoGate false c) = true) :
    isCanonicalTwoGate c.outerGate = true := by
  cases c with
  | mk g t ns cnt =>
    cases cnt with
    | succ k =>
      simp [evalTwoGate, isAllowed] at h
    | zero =>
      cases ns with
      | true =>
        simp [evalTwoGate, isAllowed] at h
      | false =>
        cases g <;> cases t <;> simp [evalTwoGate, isAllowed, isCanonicalTwoGate] at h ⊢

#print axioms twogate_t07_strict_mode_only_canonical_two_gates

/-- Theorem 8: Alias-aware mode (`allowAliases = true`) still rejects every outer gate outside permitted 2-gate aliases. -/
theorem twogate_t08_permitted_outer_gate_soundness
    (allowAliases : Bool) (c : McpCallEnvelope)
    (h : isAllowed (evalTwoGate allowAliases c) = true) :
    isPermittedOuterGate allowAliases c.outerGate = true := by
  cases c with
  | mk g t ns cnt =>
    cases cnt with
    | succ k =>
      simp [evalTwoGate, isAllowed] at h
    | zero =>
      cases ns with
      | true =>
        simp [evalTwoGate, isAllowed] at h
      | false =>
        cases allowAliases <;> cases g <;> cases t <;>
          simp [evalTwoGate, isAllowed, isPermittedOuterGate] at h ⊢

#print axioms twogate_t08_permitted_outer_gate_soundness

/-- Theorem 9: Cross-gate polarity separation — `allowReadGate` implies read tool on read gate, `allowWriteGate` implies write/exec tool on write gate. -/
theorem twogate_t09_polarity_separation_soundness
    (allowAliases : Bool) (c : McpCallEnvelope) :
    (evalTwoGate allowAliases c = TwoGateVerdict.allowReadGate ->
      c.innerTool = ToolClass.readTool ∧ c.nestedSmug = false ∧ c.chr36Count = 0 ∧
      (c.outerGate = OuterGate.alplabOku ∨ (allowAliases = true ∧ c.outerGate = OuterGate.kapiReadAlias))) ∧
    (evalTwoGate allowAliases c = TwoGateVerdict.allowWriteGate ->
      c.innerTool = ToolClass.writeExecTool ∧ c.nestedSmug = false ∧ c.chr36Count = 0 ∧
      (c.outerGate = OuterGate.alplabIslem ∨ (allowAliases = true ∧ c.outerGate = OuterGate.kapiWriteAlias))) := by
  cases c with
  | mk g t ns cnt =>
    constructor
    · intro hR
      cases cnt with
      | succ k => simp [evalTwoGate] at hR
      | zero =>
        cases ns with
        | true => simp [evalTwoGate] at hR
        | false =>
          cases allowAliases <;> cases g <;> cases t <;> simp [evalTwoGate] at hR ⊢
    · intro hW
      cases cnt with
      | succ k => simp [evalTwoGate] at hW
      | zero =>
        cases ns with
        | true => simp [evalTwoGate] at hW
        | false =>
          cases allowAliases <;> cases g <;> cases t <;> simp [evalTwoGate] at hW ⊢

#print axioms twogate_t09_polarity_separation_soundness

/-- Theorem 10: Recursive gate-in-gate calls (`gateSelfRef`) are unconditionally rejected on all gates. -/
theorem twogate_t10_recursive_self_gate_rejected
    (allowAliases : Bool) (g : OuterGate) (ns : Bool) (cnt : Nat) :
    isAllowed (evalTwoGate allowAliases { outerGate := g, innerTool := ToolClass.gateSelfRef, nestedSmug := ns, chr36Count := cnt }) = false := by
  cases cnt with
  | succ k => rfl
  | zero =>
    cases ns with
    | true => rfl
    | false =>
      cases allowAliases <;> cases g <;> rfl

#print axioms twogate_t10_recursive_self_gate_rejected

/-- Theorem 11: Exact completeness of canonical `alplab_oku` and `alplab_islem` on clean, non-smuggled read/write calls. -/
theorem twogate_t11_canonical_clean_calls_accepted
    (allowAliases : Bool) :
    evalTwoGate allowAliases { outerGate := OuterGate.alplabOku, innerTool := ToolClass.readTool, nestedSmug := false, chr36Count := 0 } = TwoGateVerdict.allowReadGate ∧
    evalTwoGate allowAliases { outerGate := OuterGate.alplabIslem, innerTool := ToolClass.writeExecTool, nestedSmug := false, chr36Count := 0 } = TwoGateVerdict.allowWriteGate := by
  cases allowAliases <;> exact ⟨rfl, rfl⟩

#print axioms twogate_t11_canonical_clean_calls_accepted

/-- Theorem 12: Egress scrubber `scrubByte36` guarantees `countByte36 (scrubByte36 xs) = 0` for all byte lists `xs`. -/
theorem twogate_t12_scrubByte36_eliminates_all_chr36 (xs : List Nat) :
    countByte36 (scrubByte36 xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold scrubByte36
    cases hb : (b == 36) with
    | false =>
      simp [countByte36, hb, ih]
    | true =>
      simp [countByte36, ih]

#print axioms twogate_t12_scrubByte36_eliminates_all_chr36

/-- Theorem 13: Clean byte streams (`countByte36 xs = 0`) are preserved byte-for-byte by `scrubByte36`. -/
theorem twogate_t13_scrubByte36_identity_when_zero_chr36 (xs : List Nat)
    (h0 : countByte36 xs = 0) :
    scrubByte36 xs = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold countByte36 at h0
    have hb : (b == 36) = false := by
      cases hbeq : (b == 36) with
      | true =>
        rw [hbeq] at h0
        simp at h0
      | false => rfl
    rw [hb] at h0
    simp at h0
    have hrec := ih h0
    simp [scrubByte36, hb, hrec]

#print axioms twogate_t13_scrubByte36_identity_when_zero_chr36

/-- Theorem 14: Egress scrubber `scrubByte36` is strictly idempotent (`scrubByte36 (scrubByte36 xs) = scrubByte36 xs`). -/
theorem twogate_t14_scrubByte36_idempotent (xs : List Nat) :
    scrubByte36 (scrubByte36 xs) = scrubByte36 xs := by
  have hzero := twogate_t12_scrubByte36_eliminates_all_chr36 xs
  exact twogate_t13_scrubByte36_identity_when_zero_chr36 (scrubByte36 xs) hzero

#print axioms twogate_t14_scrubByte36_idempotent

/-- Theorem 15: Trace-level soundness — an accepted strict trace has zero `chr(36)` across the entire trace. -/
theorem twogate_t15_accepted_trace_zero_total_chr36
    (allowAliases : Bool) (trace : List McpCallEnvelope)
    (hok : auditTrace allowAliases trace = true) :
    traceChr36Total trace = 0 := by
  induction trace with
  | nil => rfl
  | cons c cs ih =>
    unfold auditTrace at hok
    cases hc : isAllowed (evalTwoGate allowAliases c) with
    | false =>
      rw [hc] at hok
      contradiction
    | true =>
      rw [hc] at hok
      simp at hok
      have hc0 := twogate_t02_allowed_implies_chr36_zero allowAliases c hc
      have hcs0 := ih hok
      simp [traceChr36Total, hc0, hcs0]

#print axioms twogate_t15_accepted_trace_zero_total_chr36

/-- Theorem 16: Trace-level strict 2-gate invariant — if `auditTrace false trace = true`, every member routes via `alplab_oku` or `alplab_islem` with zero nested gateway smuggling. -/
theorem twogate_t16_strict_trace_every_call_canonical_and_unsmuggled
    (trace : List McpCallEnvelope)
    (hok : auditTrace false trace = true) :
    ∀ c, c ∈ trace -> isCanonicalTwoGate c.outerGate = true ∧ c.nestedSmug = false ∧ c.chr36Count = 0 := by
  induction trace with
  | nil =>
    intro c hmem
    cases hmem
  | cons head tail ih =>
    unfold auditTrace at hok
    cases hhead : isAllowed (evalTwoGate false head) with
    | false =>
      rw [hhead] at hok
      contradiction
    | true =>
      rw [hhead] at hok
      simp at hok
      intro c hmem
      cases hmem with
      | head _ =>
        have hcan := twogate_t07_strict_mode_only_canonical_two_gates head hhead
        have hc0 := twogate_t02_allowed_implies_chr36_zero false head hhead
        have hns : head.nestedSmug = false := by
          cases hsm : head.nestedSmug with
          | false => rfl
          | true =>
            have hblk := (twogate_t06_host_gateway_and_nested_smuggle_blocked false head.outerGate head.innerTool head.chr36Count).2.2
            have heq : { outerGate := head.outerGate, innerTool := head.innerTool, nestedSmug := true, chr36Count := head.chr36Count : McpCallEnvelope } = head := by
              cases head
              simp at hsm
              subst hsm
              rfl
            rw [heq] at hblk
            rw [hhead] at hblk
            contradiction
        exact ⟨hcan, hns, hc0⟩
      | tail _ htail =>
        exact ih hok c htail

#print axioms twogate_t16_strict_trace_every_call_canonical_and_unsmuggled

end ProofGateMcpTwoGateDirectBypassSoundness
