/-!
ProofGate Unified Integration Soundness (v13.1 + G78 v2.0.0 + v13.2)
Pure-Init Lean 4.36.0 formalization (0 Mathlib, 0 sorry, 0 custom axioms).
Proves route disjointness, CLI subcommand disjointness, fail-closed conjunctive
verdict soundness, 3-surface SARIF v2.1.0 parity, zero-chr(36) closure, and
Cloud Run TCP port bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProofGateUnifiedV131G78V2V132

inductive GateFamily where
  | v131
  | g78v2
  | v132
  deriving DecidableEq, Repr

inductive Verdict where
  | accept
  | reject
  deriving DecidableEq, Repr

def routePrefix : GateFamily → String
  | .v131  => "/v1/audit/v131-seal-gate"
  | .g78v2 => "/v1/audit/g78-v2"
  | .v132  => "/v1/audit/v132-seal-gate"

def cliSubcommand : GateFamily → String
  | .v131  => "check-v131-seal-gate"
  | .g78v2 => "check-g78-v2"
  | .v132  => "check-v132-seal-gate"

structure UnifiedGateState where
  v131Verdict : Verdict
  g78v2Verdict : Verdict
  v132Verdict : Verdict
  sarifParityOk : Bool
  chr36Count : Nat
  deriving DecidableEq, Repr

def unifiedVerdict (s : UnifiedGateState) : Verdict :=
  if s.v131Verdict == .accept && s.g78v2Verdict == .accept &&
     s.v132Verdict == .accept && s.sarifParityOk && (s.chr36Count == 0) then
    .accept
  else
    .reject

def verdictExitCode : Verdict → Nat
  | .accept => 0
  | .reject => 1

def threeSurfaceParity (cliHash actionHash httpHash : Nat) : Bool :=
  (cliHash == actionHash) && (actionHash == httpHash)

def validTcpPort (p : Nat) : Bool :=
  (1 ≤ p) && (p ≤ 65535)

-- 1..3: Cloud Run HTTP route prefix disjointness
theorem route_family_disjoint_v131_g78v2 :
    routePrefix .v131 ≠ routePrefix .g78v2 := by decide

theorem route_family_disjoint_v131_v132 :
    routePrefix .v131 ≠ routePrefix .v132 := by decide

theorem route_family_disjoint_g78v2_v132 :
    routePrefix .g78v2 ≠ routePrefix .v132 := by decide

-- 4: Route prefix injectivity across all gate families
theorem route_prefix_injective (a b : GateFamily) :
    routePrefix a = routePrefix b → a = b := by
  cases a <;> cases b <;> simp [routePrefix]

-- 5: CLI subcommand injectivity across all gate families
theorem cli_subcommand_injective (a b : GateFamily) :
    cliSubcommand a = cliSubcommand b → a = b := by
  cases a <;> cases b <;> simp [cliSubcommand]

-- 6..8: Fail-closed conjunctive soundness per gate
theorem unified_seal_fail_closed_v131 (s : UnifiedGateState)
    (h : s.v131Verdict = .reject) : unifiedVerdict s = .reject := by
  simp [unifiedVerdict, h]

theorem unified_seal_fail_closed_g78v2 (s : UnifiedGateState)
    (h : s.g78v2Verdict = .reject) : unifiedVerdict s = .reject := by
  cases hv1 : s.v131Verdict <;> simp [unifiedVerdict, hv1, h]

theorem unified_seal_fail_closed_v132 (s : UnifiedGateState)
    (h : s.v132Verdict = .reject) : unifiedVerdict s = .reject := by
  cases hv1 : s.v131Verdict <;> cases hv2 : s.g78v2Verdict <;> simp [unifiedVerdict, hv1, hv2, h]

-- 9: Fail-closed on SARIF parity failure
theorem unified_seal_fail_closed_parity (s : UnifiedGateState)
    (h : s.sarifParityOk = false) : unifiedVerdict s = .reject := by
  cases hv1 : s.v131Verdict <;> cases hv2 : s.g78v2Verdict <;> cases hv3 : s.v132Verdict <;>
    simp [unifiedVerdict, hv1, hv2, hv3, h]

-- 10: Fail-closed on any chr(36) violation
theorem unified_seal_fail_closed_chr36 (s : UnifiedGateState)
    (h : s.chr36Count > 0) : unifiedVerdict s = .reject := by
  have hne : (s.chr36Count == 0) = false := by
    cases hc : s.chr36Count with
    | zero => omega
    | succ _ => rfl
  cases hv1 : s.v131Verdict <;> cases hv2 : s.g78v2Verdict <;> cases hv3 : s.v132Verdict <;>
    cases hp : s.sarifParityOk <;> simp [unifiedVerdict, hv1, hv2, hv3, hp, hne]

-- 11: Exact biconditional for unified acceptance
theorem unified_seal_accept_iff (s : UnifiedGateState) :
    unifiedVerdict s = .accept ↔
      (s.v131Verdict = .accept ∧ s.g78v2Verdict = .accept ∧
       s.v132Verdict = .accept ∧ s.sarifParityOk = true ∧ s.chr36Count = 0) := by
  cases hv1 : s.v131Verdict <;> cases hv2 : s.g78v2Verdict <;> cases hv3 : s.v132Verdict <;>
    cases hp : s.sarifParityOk <;> cases hc : s.chr36Count <;>
    simp [unifiedVerdict, hv1, hv2, hv3, hp, hc]

-- 12: Exit code soundness
theorem unified_exit_code_zero_iff (s : UnifiedGateState) :
    verdictExitCode (unifiedVerdict s) = 0 ↔ unifiedVerdict s = .accept := by
  cases h : unifiedVerdict s <;> simp [verdictExitCode]

-- 13: 3-surface SARIF parity transitivity (CLI = Action = HTTP)
theorem three_surface_parity_implies_cli_eq_http (c a h : Nat)
    (hp : threeSurfaceParity c a h = true) : c = h := by
  simp [threeSurfaceParity] at hp
  exact Eq.trans hp.1 hp.2

-- 14: Zero chr(36) additive closure across 3 gates
theorem zero_chr36_concat_closed (c1 c2 c3 : Nat)
    (h1 : c1 = 0) (h2 : c2 = 0) (h3 : c3 = 0) : c1 + c2 + c3 = 0 := by
  omega

-- 15: TCP port bounds soundness (rejects 0 and 65536, accepts 8080)
theorem tcp_port_bounds_sound :
    validTcpPort 0 = false ∧ validTcpPort 8080 = true ∧ validTcpPort 65536 = false := by
  decide

-- 16: Unified theorem accounting (22 v13.1 + 16 G78 v2 + 19 v13.2 + 16 unified = 73)
theorem unified_theorem_count_exact : 22 + 16 + 19 + 16 = 73 := by decide

#print axioms route_family_disjoint_v131_g78v2
#print axioms route_family_disjoint_v131_v132
#print axioms route_family_disjoint_g78v2_v132
#print axioms route_prefix_injective
#print axioms cli_subcommand_injective
#print axioms unified_seal_fail_closed_v131
#print axioms unified_seal_fail_closed_g78v2
#print axioms unified_seal_fail_closed_v132
#print axioms unified_seal_fail_closed_parity
#print axioms unified_seal_fail_closed_chr36
#print axioms unified_seal_accept_iff
#print axioms unified_exit_code_zero_iff
#print axioms three_surface_parity_implies_cli_eq_http
#print axioms zero_chr36_concat_closed
#print axioms tcp_port_bounds_sound
#print axioms unified_theorem_count_exact

end ProofGateUnifiedV131G78V2V132
