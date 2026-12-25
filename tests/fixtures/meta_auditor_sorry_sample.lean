-- SPDX-License-Identifier: MIT
import MetaAuditor

/-!
# meta_auditor_sorry_sample
Adversarial CI fixture containing an incomplete proof (`sorry`).
Must fail compilation specifically due to `META_AUDITOR_SORRY_DETECTED`
raised by `#assert_no_sorry`, NOT due to syntax or type errors.
Note: `warningAsError` is intentionally omitted here so that Lean's default
`declaration uses 'sorry'` warning alone would NOT fail compilation — proving
that `#assert_no_sorry` itself halts compilation with non-zero exit code.
-/

set_option autoImplicit false

namespace ProofGate.MetaAuditorSorrySample

theorem llm_incomplete_claim (n : Nat) : n + 1 = n := by
  sorry

#assert_no_sorry llm_incomplete_claim

end ProofGate.MetaAuditorSorrySample
