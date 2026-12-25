-- SPDX-License-Identifier: MIT
import MetaAuditor

/-!
# MetaAuditorCleanSample
Valid proof example audited at compile time by `#assert_no_sorry`.
Compiles cleanly with exit code 0 under `lean --trust=0 -DwarningAsError=true`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProofGate.MetaAuditorCleanSample

theorem nat_add_zero_clean (n : Nat) : n + 0 = n :=
  Nat.add_zero n

theorem nat_add_comm_clean (a b : Nat) : a + b = b + a :=
  Nat.add_comm a b

#assert_no_sorry nat_add_zero_clean
#assert_no_sorry nat_add_comm_clean
#assert_no_sorry ProofGate.MetaAuditor.decideGate_deterministic
#assert_no_sorry ProofGate.MetaAuditor.allow_implies_distinct_actors
#assert_no_sorry ProofGate.MetaAuditor.counterexample_blocks_allow
#assert_no_sorry ProofGate.MetaAuditor.allow_implies_clean_kernel
#assert_no_sorry ProofGate.MetaAuditor.clean_submission_allows
#assert_no_sorry ProofGate.MetaAuditor.verdict_partition_xor

end ProofGate.MetaAuditorCleanSample
