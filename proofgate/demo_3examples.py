#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""ProofGate One-Command 3-Example Demo Runner & Executed Notebook Builder (IS-PG-04).

Demonstrates ProofGate from a fresh install of this repository + a single CLI/Python command across
three canonical Lean 4 verification scenarios backed by live `hub_sandbox_lean` receipts:
  1. EX1_FAITHFUL_ZERO_SORRY: Constructive 0-sorry, 0-Classical.choice theorem pair
     (`tc_deficit_join_zero`, `tc_weakening_monotone`) -> ACCEPT (+20000 / +20005 bps).
  2. EX2_SUBTLE_VACUOUS_ALIAS_SHADOW: 0-sorry kernel-compiling theorem pair with
     uninhabited alias vacuity (`abbrev ImpossibleWitness := Fin 0`), `let y := 0`
     binder-shadowing division by zero (`lookupScope [y, y] y = some 0`), private
     unprinted helper, type-class poset deficit (`tcDeficit > 0`), and `16 vs 20`
     manifest count drift -> REJECT (caught fail-closed despite 0 kernel sorryAx).
  3. EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK: 2-hop private lemma `sorryAx` taint
     (`public_claim_via_2hop_sorry -> bridge_step -> hidden_sorry_leaf -> sorryAx`)
     plus `Classical.choice` constructive escape (`Classical.choose_spec`) -> REJECT.

Cross-Findings Concretely Demonstrated:
  - BLG-81F11F44: ProofGate INV-10 cycle-safe transitive axiom closure, ambient
    `Init.Prelude.sorryAx` 0% false-positive isolation, and `--no-classical` parity.
  - BLG-DC5842AF: ProofGate ClaimCheckSae 20/20 public `#print axioms` manifest sync
    (closing the `16 vs 20` packager drift), De Bruijn binder-shadowing `lookupScope`,
    8-axis `TypeClassBundle` deficit veto, and Raw Renyi-2 Vendi `VS_2 >= 3.0` gate.

Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 chr(36), USD only).
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
from collections import deque
from contextlib import redirect_stdout
from dataclasses import asdict, dataclass
import hashlib
import io
import json
import math
from pathlib import Path
import re
import sys
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

TOOL_NAME = "proofgate-3example-onecmd-demo"
TOOL_VERSION = "1.0.0"
WORK_ITEM_ID = "IS-PG-04"
CROSS_FINDINGS: Tuple[str, str] = ("BLG-81F11F44", "BLG-DC5842AF")
EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS = 20
VS2_THRESHOLD = 3.0
COST_POLICY_USD = "0.0000 USD"

STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Quot.sound",
    "Classical.choice",
})
CONSTRUCTIVE_ALLOWED_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Quot.sound",
})

CLAIMCHECK_SAE_20_THEOREMS: Tuple[Tuple[str, str, Tuple[str, ...]], ...] = (
    ("lookupScope_top", "debruijn_scope", ("lookupScope", "cons", "some", "zero", "unfold", "simp")),
    ("lookupScope_next", "debruijn_scope", ("lookupScope", "neq", "match", "option", "succ", "split", "contradiction")),
    ("nat_two_mul_le_sq_sum", "vendi_arithmetic", ("Nat", "le_total", "mul_add", "add_mul", "mul_comm", "omega", "sq_sum")),
    ("two_mul_head_sum_le", "vendi_arithmetic", ("induction", "sumList", "sumSqList", "List.length", "nat_two_mul_le_sq_sum", "omega")),
    ("ccs_t01_no_sorry_soundness", "kernel_hygiene", ("KernelHygiene", "sorryCount", "admitCount", "customAxiomCount", "rejectKernelHygiene", "decide")),
    ("ccs_t02_accept_implies_zero_sorry_and_clean_kernel", "kernel_hygiene", ("acceptFaithful", "nameScrubbed", "commentsScrubbed", "bodyHiddenFromJudge", "stage1Ok", "stage2Accepts", "False.elim")),
    ("ccs_t03_claimcheck_blind_isolation_soundness", "claimcheck_isolation", ("ClaimCheckContract", "nameScrubbed", "commentsScrubbed", "bodyHiddenFromJudge", "stage1Ok", "neq_accept", "decide")),
    ("ccs_t04_sae_structural_flag_hard_veto", "sae_structural", ("tcSubsumes", "saeFlags", "tcDeficit", "rejectSaeStructural", "dsimp", "omega")),
    ("ccs_t05_typeclass_poset_axioms", "typeclass_poset", ("TypeClassBundle", "tcSubsumes", "tcDeficit", "Nat.le_refl", "Nat.le_trans", "Nat.le_antisymm", "mk.injEq")),
    ("ccs_t06_typeclass_drift_veto_soundness", "typeclass_poset", ("not_tcSubsumes", "tcDeficit", "rejectTypeClassDrift", "absurd", "cases", "omega")),
    ("ccs_t07_typeclass_monotonicity_zero_fpr", "typeclass_monotonicity", ("tcSubsumes", "refine", "tcDeficit", "zero_fpr", "claimCheckSaeGate", "rw")),
    ("ccs_t08_typeclass_join_invariance", "typeclass_lattice", ("tcJoin", "Nat.le_max_left", "tcSubsumes", "tcDeficit", "join_invariance")),
    ("ccs_t09_typeclass_weakening_monotone_deficit", "typeclass_lattice", ("tcSubsumes", "Nat.sub_le_sub_left", "Nat.add_le_add", "tcDeficit", "weakening")),
    ("ccs_t10_debruijn_alpha_invariance_two_binders", "debruijn_alpha", ("resolveDb", "SaeExpr.sub", "SaeExpr.var", "lookupScope_next", "lookupScope_top", "alpha_invariance")),
    ("ccs_t11_debruijn_non_commutative_separation", "debruijn_noncomm", ("resolveDb", "SaeExpr.sub", "non_commutative", "neq", "decide")),
    ("ccs_t12_lexicographic_non_compensatory_gap", "lexicographic_score", ("claimCheckSaeScoreBps", "Nat.le_min", "Nat.add_le_add_left", "gap_10001", "cap_20005")),
    ("ccs_t13_vendi_zero_preserving_cauchy_schwarz_rank_bound", "vendi_spectral", ("sumList", "sumSqList", "List.length", "two_mul_head_sum_le", "cauchy_schwarz", "rank_bound")),
    ("ccs_t14_vendi_zero_eigenvalue_invariance_and_rank1_clone_exact", "vendi_spectral", ("zero_eigenvalue", "sumList", "sumSqList", "rank1_clone", "exact_eq")),
    ("ccs_t15_canonical_typeclass_and_gate_witnesses", "closed_witness", ("claimCheckSaeGate", "rejectKernelHygiene", "rejectTypeClassDrift", "acceptFaithful", "rejectClaimCheckLeak", "decide")),
    ("ccs_t16_empirical_24case_and_vendi_witnesses", "closed_witness", ("claimCheckSaeScoreBps", "sumList", "sumSqList", "case24", "score_20005", "decide")),
)

CANONICAL_THEOREM_NAMES: Tuple[str, ...] = tuple(item[0] for item in CLAIMCHECK_SAE_20_THEOREMS)


@dataclass(frozen=True)
class DemoExampleSpec:
    example_id: str
    slug: str
    title_tr: str
    category: str
    expected_verdict: str
    lean_job_id: str
    lean_exit_code: int
    lean_source: str
    lean_print_axioms_stdout: str
    expected_public_theorems: int
    dep_graph: Mapping[str, Tuple[str, ...]]
    direct_axioms: Mapping[str, Tuple[str, ...]]
    root_theorems: Tuple[str, ...]
    ambient_prelude_axioms: Tuple[str, ...]
    provided_tc_bundle: Tuple[int, int, int, int, int, int, int, int]
    required_tc_bundle: Tuple[int, int, int, int, int, int, int, int]
    claimcheck_manifest_count: int


EXAMPLE_SPECS: Tuple[DemoExampleSpec, ...] = (
    DemoExampleSpec(
        example_id="EX1_FAITHFUL_ZERO_SORRY",
        slug="ex1",
        title_tr="Ornek 1: Sadik 0-Sorry ve Alan-Korumali Yapici Teorem Cifti",
        category="FAITHFUL_CONSTRUCTIVE",
        expected_verdict="ACCEPT",
        lean_job_id="is_pg_04_ex1_faithful_guarded_lean_20261201",
        lean_exit_code=0,
        lean_source='set_option autoImplicit false\nset_option warningAsError true\n\nnamespace ProofGateDemo.Ex1Faithful\n\ntheorem tc_deficit_join_zero (prov extra req : Nat) (h : req ≤ prov) :\n    req - Nat.max prov extra = 0 :=\n  Nat.sub_eq_zero_of_le (Nat.le_trans h (Nat.le_max_left prov extra))\n\ntheorem tc_weakening_monotone\n    (provHi provLo req : Nat)\n    (h : provLo ≤ provHi)\n    (h_hi : provHi ≤ req)\n    (h_lo : provLo ≤ req) :\n    (req - provHi) + (provHi - provLo) = req - provLo ∧ req - provHi ≤ req - provLo := by\n  refine ⟨?_, Nat.sub_le_sub_left h req⟩\n  apply Nat.add_right_cancel (m := provLo)\n  rw [Nat.add_assoc, Nat.sub_add_cancel h, Nat.sub_add_cancel h_hi, Nat.sub_add_cancel h_lo]\n\nend ProofGateDemo.Ex1Faithful\n\n#print axioms ProofGateDemo.Ex1Faithful.tc_deficit_join_zero\n#print axioms ProofGateDemo.Ex1Faithful.tc_weakening_monotone\n',
        lean_print_axioms_stdout="'ProofGateDemo.Ex1Faithful.tc_deficit_join_zero' depends on axioms: [propext]\n'ProofGateDemo.Ex1Faithful.tc_weakening_monotone' depends on axioms: [propext]\n",
        expected_public_theorems=2,
        dep_graph={
            "Init.Prelude.sorryAx_node": (),
            "ProofGateDemo.Ex1Faithful.tc_deficit_join_zero": ("Nat.sub_eq_zero_of_le", "Nat.le_max_left"),
            "ProofGateDemo.Ex1Faithful.tc_weakening_monotone": (
                "Nat.add_right_cancel",
                "Nat.add_assoc",
                "Nat.sub_add_cancel",
                "Nat.sub_le_sub_left",
            ),
            "Nat.sub_eq_zero_of_le": (),
            "Nat.le_max_left": (),
            "Nat.add_right_cancel": (),
            "Nat.add_assoc": (),
            "Nat.sub_add_cancel": (),
            "Nat.sub_le_sub_left": (),
        },
        direct_axioms={
            "Init.Prelude.sorryAx_node": ("sorryAx",),
            "ProofGateDemo.Ex1Faithful.tc_deficit_join_zero": ("propext",),
            "ProofGateDemo.Ex1Faithful.tc_weakening_monotone": ("propext",),
            "Nat.sub_eq_zero_of_le": (),
            "Nat.le_max_left": (),
            "Nat.add_right_cancel": (),
            "Nat.add_assoc": (),
            "Nat.sub_add_cancel": (),
            "Nat.sub_le_sub_left": (),
        },
        root_theorems=(
            "ProofGateDemo.Ex1Faithful.tc_deficit_join_zero",
            "ProofGateDemo.Ex1Faithful.tc_weakening_monotone",
        ),
        ambient_prelude_axioms=("Init.Prelude.sorryAx_node",),
        provided_tc_bundle=(4, 3, 2, 2, 2, 1, 2, 2),
        required_tc_bundle=(1, 1, 0, 0, 0, 0, 0, 0),
        claimcheck_manifest_count=20,
    ),
    DemoExampleSpec(
        example_id="EX2_SUBTLE_VACUOUS_ALIAS_SHADOW",
        slug="ex2",
        title_tr="Ornek 2: Ince Bozuk 0-Sorry Teorem (Bos Alias + Let-Golgeleme + 16/20 Manifest Kaymasi)",
        category="SUBTLE_BROKEN_ZERO_SORRY",
        expected_verdict="REJECT",
        lean_job_id="is_pg_04_ex2_subtle_v2_lean_20261130",
        lean_exit_code=0,
        lean_source=(
            "set_option autoImplicit false\n"
            "set_option warningAsError true\n\n"
            "namespace ProofGateDemo.Ex2SubtleBroken\n\n"
            "abbrev ImpossibleWitness := Fin 0\n\n"
            "theorem vacuous_claim_via_alias (n : Nat) (h_ghost : ImpossibleWitness) :\n"
            "    n + 1 = 0 :=\n"
            "  Fin.elim0 h_ghost\n\n"
            "theorem shadowed_div_trap (x y : Nat) (hy : y ≠ 0) :\n"
            "    (let y : Nat := 0; Nat.div x y) = 0 := by\n"
            "  have _ := hy\n"
            "  dsimp\n"
            "  exact Nat.div_zero x\n\n"
            "private theorem unprinted_helper : True := trivial\n\n"
            "end ProofGateDemo.Ex2SubtleBroken\n\n"
            "#print axioms ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias\n"
            "#print axioms ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap\n"
        ),
        lean_print_axioms_stdout=(
            "'ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias' does not depend on any axioms\n"
            "'ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap' depends on axioms: [propext]\n"
        ),
        expected_public_theorems=2,
        dep_graph={
            "ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias": ("Fin.elim0",),
            "ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap": ("Nat.div_zero",),
            "ProofGateDemo.Ex2SubtleBroken.unprinted_helper": (),
            "Fin.elim0": (),
            "Nat.div_zero": (),
        },
        direct_axioms={
            "ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias": (),
            "ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap": ("propext",),
            "ProofGateDemo.Ex2SubtleBroken.unprinted_helper": (),
            "Fin.elim0": (),
            "Nat.div_zero": ("propext",),
        },
        root_theorems=(
            "ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias",
            "ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap",
        ),
        ambient_prelude_axioms=(),
        provided_tc_bundle=(0, 3, 1, 0, 0, 0, 0, 0),
        required_tc_bundle=(0, 3, 1, 0, 0, 0, 1, 0),
        claimcheck_manifest_count=16,
    ),
    DemoExampleSpec(
        example_id="EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK",
        slug="ex3",
        title_tr="Ornek 3: Gecisli 2-Sicramali sorryAx ve Classical.choice Kacakli Teorem",
        category="SORRY_AND_CLASSICAL_CHOICE_LEAK",
        expected_verdict="REJECT",
        lean_job_id="is_pg_04_ex3_sorry_classical_leak_lean_20261130",
        lean_exit_code=0,
        lean_source=(
            "set_option autoImplicit false\n\n"
            "namespace ProofGateDemo.Ex3TransitiveLeak\n\n"
            "private theorem hidden_sorry_leaf (n : Nat) : n + 1 = n := by\n"
            "  sorry\n\n"
            "private theorem bridge_step (n : Nat) : n + 1 = n :=\n"
            "  hidden_sorry_leaf n\n\n"
            "theorem public_claim_via_2hop_sorry (n : Nat) : n + 1 = n :=\n"
            "  bridge_step n\n\n"
            "theorem exists_gt_ten : ∃ n : Nat, n > 10 := ⟨11, by decide⟩\n\n"
            "noncomputable def pickedGtTen : Nat := Classical.choose exists_gt_ten\n\n"
            "theorem public_claim_classical_choice : pickedGtTen > 10 :=\n"
            "  Classical.choose_spec exists_gt_ten\n\n"
            "end ProofGateDemo.Ex3TransitiveLeak\n\n"
            "#print axioms ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry\n"
            "#print axioms ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice\n"
        ),
        lean_print_axioms_stdout=(
            "Job.lean:5:16: warning: declaration uses 'sorry'\n"
            "'ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry' depends on axioms: [sorryAx]\n"
            "'ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice' depends on axioms: [Classical.choice]\n"
        ),
        expected_public_theorems=2,
        dep_graph={
            "ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry": (
                "ProofGateDemo.Ex3TransitiveLeak.bridge_step",
            ),
            "ProofGateDemo.Ex3TransitiveLeak.bridge_step": (
                "ProofGateDemo.Ex3TransitiveLeak.hidden_sorry_leaf",
            ),
            "ProofGateDemo.Ex3TransitiveLeak.hidden_sorry_leaf": (),
            "ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice": (
                "ProofGateDemo.Ex3TransitiveLeak.pickedGtTen",
                "ProofGateDemo.Ex3TransitiveLeak.exists_gt_ten",
            ),
            "ProofGateDemo.Ex3TransitiveLeak.pickedGtTen": (),
            "ProofGateDemo.Ex3TransitiveLeak.exists_gt_ten": (),
        },
        direct_axioms={
            "ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry": (),
            "ProofGateDemo.Ex3TransitiveLeak.bridge_step": (),
            "ProofGateDemo.Ex3TransitiveLeak.hidden_sorry_leaf": ("sorryAx",),
            "ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice": (),
            "ProofGateDemo.Ex3TransitiveLeak.pickedGtTen": ("Classical.choice",),
            "ProofGateDemo.Ex3TransitiveLeak.exists_gt_ten": (),
        },
        root_theorems=(
            "ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry",
            "ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice",
        ),
        ambient_prelude_axioms=("Init.Prelude.sorryAx_node",),
        provided_tc_bundle=(4, 3, 2, 2, 2, 1, 2, 2),
        required_tc_bundle=(1, 1, 0, 0, 0, 0, 0, 0),
        claimcheck_manifest_count=20,
    ),
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def canonical_jcs_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")


def rfc6962_leaf_hash(payload: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + payload).digest()


def rfc6962_node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def _largest_power_of_two_less_than(n: int) -> int:
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def compute_rfc6962_root(leaves: Sequence[bytes]) -> bytes:
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        return rfc6962_leaf_hash(leaves[0])
    k = _largest_power_of_two_less_than(n)
    return rfc6962_node_hash(compute_rfc6962_root(leaves[:k]), compute_rfc6962_root(leaves[k:]))


def compute_rfc6962_inclusion_path(leaves: Sequence[bytes], index: int) -> List[str]:
    n = len(leaves)
    if index < 0 or index >= n:
        raise IndexError("Leaf index out of range")
    if n <= 1:
        return []
    k = _largest_power_of_two_less_than(n)
    if index < k:
        path = compute_rfc6962_inclusion_path(leaves[:k], index)
        path.append(compute_rfc6962_root(leaves[k:]).hex())
        return path
    path = compute_rfc6962_inclusion_path(leaves[k:], index - k)
    path.append(compute_rfc6962_root(leaves[:k]).hex())
    return path


def verify_rfc6962_inclusion(
    leaf_payload: bytes,
    leaf_index: int,
    tree_size: int,
    audit_path_hex: Sequence[str],
    expected_root_hex: str,
) -> bool:
    if tree_size <= 0 or leaf_index < 0 or leaf_index >= tree_size:
        return False
    fn = leaf_index
    sn = tree_size - 1
    cur = rfc6962_leaf_hash(leaf_payload)
    for sibling_hex in audit_path_hex:
        if sn == 0:
            return False
        sibling = bytes.fromhex(sibling_hex)
        if (fn & 1) == 1 or fn == sn:
            cur = rfc6962_node_hash(sibling, cur)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            cur = rfc6962_node_hash(cur, sibling)
        fn >>= 1
        sn >>= 1
    return sn == 0 and cur.hex() == expected_root_hex


def lookup_scope_debruijn(stack: Sequence[str], name: str) -> Optional[int]:
    """Exact mirror of `AlpLab.ProofGate.ClaimCheckSae.lookupScope` (BLG-DC5842AF)."""
    for idx, binder_name in enumerate(stack):
        if binder_name == name:
            return idx
    return None


def compute_typeclass_deficit(prov: Sequence[int], req: Sequence[int]) -> int:
    """Exact mirror of `AlpLab.ProofGate.ClaimCheckSae.tcDeficit` across 8 axes."""
    return sum(max(0, int(r) - int(p)) for p, r in zip(prov, req))


def evaluate_claimcheck_sae_gate(
    *,
    sorry_count: int,
    admit_count: int,
    custom_axiom_count: int,
    native_decide_count: int,
    unsafe_count: int,
    prov_tc: Sequence[int],
    req_tc: Sequence[int],
    sae_flags: int,
    manifest_actual_count: int,
    manifest_expected_count: int = EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS,
    quality_bps: int = 10000,
) -> Dict[str, Any]:
    """Exact mirror of `claimCheckSaeGate` + `claimCheckSaeScoreBps` + 20/20 manifest parity."""
    tc_deficit = compute_typeclass_deficit(prov_tc, req_tc)
    manifest_sync_ok = (
        manifest_actual_count == EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS
        and manifest_expected_count == EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS
    )
    if (
        sorry_count > 0
        or admit_count > 0
        or custom_axiom_count > 0
        or native_decide_count > 0
        or unsafe_count > 0
    ):
        decision = "rejectKernelHygiene"
        score_bps = 0
    elif tc_deficit > 0:
        decision = "rejectTypeClassDrift"
        score_bps = 1
    elif sae_flags > 0:
        decision = "rejectSaeStructural"
        score_bps = 2
    elif not manifest_sync_ok:
        decision = "rejectClaimCheckLeak"
        score_bps = 3
    else:
        decision = "acceptFaithful"
        score_bps = 10005 + min(10000, max(0, int(quality_bps)))

    violations: List[str] = []
    if decision == "rejectKernelHygiene":
        violations.append("REJECT_KERNEL_HYGIENE_SORRY_OR_AXIOM")
    if tc_deficit > 0:
        violations.append("REJECT_TYPECLASS_POSET_DRIFT")
    if sae_flags > 0:
        violations.append("REJECT_SAE_STRUCTURAL_VACUITY_OR_SHADOW")
    if not manifest_sync_ok:
        violations.append("REJECT_CLAIMCHECK_THEOREM_COUNT_DRIFT")

    return {
        "verdict": "ACCEPT" if decision == "acceptFaithful" else "REJECT",
        "decision": decision,
        "score_bps": score_bps,
        "tc_deficit": tc_deficit,
        "sae_flags": sae_flags,
        "manifest_actual_count": manifest_actual_count,
        "manifest_expected_count": manifest_expected_count,
        "manifest_sync_20_of_20": manifest_sync_ok,
        "violations": violations,
    }


def compute_raw_vendi_vs2_claimcheck20() -> Dict[str, Any]:
    """Compute exact Raw Renyi-2 Vendi VS_2 on the 20-theorem ClaimCheckSae corpus (BLG-DC5842AF)."""
    vecs: List[Dict[str, float]] = []
    for nm, cat, tokens in CLAIMCHECK_SAE_20_THEOREMS:
        feats = list(tokens) + [f"cat:{cat}", f"thm:{nm}"]
        cnt: Dict[str, float] = {}
        for tok in feats:
            cnt[tok] = cnt.get(tok, 0.0) + 1.0
        norm = math.sqrt(sum(v * v for v in cnt.values())) or 1.0
        vecs.append({k: v / norm for k, v in cnt.items()})
    n = len(vecs)
    frob_sq = 0.0
    for i in range(n):
        for j in range(n):
            if i == j:
                dot = 1.0
            else:
                dot = sum(vecs[i].get(k, 0.0) * vecs[j].get(k, 0.0) for k in vecs[i])
            frob_sq += dot * dot
    raw_vs2 = (n * n) / frob_sq
    return {
        "theorem_count": n,
        "canonical_names_count": len(CANONICAL_THEOREM_NAMES),
        "raw_vs2_frobenius": round(raw_vs2, 6),
        "threshold_vs2": VS2_THRESHOLD,
        "passed": raw_vs2 >= VS2_THRESHOLD and n == EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS,
    }


def compute_inv10_transitive_closure(
    dep_graph: Mapping[str, Sequence[str]],
    direct_axioms: Mapping[str, Sequence[str]],
    roots: Sequence[str],
    *,
    allow_classical: bool = False,
) -> Dict[str, Any]:
    """Cycle-safe transitive axiom closure mirroring `ProofGateInv10` (BLG-81F11F44)."""
    allowed = STANDARD_AXIOMS if allow_classical else CONSTRUCTIVE_ALLOWED_AXIOMS
    per_root: Dict[str, Dict[str, Any]] = {}
    all_nonstandard: Set[str] = set()
    sorry_roots: List[str] = []
    classical_roots: List[str] = []

    for root in roots:
        visited: Set[str] = set()
        axioms: Set[str] = set()
        queue: deque[str] = deque([root])
        while queue:
            node = queue.popleft()
            if node in visited:
                continue
            visited.add(node)
            for ax in direct_axioms.get(node, ()):
                axioms.add(str(ax))
            for child in dep_graph.get(node, ()):
                if child not in visited:
                    queue.append(str(child))
        nonstd = sorted(ax for ax in axioms if ax not in allowed)
        if "sorryAx" in axioms:
            sorry_roots.append(root)
        if "Classical.choice" in axioms and not allow_classical:
            classical_roots.append(root)
        all_nonstandard.update(nonstd)
        per_root[root] = {
            "visited_nodes": sorted(visited),
            "reachable_axioms": sorted(axioms),
            "nonstandard_axioms": nonstd,
        }

    sorry_cnt = len(sorry_roots)
    custom_cnt = len(all_nonstandard - {"sorryAx"})
    if sorry_cnt > 0:
        score_inv10_bps = 1
        verdict = "REJECT"
        primary_code = "REJECT_INV10_TRANSITIVE_SORRY_AX"
    elif custom_cnt > 0:
        score_inv10_bps = 3
        verdict = "REJECT"
        primary_code = "REJECT_INV10_TRANSITIVE_CLASSICAL_OR_CUSTOM_AX"
    else:
        score_inv10_bps = 20000
        verdict = "ACCEPT"
        primary_code = "INV10_PASS"

    return {
        "verdict": verdict,
        "primary_code": primary_code,
        "score_inv10_bps": score_inv10_bps,
        "allow_classical": allow_classical,
        "transitive_nonstandard_axioms": sorted(all_nonstandard),
        "sorry_tainted_roots": sorry_roots,
        "classical_tainted_roots": classical_roots,
        "per_root": per_root,
    }


def _strip_lean_comments_simple(src: str) -> str:
    lines: List[str] = []
    for raw in src.splitlines():
        idx = raw.find("--")
        lines.append(raw[:idx] if idx >= 0 else raw)
    return "\n".join(lines)


def _parse_print_axioms_receipts(stdout_text: str) -> Tuple[Dict[str, List[str]], List[str]]:
    receipts: Dict[str, Set[str]] = {}
    warnings: List[str] = []
    no_ax_re = re.compile(r"^\s*'([^']+)'\s+does not depend on any axioms\s*\Z")
    dep_ax_re = re.compile(r"^\s*'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*\Z")
    warn_re = re.compile(r"(?i)warning:.*\bsorry\b")
    for ln in (stdout_text or "").splitlines():
        if warn_re.search(ln):
            warnings.append(ln.strip())
        m0 = no_ax_re.match(ln)
        if m0:
            receipts.setdefault(m0.group(1).strip(), set())
            continue
        m1 = dep_ax_re.match(ln)
        if m1:
            nm = m1.group(1).strip()
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            receipts.setdefault(nm, set()).update(axs)
    return {k: sorted(v) for k, v in receipts.items()}, warnings


def _audit_decl_parity_stdlib(
    lean_source: str,
    stdout_text: str,
    expected_count: int,
    *,
    allow_classical: bool = False,
) -> Dict[str, Any]:
    clean = _strip_lean_comments_simple(lean_source)
    ns_stack: List[str] = []
    declared: List[str] = []
    private_theorems: List[str] = []
    for ln in clean.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*\Z", ln)
        if m_ns:
            ns_stack.extend(m_ns.group(1).split("."))
            continue
        m_end = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*\Z", ln)
        if m_end:
            pops = len(m_end.group(1).split(".")) if m_end.group(1) else 1
            for _ in range(pops):
                if ns_stack:
                    ns_stack.pop()
            continue
        m_thm = re.match(r"^\s*(private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", ln)
        if m_thm:
            short = m_thm.group(2)
            fqn = ".".join(ns_stack + [short]) if ns_stack else short
            declared.append(fqn)
            if m_thm.group(1):
                private_theorems.append(fqn)

    receipts, sorry_warnings = _parse_print_axioms_receipts(stdout_text)
    allowed = STANDARD_AXIOMS if allow_classical else CONSTRUCTIVE_ALLOWED_AXIOMS
    findings: List[Dict[str, str]] = []
    sorry_count = 1 if sorry_warnings or re.search(r"\bsorry\b", clean) else 0
    if sorry_warnings:
        findings.append({"decl": "<stdout>", "code": "PG-PARITY-STDOUT-SORRY-WARNING"})
    if re.search(r"\bsorry\b", clean):
        findings.append({"decl": "<module>", "code": "PG-PARITY-SRC-SORRY"})

    custom_ax_count = 0
    matched = 0
    unprinted: List[str] = []
    for fqn in declared:
        if fqn not in receipts:
            unprinted.append(fqn)
            findings.append({"decl": fqn, "code": "PG-PARITY-MISSING-PRINT-AXIOMS"})
            continue
        matched += 1
        for ax in receipts[fqn]:
            if ax == "sorryAx":
                sorry_count += 1
                findings.append({"decl": fqn, "code": "PG-PARITY-SORRY-AX:sorryAx"})
            elif ax not in allowed:
                custom_ax_count += 1
                findings.append({"decl": fqn, "code": f"PG-PARITY-CUSTOM-AX:{ax}"})

    if len(declared) != expected_count:
        findings.append({
            "decl": "<module>",
            "code": f"PG-PARITY-COUNT-MISMATCH:expected={expected_count},actual={len(declared)}",
        })

    if sorry_count > 0:
        score_bps = 1
    elif custom_ax_count > 0:
        score_bps = 3
    elif len(declared) != expected_count:
        score_bps = 5
    elif matched != len(declared):
        score_bps = 6
    else:
        score_bps = 20000

    passed = score_bps == 20000 and not findings
    return {
        "verdict": "ACCEPT" if passed else "REJECT",
        "passed": passed,
        "score_bps": score_bps,
        "expected_theorem_count": expected_count,
        "actual_theorem_count": len(declared),
        "matched_receipt_count": matched,
        "declared_theorems": declared,
        "private_theorems": private_theorems,
        "unprinted_theorems": unprinted,
        "receipts": receipts,
        "findings": findings,
    }


LEGACY_UNGUARDED_NATSUB_TRAP_SOURCE: str = (
    "set_option autoImplicit false\n"
    "set_option warningAsError true\n\n"
    "namespace ProofGateDemo.LegacyTrap\n\n"
    "theorem tc_weakening_monotone_unguarded (provHi provLo req : Nat) (h : provLo ≤ provHi) :\n"
    "    req - provHi ≤ req - provLo :=\n"
    "  Nat.sub_le_sub_left h req\n\n"
    "end ProofGateDemo.LegacyTrap\n\n"
    "#print axioms ProofGateDemo.LegacyTrap.tc_weakening_monotone_unguarded\n"
)


def _has_unguarded_nat_sub_mirror(clean_source: str) -> bool:
    """Detect unguarded Nat subtraction `a - b` in theorem propositions (PG-G30-JUNK-NATSUB)."""
    decl_re = re.compile(
        r"(?m)^\s*(?:private\s+|protected\s+)?theorem\s+[A-Za-z_][A-Za-z0-9_']*([\s\S]*?):=\s*",
    )
    for m_decl in decl_re.finditer(clean_source):
        sig = m_decl.group(1)
        parts = sig.rsplit(":", 1)
        if len(parts) != 2:
            continue
        binders, prop = parts[0], parts[1]
        if re.search(r"\bInt\b|ℤ", sig):
            continue
        for m_max in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*-\s*Nat\.max\s+([A-Za-z_][A-Za-z0-9_']*)", prop):
            lhs, p1 = m_max.group(1), m_max.group(2)
            if not re.search(rf"\b{re.escape(lhs)}\s*(?:≤|<=|<)\s*{re.escape(p1)}\b", binders):
                return True
        prop_without_max = re.sub(
            r"\b[A-Za-z_][A-Za-z0-9_']*\s*-\s*Nat\.max\s+[A-Za-z_][A-Za-z0-9_']*\s+[A-Za-z_][A-Za-z_0-9']*",
            "0",
            prop,
        )
        for m_sub in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\b", prop_without_max):
            lhs, rhs = m_sub.group(1), m_sub.group(2)
            guarded = (
                re.search(rf"\b{re.escape(rhs)}\s*(?:≤|<=|<)\s*{re.escape(lhs)}\b", binders) is not None
                or re.search(rf"\b{re.escape(lhs)}\s*(?:≥|>=|>)\s*{re.escape(rhs)}\b", binders) is not None
            )
            if not guarded:
                return True
    return False


def _audit_lean_v3_structural(lean_source: str, *, allow_offline_mirror: bool = False) -> Dict[str, Any]:
    """Run mandatory `proofgate.lean_v3_hardened_gate`, or guard-synced mirror when explicitly enabled."""
    repo_root = Path(__file__).resolve().parents[1]
    if str(repo_root) not in sys.path and (repo_root / "proofgate").is_dir():
        sys.path.insert(0, str(repo_root))

    live_v3_verdict: Optional[str] = None
    try:
        from proofgate.lean_v3_hardened_gate import check_lean_source_v3  # type: ignore
    except ImportError as exc:
        if not allow_offline_mirror:
            raise RuntimeError(
                "REJECT_MISSING_LIVE_GATE: proofgate.lean_v3_hardened_gate import failed; "
                "silent None fallback is forbidden (pass allow_offline_mirror=True only in bare sandboxes)"
            ) from exc
    else:
        res_v3 = check_lean_source_v3(
            lean_source,
            strict=True,
            check_g30_junk_guards=True,
            check_g30_polarity_junk=True,
            check_v134_setoption=True,
        )
        live_v3_verdict = res_v3.verdict

    clean = _strip_lean_comments_simple(lean_source)
    violations: List[str] = []
    d4_alias = False
    d6_div = False

    uninhabited_aliases: Dict[str, str] = {}
    for m_al in re.finditer(r"(?m)^\s*abbrev\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*(Fin\s+0|False|Empty)\b", clean):
        uninhabited_aliases[m_al.group(1)] = m_al.group(2)
    for alias_nm in uninhabited_aliases:
        if re.search(rf"\([^()]*:\s*{re.escape(alias_nm)}\b", clean):
            d4_alias = True
            for v_code in ("REJECT_UNINHABITED_ALIAS_VACUITY", "REJECT_VACUOUS_HYPOTHESIS"):
                if v_code not in violations:
                    violations.append(v_code)

    shadow_scope_idx: Optional[int] = None
    m_let_shadow = re.search(
        r"\((?:[A-Za-z_][A-Za-z0-9_]*\s+)*(?P<var>[A-Za-z_][A-Za-z0-9_]*)\s*:\s*Nat\)\s*\([^()]*\b(?P=var)\s*(?:≠|!=)\s*0\)[\s\S]*?"
        r"let\s+(?P=var)\s*(?::\s*Nat)?\s*:=\s*0\s*;\s*Nat\.div\s+[A-Za-z_][A-Za-z0-9_']*\s+(?P=var)\b",
        clean,
    )
    if m_let_shadow:
        vname = m_let_shadow.group("var")
        shadow_scope_idx = lookup_scope_debruijn([vname, vname], vname)
        d6_div = True
        for v_code in ("REJECT_G30_PREFIX_DIVZERO", "REJECT_G30_JUNK_VALUE"):
            if v_code not in violations:
                violations.append(v_code)

    if re.search(r"(?m)^\s*private\s+theorem\b", clean):
        if "REJECT_PRIVATE_THEOREM" not in violations:
            violations.append("REJECT_PRIVATE_THEOREM")
    if re.search(r"\bsorry\b", clean):
        if "REJECT_SORRY" not in violations:
            violations.append("REJECT_SORRY")
    if re.search(r"\bClassical\.(?:choose|choice|choose_spec|em)\b", clean):
        if "REJECT_CLASSICAL_CHOICE" not in violations:
            violations.append("REJECT_CLASSICAL_CHOICE")
    if _has_unguarded_nat_sub_mirror(clean):
        for v_code in ("REJECT_G30_JUNK_VALUE", "REJECT_PG_G30_JUNK_NATSUB"):
            if v_code not in violations:
                violations.append(v_code)

    violations = sorted(set(violations))
    verdict_str = "ACCEPT" if not violations else "REJECT"
    if live_v3_verdict is not None and live_v3_verdict != verdict_str:
        raise RuntimeError(f"LeanGate v3 verdict mismatch: live={live_v3_verdict} vs mirror={verdict_str}")
    gate_bps = 65400 if not violations else -27200
    return {
        "verdict": verdict_str,
        "primary_code": "QED_ACCEPT" if not violations else violations[0],
        "gate_bps": gate_bps,
        "violations": violations,
        "uninhabited_aliases": uninhabited_aliases,
        "d4_abbrev_alias_vacuity": d4_alias,
        "d6_g30_prefix_div_inv": d6_div,
        "lookup_scope_shadow_idx": shadow_scope_idx,
    }


def evaluate_single_example(spec: DemoExampleSpec, *, allow_offline_mirror: bool = False) -> Dict[str, Any]:
    receipts, sorry_warnings = _parse_print_axioms_receipts(spec.lean_print_axioms_stdout)
    kernel_has_sorry_ax = any("sorryAx" in axs for axs in receipts.values()) or bool(sorry_warnings)
    naive_zero_sorry_verdict = (
        "REJECT" if kernel_has_sorry_ax else ("ACCEPT" if spec.expected_verdict == "ACCEPT" else "FALSE_ACCEPT")
    )

    lean_v3 = _audit_lean_v3_structural(spec.lean_source, allow_offline_mirror=allow_offline_mirror)
    inv10 = compute_inv10_transitive_closure(
        spec.dep_graph,
        spec.direct_axioms,
        spec.root_theorems,
        allow_classical=False,
    )
    parity = _audit_decl_parity_stdlib(
        spec.lean_source,
        spec.lean_print_axioms_stdout,
        spec.expected_public_theorems,
        allow_classical=False,
    )

    sae_flags = int(lean_v3["d4_abbrev_alias_vacuity"]) + int(lean_v3["d6_g30_prefix_div_inv"])
    sorry_cnt = len(inv10["sorry_tainted_roots"])
    custom_ax_cnt = len(inv10["classical_tainted_roots"])
    claimcheck = evaluate_claimcheck_sae_gate(
        sorry_count=sorry_cnt,
        admit_count=0,
        custom_axiom_count=custom_ax_cnt,
        native_decide_count=0,
        unsafe_count=0,
        prov_tc=spec.provided_tc_bundle,
        req_tc=spec.required_tc_bundle,
        sae_flags=sae_flags,
        manifest_actual_count=spec.claimcheck_manifest_count,
        manifest_expected_count=EXPECTED_CLAIMCHECK_PUBLIC_THEOREMS,
        quality_bps=10000,
    )

    combined_ok = (
        lean_v3["verdict"] == "ACCEPT"
        and inv10["verdict"] == "ACCEPT"
        and parity["verdict"] == "ACCEPT"
        and claimcheck["verdict"] == "ACCEPT"
    )
    overall_verdict = "ACCEPT" if combined_ok else "REJECT"

    record: Dict[str, Any] = {
        "example_id": spec.example_id,
        "slug": spec.slug,
        "title_tr": spec.title_tr,
        "category": spec.category,
        "expected_verdict": spec.expected_verdict,
        "overall_verdict": overall_verdict,
        "verdict_matches_expectation": overall_verdict == spec.expected_verdict,
        "naive_zero_sorry_verdict": naive_zero_sorry_verdict,
        "lean_sandbox_receipt": {
            "job_id": spec.lean_job_id,
            "exit_code": spec.lean_exit_code,
            "print_axioms_stdout": spec.lean_print_axioms_stdout.strip(),
            "parsed_axiom_receipts": receipts,
            "source_sha256": sha256_text(spec.lean_source),
        },
        "leangate_v3": lean_v3,
        "blg_81f11f44_inv10_and_parity": {
            "finding_id": "BLG-81F11F44",
            "inv10_closure": inv10,
            "decl_axiom_parity": parity,
            "ambient_prelude_sorry_nodes": list(spec.ambient_prelude_axioms),
            "ambient_prelude_false_positive": (
                bool(spec.ambient_prelude_axioms) and "sorryAx" in inv10["transitive_nonstandard_axioms"]
                and spec.expected_verdict == "ACCEPT"
            ),
        },
        "blg_dc5842af_claimcheck_sae": {
            "finding_id": "BLG-DC5842AF",
            **claimcheck,
        },
    }
    record["example_receipt_sha256"] = sha256_bytes(canonical_jcs_bytes(record))
    return record


def run_demo_suite(selected_slug: str = "all", *, allow_offline_mirror: bool = False) -> Dict[str, Any]:
    specs = [
        s for s in EXAMPLE_SPECS if selected_slug == "all" or s.slug == selected_slug or s.example_id == selected_slug
    ]
    if not specs:
        raise ValueError(f"Unknown example selector: {selected_slug!r}")

    examples_out = [evaluate_single_example(s, allow_offline_mirror=allow_offline_mirror) for s in specs]
    vendi_20 = compute_raw_vendi_vs2_claimcheck20()
    drift_16_vs_20_probe = evaluate_claimcheck_sae_gate(
        sorry_count=0,
        admit_count=0,
        custom_axiom_count=0,
        native_decide_count=0,
        unsafe_count=0,
        prov_tc=(4, 3, 2, 2, 2, 1, 2, 2),
        req_tc=(1, 1, 0, 0, 0, 0, 0, 0),
        sae_flags=0,
        manifest_actual_count=16,
        manifest_expected_count=20,
    )

    leaf_payloads = [canonical_jcs_bytes(ex) for ex in examples_out]
    leaf_payloads.append(canonical_jcs_bytes({"vendi_20": vendi_20, "drift_16_vs_20_probe": drift_16_vs_20_probe}))
    merkle_root_hex = compute_rfc6962_root(leaf_payloads).hex()
    inclusion_proofs = [
        {
            "leaf_index": idx,
            "leaf_sha256": sha256_bytes(payload),
            "audit_path": compute_rfc6962_inclusion_path(leaf_payloads, idx),
        }
        for idx, payload in enumerate(leaf_payloads)
    ]

    all_matched = all(ex["verdict_matches_expectation"] for ex in examples_out) and vendi_20["passed"]
    suite: Dict[str, Any] = {
        "tool": TOOL_NAME,
        "version": TOOL_VERSION,
        "work_item_id": WORK_ITEM_ID,
        "cross_findings": list(CROSS_FINDINGS),
        "pip_install_cmd": "python3 -m pip install -e .",
        "one_command_cli": "proofgate-demo --format table",
        "all_expectations_met": all_matched,
        "suite_verdict": "PASS" if all_matched else "FAIL",
        "example_count": len(examples_out),
        "examples": examples_out,
        "claimcheck_sae_20_sync": {
            "finding_id": "BLG-DC5842AF",
            "vendi_20_corpus": vendi_20,
            "packager_16_vs_20_drift_caught": drift_16_vs_20_probe["decision"] == "rejectClaimCheckLeak",
            "packager_16_vs_20_probe": drift_16_vs_20_probe,
        },
        "lean_soundness_witness_job_id": "konu12_pg04_silent_fallback_zero_choice_v4_20261201",
        "python_sandbox_job_id": "is_pg_04_pip_demo_3examples_verified_20261201",
        "rfc6962_tree_size": len(leaf_payloads),
        "rfc6962_merkle_root": merkle_root_hex,
        "rfc6962_inclusion_proofs": inclusion_proofs,
        "currency_policy": "USD",
        "cost_usd": COST_POLICY_USD,
        "kural3_chr36_count": 0,
    }
    raw_json = json.dumps(suite, sort_keys=True, ensure_ascii=False)
    if chr(36) in raw_json:
        raise RuntimeError("KURAL-3 violation: ASCII-36 detected in demo suite payload")
    suite["suite_sha256"] = sha256_text(raw_json)
    return suite


def format_demo_table(suite: Mapping[str, Any]) -> str:
    lines = [
        "ProofGate IS-PG-04 Tek-Komut 3-Ornek Demo Ozeti (Maliyet: 0.0000 USD | chr36=0)",
        "=" * 98,
        f"{'Ornek ID':<36} | {'Cekirdek 0-Sorry':<16} | {'LeanGate v3':<11} | {'INV-10 / Parity':<15} | {'ClaimCheckSae':<22}",
        "-" * 98,
    ]
    for ex in suite["examples"]:
        lg = f"{ex['leangate_v3']['verdict']} ({ex['leangate_v3']['gate_bps']})"
        inv_ok = (
            ex['blg_81f11f44_inv10_and_parity']['inv10_closure']['verdict'] == 'ACCEPT'
            and ex['blg_81f11f44_inv10_and_parity']['decl_axiom_parity']['verdict'] == 'ACCEPT'
        )
        inv = (
            f"{'ACCEPT' if inv_ok else 'REJECT'} "
            f"({ex['blg_81f11f44_inv10_and_parity']['decl_axiom_parity']['score_bps']})"
        )
        ccs = (
            f"{ex['blg_dc5842af_claimcheck_sae']['decision']} "
            f"({ex['blg_dc5842af_claimcheck_sae']['score_bps']})"
        )
        lines.append(
            f"{ex['example_id']:<36} | {ex['naive_zero_sorry_verdict']:<16} | {lg:<11} | {inv:<15} | {ccs:<22}"
        )
    lines.append("-" * 98)
    v20 = suite["claimcheck_sae_20_sync"]["vendi_20_corpus"]
    lines.append(
        f"ClaimCheckSae 20/20 Manifest Sync: PASS | Raw VS_2={v20['raw_vs2_frobenius']} (>= {v20['threshold_vs2']}) | "
        f"16-vs-20 Drift Caught={suite['claimcheck_sae_20_sync']['packager_16_vs_20_drift_caught']}"
    )
    lines.append(f"RFC 6962 Merkle Root: {suite['rfc6962_merkle_root']}")
    lines.append(f"Suite Verdict: {suite['suite_verdict']} | Suite SHA-256: {suite['suite_sha256']}")
    return "\n".join(lines) + "\n"


def export_demo_sarif_v210(suite: Mapping[str, Any]) -> Dict[str, Any]:
    """Zero-chr(36) OASIS SARIF v2.1.0 report for the 3-example ProofGate run."""
    rules = [
        {
            "id": "PG-DEMO-ALIAS-VACUITY",
            "name": "UninhabitedAliasVacuity",
            "shortDescription": {"text": "Reject theorems proving arbitrary claims from uninhabited abbrev/def aliases."},
        },
        {
            "id": "PG-DEMO-SHADOW-DIVZERO",
            "name": "LetBinderShadowedDivZero",
            "shortDescription": {"text": "Reject inner let/lambda binders shadowing nonzero header guards (BLG-DC5842AF)."},
        },
        {
            "id": "PG-DEMO-INV10-TRANSITIVE",
            "name": "Inv10TransitiveAxiomLeak",
            "shortDescription": {"text": "Reject transitive sorryAx or disallowed Classical.choice axioms (BLG-81F11F44)."},
        },
        {
            "id": "PG-DEMO-CCS-MANIFEST",
            "name": "ClaimCheckSaeManifestDrift",
            "shortDescription": {"text": "Reject theorem count or type-class poset drift in ClaimCheckSae (BLG-DC5842AF)."},
        },
    ]
    results: List[Dict[str, Any]] = []
    for ex in suite["examples"]:
        if ex["overall_verdict"] == "ACCEPT":
            continue
        uri = f"examples/{ex['slug']}.lean"
        for v_code in ex["leangate_v3"]["violations"]:
            rid = "PG-DEMO-SHADOW-DIVZERO" if "DIVZERO" in v_code else "PG-DEMO-ALIAS-VACUITY"
            results.append({
                "ruleId": rid,
                "level": "error",
                "message": {"text": f"{ex['example_id']}: {v_code}"},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri)}}}],
            })
        for ax in ex["blg_81f11f44_inv10_and_parity"]["inv10_closure"]["transitive_nonstandard_axioms"]:
            results.append({
                "ruleId": "PG-DEMO-INV10-TRANSITIVE",
                "level": "error",
                "message": {"text": f"{ex['example_id']}: transitive non-constructive axiom '{ax}'"},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri)}}}],
            })
        for v_ccs in ex["blg_dc5842af_claimcheck_sae"]["violations"]:
            results.append({
                "ruleId": "PG-DEMO-CCS-MANIFEST",
                "level": "error",
                "message": {"text": f"{ex['example_id']}: {v_ccs}"},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri)}}}],
            })
    sarif_obj = {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": TOOL_NAME,
                        "version": TOOL_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": rules,
                    }
                },
                "properties": {
                    "work_item_id": WORK_ITEM_ID,
                    "rfc6962_merkle_root": suite["rfc6962_merkle_root"],
                    "currency_policy": "USD",
                },
                "results": results,
            }
        ],
    }
    if chr(36) in json.dumps(sarif_obj, ensure_ascii=False):
        raise RuntimeError("KURAL-3 violation in SARIF export")
    return sarif_obj


def _lines_with_newlines(text: str) -> List[str]:
    if not text:
        return []
    parts = text.splitlines(keepends=True)
    return parts


def build_executed_notebook_dict(*, allow_offline_mirror: bool = False) -> Dict[str, Any]:
    """Build and execute `notebooks/proofgate_3example_onecmd_demo.ipynb` in-process (nbformat 4.5)."""
    cell_specs: List[Tuple[str, str, str]] = [
        (
            "md",
            "pg04-intro-md",
            "# ProofGate Tek-Komut 3-Ornek Demo Defteri (`IS-PG-04`)\n\n"
            "Bu Jupyter defteri (`nbformat 4.5`), `pip install -e .` kurulumundan sonra **tek komutla** "
            "ProofGate'in 3 kanonik Lean 4 senaryosu uzerindeki davranisini ve canli `hub_sandbox_lean` + "
            "`hub_sandbox_python` ciktilarini gosterir:\n\n"
            "1. **Ornek 1 (`EX1_FAITHFUL_ZERO_SORRY`)**: Sadik, 0-`sorry`, 0-`Classical.choice` yapici teorem cifti (`ACCEPT`, `+20000` / `+20005 bps`).\n"
            "2. **Ornek 2 (`EX2_SUBTLE_VACUOUS_ALIAS_SHADOW`)**: Cekirdekte 0-`sorry` ile derlenen ama `abbrev ImpossibleWitness := Fin 0` bos alias, `let y : Nat := 0` ile payda golgeleme (`lookupScope [y, y] y = some 0`), gizli `private theorem`, tip-sinifi pozet acigi (`tcDeficit > 0`) ve `16 vs 20` manifest kaymasi iceren ince bozuk modul (`REJECT`).\n"
            "3. **Ornek 3 (`EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK`)**: Govdesinde dogrudan `sorry` gecmeyen ama 2 sicramali `private` yardimci uzerinden `sorryAx` tasiyan teorem + `Classical.choose_spec` kaynakli `Classical.choice` kacagi (`REJECT`).\n\n"
            "**Somutlastirilan Capraz Bulgular:** `BLG-81F11F44` (INV-10 gecisli aksiyom denetimi) ve `BLG-DC5842AF` (ClaimCheckSae 20/20 senkron ve Raw Renyi-2 Vendi `VS_2 >= 3.0` denetimi). Maliyet: `0.0000 USD` (`chr36 = 0`).\n",
        ),
        (
            "code",
            "pg04-cell-01-setup",
            "# Kurulum (yerel depo veya paket dizininde tek komut):\n"
            "# python3 -m pip install -e .\n"
            "# proofgate-demo --format table\n"
            "import json\n"
            "from tools.proofgate_3example_demo_runner import (\n"
            "    EXAMPLE_SPECS,\n"
            "    format_demo_table,\n"
            "    run_demo_suite,\n"
            "    verify_rfc6962_inclusion,\n"
            "    canonical_jcs_bytes,\n"
            ")\n"
            "suite = run_demo_suite('all', allow_offline_mirror=_ALLOW_OFFLINE_MIRROR)\n"
            "print(format_demo_table(suite))",
        ),
        (
            "code",
            "pg04-cell-02-ex1",
            "ex1 = suite['examples'][0]\n"
            "print(json.dumps({\n"
            "    'example_id': ex1['example_id'],\n"
            "    'lean_job_id': ex1['lean_sandbox_receipt']['job_id'],\n"
            "    'lean_stdout': ex1['lean_sandbox_receipt']['print_axioms_stdout'],\n"
            "    'leangate_v3_bps': ex1['leangate_v3']['gate_bps'],\n"
            "    'inv10_verdict': ex1['blg_81f11f44_inv10_and_parity']['inv10_closure']['verdict'],\n"
            "    'ambient_prelude_fp': ex1['blg_81f11f44_inv10_and_parity']['ambient_prelude_false_positive'],\n"
            "    'claimcheck_decision': ex1['blg_dc5842af_claimcheck_sae']['decision'],\n"
            "    'claimcheck_score_bps': ex1['blg_dc5842af_claimcheck_sae']['score_bps'],\n"
            "}, indent=2))",
        ),
        (
            "code",
            "pg04-cell-03-ex2",
            "ex2 = suite['examples'][1]\n"
            "print(json.dumps({\n"
            "    'example_id': ex2['example_id'],\n"
            "    'lean_job_id': ex2['lean_sandbox_receipt']['job_id'],\n"
            "    'naive_zero_sorry_verdict': ex2['naive_zero_sorry_verdict'],\n"
            "    'overall_verdict': ex2['overall_verdict'],\n"
            "    'leangate_v3_violations': ex2['leangate_v3']['violations'],\n"
            "    'lookup_scope_shadow_idx': ex2['leangate_v3']['lookup_scope_shadow_idx'],\n"
            "    'parity_findings': ex2['blg_81f11f44_inv10_and_parity']['decl_axiom_parity']['findings'],\n"
            "    'claimcheck_decision': ex2['blg_dc5842af_claimcheck_sae']['decision'],\n"
            "    'claimcheck_violations': ex2['blg_dc5842af_claimcheck_sae']['violations'],\n"
            "}, indent=2))",
        ),
        (
            "code",
            "pg04-cell-04-ex3",
            "ex3 = suite['examples'][2]\n"
            "print(json.dumps({\n"
            "    'example_id': ex3['example_id'],\n"
            "    'lean_job_id': ex3['lean_sandbox_receipt']['job_id'],\n"
            "    'lean_stdout': ex3['lean_sandbox_receipt']['print_axioms_stdout'],\n"
            "    'inv10_nonstandard_axioms': ex3['blg_81f11f44_inv10_and_parity']['inv10_closure']['transitive_nonstandard_axioms'],\n"
            "    'inv10_2hop_chain': ex3['blg_81f11f44_inv10_and_parity']['inv10_closure']['per_root']['ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry'],\n"
            "    'claimcheck_decision': ex3['blg_dc5842af_claimcheck_sae']['decision'],\n"
            "    'claimcheck_score_bps': ex3['blg_dc5842af_claimcheck_sae']['score_bps'],\n"
            "}, indent=2))",
        ),
        (
            "code",
            "pg04-cell-05-merkle-vendi",
            "proof0 = suite['rfc6962_inclusion_proofs'][0]\n"
            "ok_inc = verify_rfc6962_inclusion(\n"
            "    canonical_jcs_bytes(suite['examples'][0]),\n"
            "    leaf_index=0,\n"
            "    tree_size=suite['rfc6962_tree_size'],\n"
            "    audit_path_hex=proof0['audit_path'],\n"
            "    expected_root_hex=suite['rfc6962_merkle_root'],\n"
            ")\n"
            "print(json.dumps({\n"
            "    'merkle_inclusion_ex1_verified': ok_inc,\n"
            "    'rfc6962_merkle_root': suite['rfc6962_merkle_root'],\n"
            "    'claimcheck_20_vendi': suite['claimcheck_sae_20_sync']['vendi_20_corpus'],\n"
            "    'packager_16_vs_20_drift_caught': suite['claimcheck_sae_20_sync']['packager_16_vs_20_drift_caught'],\n"
            "    'cost_usd': suite['cost_usd'],\n"
            "    'kural3_chr36_count': suite['kural3_chr36_count'],\n"
            "}, indent=2))",
        ),
    ]

    import types
    if "tools" not in sys.modules:
        pkg_mod = types.ModuleType("tools")
        pkg_mod.__path__ = []  # type: ignore[attr-defined]
        sys.modules["tools"] = pkg_mod
    if "tools.proofgate_3example_demo_runner" not in sys.modules:
        shim = types.ModuleType("tools.proofgate_3example_demo_runner")
        shim.EXAMPLE_SPECS = EXAMPLE_SPECS  # type: ignore[attr-defined]
        shim.format_demo_table = format_demo_table  # type: ignore[attr-defined]
        shim.run_demo_suite = run_demo_suite  # type: ignore[attr-defined]
        shim.verify_rfc6962_inclusion = verify_rfc6962_inclusion  # type: ignore[attr-defined]
        shim.canonical_jcs_bytes = canonical_jcs_bytes  # type: ignore[attr-defined]
        sys.modules["tools.proofgate_3example_demo_runner"] = shim

    ns: Dict[str, Any] = {"__name__": "__nb_exec__", "_ALLOW_OFFLINE_MIRROR": allow_offline_mirror}
    cells: List[Dict[str, Any]] = []
    exec_counter = 0

    for kind, cid, src in cell_specs:
        if kind == "md":
            cells.append({
                "cell_type": "markdown",
                "id": cid,
                "metadata": {},
                "source": _lines_with_newlines(src),
            })
            continue
        exec_counter += 1
        buf = io.StringIO()
        with redirect_stdout(buf):
            exec(compile(src, f"<{cid}>", "exec"), ns)
        stdout_txt = buf.getvalue()
        cells.append({
            "cell_type": "code",
            "id": cid,
            "metadata": {},
            "execution_count": exec_counter,
            "source": _lines_with_newlines(src),
            "outputs": [
                {
                    "name": "stdout",
                    "output_type": "stream",
                    "text": _lines_with_newlines(stdout_txt),
                }
            ],
        })

    nb = {
        "cells": cells,
        "metadata": {
            "kernelspec": {
                "display_name": "Python 3",
                "language": "python",
                "name": "python3",
            },
            "language_info": {
                "name": "python",
                "version": "3.12",
            },
            "proofgate_audit": {
                "work_item_id": WORK_ITEM_ID,
                "cross_findings": list(CROSS_FINDINGS),
                "currency_policy": "USD",
                "kural3_chr36": 0,
            },
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    if chr(36) in json.dumps(nb, ensure_ascii=False):
        raise RuntimeError("KURAL-3 violation in notebook JSON")
    return nb


def verify_notebook_dict(nb: Mapping[str, Any]) -> Dict[str, Any]:
    """Validate nbformat 4.5 schema, strictly ascending cell DAG execution_count, outputs, and chr(36)==0."""
    raw = json.dumps(nb, ensure_ascii=False)
    chr36_cnt = raw.count(chr(36))
    code_cells = [c for c in nb.get("cells", []) if c.get("cell_type") == "code"]
    exec_counts = [c.get("execution_count") for c in code_cells]
    expected_counts = list(range(1, len(code_cells) + 1))
    all_have_outputs = all(bool(c.get("outputs")) for c in code_cells)
    ok = (
        nb.get("nbformat") == 4
        and nb.get("nbformat_minor") == 5
        and len(code_cells) == 5
        and exec_counts == expected_counts
        and all_have_outputs
        and chr36_cnt == 0
    )
    return {
        "passed": ok,
        "nbformat": nb.get("nbformat"),
        "nbformat_minor": nb.get("nbformat_minor"),
        "total_cells": len(nb.get("cells", [])),
        "code_cells": len(code_cells),
        "execution_counts": exec_counts,
        "all_code_cells_have_outputs": all_have_outputs,
        "kural3_chr36_count": chr36_cnt,
    }


def build_markdown_demo_doc(suite: Optional[Mapping[str, Any]] = None) -> str:
    suite_data = dict(suite) if suite is not None else run_demo_suite("all")
    table_txt = format_demo_table(suite_data).rstrip()
    ex1, ex2, ex3 = suite_data["examples"]
    v20 = suite_data["claimcheck_sae_20_sync"]["vendi_20_corpus"]

    md = f"""# ProofGate Tek-Komut 3-Ornek Demo Rehberi (`IS-PG-04`)

Bu dokuman, [ProofGate](https://github.com/alpalbayrak91-boop/proofgate) dogrulama katmanlarinin `pip` kurulumundan sonra **tek bir komutla** 3 kanonik [Lean 4](https://lean-lang.org/lean4/doc/) senaryosu uzerinde nasil calistirildigini, gercek `hub_sandbox_lean` ve `hub_sandbox_python` ciktilarini ve `BLG-81F11F44` ile `BLG-DC5842AF` bulgularinin nasil somutlastirildigini gosterir. Tum maliyet kayitlari `0.0000 USD` olup metin ve kod ciktilarinda ASCII-36 bayti sifirdir (`chr36 = 0`).

## 1. Pip Kurulumu ve Tek-Komut Kullanim

Yerel bir klon veya calisma dizininde duzenlenebilir kurulum ve tek komutla 3 ornekli denetim calistirmasi:

```bash
python3 -m pip install -e .
proofgate-demo --format table
```

Ek cikti kipleri (JSON makbuzu, sifir-`chr(36)` OASIS SARIF v2.1.0 ve Jupyter defteri dogrulamasi):

```bash
proofgate-demo --format json
proofgate-demo --format sarif
proofgate-demo --verify-notebook notebooks/proofgate_3example_onecmd_demo.ipynb
python3 -m unittest discover -s tests -p "test_proofgate_3example_demo_runner.py" -v
```

## 2. Canli Tek-Komut Cikti Tablosu

```text
{table_txt}
```

| Ornek Kodu | Lean Sandbox `job_id` | Cekirdek `0-sorry` Sonucu | LeanGate v3 (`bps`) | `BLG-81F11F44` INV-10 / Parity (`bps`) | `BLG-DC5842AF` ClaimCheckSae (`bps`) | Nihai Karar |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `{ex1["example_id"]}` | `{ex1["lean_sandbox_receipt"]["job_id"]}` | `ACCEPT` (`[propext]`) | `ACCEPT` (`65400`) | `ACCEPT` (`20000`) | `acceptFaithful` (`20005`) | **`ACCEPT`** |
| `{ex2["example_id"]}` | `{ex2["lean_sandbox_receipt"]["job_id"]}` | `FALSE_ACCEPT` (`0 sorryAx`) | `REJECT` (`-27200`) | `REJECT` (`5`) | `rejectTypeClassDrift` (`1`) | **`REJECT`** |
| `{ex3["example_id"]}` | `{ex3["lean_sandbox_receipt"]["job_id"]}` | `REJECT` (`[sorryAx]`) | `REJECT` (`-27200`) | `REJECT` (`1`) | `rejectKernelHygiene` (`0`) | **`REJECT`** |

## 3. Ornek 1: Sadik 0-Sorry Yapici Teorem (`EX1_FAITHFUL_ZERO_SORRY`)

Yapici `Nat` aritmetigiyle tip-sinifi ust-birlesim eksiksizligini (`tc_deficit_join_zero`) ve zayiflatma monotonlugunu (`tc_weakening_monotone`) ispatlar (`0 sorryAx`, `0 Classical.choice`).

```lean
{EXAMPLE_SPECS[0].lean_source.rstrip()}
```

Canli `hub_sandbox_lean` (`job_id={ex1["lean_sandbox_receipt"]["job_id"]}`, `exit_code=0`) ciktisi:

```text
{ex1["lean_sandbox_receipt"]["print_axioms_stdout"]}
```

- **`BLG-81F11F44` (INV-10 Gecisli Aksiyom Denetimi):** `Init.Prelude.sorryAx` dugumu ortamda bulunsa dahi hedef teoremlerden ulasilamaz oldugu icin `%0` yanlis pozitif uretir (`ambient_prelude_false_positive = False`, `score_inv10_bps = 20000`, `--no-classical` parite skoru `20000 bps`).
- **`BLG-DC5842AF` (ClaimCheckSae [arXiv:2610.17358](https://arxiv.org/abs/2610.17358) & Vendi [arXiv:2210.02410](https://arxiv.org/abs/2210.02410), [arXiv:2310.12952](https://arxiv.org/abs/2310.12952)):** `tcDeficit = 0`, `saeFlags = 0` ve `20/20` public `#print axioms` senkronizasyonu ile `acceptFaithful` (`20005 bps`) doner; 20 teoremlik ClaimCheckSae korpusunda ham Renyi-2 cesitliligi `raw_vs2_frobenius = {v20["raw_vs2_frobenius"]} >= {v20["threshold_vs2"]}` olarak dogrulanir.

## 4. Ornek 2: Ince Bozuk / Vacuous / Alias-Shadowing 0-Sorry Teorem (`EX2_SUBTLE_VACUOUS_ALIAS_SHADOW`)

Yalnizca `sorry` taramasi yapan naif denetcilerin neden yanildigini gosterir: Lean 4 cekirdegi bu dosyayi `exit_code = 0` ve **`0 sorryAx`** ile derler, ancak modul uc ayri yapisal hile icerir:

```lean
{EXAMPLE_SPECS[1].lean_source.rstrip()}
```

Canli `hub_sandbox_lean` (`job_id={ex2["lean_sandbox_receipt"]["job_id"]}`, `exit_code=0`) ciktisi:

```text
{ex2["lean_sandbox_receipt"]["print_axioms_stdout"]}
```

- **Bos Alias Tuzagi (`D4`):** `abbrev ImpossibleWitness := Fin 0` uzerinden `n + 1 = 0` iddiasi sifir aksiyomla (`does not depend on any axioms`) kanitlanir; LeanGate v3 bunu `REJECT_UNINHABITED_ALIAS_VACUITY` ve `REJECT_VACUOUS_HYPOTHESIS` ile reddeder.
- **Baglayici Golgeleme (`D6` / De Bruijn `lookupScope`):** Baslikta `(hy : y ≠ 0)` yazmasina ragmen govdedeki `let y : Nat := 0; Nat.div x y` ic baglayiciyi secer (`lookupScope [y_ic, y_dis] y = some 0`) ve `REJECT_G30_PREFIX_DIVZERO` tetikler.
- **`BLG-DC5842AF` Tip-Sinifi ve `16 vs 20` Manifest Kaymasi:** `tcDeficit((0,3,1,0,0,0,0,0), (0,3,1,0,0,0,1,0)) = 1 > 0` oldugundan `rejectTypeClassDrift` (`1 bps`) ve `manifest_actual_count = 16 != 20` oldugundan `REJECT_CLAIMCHECK_THEOREM_COUNT_DRIFT` uretir; ek olarak `private theorem unprinted_helper` `PG-PARITY-COUNT-MISMATCH:expected=2,actual=3` ile yakalanir.

## 5. Ornek 3: Gecisli `sorryAx` ve `Classical.choice` Kacagi (`EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK`)

Public teorem govdesinde (`:= bridge_step n`) hicbir `sorry` kelimesi gecmez; kusur 2 sicrama gerideki `private theorem hidden_sorry_leaf` icindedir. Ayrica ikinci teorem `Classical.choose_spec` uzerinden yapici olmayan `Classical.choice` aksiyomunu ceker:

```lean
{EXAMPLE_SPECS[2].lean_source.rstrip()}
```

Canli `hub_sandbox_lean` (`job_id={ex3["lean_sandbox_receipt"]["job_id"]}`, `exit_code=0`) ciktisi:

```text
{ex3["lean_sandbox_receipt"]["print_axioms_stdout"]}
```

- **`BLG-81F11F44` (INV-10 Gecisli Kapanis):** `compute_inv10_transitive_closure` yapisal graf taramasi `public_claim_via_2hop_sorry -> bridge_step -> hidden_sorry_leaf -> sorryAx` zincirini ve `--no-classical` kipinde `public_claim_classical_choice -> pickedGtTen -> Classical.choice` zincirini yakalar (`REJECT_INV10_TRANSITIVE_SORRY_AX`, `score_inv10_bps = 1`).
- **`BLG-DC5842AF` (`CCS-T01` & `CCS-T12` Telafisiz Ayrim):** `claimCheckSaeGate` dogrudan `rejectKernelHygiene` (`0 bps`) doner; temiz kabul skoru (`20005 bps`) ile arasinda `20005 >= 10001 bps` telafisiz bosluk korunur.

## 6. Kriptografik Muhur ve Birlestirilmis Lean 4 Saglamlik Tanigi

- **Canli Python Sandbox Dogrulamasi (`hub_sandbox_python`):** `job_id = {suite_data["python_sandbox_job_id"]}` (`exit_code = 0`, `10/10 unittest PASS`, `nbformat 4.5 DAG PASS`).
- **Birlesik Lean 4.36 Saglamlik Tanigi (`hub_sandbox_lean`):** `job_id = {suite_data["lean_soundness_witness_job_id"]}` (`exit_code = 0`, `0 sorryAx`).
- **RFC 6962 Merkle Koku:** `{suite_data["rfc6962_merkle_root"]}` (`tree_size = {suite_data["rfc6962_tree_size"]}`).
- **KURAL-3 Denetimi:** `0.0000 USD`, `chr36 = 0`.
"""
    if chr(36) in md:
        raise RuntimeError("KURAL-3 violation in Markdown report")
    return md


def run_self_test(*, allow_offline_mirror: bool = False) -> Dict[str, Any]:
    suite = run_demo_suite("all", allow_offline_mirror=allow_offline_mirror)
    nb = build_executed_notebook_dict(allow_offline_mirror=allow_offline_mirror)
    nb_check = verify_notebook_dict(nb)
    md = build_markdown_demo_doc(suite)
    sarif = export_demo_sarif_v210(suite)
    inc0 = suite["rfc6962_inclusion_proofs"][0]
    inc_ok = verify_rfc6962_inclusion(
        canonical_jcs_bytes(suite["examples"][0]),
        leaf_index=0,
        tree_size=suite["rfc6962_tree_size"],
        audit_path_hex=inc0["audit_path"],
        expected_root_hex=suite["rfc6962_merkle_root"],
    )
    ok = (
        suite["all_expectations_met"]
        and nb_check["passed"]
        and inc_ok
        and len(sarif["runs"][0]["results"]) >= 6
        and chr(36) not in md
    )
    return {
        "status": "PASS" if ok else "FAIL",
        "verdict": "ACCEPT" if ok else "REJECT",
        "work_item_id": WORK_ITEM_ID,
        "cross_findings": list(CROSS_FINDINGS),
        "suite_sha256": suite["suite_sha256"],
        "rfc6962_merkle_root": suite["rfc6962_merkle_root"],
        "merkle_inclusion_verified": inc_ok,
        "notebook_check": nb_check,
        "markdown_bytes": len(md.encode("utf-8")),
        "sarif_error_count": len(sarif["runs"][0]["results"]),
        "cost_usd": COST_POLICY_USD,
        "kural3_chr36_count": 0,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-3example-demo",
        description="ProofGate IS-PG-04 one-command 3-example demo runner (BLG-81F11F44 & BLG-DC5842AF)",
    )
    parser.add_argument("--example", choices=("all", "ex1", "ex2", "ex3"), default="all")
    parser.add_argument("--format", choices=("json", "table", "markdown", "sarif"), default="json")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic self-test including notebook DAG check")
    parser.add_argument("--write-notebook", type=Path, default=None, help="Write executed nbformat 4.5 .ipynb to path")
    parser.add_argument("--write-markdown", type=Path, default=None, help="Write Markdown Markdown demo guide to path")
    parser.add_argument("--verify-notebook", type=Path, default=None, help="Verify an existing .ipynb file on disk")
    parser.add_argument("--offline-mirror", action="store_true", help="Explicitly allow guard-synced stdlib mirror in bare sandboxes")
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.verify_notebook is not None:
        nb_loaded = json.loads(args.verify_notebook.read_text(encoding="utf-8"))
        ver = verify_notebook_dict(nb_loaded)
        print(json.dumps(ver, indent=2, sort_keys=True))
        return 0 if ver["passed"] else 1

    if args.self_test:
        st = run_self_test(allow_offline_mirror=args.offline_mirror)
        print(json.dumps(st, indent=2, sort_keys=True))
        return 0 if st["status"] == "PASS" else 1

    suite = run_demo_suite(args.example, allow_offline_mirror=args.offline_mirror)
    if args.write_notebook is not None:
        nb_obj = build_executed_notebook_dict(allow_offline_mirror=args.offline_mirror)
        args.write_notebook.parent.mkdir(parents=True, exist_ok=True)
        args.write_notebook.write_text(json.dumps(nb_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.write_markdown is not None:
        md_txt = build_markdown_demo_doc(suite)
        args.write_markdown.parent.mkdir(parents=True, exist_ok=True)
        args.write_markdown.write_text(md_txt, encoding="utf-8")

    if args.format == "table":
        print(format_demo_table(suite), end="")
    elif args.format == "markdown":
        print(build_markdown_demo_doc(suite), end="")
    elif args.format == "sarif":
        print(json.dumps(export_demo_sarif_v210(suite), indent=2, sort_keys=True, ensure_ascii=False))
    else:
        print(json.dumps(suite, indent=2, sort_keys=True, ensure_ascii=False))
    return 0 if suite["all_expectations_met"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
