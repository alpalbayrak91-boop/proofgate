# SPDX-License-Identifier: MIT
"""ProofGate Pre-Proof v2.1 23-Cell Adversarial Attack Matrix & PR #150 Integration Suite.

Covers:
  - 3 Erdos/OEIS reference vectors (REF-01..03) + SARIF 2.1.0 round-trip.
  - 20 adversarial attack cells (ATK-01..20), including ATK-19 & ATK-20 fail-closed
    bundle verification (REPLAY_UNVERIFIED_CLAIM, rc=2 even in advisory mode).
  - PR #150 security & CLI invariants: --precheck-module absent, O_NOFOLLOW + S_ISREG,
    10 MiB size cap, strict JSON/prefix rejection, and --verify-bundle CLI wiring.

Zero `assert` statements; safe under `python3 -O -IB`.
"""

from __future__ import annotations

import ast
import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate import precheck_receipt as pr150  # noqa: E402
from proofgate import precheck_v2 as v2  # noqa: E402


def _forge_self_consistent_receipt(overrides: Dict[str, Any]) -> Dict[str, Any]:
    """Build a dict with a recomputed valid receipt_sha256 (simulating an attacker controlling hash)."""
    base = {
        "schema_version": v2.SCHEMA_VERSION_V2,
        "claim_id": "OM86-ERDOS-787-A13-SYM-F-LE-3",
        "job_id": "forged_job",
        "runner": "python_sandbox_v2",
        "status": "NO_COUNTEREXAMPLE",
        "tested_domain": "exhaustive subsets of A13_sym, claimed_max_f=3",
        "domain_spec": {
            "kind": "finite_subset_exhaustive",
            "elements": list(range(-6, 7)),
            "claimed_max_f": 3,
            "checked_count": sum(v2._comb(13, k) for k in range(4, 14)),
            "full_conjecture_covered": False,
        },
        "run_manifest": {
            "runner_version": "precheck_v2.1",
            "input_sha256": v2.sha256_text("forged"),
            "strict_unverifiable": False,
        },
        "data_snapshot": "none",
        "exit_code": 0,
        "stdout_sha256": v2.sha256_text("fake clean run"),
        "summary": "Forged clean run",
        "witness": None,
        "qed_accept_allowed": False,
        "evidence_level": "PRECHECK_BOUNDED_NO_COUNTEREXAMPLE",
    }
    base.update(overrides)
    base["receipt_sha256"] = v2.compute_receipt_sha256(base)
    return base


def run_attack_matrix() -> Dict[str, Any]:
    v1 = pr150

    sample_index = {
        "A000045": [0, 1, 1, 2, 3, 5, 8, 13],
        "A000040": [2, 3, 5],
    }
    rows: List[Dict[str, Any]] = []

    def record(
        cell_id: str,
        category: str,
        v1_obs: str,
        expected: str,
        observed: str,
        passed: bool,
    ) -> None:
        rows.append(
            {
                "id": cell_id,
                "category": category,
                "v1_observed": v1_obs,
                "v2_expected": expected,
                "v2_observed": observed,
                "passed": bool(passed),
            }
        )

    # -----------------------------------------------------------------------
    # Baseline Reference Vectors (REF-01..REF-03)
    # -----------------------------------------------------------------------
    r1 = v2.run_erdos11_small_odd_check(n_max=5001)
    rep1 = v2.replay_and_verify_receipt(r1)
    u1 = v2.map_to_u205_evidence_level(r1)
    ok_ref1 = (
        r1.status == "NO_COUNTEREXAMPLE"
        and r1.exit_code == 0
        and r1.qed_accept_allowed is False
        and rep1["outcome"] == "VERIFIED"
        and u1["evidence_level"] == "PRECHECK_BOUNDED_NO_COUNTEREXAMPLE"
        and u1["can_promote_to_qed_accept"] is False
    )
    record(
        "REF-01",
        "Erdos #11 bounded odd scan (3..5001)",
        "NO_COUNTEREXAMPLE (no replay)",
        "NO_COUNTEREXAMPLE + VERIFIED replay + non-QED U205 map",
        f"status={r1.status}, replay={rep1['outcome']}, ev={u1['evidence_level']}",
        ok_ref1,
    )

    r2 = v2.run_erdos787_a13_sym_check(claimed_max_f=3)
    rep2 = v2.replay_and_verify_receipt(r2)
    u2 = v2.map_to_u205_evidence_level(r2)
    ok_ref2 = (
        r2.status == "COUNTEREXAMPLE_FOUND"
        and r2.exit_code == 1
        and r2.qed_accept_allowed is False
        and rep2["outcome"] == "VERIFIED"
        and u2["evidence_level"] == "PRECHECK_REFUTED_COUNTEREXAMPLE"
    )
    record(
        "REF-02",
        "Erdos #787 A13_sym f<=3 refutation",
        "COUNTEREXAMPLE_FOUND (witness dict unchecked)",
        "COUNTEREXAMPLE_FOUND + VERIFIED combinatorial witness",
        f"status={r2.status}, replay={rep2['outcome']}, reason={rep2['reasons'][0]}",
        ok_ref2,
    )

    r3_adv = v2.run_oeis_local_snapshot_check(
        "A403678", sample_index, expected_prefix=[2, 2, 2, 3, 3, 3, 3, 3, 3, 4], strict_unverifiable=False
    )
    r3_str = v2.run_oeis_local_snapshot_check(
        "A403678", sample_index, expected_prefix=[2, 2, 2, 3, 3, 3, 3, 3, 3, 4], strict_unverifiable=True
    )
    b_ref3_adv = v2.verify_receipt_bundle([r3_adv], local_index=sample_index, strict_unverifiable=False)
    b_ref3_str = v2.verify_receipt_bundle([r3_str], local_index=sample_index, strict_unverifiable=True)
    sarif_adv = v2.to_sarif_210_v2([r1, r2, r3_adv], strict_unverifiable=False, kural3_zero_chr36=False)
    sarif_k3 = v2.to_sarif_210_v2([r1, r2, r3_str], strict_unverifiable=True, kural3_zero_chr36=True)
    ok_s_adv, _ = v2.verify_sarif_roundtrip(sarif_adv, [r1, r2, r3_adv], strict_unverifiable=False, kural3_zero_chr36=False)
    ok_s_k3, _ = v2.verify_sarif_roundtrip(sarif_k3, [r1, r2, r3_str], strict_unverifiable=True, kural3_zero_chr36=True)
    ok_ref3 = (
        r3_adv.status == "UNVERIFIABLE_LOCAL_DATA"
        and b_ref3_adv["bundle_ok"] is True
        and b_ref3_adv["exit_code"] == 0
        and b_ref3_adv["reason"] == "BUNDLE_VERIFIED"
        and b_ref3_str["bundle_ok"] is True
        and b_ref3_str["exit_code"] == 2
        and ok_s_adv
        and ok_s_k3
        and ("sarif_schema_uri" not in sarif_k3)
        and (chr(36) not in json.dumps(sarif_k3))
    )
    record(
        "REF-03",
        "OEIS A403678 absent + bundle advisory/strict + SARIF round-trip",
        "UNVERIFIABLE_LOCAL_DATA (SARIF lacked locations/pg33/kural3)",
        "Bundle advisory rc=0 / strict rc=2 + SARIF roundtrip OK",
        f"b_adv=({b_ref3_adv['bundle_ok']},{b_ref3_adv['exit_code']},{b_ref3_adv['reason']}), b_str_rc={b_ref3_str['exit_code']}, sarif=({ok_s_adv},{ok_s_k3})",
        ok_ref3,
    )

    # -----------------------------------------------------------------------
    # Adversarial Attack Matrix (ATK-01..ATK-20)
    # -----------------------------------------------------------------------

    # ATK-01: Empty expected_prefix=[] on OEIS
    v1_atk01 = "N/A"
    if v1 is not None:
        v1_r = v1.run_oeis_local_snapshot_check("A000045", sample_index, expected_prefix=[])
        v1_atk01 = f"SILENT_ACCEPT:{v1_r.status}(rc={v1_r.exit_code})"
    try:
        v2.run_oeis_local_snapshot_check("A000045", sample_index, expected_prefix=[])
        v2_obs01, ok01 = "ACCEPTED_UNEXPECTEDLY", False
    except ValueError as exc:
        v2_obs01, ok01 = f"REJECTED(ValueError:{str(exc)[:60]})", True
    record("ATK-01", "OEIS empty expected_prefix=[]", v1_atk01, "Fail-closed ValueError", v2_obs01, ok01)

    # ATK-02: expected_prefix=None on OEIS
    v1_atk02 = "N/A"
    if v1 is not None:
        v1_r = v1.run_oeis_local_snapshot_check("A000045", sample_index, expected_prefix=None)
        v1_atk02 = f"SILENT_ACCEPT:{v1_r.status}(rc={v1_r.exit_code})"
    try:
        v2.run_oeis_local_snapshot_check("A000045", sample_index, expected_prefix=None)  # type: ignore[arg-type]
        v2_obs02, ok02 = "ACCEPTED_UNEXPECTEDLY", False
    except ValueError as exc:
        v2_obs02, ok02 = f"REJECTED(ValueError:{str(exc)[:60]})", True
    record("ATK-02", "OEIS expected_prefix=None", v1_atk02, "Fail-closed ValueError", v2_obs02, ok02)

    # ATK-03: Missing actual OEIS terms
    v1_atk03 = "N/A"
    if v1 is not None:
        v1_r = v1.run_oeis_local_snapshot_check("A000040", sample_index, expected_prefix=[2, 3, 5, 7, 11])
        v1_atk03 = f"FALSE_REFUTATION:{v1_r.status}(rc={v1_r.exit_code})"
    r_atk03 = v2.run_oeis_local_snapshot_check("A000040", sample_index, expected_prefix=[2, 3, 5, 7, 11], strict_unverifiable=True)
    rep_atk03 = v2.replay_and_verify_receipt(r_atk03, local_index=sample_index)
    ok03 = r_atk03.status == "UNVERIFIABLE_LOCAL_DATA" and r_atk03.exit_code == 2 and rep_atk03["outcome"] == "VERIFIED"
    record(
        "ATK-03",
        "OEIS truncated actual terms (len 3 < expected 5)",
        v1_atk03,
        "UNVERIFIABLE_LOCAL_DATA (rc=2 strict) + VERIFIED replay",
        f"{r_atk03.status}(rc={r_atk03.exit_code}), replay={rep_atk03['outcome']}",
        ok03,
    )

    # ATK-04: Corrupt/non-integer OEIS local snapshot entry
    corrupt_idx = {"A000045": "fibonacci"}
    v1_atk04 = "N/A"
    if v1 is not None:
        v1_r = v1.run_oeis_local_snapshot_check("A000045", corrupt_idx, expected_prefix=[0, 1])  # type: ignore[arg-type]
        v1_atk04 = f"FALSE_REFUTATION:{v1_r.status}"
    r_atk04 = v2.run_oeis_local_snapshot_check("A000045", corrupt_idx, expected_prefix=[0, 1], strict_unverifiable=True)
    rep_atk04 = v2.replay_and_verify_receipt(r_atk04, local_index=corrupt_idx)  # type: ignore[arg-type]
    ok04 = r_atk04.status == "UNVERIFIABLE_LOCAL_DATA" and r_atk04.exit_code == 2 and rep_atk04["outcome"] == "VERIFIED"
    record(
        "ATK-04",
        "OEIS corrupt non-integer snapshot entry",
        v1_atk04,
        "UNVERIFIABLE_LOCAL_DATA (rc=2 strict)",
        f"{r_atk04.status}(rc={r_atk04.exit_code}), replay={rep_atk04['outcome']}",
        ok04,
    )

    # ATK-05: Corrupt/empty/inverted domain (erdos11 n_max=1 -> 0 tested)
    v1_atk05 = "N/A"
    if v1 is not None:
        v1_r = v1.run_erdos11_small_odd_check(n_max=1)
        v1_atk05 = f"SILENT_ACCEPT:{v1_r.status}({v1_r.tested_domain})"
    try:
        v2.run_erdos11_small_odd_check(n_max=1)
        v2_obs05, ok05 = "ACCEPTED_UNEXPECTEDLY", False
    except ValueError as exc:
        v2_obs05, ok05 = f"REJECTED(ValueError:{str(exc)[:60]})", True
    record("ATK-05", "Corrupt/empty domain_spec (erdos11 n_max=1)", v1_atk05, "Fail-closed ValueError", v2_obs05, ok05)

    # ATK-06: Status vs exit_code mismatch
    v1_atk06 = "N/A"
    if v1 is not None:
        v1_r = v1.build_receipt(
            claim_id="X",
            job_id="J",
            runner="python_sandbox",
            status=v1.PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain="d",
            data_snapshot="none",
            exit_code=0,
            raw_stdout="bad",
            witness={"fake": 1},
        )
        v1_atk06 = f"SILENT_ACCEPT:status={v1_r.status},exit_code={v1_r.exit_code}"
    try:
        v2.build_receipt_v2(
            claim_id="OM86-ERDOS-787-A13-SYM-F-LE-3",
            job_id="J",
            runner="python_sandbox_v2",
            status=v2.PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain="A13_sym",
            domain_spec=r2.domain_spec,
            run_manifest=r2.run_manifest,
            data_snapshot="none",
            exit_code=0,
            raw_stdout="bad",
            witness=r2.witness,
        )
        v2_obs06, ok06 = "ACCEPTED_UNEXPECTEDLY", False
    except ValueError as exc:
        v2_obs06, ok06 = f"REJECTED(ValueError:{str(exc)[:65]})", True
    record("ATK-06", "Status vs exit_code mismatch (CE with rc=0)", v1_atk06, "Fail-closed ValueError", v2_obs06, ok06)

    # ATK-07: Empty receipt list aggregation & bundle verification
    v1_atk07 = f"SILENT_ACCEPT:rc={v1.aggregate_exit_code([])}" if v1 is not None else "N/A"
    v2_rc_empty = v2.aggregate_exit_code([])
    v2_bundle_empty = v2.verify_receipt_bundle([])
    sarif_empty_rejected = False
    try:
        v2.to_sarif_210_v2([])
    except ValueError:
        sarif_empty_rejected = True
    ok07 = v2_rc_empty == 2 and v2_bundle_empty["bundle_ok"] is False and v2_bundle_empty["exit_code"] == 2 and sarif_empty_rejected
    record(
        "ATK-07",
        "Empty receipt list aggregate_exit_code([])",
        v1_atk07,
        "rc=2 + bundle_ok=False + SARIF rejected",
        f"rc={v2_rc_empty}, bundle_ok={v2_bundle_empty['bundle_ok']}, reason={v2_bundle_empty['reason']}, sarif_rej={sarif_empty_rejected}",
        ok07,
    )

    # ATK-08: Fake NO_COUNTEREXAMPLE on Erdos #787 A13_sym (with recomputed valid SHA-256!)
    forged_no_ce = _forge_self_consistent_receipt({})
    ok_struct08, _ = v2.verify_receipt_structure_and_hash(forged_no_ce)
    rep08 = v2.replay_and_verify_receipt(forged_no_ce)
    ok08 = ok_struct08 is True and rep08["outcome"] == "REJECTED" and any("REPLAY_MISMATCH_COUNTEREXAMPLE_EXISTS" in x for x in rep08["reasons"])
    record(
        "ATK-08",
        "Fake NO_COUNTEREXAMPLE on A13_sym (recomputed SHA-256)",
        "NO_VERIFIER (accepted if schema ok)",
        "Struct hash OK -> REJECTED by independent replay",
        f"struct_ok={ok_struct08}, replay={rep08['outcome']}, reason={rep08['reasons'][0]}",
        ok08,
    )

    # ATK-09: Fake NO_COUNTEREXAMPLE with truncated checked_count
    forged_trunc = _forge_self_consistent_receipt(
        {
            "claim_id": "ERDOS-11-SQUAREFREE-PLUS-POW2",
            "tested_domain": "odd 3 <= n <= 5001",
            "domain_spec": {
                "kind": "odd_integer_range",
                "n_min": 3,
                "n_max": 5001,
                "step": 2,
                "checked_count": 1,
                "full_conjecture_covered": False,
            },
        }
    )
    rep09 = v2.replay_and_verify_receipt(forged_trunc)
    ok09 = rep09["outcome"] == "REJECTED" and any("INVALID_DOMAIN_SPEC" in x for x in rep09["reasons"])
    record(
        "ATK-09",
        "Truncated scan checked_count=1 for odd 3..5001",
        "NO_VERIFIER (free-text domain)",
        "REJECTED by domain_spec cardinality check",
        f"replay={rep09['outcome']}, reason={rep09['reasons'][0][:65]}",
        ok09,
    )

    # ATK-10: Invalid combinatorial witness on Erdos #787
    bad_witness_787 = {"A": list(range(-6, 7)), "B": [-6, -5, 1, 2], "size": 4, "claimed_max_f": 3}
    v1_atk10 = "N/A"
    if v1 is not None:
        v1_r = v1.build_receipt(
            claim_id="OM86-ERDOS-787-A13-SYM-F-LE-3",
            job_id="J",
            runner="python_sandbox",
            status=v1.PrecheckStatus.COUNTEREXAMPLE_FOUND,
            tested_domain="A13_sym",
            data_snapshot="none",
            exit_code=1,
            raw_stdout="fake",
            witness=bad_witness_787,
        )
        v1_atk10 = f"SILENT_ACCEPT:{v1_r.status}(bad B={bad_witness_787['B']})"
    ok_w10, reason_w10 = v2.verify_witness("OM86-ERDOS-787-A13-SYM-F-LE-3", r2.domain_spec, bad_witness_787)
    forged_w10 = _forge_self_consistent_receipt(
        {
            "status": "COUNTEREXAMPLE_FOUND",
            "exit_code": 1,
            "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
            "witness": bad_witness_787,
        }
    )
    rep10 = v2.replay_and_verify_receipt(forged_w10)
    ok10 = (not ok_w10) and ("SUM_CONFLICT" in reason_w10) and rep10["outcome"] == "REJECTED"
    record(
        "ATK-10",
        "Invalid combinatorial witness (B=[-6,-5,1,2], -6+1=-5 in A)",
        v1_atk10,
        "REJECTED (ERDOS787_WITNESS_SUM_CONFLICT)",
        f"verify_witness={ok_w10}({reason_w10}), replay={rep10['outcome']}",
        ok10,
    )

    # ATK-11: Invalid arithmetic witness on Erdos #11
    bad_w11 = {"odd_n": 7}
    ok_w11, reason_w11 = v2.verify_witness("ERDOS-11-SQUAREFREE-PLUS-POW2", r1.domain_spec, bad_w11)
    ok_w11_even, reason_w11_even = v2.verify_witness("ERDOS-11-SQUAREFREE-PLUS-POW2", r1.domain_spec, {"odd_n": 8})
    ok11 = (not ok_w11) and ("INVALID_DECOMPOSITION" in reason_w11) and (not ok_w11_even)
    record(
        "ATK-11",
        "Invalid arithmetic witness Erdos #11 (odd_n=7, odd_n=8)",
        "SILENT_ACCEPT (any non-empty dict)",
        "REJECTED (decomposition found / not odd)",
        f"n=7:{reason_w11}; n=8:{reason_w11_even}",
        ok11,
    )

    # ATK-12: Invalid OEIS witness
    oeis_ds = {"kind": "oeis_prefix_lookup", "a_number": "A000045", "expected_prefix": [0, 1, 1], "checked_count": 3}
    bad_w12 = {"a_number": "A000045", "expected": [0, 1, 1], "actual": [0, 1, 1], "mismatch_index": 1}
    ok_w12, reason_w12 = v2.verify_witness("OEIS-REF-A000045", oeis_ds, bad_w12, local_index=sample_index)
    ok12 = (not ok_w12) and ("NO_MISMATCH_AT_INDEX" in reason_w12)
    record(
        "ATK-12",
        "Invalid OEIS witness (expected[1]==actual[1])",
        "SILENT_ACCEPT (any non-empty dict)",
        "REJECTED (OEIS_WITNESS_NO_MISMATCH_AT_INDEX)",
        f"verify_witness={ok_w12}({reason_w12})",
        ok12,
    )

    # ATK-13: Post-build canonical payload tampering
    tampered = copy.deepcopy(r1.to_dict())
    tampered["domain_spec"]["n_max"] = 10_000_000_001
    ok_struct13, errs13 = v2.verify_receipt_structure_and_hash(tampered)
    rep13 = v2.replay_and_verify_receipt(tampered)
    ok13 = (not ok_struct13) and any("RECEIPT_SHA256_MISMATCH" in e for e in errs13) and rep13["outcome"] == "REJECTED"
    record(
        "ATK-13",
        "Receipt field tampering (n_max mutated post-build)",
        "NO_VERIFIER (receipt_sha256 never checked)",
        "REJECTED (RECEIPT_SHA256_MISMATCH)",
        f"struct_ok={ok_struct13}, errs={errs13[:2]}",
        ok13,
    )

    # ATK-14: QED_ACCEPT / KERNEL_BOUND_VERIFIED privilege escalation
    forged_qed = _forge_self_consistent_receipt({"evidence_level": "KERNEL_BOUND_VERIFIED"})
    ok_struct14, errs14 = v2.verify_receipt_structure_and_hash(forged_qed)
    forged_qed_bool = _forge_self_consistent_receipt({"qed_accept_allowed": True})
    map14_rejected = False
    try:
        v2.map_to_u205_evidence_level(forged_qed_bool)
    except ValueError:
        map14_rejected = True
    ok14 = (not ok_struct14) and any("FORBIDDEN_EVIDENCE_LEVEL" in e for e in errs14) and map14_rejected
    record(
        "ATK-14",
        "Privilege escalation to QED_ACCEPT / KERNEL_BOUND_VERIFIED",
        "Builder checked bool; no evidence_level gate",
        "REJECTED by verifier + one-way U205 mapper",
        f"struct_ok={ok_struct14}, errs={errs14[:1]}, map_rej={map14_rejected}",
        ok14,
    )

    # ATK-15: SARIF round-trip attack: PG-LEAN-999 / unregistered ruleId
    sarif_bad_rule = copy.deepcopy(sarif_adv)
    sarif_bad_rule["runs"][0]["results"][0]["ruleId"] = "PG-LEAN-999"
    ok_s15, errs_s15 = v2.verify_sarif_roundtrip(sarif_bad_rule, [r1, r2, r3_adv], strict_unverifiable=False)
    ok15 = (not ok_s15) and any("UNCATALOGUED_RULE_ID" in e for e in errs_s15)
    record(
        "ATK-15",
        "SARIF round-trip: PG-LEAN-999 / uncatalogued ruleId",
        "U205 found PG-LEAN-999 fallback on missing catalog",
        "REJECTED (UNCATALOGUED_RULE_ID)",
        f"ok={ok_s15}, errs={errs_s15[:2]}",
        ok15,
    )

    # ATK-16: SARIF round-trip attack: level downgrade + stripped locations + chr(36) leak
    sarif_tampered = copy.deepcopy(sarif_k3)
    sarif_tampered["runs"][0]["results"][1]["level"] = "note"
    del sarif_tampered["runs"][0]["results"][0]["locations"]
    sarif_tampered["runs"][0]["results"][0]["message"]["text"] = "leaked " + chr(36) + "schema"
    ok_s16, errs_s16 = v2.verify_sarif_roundtrip(
        sarif_tampered, [r1, r2, r3_str], strict_unverifiable=True, kural3_zero_chr36=True
    )
    ok16 = (
        (not ok_s16)
        and any("KURAL3_CHR36_LEAK_DETECTED" in e for e in errs_s16)
        and any("LEVEL_MISMATCH" in e for e in errs_s16)
        and any("MISSING_LOCATIONS" in e for e in errs_s16)
    )
    record(
        "ATK-16",
        "SARIF round-trip: level downgrade + missing locations + chr(36) leak",
        "NO_ROUNDTRIP_VERIFIER",
        "REJECTED (all 3 tamper signals caught)",
        f"ok={ok_s16}, errs={errs_s16}",
        ok16,
    )

    # ATK-17: Single-receipt replay budget exceeded (OM #85 10^10 scale)
    huge_n_max = 10_000_000_001
    huge_count = ((huge_n_max - 3) // 2) + 1
    huge_rec = _forge_self_consistent_receipt(
        {
            "claim_id": "ERDOS-11-SQUAREFREE-PLUS-POW2",
            "tested_domain": f"odd 3 <= n <= {huge_n_max}",
            "domain_spec": {
                "kind": "odd_integer_range",
                "n_min": 3,
                "n_max": huge_n_max,
                "step": 2,
                "checked_count": huge_count,
                "full_conjecture_covered": False,
            },
        }
    )
    rep17 = v2.replay_and_verify_receipt(huge_rec)
    ok17 = rep17["outcome"] == "UNVERIFIABLE_LOCAL_DATA" and any("REPLAY_BUDGET_EXCEEDED" in x for x in rep17["reasons"])
    record(
        "ATK-17",
        "Replay budget exceeded (OM #85 10^10 scale, single receipt)",
        "Trusts free-text domain blindly",
        "Honest UNVERIFIABLE_LOCAL_DATA (REPLAY_BUDGET_EXCEEDED)",
        f"replay={rep17['outcome']}, reason={rep17['reasons'][0]}",
        ok17,
    )

    # ATK-18: Single-receipt unknown black-box runner/claim
    unknown_rec = _forge_self_consistent_receipt(
        {
            "claim_id": "CUSTOM-EXTERNAL-CONJECTURE-999",
            "runner": "blackbox_gpu_runner",
            "tested_domain": "custom space",
            "domain_spec": {"kind": "custom_external_space", "checked_count": 42},
        }
    )
    rep18 = v2.replay_and_verify_receipt(unknown_rec)
    ok18 = rep18["outcome"] == "UNVERIFIABLE_LOCAL_DATA" and any("UNKNOWN_CLAIM_VERIFIER" in x for x in rep18["reasons"])
    record(
        "ATK-18",
        "Unknown black-box claim/runner replay (single receipt)",
        "Trusts free-text domain blindly",
        "Honest UNVERIFIABLE_LOCAL_DATA (UNKNOWN_CLAIM_VERIFIER)",
        f"replay={rep18['outcome']}, reason={rep18['reasons'][0]}",
        ok18,
    )

    # ATK-19: Bundle fail-closed on budget-exceeded NO_COUNTEREXAMPLE (strict=False & True)
    b19_adv = v2.verify_receipt_bundle([huge_rec], strict_unverifiable=False)
    b19_str = v2.verify_receipt_bundle([huge_rec], strict_unverifiable=True)
    b19_mix = v2.verify_receipt_bundle([r1, huge_rec], strict_unverifiable=False)
    ok19 = (
        b19_adv["bundle_ok"] is False
        and b19_adv["exit_code"] == 2
        and b19_adv["reason"] == "REPLAY_UNVERIFIED_CLAIM"
        and b19_str["bundle_ok"] is False
        and b19_str["exit_code"] == 2
        and b19_mix["bundle_ok"] is False
        and b19_mix["exit_code"] == 2
    )
    record(
        "ATK-19",
        "Bundle fail-closed: budget-exceeded NO_COUNTEREXAMPLE (strict=False)",
        "v2.0 FAIL_OPEN: bundle_ok=True, rc=0, BUNDLE_VERIFIED",
        "bundle_ok=False, rc=2, REPLAY_UNVERIFIED_CLAIM (never BUNDLE_VERIFIED/0)",
        f"adv=({b19_adv['bundle_ok']},{b19_adv['exit_code']},{b19_adv['reason']}), mix=({b19_mix['bundle_ok']},{b19_mix['exit_code']})",
        ok19,
    )

    # ATK-20: Bundle fail-closed on unknown-claim NO_COUNTEREXAMPLE (strict=False & True)
    b20_adv = v2.verify_receipt_bundle([unknown_rec], strict_unverifiable=False)
    b20_str = v2.verify_receipt_bundle([unknown_rec], strict_unverifiable=True)
    b20_mix = v2.verify_receipt_bundle([r1, unknown_rec], strict_unverifiable=False)
    ok20 = (
        b20_adv["bundle_ok"] is False
        and b20_adv["exit_code"] == 2
        and b20_adv["reason"] == "REPLAY_UNVERIFIED_CLAIM"
        and b20_str["bundle_ok"] is False
        and b20_str["exit_code"] == 2
        and b20_mix["bundle_ok"] is False
        and b20_mix["exit_code"] == 2
    )
    record(
        "ATK-20",
        "Bundle fail-closed: unknown-claim NO_COUNTEREXAMPLE (strict=False)",
        "v2.0 FAIL_OPEN: bundle_ok=True, rc=0, BUNDLE_VERIFIED",
        "bundle_ok=False, rc=2, REPLAY_UNVERIFIED_CLAIM (never BUNDLE_VERIFIED/0)",
        f"adv=({b20_adv['bundle_ok']},{b20_adv['exit_code']},{b20_adv['reason']}), mix=({b20_mix['bundle_ok']},{b20_mix['exit_code']})",
        ok20,
    )

    passed_count = sum(1 for r in rows if r["passed"])
    return {
        "total_cells": len(rows),
        "passed_cells": passed_count,
        "failed_cells": len(rows) - passed_count,
        "rows": rows,
    }


class TestPrecheckV2AttackMatrix(unittest.TestCase):
    def test_full_23_cell_attack_matrix(self) -> None:
        summary = run_attack_matrix()
        self.assertEqual(summary["total_cells"], 23)
        self.assertEqual(summary["passed_cells"], 23)
        self.assertEqual(summary["failed_cells"], 0)
        expected_ids = [f"REF-{i:02d}" for i in range(1, 4)] + [f"ATK-{i:02d}" for i in range(1, 21)]
        self.assertEqual([r["id"] for r in summary["rows"]], expected_ids)
        for row in summary["rows"]:
            with self.subTest(cell=row["id"]):
                self.assertTrue(row["passed"], msg=f"{row['id']} failed: {row}")


class TestPrecheckV2ProofGateIntegration(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.work = Path(cls.tmpdir.name)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmpdir.cleanup()

    def _run_cli(self, cli_args: List[str]) -> subprocess.CompletedProcess[str]:
        code = (
            f"import sys; sys.path.insert(0, {str(REPO_ROOT)!r}); "
            f"from proofgate.cli import main; "
            f"sys.exit(main({cli_args!r}))"
        )
        return subprocess.run(
            [sys.executable, "-O", "-IB", "-c", code],
            cwd=str(self.work),
            capture_output=True,
            text=True,
            timeout=60,
        )

    def test_zero_asserts_in_precheck_v2_module(self) -> None:
        mod_path = REPO_ROOT / "proofgate" / "precheck_v2.py"
        tree = ast.parse(mod_path.read_text(encoding="utf-8"))
        assert_lines = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(assert_lines, [], msg=f"Found assert statements at lines: {assert_lines}")

    def test_pr150_precheck_module_flag_remains_absent_and_rejected(self) -> None:
        cli_src = (REPO_ROOT / "proofgate" / "cli.py").read_text(encoding="utf-8")
        self.assertNotIn("--precheck-module", cli_src)
        res = self._run_cli(["check-preproof", "--demo", "--precheck-module", "foo.py"])
        self.assertEqual(res.returncode, 2)

    def test_verify_bundle_cli_ref_bundle_and_sarif_roundtrip(self) -> None:
        sample_index = {"A000045": [0, 1, 1, 2, 3, 5, 8, 13]}
        snap = self.work / "v2_ref_oeis.json"
        snap.write_text(json.dumps(sample_index), encoding="utf-8")

        receipts = [
            v2.run_erdos11_small_odd_check(n_max=5001).to_dict(),
            v2.run_erdos787_a13_sym_check(claimed_max_f=3).to_dict(),
            v2.run_oeis_local_snapshot_check(
                "A403678",
                sample_index,
                expected_prefix=[2, 2, 2, 3, 3],
            ).to_dict(),
        ]
        bundle_path = self.work / "v2_ref_bundle.json"
        bundle_path.write_text(json.dumps({"receipts": receipts}), encoding="utf-8")
        sarif_path = self.work / "v2_ref_bundle.sarif"

        res = self._run_cli(
            [
                "check-preproof",
                "--verify-bundle",
                str(bundle_path),
                "--oeis-snapshot",
                str(snap),
                "--kural3-zero-chr36",
                "--sarif-out",
                str(sarif_path),
            ]
        )
        self.assertEqual(res.returncode, 1, msg=res.stderr + res.stdout)
        payload = json.loads(res.stdout)
        self.assertFalse(payload["qed_accept_allowed"])
        self.assertTrue(payload["bundle_verification"]["bundle_ok"])
        self.assertEqual(payload["bundle_verification"]["reason"], "BUNDLE_VERIFIED")
        self.assertTrue(payload["sarif_roundtrip_ok"])
        self.assertEqual(payload["sarif_roundtrip_errors"], [])
        raw_sarif = sarif_path.read_text(encoding="utf-8")
        self.assertEqual(raw_sarif.count(chr(36)), 0)

    def test_verify_bundle_cli_advisory_unverifiable_claim_returns_rc2(self) -> None:
        big_n_max = 10_000_000_001
        big_count = ((big_n_max - 3) // 2) + 1
        atk19 = _forge_self_consistent_receipt(
            {
                "claim_id": "OM85-ERDOS-11-ODD-SCAN",
                "status": "NO_COUNTEREXAMPLE",
                "tested_domain": f"odd integers in [3, {big_n_max}]",
                "domain_spec": {
                    "kind": "odd_integer_range",
                    "n_min": 3,
                    "n_max": big_n_max,
                    "step": 2,
                    "checked_count": big_count,
                    "full_conjecture_covered": False,
                },
                "exit_code": 0,
                "evidence_level": "PRECHECK_BOUNDED_NO_COUNTEREXAMPLE",
            }
        )
        p19 = self.work / "atk19_bundle.json"
        p19.write_text(json.dumps({"receipts": [atk19]}), encoding="utf-8")
        res19 = self._run_cli(["check-preproof", "--verify-bundle", str(p19)])
        self.assertEqual(res19.returncode, 2, msg=res19.stderr + res19.stdout)
        out19 = json.loads(res19.stdout)
        self.assertFalse(out19["qed_accept_allowed"])
        self.assertFalse(out19["bundle_verification"]["bundle_ok"])
        self.assertEqual(out19["bundle_verification"]["reason"], "REPLAY_UNVERIFIED_CLAIM")

        atk20 = _forge_self_consistent_receipt(
            {
                "claim_id": "CUSTOM-EXTERNAL-CONJECTURE-999",
                "runner": "external_blackbox_solver",
                "status": "NO_COUNTEREXAMPLE",
                "tested_domain": "custom external space",
                "domain_spec": {
                    "kind": "custom_external_space",
                    "checked_count": 42,
                    "full_conjecture_covered": False,
                },
                "exit_code": 0,
                "evidence_level": "PRECHECK_BOUNDED_NO_COUNTEREXAMPLE",
            }
        )
        p20 = self.work / "atk20_bundle.json"
        p20.write_text(json.dumps([atk20]), encoding="utf-8")
        res20 = self._run_cli(["check-preproof", "--verify-bundle", str(p20)])
        self.assertEqual(res20.returncode, 2, msg=res20.stderr + res20.stdout)
        out20 = json.loads(res20.stdout)
        self.assertFalse(out20["qed_accept_allowed"])
        self.assertFalse(out20["bundle_verification"]["bundle_ok"])
        self.assertEqual(out20["bundle_verification"]["reason"], "REPLAY_UNVERIFIED_CLAIM")

    def test_verify_bundle_file_security_gates_nofollow_size_strict_json(self) -> None:
        valid_target = self.work / "valid_bundle.json"
        valid_target.write_text(
            json.dumps({"receipts": [v2.run_erdos11_small_odd_check(n_max=501).to_dict()]}),
            encoding="utf-8",
        )

        sym = self.work / "symlink_bundle.json"
        if sym.exists() or sym.is_symlink():
            sym.unlink()
        os.symlink(str(valid_target), str(sym))
        res_sym = self._run_cli(["check-preproof", "--verify-bundle", str(sym)])
        self.assertEqual(res_sym.returncode, 2)

        res_dir = self._run_cli(["check-preproof", "--verify-bundle", str(self.work)])
        self.assertEqual(res_dir.returncode, 2)

        self.assertEqual(v2.MAX_RECEIPT_BUNDLE_BYTES, 10 * 1024 * 1024)
        big_bundle = self.work / "big_bundle.json"
        big_bundle.write_bytes(b"{" + b" " * 2048 + b"}")
        with self.assertRaises(ValueError):
            v2.load_receipt_bundle_json(big_bundle, max_bytes=1024)

        bad_files = {
            "bom_bundle.json": bytes([0xEF, 0xBB, 0xBF]) + b'{"receipts": []}',
            "dup_bundle.json": b'{"receipts": [], "receipts": []}',
            "nan_bundle.json": b'{"receipts": [{"x": NaN}]}',
            "malformed_bundle.json": b"{not json",
        }
        for fname, raw in bad_files.items():
            p = self.work / fname
            p.write_bytes(raw)
            res_bad = self._run_cli(["check-preproof", "--verify-bundle", str(p)])
            self.assertEqual(res_bad.returncode, 2, msg=f"Expected rc=2 for {fname}")

        res_mutex = self._run_cli(["check-preproof", "--demo", "--verify-bundle", str(valid_target)])
        self.assertEqual(res_mutex.returncode, 2)


    def test_u201_revise_findings_oeis_fail_closed_claim_binding_summary_and_dos(self) -> None:
        # ATK-21 (Bulgu #1 / P0): Forged OEIS COUNTEREXAMPLE_FOUND without --oeis-snapshot
        forged_oeis_ce = _forge_self_consistent_receipt(
            {
                "claim_id": "OEIS-REF-A000045",
                "runner": "oeis_prefix_check",
                "status": "COUNTEREXAMPLE_FOUND",
                "tested_domain": "OEIS A000045 prefix [0, 1, 1]",
                "domain_spec": {
                    "kind": "oeis_prefix_lookup",
                    "a_number": "A000045",
                    "expected_prefix": [0, 1, 1],
                    "checked_count": 3,
                    "full_conjecture_covered": False,
                },
                "witness": {
                    "a_number": "A000045",
                    "expected": [0, 1, 1],
                    "actual": [999, 1, 1],
                    "mismatch_index": 0,
                },
                "exit_code": 1,
                "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
                "summary": "Forged OEIS mismatch without snapshot",
            }
        )
        for strict_flag in (False, True):
            b_res = v2.verify_receipt_bundle(
                [forged_oeis_ce], local_index=None, strict_unverifiable=strict_flag
            )
            self.assertFalse(b_res["bundle_ok"])
            self.assertEqual(b_res["exit_code"], 2)
            self.assertEqual(b_res["reason"], "REPLAY_UNVERIFIED_CLAIM")
            self.assertEqual(
                b_res["per_receipt"][0]["reasons"],
                ["OEIS_REPLAY_LOCAL_INDEX_NOT_PROVIDED"],
            )

        atk21_path = self.work / "atk21_forged_oeis_ce.json"
        atk21_path.write_text(json.dumps({"receipts": [forged_oeis_ce]}), encoding="utf-8")
        for extra in ([], ["--strict-unverifiable"]):
            sarif_p = self.work / f"atk21_{len(extra)}.sarif"
            res21 = self._run_cli(
                [
                    "check-preproof",
                    "--verify-bundle",
                    str(atk21_path),
                    *extra,
                    "--kural3-zero-chr36",
                    "--sarif-out",
                    str(sarif_p),
                ]
            )
            self.assertEqual(res21.returncode, 2, msg=res21.stderr + res21.stdout)
            out21 = json.loads(res21.stdout)
            self.assertFalse(out21["bundle_verification"]["bundle_ok"])
            self.assertEqual(out21["bundle_verification"]["reason"], "REPLAY_UNVERIFIED_CLAIM")

        # ATK-22 (Bulgu #2 / P1): Claim-ID impersonation, bogus domain_spec kind, and OEIS claim/a_number mismatch
        probe_2a = _forge_self_consistent_receipt(
            {
                "claim_id": "ARBITRARY-UNKNOWN-CLAIM-XYZ",
                "status": "COUNTEREXAMPLE_FOUND",
                "tested_domain": "impersonated finite subset",
                "domain_spec": {
                    "kind": "finite_subset_exhaustive",
                    "elements": [1, 3, 5, 7],
                    "claimed_max_f": 1,
                    "checked_count": 1,
                    "full_conjecture_covered": False,
                },
                "witness": {"A": [1, 3, 5, 7], "B": [1, 3], "size": 2, "claimed_max_f": 1},
                "exit_code": 1,
                "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
                "summary": "Probe 2A",
            }
        )
        probe_2b = _forge_self_consistent_receipt(
            {
                "claim_id": "OM86-ERDOS-787-A13-SYM-F-LE-3",
                "status": "COUNTEREXAMPLE_FOUND",
                "tested_domain": "bogus domain kind",
                "domain_spec": {
                    "kind": "bogus_kind_bypass",
                    "checked_count": 1,
                    "full_conjecture_covered": False,
                },
                "witness": {"A": [1, 3, 5, 7], "B": [1, 3], "size": 2, "claimed_max_f": 1},
                "exit_code": 1,
                "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
                "summary": "Probe 2B",
            }
        )
        probe_2c_ce = _forge_self_consistent_receipt(
            {
                "claim_id": "OEIS-REF-A000001",
                "status": "COUNTEREXAMPLE_FOUND",
                "tested_domain": "mismatched OEIS claim_id",
                "domain_spec": {
                    "kind": "oeis_prefix_lookup",
                    "a_number": "A000045",
                    "expected_prefix": [0, 1, 9],
                    "checked_count": 3,
                    "full_conjecture_covered": False,
                },
                "witness": {
                    "a_number": "A000045",
                    "expected": [0, 1, 9],
                    "actual": [0, 1, 1],
                    "mismatch_index": 2,
                },
                "exit_code": 1,
                "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
                "summary": "Probe 2C CE",
            }
        )
        probe_2c_nce = _forge_self_consistent_receipt(
            {
                "claim_id": "OEIS-REF-A000001",
                "status": "NO_COUNTEREXAMPLE",
                "tested_domain": "mismatched OEIS claim_id NCE",
                "domain_spec": {
                    "kind": "oeis_prefix_lookup",
                    "a_number": "A000045",
                    "expected_prefix": [0, 1, 1],
                    "checked_count": 3,
                    "full_conjecture_covered": False,
                },
                "exit_code": 0,
                "evidence_level": "PRECHECK_BOUNDED_NO_COUNTEREXAMPLE",
                "summary": "Probe 2C NCE",
            }
        )
        snap_idx = {"A000045": [0, 1, 1, 2, 3, 5]}
        for label, rec in (
            ("2a", probe_2a),
            ("2b", probe_2b),
            ("2c_ce", probe_2c_ce),
            ("2c_nce", probe_2c_nce),
        ):
            b_res = v2.verify_receipt_bundle([rec], local_index=snap_idx, strict_unverifiable=False)
            self.assertFalse(b_res["bundle_ok"], msg=label)
            self.assertEqual(b_res["exit_code"], 2, msg=label)
            self.assertEqual(b_res["reason"], "REPLAY_UNVERIFIED_CLAIM", msg=label)

        # ATK-23 (Bulgu #3 / P1): Missing or non-str summary must fail-closed cleanly with rc=2 (no KeyError)
        base_rec = v2.run_erdos11_small_odd_check(n_max=51).to_dict()
        no_summary = dict(base_rec)
        del no_summary["summary"]
        no_summary["receipt_sha256"] = v2.compute_receipt_sha256(no_summary)
        ok_s, errs_s = v2.verify_receipt_structure_and_hash(no_summary)
        self.assertFalse(ok_s)
        self.assertIn("INVALID_OR_MISSING_SUMMARY", errs_s)

        non_str_summary = dict(base_rec)
        non_str_summary["summary"] = 12345
        non_str_summary["receipt_sha256"] = v2.compute_receipt_sha256(non_str_summary)
        ok_ns, errs_ns = v2.verify_receipt_structure_and_hash(non_str_summary)
        self.assertFalse(ok_ns)
        self.assertIn("INVALID_OR_MISSING_SUMMARY", errs_ns)

        p23 = self.work / "atk23_no_summary.json"
        p23.write_text(json.dumps({"receipts": [no_summary]}), encoding="utf-8")
        sarif23 = self.work / "atk23.sarif"
        res23 = self._run_cli(
            ["check-preproof", "--verify-bundle", str(p23), "--sarif-out", str(sarif23)]
        )
        self.assertEqual(res23.returncode, 2, msg=res23.stderr + res23.stdout)
        out23 = json.loads(res23.stdout)
        self.assertFalse(out23["bundle_verification"]["bundle_ok"])
        self.assertEqual(out23["bundle_verification"]["reason"], "RECEIPT_VERIFICATION_REJECTED")

        # ATK-24 (Bulgu #4 / P2): verify_witness CPU DoS budget bounds
        huge_odd = (10 ** 40) + 1
        dos_e11 = _forge_self_consistent_receipt(
            {
                "claim_id": "ERDOS-11-SQUAREFREE-PLUS-POW2",
                "status": "COUNTEREXAMPLE_FOUND",
                "tested_domain": "huge odd witness",
                "domain_spec": {
                    "kind": "odd_integer_range",
                    "n_min": 3,
                    "n_max": huge_odd,
                    "step": 2,
                    "checked_count": ((huge_odd - 3) // 2) + 1,
                    "full_conjecture_covered": False,
                },
                "witness": {"odd_n": huge_odd},
                "exit_code": 1,
                "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
                "summary": "Huge odd_n DoS witness",
            }
        )
        res_dos11 = v2.verify_receipt_bundle([dos_e11], strict_unverifiable=False)
        self.assertFalse(res_dos11["bundle_ok"])
        self.assertEqual(res_dos11["exit_code"], 2)
        self.assertEqual(res_dos11["reason"], "REPLAY_UNVERIFIED_CLAIM")
        self.assertTrue(
            res_dos11["per_receipt"][0]["reasons"][0].startswith("WITNESS_BUDGET_EXCEEDED:")
        )

        big_a = list(range(1, 200))
        dos_e787 = _forge_self_consistent_receipt(
            {
                "claim_id": "OM86-ERDOS-787-A13-SYM-F-LE-3",
                "status": "COUNTEREXAMPLE_FOUND",
                "tested_domain": "huge finite subset witness",
                "domain_spec": {
                    "kind": "finite_subset_exhaustive",
                    "elements": big_a,
                    "claimed_max_f": 1,
                    "checked_count": 1,
                    "full_conjecture_covered": False,
                },
                "witness": {"A": big_a, "B": big_a, "size": len(big_a), "claimed_max_f": 1},
                "exit_code": 1,
                "evidence_level": "PRECHECK_REFUTED_COUNTEREXAMPLE",
                "summary": "Huge Erdős-787 DoS witness",
            }
        )
        res_dos787 = v2.verify_receipt_bundle([dos_e787], strict_unverifiable=False)
        self.assertFalse(res_dos787["bundle_ok"])
        self.assertEqual(res_dos787["exit_code"], 2)
        self.assertEqual(res_dos787["reason"], "REPLAY_UNVERIFIED_CLAIM")
        self.assertTrue(
            res_dos787["per_receipt"][0]["reasons"][0].startswith("WITNESS_BUDGET_EXCEEDED:")
        )

if __name__ == "__main__":
    unittest.main(verbosity=2)
