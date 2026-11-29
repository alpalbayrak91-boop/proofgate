"""Pytest suite for ProofGate G77 v2.0.0 Hardened Gate (`PG-G77-V2-D1..D6`)."""
from __future__ import annotations

import json
import pytest

from proofgate.g77_semanteq_auxspec_eg_vendi_gate import (
    audit_g77_bundle as legacy_v077_audit_g77_bundle,
    audit_pool_vendi_and_dyadic_clones as legacy_v077_audit_vendi,
    audit_semanteq_proof_term as legacy_v077_audit_semanteq,
    build_g77_selftest_bundle,
    compute_entailment_frontiers_and_residue as legacy_v077_compute_eg,
    normalize_g77_sarif_uri as legacy_v077_normalize_uri,
)
from proofgate.g77_v20_hardened_semanteq_auxspec_eg_vendi_gate import (
    audit_g77_v2_bundle,
    audit_pool_vendi_and_dyadic_clones_v2,
    audit_semanteq_proof_term_v2,
    compute_entailment_frontiers_and_residue_v2,
    evaluate_auxspec_truth_table_v2,
    export_g77_v2_sarif_v210,
    handle_g77_v2_http,
    normalize_g77_v2_sarif_uri,
    proofgate_g77_v2_hardened_gate_bps,
    run_g77_v077_vs_v200_comparative_audit,
)


def test_g77_v2_clean_selftest_bundle_passes_with_65400_bps():
    bundle = build_g77_selftest_bundle()
    res = audit_g77_v2_bundle(bundle)
    assert res["verdict"] == "ACCEPT"
    assert res["primary_code"] == "PG77_V2_HARDENED_PASS"
    assert res["gate_bps"] == 65_400
    assert res["ring_scores"] == [100, 100, 100, 100, 100, 100]
    assert res["violations"] == []
    assert chr(36) not in json.dumps(res, ensure_ascii=False)


@pytest.mark.parametrize(
    "name,exploit_src,expected_v2_verdict,expected_v2_code",
    [
        (
            "d1a_prime_char_desync_swallows_sorry",
            'def _msg := id x\'"\'/- "\ntheorem t : P <-> Q := by sorry\ndef _end := " -/ ⟨fun h => f h, fun h => g h⟩"',
            "REJECTED_UNSOUND",
            "PG77-UNSOUND-SORRY",
        ),
        (
            "d1b_shadowed_inner_lambda_binder",
            "theorem t : P <-> Q := ⟨fun h => (fun h => thmQ) witnessQ, fun h => (fun h => thmP) witnessP⟩",
            "REJECTED_TRUE_DETOUR",
            "PG77-SEMANTEQ-MP-IGNORES-HYP",
        ),
        (
            "d1c_tactic_rfl_without_intro_consumption",
            "theorem t : P <-> Q := ⟨by apply thmQ; rfl, by apply thmP; rfl⟩",
            "REJECTED_TRUE_DETOUR",
            "PG77-SEMANTEQ-MP-IGNORES-HYP",
        ),
        (
            "d1d_iff_trans_true_detour_combinator",
            "theorem t : P <-> Q := Iff.trans (iff_true_intro hP) (iff_true_intro hQ).symm",
            "REJECTED_TRUE_DETOUR",
            "PG77-SEMANTEQ-PROPEXT-DETOUR",
        ),
        (
            "d1f_rsplit_inner_have_hides_propext",
            "theorem t : P <-> Q := Iff.of_eq (propext (by have _spoof := ⟨fun h => f h, fun h => g h⟩; exact h_equiv))",
            "REJECTED_TRUE_DETOUR",
            "PG77-SEMANTEQ-PROPEXT-DETOUR",
        ),
    ],
)
def test_d1_semanteq_bypasses_reproduced_on_v077_and_closed_on_v200(
    name: str, exploit_src: str, expected_v2_verdict: str, expected_v2_code: str
):
    legacy = legacy_v077_audit_semanteq(exploit_src)
    assert legacy.verdict == "ACCEPTED", f"{name} should bypass legacy v0.77.0"
    hardened = audit_semanteq_proof_term_v2(exploit_src)
    assert hardened.verdict == expected_v2_verdict
    assert expected_v2_code in hardened.findings


def test_d2_entailment_empty_frontiers_bool_masks_and_downgrade_closed():
    assert legacy_v077_compute_eg(target_mask=15, candidates={}, universe_mask=15).is_bracketed is True
    with pytest.raises(ValueError):
        compute_entailment_frontiers_and_residue_v2(target_mask=15, candidates={}, universe_mask=15)

    down_payload = {
        "entailment": {
            "target_mask": 0b0011,
            "universe_mask": 0b1111,
            "candidates": {"c1": 0b0001, "c2": 0b0111},
            "require_unambiguous": False,
        }
    }
    assert legacy_v077_audit_g77_bundle(down_payload)["verdict"] == "ACCEPT"
    res_v2 = audit_g77_v2_bundle(down_payload)
    assert res_v2["verdict"] == "REJECT"
    assert "PG77-EG-POLICY-DOWNGRADE" in res_v2["violations"]
    assert "PG77-EG-AMBIGUITY-RESIDUE" in res_v2["violations"]
    assert res_v2["gate_bps"] == -27_200

    bool_payload = {
        "entailment": {"target_mask": True, "universe_mask": True, "candidates": {"c1": True}}
    }
    assert legacy_v077_audit_g77_bundle(bool_payload)["verdict"] == "ACCEPT"
    res_bool_v2 = audit_g77_v2_bundle(bool_payload)
    assert res_bool_v2["verdict"] == "REJECT"
    assert "PG77-EG-INVALID-BITMASK" in res_bool_v2["violations"]


def test_d3_auxspec_truthy_string_coercion_and_downgrade_closed():
    spoof_payload = {
        "auxspec": {
            "spec_id": "string_bool_spoof",
            "candidate_outputs": ["false", "false"],
            "oracle_outputs": [True, True],
            "require_exact_match": True,
        }
    }
    assert legacy_v077_audit_g77_bundle(spoof_payload)["verdict"] == "ACCEPT"
    res_v2 = audit_g77_v2_bundle(spoof_payload)
    assert res_v2["verdict"] == "REJECT"
    assert "PG77-AUXSPEC-EMPTY-OR-MISMATCH" in res_v2["violations"]

    down_payload = {
        "auxspec": {
            "spec_id": "downgrade_spoof",
            "candidate_outputs": [False, False],
            "oracle_outputs": [True, True],
            "require_exact_match": False,
        }
    }
    assert legacy_v077_audit_g77_bundle(down_payload)["verdict"] == "ACCEPT"
    res_down_v2 = audit_g77_v2_bundle(down_payload)
    assert res_down_v2["verdict"] == "REJECT"
    assert "PG77-AUXSPEC-POLICY-DOWNGRADE" in res_down_v2["violations"]
    assert "PG77-AUXSPEC-DISAGREEMENT" in res_down_v2["violations"]


def test_d4_vendi_zero_vectors_antipodal_clones_and_threshold_downgrade_closed():
    zero_5 = [[0.0, 0.0, 0.0] for _ in range(5)]
    assert legacy_v077_audit_vendi(zero_5).vs2 == pytest.approx(5.0)
    assert legacy_v077_audit_vendi(zero_5).passes_vs2_threshold is True

    rep_v2 = audit_pool_vendi_and_dyadic_clones_v2(zero_5)
    assert rep_v2.vs2 == 0.0
    assert rep_v2.passes_vs2_threshold is False
    assert rep_v2.zero_norm_indices == (0, 1, 2, 3, 4)

    dyadic_antipodal_6 = [
        [1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [-0.95, 0.3122498999199199, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -0.95, 0.3122498999199199, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, -0.95, 0.3122498999199199],
    ]
    assert legacy_v077_audit_vendi(dyadic_antipodal_6).passes_vs2_threshold is True
    assert legacy_v077_audit_vendi(dyadic_antipodal_6).flagged_clones == ()
    rep_anti_v2 = audit_pool_vendi_and_dyadic_clones_v2(dyadic_antipodal_6)
    assert set(rep_anti_v2.flagged_clones) == {0, 1, 2, 3, 4, 5}
    assert rep_anti_v2.max_other_abs_sim[0] == pytest.approx(0.95)

    down_vendi = {"vectors": [[1.0, 0.0], [1.0, 0.0]], "vs2_threshold": 0.5, "dyadic_threshold": 2.0}
    assert legacy_v077_audit_g77_bundle(down_vendi)["verdict"] == "ACCEPT"
    res_down_v2 = audit_g77_v2_bundle(down_vendi)
    assert res_down_v2["verdict"] == "REJECT"
    assert "PG77-VENDI-POLICY-DOWNGRADE" in res_down_v2["violations"]


def test_d5_sarif_uri_custom_scheme_and_cli_flag_closed():
    assert legacy_v077_normalize_uri("ftp://evil.com/x.lean")[1] is None
    assert legacy_v077_normalize_uri("--trust=1024.lean")[1] is None

    assert normalize_g77_v2_sarif_uri("ftp://evil.com/x.lean")[1] == "REJECT_SARIF_SCHEME_OR_COLON"
    assert normalize_g77_v2_sarif_uri("--trust=1024.lean")[1] == "REJECT_SARIF_CLI_FLAG_SEGMENT"
    assert normalize_g77_v2_sarif_uri("%252e%252e/etc/passwd")[1] == "REJECT_SARIF_PERCENT_ENCODING"


def test_d6_malformed_entry_rejection_http_and_10k_pbt():
    mal_payload = {"lean_sources": [12345, {"uri": "x.lean", "source": "theorem t : P <-> P := Iff.rfl"}]}
    assert legacy_v077_audit_g77_bundle(mal_payload)["verdict"] == "ACCEPT"
    res_v2 = audit_g77_v2_bundle(mal_payload)
    assert res_v2["verdict"] == "REJECT"
    assert "PG77-SEMANTEQ-MALFORMED-ENTRY" in res_v2["violations"]

    st_health, _, b_health = handle_g77_v2_http("GET", "/v1/audit/g77/health", {}, b"")
    assert st_health == 200
    assert json.loads(b_health.decode("utf-8"))["version"] == "2.0.0"

    st_bad_fmt, _, _ = handle_g77_v2_http(
        "POST",
        "/v1/audit/g77",
        {"Content-Type": "application/json"},
        json.dumps({"format": 123, "lean_source": "theorem t : P <-> P := Iff.rfl"}).encode("utf-8"),
    )
    assert st_bad_fmt == 400

    sarif_doc = export_g77_v2_sarif_v210(res_v2)
    assert sarif_doc["version"] == "2.1.0"
    assert chr(36) not in json.dumps(sarif_doc, ensure_ascii=False)

    comp = run_g77_v077_vs_v200_comparative_audit(pbt_trials=10000)
    assert comp["verdict"] == "ACCEPT"
    assert comp["legacy_v077_bypasses_reproduced"] == 12
    assert comp["v200_bypasses_closed"] == 12
    assert comp["pbt_failures"] == 0
    assert comp["exact_mixed_hessians"] == [2]
