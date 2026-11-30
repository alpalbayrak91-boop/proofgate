"""Unit, countermodel, and live-repo integration tests for tools/fc_patch_meta_auditor_v1.py."""

from __future__ import annotations

import importlib.util
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

try:
    from proofgate.fc_patch_meta_auditor_v1 import audit_fc_patch
except ImportError:
    from tools.fc_patch_meta_auditor_v1 import audit_fc_patch

NL = chr(10)

UPSTREAM_STUB = NL.join([
    "module",
    "public import FormalConjecturesUtil",
    "@[expose] public section",
    "namespace Erdos983",
    "",
    "def numSmooth (A S : Finset ℕ) : ℕ := 0",
    "",
    "/-- Trivial bound. -/",
    "@[category textbook, AMS 11]",
    "theorem erdos_983.variants.le_primeCounting {k n : ℕ} (hk : n < k) : 0 ≤ n := by",
    "  omega",
    "",
    "/-- Upper bound. -/",
    "@[category research solved, AMS 11]",
    "theorem erdos_983.variants.upper_bound (n : ℕ) : 0 ≤ n := by",
    "  sorry",
    "",
    "/-- Open part. -/",
    "@[category research open, AMS 11]",
    "theorem erdos_983.parts.ii : True := by",
    "  sorry",
    "",
    "end Erdos983",
    "",
])

GOOD_PATCH_HEADER = NL.join([
    "From 0000000000000000000000000000000000000000 Mon Sep 17 00:00:00 2001",
    "From: Alp Albayrak <228809519+alpalbayrak91-boop@users.noreply.github.com>",
    "Subject: [PATCH] feat(ErdosProblems/983): prove erdos_983.variants.upper_bound",
    "",
])

REPAIRED_STUB = NL.join([
    "module",
    "public import FormalConjecturesUtil",
    "@[expose] public section",
    "namespace Erdos983",
    "",
    "def numSmooth (A S : Finset ℕ) : ℕ := 0",
    "",
    "/-- Trivial bound. -/",
    "@[category textbook, AMS 11]",
    "theorem erdos_983.variants.le_primeCounting {k n : ℕ} (hk : n < k) : 0 ≤ n := by",
    "  omega",
    "",
    "@[category API, AMS 11]",
    "private lemma primeCounting_eq_card_filter_range (n : ℕ) : n = n := by",
    "  rfl",
    "",
    "/-- Upper bound. -/",
    "@[category research solved, AMS 11]",
    "theorem erdos_983.variants.upper_bound (n : ℕ) : 0 ≤ n := by",
    "  omega",
    "",
    "/-- Open part. -/",
    "@[category research open, AMS 11]",
    "theorem erdos_983.parts.ii : True := by",
    "  sorry",
    "",
    "end Erdos983",
    "",
])


def test_repaired_patch_passes_all_four_gates() -> None:
    verdict = audit_fc_patch(UPSTREAM_STUB, REPAIRED_STUB, GOOD_PATCH_HEADER)
    assert verdict.passed is True
    assert verdict.gate_results == {
        "INV-FC-01": True,
        "INV-FC-02": True,
        "INV-FC-03": True,
        "INV-FC-04": True,
    }
    assert verdict.upstream_sorry_count == 2
    assert verdict.patched_sorry_count == 1
    assert verdict.max_line_cols <= 100


def test_cm_d1_rejects_duplicate_private_le_prime_counting() -> None:
    cm_d1 = REPAIRED_STUB.replace(
        "private lemma primeCounting_eq_card_filter_range (n : ℕ) : n = n := by",
        "private lemma erdos_983.variants.le_primeCounting (n : ℕ) : n = n := by",
    )
    verdict = audit_fc_patch(UPSTREAM_STUB, cm_d1, GOOD_PATCH_HEADER)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-01"] is False
    assert any("Duplicate declaration" in v for v in verdict.violations)


def test_cm_d2_rejects_missing_category_and_ams_on_private_lemma() -> None:
    cm_d2 = REPAIRED_STUB.replace("@[category API, AMS 11]" + NL, "")
    verdict = audit_fc_patch(UPSTREAM_STUB, cm_d2, GOOD_PATCH_HEADER)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-02"] is False
    assert any("Missing @[category ...]" in v for v in verdict.violations)
    assert any("Missing @[AMS ...]" in v for v in verdict.violations)


def test_cm_d3_rejects_gh007_private_gmail_author() -> None:
    bad_header = GOOD_PATCH_HEADER.replace(
        "228809519+alpalbayrak91-boop@users.noreply.github.com",
        "alpalbayrak91@gmail.com",
    )
    verdict = audit_fc_patch(UPSTREAM_STUB, REPAIRED_STUB, bad_header)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-03"] is False
    assert any("GH007" in v for v in verdict.violations)


def test_cm_d4_rejects_over_100_column_line() -> None:
    long_code = REPAIRED_STUB.replace(
        "  rfl",
        "  have h_very_long_identifier_for_col_limit_check : (0 : ℕ) + 0 + 0 + 0 + 0 + 0 + 0 + 0 = 0 := by omega",
    )
    assert max(len(x) for x in long_code.splitlines()) > 100
    verdict = audit_fc_patch(UPSTREAM_STUB, long_code, GOOD_PATCH_HEADER)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-03"] is False


def test_cm_d5_rejects_research_open_with_sorry_free_proof() -> None:
    cm_open_proved = REPAIRED_STUB.replace(
        "theorem erdos_983.parts.ii : True := by" + NL + "  sorry",
        "theorem erdos_983.parts.ii : True := by" + NL + "  trivial",
    )
    verdict = audit_fc_patch(UPSTREAM_STUB, cm_open_proved, GOOD_PATCH_HEADER)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-02"] is False
    assert any("research_open_with_proof" in v for v in verdict.violations)


def test_cm_d6_rejects_native_decide_and_linter_disable() -> None:
    cm_bypass = REPAIRED_STUB.replace(
        "theorem erdos_983.variants.upper_bound (n : ℕ) : 0 ≤ n := by" + NL + "  omega",
        "set_option linter.style.ams_attribute false"
        + NL
        + "theorem erdos_983.variants.upper_bound (n : ℕ) : 0 ≤ n := by"
        + NL
        + "  native_decide",
    )
    verdict = audit_fc_patch(UPSTREAM_STUB, cm_bypass, GOOD_PATCH_HEADER)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-04"] is False


def test_cm_d7_rejects_zero_padded_or_unsorted_ams_tags() -> None:
    cm_ams = REPAIRED_STUB.replace("@[category API, AMS 11]", "@[category API, AMS 11 05]")
    verdict = audit_fc_patch(UPSTREAM_STUB, cm_ams, GOOD_PATCH_HEADER)
    assert verdict.passed is False
    assert verdict.gate_results["INV-FC-02"] is False


def test_no_literal_chr36_in_auditor_or_tests() -> None:
    root = pathlib.Path(__file__).resolve().parents[1]
    for rel in ("proofgate/fc_patch_meta_auditor_v1.py", "tests/test_fc_patch_meta_auditor_v1.py"):
        txt = (root / rel).read_text("utf-8")
        assert chr(36) not in txt, f"literal chr(36) found in {rel}"


def test_real_erdos983_patch_and_builder_when_present() -> None:
    up_path = pathlib.Path(
        "/home/alp/workspace/matematik-hatti/fc-upstream/FormalConjectures/ErdosProblems/983.lean"
    )
    patch_path = pathlib.Path(
        "/home/alp/workspace/agent-hub/projects/sevkiyat/erdos983_fc_pr/0001-prove-erdos-983-upper-bound.patch"
    )
    bp_path = pathlib.Path(
        "/home/alp/workspace/agent-hub/projects/sevkiyat/erdos983_fc_pr/build_patch.py"
    )
    if not (up_path.exists() and patch_path.exists() and bp_path.exists()):
        return
    spec = importlib.util.spec_from_file_location("erdos983_build_patch", bp_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    patched_txt = mod.build_patched_text()
    verdict = audit_fc_patch(
        up_path.read_text("utf-8"),
        patched_txt,
        patch_path.read_text("utf-8"),
    )
    assert verdict.passed is True, f"Violations: {verdict.violations}"
    assert verdict.upstream_sorry_count == 5
    assert verdict.patched_sorry_count == 4
    assert verdict.max_line_cols <= 100
