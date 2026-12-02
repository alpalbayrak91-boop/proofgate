# SPDX-License-Identifier: MIT
"""Live reproduction (PG-EVAL-V3-D1..D6) on legacy agent_eval.py + v3.0.0 closure & 10k PBT."""
from __future__ import annotations

import ast
import contextlib
import inspect
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main

from proofgate import agent_eval as legacy
from proofgate import agent_eval_v3_hardened_gate as v3


def _case_d1_junit_and_promptfoo_false_green_repro_and_v3_closure() -> None:
    # 3/3 passing runs -> Wilson LCB = 4385 < 7000 -> REJECT_EVAL_WILSON_LCB
    runs_small = [{"run_id": f"r-{i}", "agent": "argon"} for i in range(3)]
    leg_rep = legacy.evaluate_fleet_runs(runs_small)
    assert leg_rep["verdict"] == "REJECT"
    leg_ts = ET.fromstring(legacy.export_junit_xml(leg_rep)).find("testsuite")
    assert leg_ts is not None and leg_ts.attrib["failures"] == "0"  # legacy false-green bug
    assert legacy.export_promptfoo_json(leg_rep)["results"]["stats"]["failures"] == 0

    v3_rep = v3.evaluate_fleet_runs_v3(runs_small)
    assert v3_rep["verdict"] == "REJECT"
    v3_ts = ET.fromstring(v3.export_junit_xml_v3(v3_rep)).find("testsuite")
    assert v3_ts is not None
    assert int(v3_ts.attrib["failures"]) >= 1
    assert int(v3_ts.attrib["tests"]) == 4
    v3_pf = v3.export_promptfoo_json_v3(v3_rep)
    assert v3_pf["results"]["stats"]["failures"] >= 1
    assert v3_pf["proofgateSummary"]["fleet_gate_failed"] is True

    # Empty fleet
    v3_empty = v3.evaluate_fleet_runs_v3([])
    v3_empty_ts = ET.fromstring(v3.export_junit_xml_v3(v3_empty)).find("testsuite")
    assert v3_empty_ts is not None and int(v3_empty_ts.attrib["failures"]) == 1

    # Non-bool passed="false" string coercion closed
    spoof = {"verdict": "ACCEPT", "runs": [{"run_id": "x1", "agent": "a", "passed": "false", "score_4gate_bps": 10000}]}
    spoof_ts = ET.fromstring(v3.export_junit_xml_v3(spoof)).find("testsuite")
    assert spoof_ts is not None and int(spoof_ts.attrib["failures"]) >= 1
    spoof_pf = v3.export_promptfoo_json_v3(spoof)
    assert spoof_pf["results"]["stats"]["successes"] == 0
    assert spoof_pf["results"]["stats"]["failures"] >= 1
    assert spoof_pf["results"]["results"][0]["score"] == 0.0


def _case_d2_unified_4gate_6tier_coherence_and_no_promptfoo_inflation() -> None:
    # Legacy gave score_4gate_bps=10000 and promptfoo score=1.0 on workspace_ok=False
    leg_ws = legacy.evaluate_agent_run({"run_id": "ws-fail", "workspace_ok": False, "quality_bps": 10_000})
    assert leg_ws["score_4gate_bps"] == 10_000
    assert leg_ws["passed"] is False

    v3_ws = v3.evaluate_agent_run_v3({"run_id": "ws-fail", "workspace_ok": False, "quality_bps": 10_000})
    assert v3_ws["passed"] is False
    assert v3_ws["score_4gate_bps"] == -25_000
    assert v3_ws["verdict"] == "FAIL"
    pf_ws = v3.export_promptfoo_json_v3({"verdict": "REJECT", "runs": [v3_ws]})
    assert pf_ws["results"]["results"][0]["score"] == 0.0

    # workspace_ok=False + referee_reachable=False -> FAIL (-25000), never QUARANTINE (-23000)
    v3_both = v3.evaluate_agent_run_v3({"run_id": "ws-ref", "workspace_ok": False, "referee_reachable": False})
    assert v3_both["score_4gate_bps"] == -25_000
    assert v3_both["verdict"] == "FAIL"

    # budget_ok=False -> -21000, REJECT_EVAL_BUDGET
    v3_bud = v3.evaluate_agent_run_v3({"run_id": "bud-fail", "budget_ok": False})
    assert v3_bud["score_4gate_bps"] == -21_000
    assert "REJECT_EVAL_BUDGET" in v3_bud["violations"]

    # p1_defects reflected in linear_baseline_score
    v3_p1 = v3.evaluate_agent_run_v3({"run_id": "p1-extra", "p1_defects": 5, "quality_bps": 10_000})
    assert v3_p1["linear_baseline_score"] == 90


def _case_d3_exact_wilson_no_overflow_and_strict_sub_10000() -> None:
    # Legacy OverflowError on 10**310
    with unittest.TestCase().assertRaises(OverflowError):
        legacy.wilson_ci_bps(1, 10**310)

    # v3 handles 10**500 cleanly without overflow
    lcb_huge, ucb_huge = v3.wilson_ci_bps_exact(1, 10**500)
    assert lcb_huge == 0 and ucb_huge == 1

    # Legacy returned (10000, 10000) for 10**18-1 / 10**18; v3 enforces strict LCB <= 9999
    lcb_18, ucb_18 = v3.wilson_ci_bps_exact(10**18 - 1, 10**18)
    assert lcb_18 == 9999 and ucb_18 == 10_000

    lcb_full, ucb_full = v3.wilson_ci_bps_exact(10**18, 10**18)
    assert lcb_full == 9999 and ucb_full == 10_000

    # Edge cases
    assert v3.wilson_ci_bps_exact(0, 0) == (0, 0)
    assert v3.wilson_ci_bps_exact(0, 100) == (0, 370)
    assert v3.wilson_ci_bps_exact(15, 15)[0] == 7961


def _case_d4_exact_page_cusum_zero_ieee754_drift_and_nonneg_guard() -> None:
    # Legacy misses exact threshold=2.1 on 3x1.0 with target=0.1, slack=0.2
    leg_c = legacy.PageCusumDetector(target=0.1, slack=0.2, threshold=2.1)
    assert leg_c.evaluate_series([1.0, 1.0, 1.0])["quarantined"] is False

    # v3 exact Fraction hits 21/10 == 21/10 and quarantines at step 3
    v3_c = v3.ExactPageCusumDetector(target=0.1, slack=0.2, threshold=2.1)
    rep = v3_c.evaluate_series([1.0, 1.0, 1.0])
    assert rep["quarantined"] is True
    assert rep["first_alarm_step"] == 3
    assert rep["final_cusum_exact"] == "21/10"

    # Legacy misses exact threshold=9.9 on 11x1.0 with target=0.05, slack=0.05
    v3_c2 = v3.ExactPageCusumDetector(target=0.05, slack=0.05, threshold=9.9)
    rep2 = v3_c2.evaluate_series([1.0] * 11)
    assert rep2["quarantined"] is True
    assert rep2["first_alarm_step"] == 11
    assert rep2["final_cusum_exact"] == "99/10"

    # Negative observation rejected
    with unittest.TestCase().assertRaises(ValueError):
        v3_c.update(-1.0)


def _case_d5_strict_duration_and_metadata_validation() -> None:
    for bad_dur in (float("nan"), float("inf"), -0.01, True, "1.0"):
        res = v3.evaluate_agent_run_v3({"run_id": "dur-test", "duration_sec": bad_dur})
        assert res["passed"] is False
        assert "REJECT_EVAL_INVALID_DURATION" in res["violations"]
        assert res["score_4gate_bps"] == -26_000

    for bad_id in ("", "   ", "bad\x00id", 123, None):
        res = v3.evaluate_agent_run_v3({"run_id": bad_id, "agent": "argon"})
        assert res["passed"] is False
        assert "REJECT_EVAL_INVALID_METADATA" in res["violations"]


def _case_d6_sybil_duplicate_run_id_veto() -> None:
    sybil_runs = [{"run_id": "sybil-1", "agent": "argon"}] * 15
    assert legacy.evaluate_fleet_runs(sybil_runs)["verdict"] == "ACCEPT"  # legacy bypass

    rep = v3.evaluate_fleet_runs_v3(sybil_runs)
    assert rep["verdict"] == "REJECT"
    assert "REJECT_EVAL_DUPLICATE_RUN_ID" in rep["violations"]
    assert rep["duplicate_run_ids"] == ["sybil-1"]

    # 15 distinct clean runs -> ACCEPT
    clean_runs = [{"run_id": f"clean-{i}", "agent": "argon"} for i in range(15)]
    rep_ok = v3.evaluate_fleet_runs_v3(clean_runs)
    assert rep_ok["verdict"] == "ACCEPT"
    assert rep_ok["primary_code"] == "FLEET_EVAL_ACCEPT"
    ts_ok = ET.fromstring(v3.export_junit_xml_v3(rep_ok)).find("testsuite")
    assert ts_ok is not None and ts_ok.attrib["failures"] == "0" and ts_ok.attrib["tests"] == "15"


def _case_pbt_10000_exact_wilson_conservatism_and_supermodular_gate() -> None:
    rng = random.Random(20261128)
    for _ in range(5000):
        n = rng.randint(1, 5000)
        s = rng.randint(0, n)
        lcb, ucb = v3.wilson_ci_bps_exact(s, n)
        assert 0 <= lcb <= ucb <= 10_000
        assert lcb <= 9999
        # Exact algebraic check: lcb / 10000 <= true LCB
        zn, zd = v3.WILSON_Z_95_NUM, v3.WILSON_Z_95_DEN
        D = 2 * n * (n * zd * zd + zn * zn)
        C = n * (2 * s * zd * zd + zn * zn)
        rad = (zn * zn) * n * (4 * s * (n - s) * zd * zd + n * zn * zn)
        lhs = 10_000 * C - lcb * D
        assert lhs >= 0
        assert lhs * lhs >= 100_000_000 * rad

    for _ in range(5000):
        rings = [rng.randint(60, 99) for _ in range(6)]
        val = v3.proofgate_agent_eval_v3_gate_bps(*rings)
        assert 5400 <= val <= 65400
        assert val - (-27000) >= 32400
        # Check cyclic mixed Hessian == +2 on random adjacent pair
        i = rng.randint(0, 5)
        j = (i + 1) % 6
        r11 = list(rings); r11[i] += 1; r11[j] += 1
        r10 = list(rings); r10[i] += 1
        r01 = list(rings); r01[j] += 1
        hess = (
            v3.proofgate_agent_eval_v3_gate_bps(*r11)
            - v3.proofgate_agent_eval_v3_gate_bps(*r10)
            - v3.proofgate_agent_eval_v3_gate_bps(*r01)
            + val
        )
        assert hess == 2
        assert v3.proofgate_agent_eval_v3_gate_bps(*r10) - val >= 170

    assert v3.proofgate_agent_eval_v3_gate_bps(60, 60, 60, 60, 60, 60) == 5400
    assert v3.proofgate_agent_eval_v3_gate_bps(80, 80, 80, 80, 80, 80) == 30600
    assert v3.proofgate_agent_eval_v3_gate_bps(100, 100, 100, 100, 100, 100) == 65400
    assert v3.proofgate_agent_eval_v3_gate_bps(True, 80, 80, 80, 80, 80) == -31000
    assert v3.proofgate_agent_eval_v3_gate_bps(59, 80, 80, 80, 80, 80) == -27000


def _case_pure_ast_gate_structural_hygiene_and_zero_chr36() -> None:
    src = inspect.getsource(v3.proofgate_agent_eval_v3_gate_bps)
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Call, ast.Attribute, ast.For, ast.While, ast.FloorDiv, ast.Subscript))
    assert v3.proofgate_agent_eval_v3_gate_bps.__code__.co_names == ()

    root = pathlib.Path(__file__).resolve().parents[1]
    for rel in (
        "proofgate/agent_eval_v3_hardened_gate.py",
        "formal/ProofGateAgentEvalV3HardenedSoundness.lean",
        "tests/test_agent_eval_v3_hardened_gate.py",
    ):
        txt = (root / rel).read_text(encoding="utf-8")
        assert chr(36) not in txt


class TestAgentEvalV3HardenedGateUnittest(unittest.TestCase):
    def test_01_d1_junit_and_promptfoo_false_green_repro_and_v3_closure(self) -> None:
        _case_d1_junit_and_promptfoo_false_green_repro_and_v3_closure()

    def test_02_d2_unified_4gate_6tier_coherence_and_no_promptfoo_inflation(self) -> None:
        _case_d2_unified_4gate_6tier_coherence_and_no_promptfoo_inflation()

    def test_03_d3_exact_wilson_no_overflow_and_strict_sub_10000(self) -> None:
        _case_d3_exact_wilson_no_overflow_and_strict_sub_10000()

    def test_04_d4_exact_page_cusum_zero_ieee754_drift_and_nonneg_guard(self) -> None:
        _case_d4_exact_page_cusum_zero_ieee754_drift_and_nonneg_guard()

    def test_05_d5_strict_duration_and_metadata_validation(self) -> None:
        _case_d5_strict_duration_and_metadata_validation()

    def test_06_d6_sybil_duplicate_run_id_veto(self) -> None:
        _case_d6_sybil_duplicate_run_id_veto()

    def test_07_pbt_10000_exact_wilson_conservatism_and_supermodular_gate(self) -> None:
        _case_pbt_10000_exact_wilson_conservatism_and_supermodular_gate()

    def test_08_pure_ast_gate_structural_hygiene_and_zero_chr36(self) -> None:
        _case_pure_ast_gate_structural_hygiene_and_zero_chr36()


    def test_09_d7_cli_and_action_runner_live_v31_closure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = pathlib.Path(tmp)
            sybil_json = tdir / "sybil.json"
            sybil_json.write_text(json.dumps([{"run_id": "dup-1", "agent": "argon"}] * 15), encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_syb = cli_main(["eval-agents", str(sybil_json), "--format", "json"])
            self.assertEqual(rc_syb, 1)
            rep_syb = json.loads(buf.getvalue())
            self.assertEqual(rep_syb["verdict"], "REJECT")
            self.assertIn("REJECT_EVAL_DUPLICATE_RUN_ID", rep_syb["violations"])

            empty_json = tdir / "empty.json"
            empty_json.write_text(json.dumps({"runs": []}), encoding="utf-8")
            buf_xml = io.StringIO()
            with contextlib.redirect_stdout(buf_xml):
                rc_emp = cli_main(["eval-agents", str(empty_json), "--format", "junit"])
            self.assertEqual(rc_emp, 1)
            ts = ET.fromstring(buf_xml.getvalue()).find("testsuite")
            self.assertIsNotNone(ts)
            assert ts is not None
            self.assertEqual(int(ts.attrib["failures"]), 1)

            dup_key_json = tdir / "dup_key.json"
            dup_key_json.write_text(
                '[{"run_id": "r0", "p0_axiom_bypass": 1, "p0_axiom_bypass": 0}]',
                encoding="utf-8",
            )
            buf_dk = io.StringIO()
            with contextlib.redirect_stdout(buf_dk):
                rc_dk = cli_main(["eval-agents", str(dup_key_json), "--format", "json"])
            self.assertEqual(rc_dk, 1)
            self.assertEqual(json.loads(buf_dk.getvalue())["primary_code"], "REJECT_EVAL_INVALID_JSON_INPUT")

            sarif_file = tdir / "eval_v3.sarif"
            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main(["check-agent-eval-v3", "--adversarial-demo", "--sarif-out", str(sarif_file), "--format", "json"])
            self.assertEqual(rc_adv, 1)
            self.assertTrue(sarif_file.is_file())
            self.assertEqual(sarif_file.read_bytes().count(36), 0)
            sarif_doc = json.loads(sarif_file.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertGreaterEqual(len(sarif_doc["runs"][0]["results"]), 4)

            sarif_act = tdir / "act_eval_v3.sarif"
            buf_act = io.StringIO()
            with mock.patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "eval-agents",
                    "INPUT_TARGET": "--self-test",
                    "INPUT_FORMAT": "json",
                    "INPUT_SARIF_OUT": str(sarif_act),
                },
                clear=False,
            ):
                with contextlib.redirect_stdout(buf_act):
                    rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertTrue(sarif_act.is_file())
            self.assertEqual(sarif_act.read_bytes().count(36), 0)

    def test_10_d8_unicode_zwsp_bidi_c1_chr36_and_nfkc_sybil_closure(self) -> None:
        zwsp = chr(0x200B)
        zwsp_runs = [{"run_id": "ok-1" + (zwsp * i), "agent": "argon"} for i in range(15)]
        rep_zw = v3.evaluate_fleet_runs_v3(zwsp_runs)
        self.assertEqual(rep_zw["verdict"], "REJECT")
        self.assertEqual(rep_zw["failed_runs"], 14)
        self.assertIn("REJECT_EVAL_INVALID_METADATA", rep_zw["violations"])

        for bad_tok in ("id" + chr(0x202E) + "1", "id" + chr(0x85) + "1", "id" + chr(0xA0) + "1", "id" + chr(36) + "1"):
            r_bad = v3.evaluate_agent_run_v3({"run_id": bad_tok, "agent": "argon"})
            self.assertFalse(r_bad["passed"])
            self.assertIn("REJECT_EVAL_INVALID_METADATA", r_bad["violations"])

        fw_ok1 = chr(0xFF4F) + chr(0xFF4B) + "-" + chr(0xFF11)
        nfkc_runs = [{"run_id": "ok-1", "agent": "argon"}] + [{"run_id": fw_ok1, "agent": "argon"}] * 14
        rep_nf = v3.evaluate_fleet_runs_v3(nfkc_runs)
        self.assertEqual(rep_nf["verdict"], "REJECT")
        self.assertIn("REJECT_EVAL_DUPLICATE_RUN_ID", rep_nf["violations"])
        self.assertEqual(rep_nf["duplicate_run_ids"], ["ok-1"])

    def test_11_d9_alias_shadow_smuggling_closure(self) -> None:
        r_conf = v3.evaluate_agent_run_v3({"run_id": "clean-1", "id": "clean-2", "agent": "argon"})
        self.assertFalse(r_conf["passed"])
        self.assertEqual(r_conf["score_4gate_bps"], -26_000)
        self.assertIn("REJECT_EVAL_ALIAS_MISMATCH", r_conf["violations"])

        r_ag = v3.evaluate_agent_run_v3({"run_id": "clean-1", "agent": "argon", "provider": "flash"})
        self.assertFalse(r_ag["passed"])
        self.assertIn("REJECT_EVAL_ALIAS_MISMATCH", r_ag["violations"])

        r_poison = v3.evaluate_agent_run_v3({"run_id": "clean-1", "id": "bad" + chr(0), "agent": "argon"})
        self.assertFalse(r_poison["passed"])
        self.assertIn("REJECT_EVAL_INVALID_METADATA", r_poison["violations"])

        fw_clean1 = chr(0xFF43) + chr(0xFF4C) + chr(0xFF45) + chr(0xFF41) + chr(0xFF4E) + "-" + chr(0xFF11)
        r_same = v3.evaluate_agent_run_v3({"run_id": "clean-1", "id": fw_clean1, "agent": "argon"})
        self.assertTrue(r_same["passed"])
        self.assertEqual(r_same["run_id"], "clean-1")

    def test_12_d10_and_d11_exporter_spoof_and_upstream_fail_closure(self) -> None:
        for payload in (
            {"run_id": "u1", "agent": "argon", "passed": False},
            {"run_id": "u2", "agent": "argon", "verdict": "FAIL"},
            {"run_id": "u3", "agent": "argon", "violations": ["UPSTREAM_TIMEOUT"]},
        ):
            ev = v3.evaluate_agent_run_v3(payload)
            self.assertFalse(ev["passed"])
            self.assertIn("REJECT_EVAL_UPSTREAM_FAILED", ev["violations"])
            self.assertLessEqual(ev["score_4gate_bps"], -22_000)

        spoof_rep = {
            "verdict": "ACCEPT",
            "violations": [],
            "cusum_quarantined": False,
            "runs": [{
                "run_id": "spoof-1",
                "agent": "argon",
                "passed": True,
                "verdict": "FAIL",
                "score_4gate_bps": -25_000,
                "score_6tier": 0,
                "violations": ["REJECT_EVAL_P0_INTEGRITY"],
            }],
        }
        ts = ET.fromstring(v3.export_junit_xml_v3(spoof_rep)).find("testsuite")
        self.assertIsNotNone(ts)
        assert ts is not None
        self.assertGreaterEqual(int(ts.attrib["failures"]), 2)
        pf = v3.export_promptfoo_json_v3(spoof_rep)
        self.assertEqual(pf["results"]["stats"]["successes"], 0)
        self.assertGreaterEqual(pf["results"]["stats"]["failures"], 2)
        self.assertTrue(pf["proofgateSummary"]["fleet_gate_failed"])

    def test_13_d12_sarif_v210_and_v31_pure_ast_gate_pbt(self) -> None:
        src31 = inspect.getsource(v3.proofgate_agent_eval_v31_cli_gate_bps)
        tree31 = ast.parse(src31)
        for node in ast.walk(tree31):
            self.assertFalse(isinstance(node, (ast.Call, ast.Attribute, ast.For, ast.While, ast.FloorDiv, ast.Subscript)))
        self.assertEqual(v3.proofgate_agent_eval_v31_cli_gate_bps.__code__.co_names, ())
        self.assertEqual(v3.proofgate_agent_eval_v31_cli_gate_bps(60, 60, 60, 60, 60, 60), 5600)
        self.assertEqual(v3.proofgate_agent_eval_v31_cli_gate_bps(80, 80, 80, 80, 80, 80), 32000)
        self.assertEqual(v3.proofgate_agent_eval_v31_cli_gate_bps(100, 100, 100, 100, 100, 100), 68000)
        self.assertEqual(v3.proofgate_agent_eval_v31_cli_gate_bps(False, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(v3.proofgate_agent_eval_v31_cli_gate_bps(59, 80, 80, 80, 80, 80), -27200)

        rng = random.Random(20261202)
        for _ in range(3000):
            rings = [rng.randint(60, 99) for _ in range(6)]
            val = v3.proofgate_agent_eval_v31_cli_gate_bps(*rings)
            self.assertGreaterEqual(val, 5600)
            self.assertLessEqual(val, 68000)
            self.assertGreaterEqual(val - (-27200), 32800)
            i = rng.randint(0, 5)
            j = (i + 1) % 6
            r11 = list(rings); r11[i] += 1; r11[j] += 1
            r10 = list(rings); r10[i] += 1
            r01 = list(rings); r01[j] += 1
            hess = (
                v3.proofgate_agent_eval_v31_cli_gate_bps(*r11)
                - v3.proofgate_agent_eval_v31_cli_gate_bps(*r10)
                - v3.proofgate_agent_eval_v31_cli_gate_bps(*r01)
                + val
            )
            self.assertEqual(hess, 2)
            self.assertGreaterEqual(v3.proofgate_agent_eval_v31_cli_gate_bps(*r10) - val, 180)


if __name__ == "__main__":
    unittest.main()
