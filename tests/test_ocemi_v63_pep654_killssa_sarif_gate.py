# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest & Unittest Suite for ProofGate OC-EMI v6.3.0:
PEP 654 Sequential Split-Lattice, Dominance-Scoped ContextVar, Structured-CFG Cell DSE,
Kill-Aware Tier-3.1 SSA Canonicalizer, CreativeDC + qVS_1 8-Operator Portfolio,
6-Ring Pure-AST Supermodular Gate, CLI & SARIF v2.1.0 Catalog Integration.
Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import io
import json
import pathlib
import unittest
from contextlib import redirect_stdout

from proofgate import cli
from proofgate import ocemi_v63_pep654_killssa_sarif_gate as v63
from proofgate import sarif_export as se


class TestOcEmiV63Pep654KillSsaSarifGate(unittest.TestCase):
    def test_01_d1_pep654_sequential_raw_and_remainder_escape(self) -> None:
        src_d1_raw = (
            "def handle_eg(fn):\n"
            "    x = 1\n"
            "    y = 0\n"
            "    try:\n"
            "        fn()\n"
            "    except* ValueError:\n"
            "        x = 0\n"
            "    except* TypeError:\n"
            "        y = 100 // x\n"
            "    return y\n"
        )
        findings_raw = v63.audit_ocemi_v63_source(src_d1_raw, artifact_uri="d1_raw.py")
        self.assertEqual([f.rule_id for f in findings_raw], ["PG-OCEMI-FS04"])
        self.assertIn("seq_raw_fallthrough=['x']", findings_raw[0].evidence)

        src_d1_rem = (
            "G_SHARED = 0\n"
            "def handle_rem(fn):\n"
            "    global G_SHARED\n"
            "    try:\n"
            "        fn()\n"
            "    except* ValueError:\n"
            "        G_SHARED = 9\n"
        )
        findings_rem = v63.audit_ocemi_v63_source(src_d1_rem, artifact_uri="d1_rem.py")
        self.assertEqual([f.rule_id for f in findings_rem], ["PG-OCEMI-FS04"])
        self.assertIn("remainder_shared_escape=['G_SHARED']", findings_rem[0].evidence)

    def test_02_d2_contextvar_post_finally_second_set_bypass_closed(self) -> None:
        src_d2 = (
            "from contextvars import ContextVar\n"
            "req_ctx = ContextVar('req', default=0)\n"
            "async def leak(coro, v):\n"
            "    tok = req_ctx.set(v)\n"
            "    try:\n"
            "        pass\n"
            "    finally:\n"
            "        req_ctx.reset(tok)\n"
            "    req_ctx.set(999)\n"
            "    await coro()\n"
        )
        findings = v63.audit_ocemi_v63_source(src_d2, artifact_uri="d2_ctx.py")
        self.assertEqual([f.rule_id for f in findings], ["PG-OCEMI-FS04"])
        self.assertEqual(findings[0].violation_code, "REJECT_OCEMI_FS04_CTXVAR_UNSCOPED")

        src_clean = (
            "from contextvars import ContextVar\n"
            "req_ctx = ContextVar('req', default=0)\n"
            "async def safe_run(coro, v):\n"
            "    tok = req_ctx.set(v)\n"
            "    try:\n"
            "        await coro()\n"
            "    finally:\n"
            "        req_ctx.reset(tok)\n"
        )
        self.assertEqual(v63.audit_ocemi_v63_source(src_clean, artifact_uri="ok_ctx.py"), [])

    def test_03_d3_string_spoof_rejected_and_outer_sync_factory_zero_fp(self) -> None:
        src_d3a = (
            "def outer():\n"
            "    x = 1\n"
            "    def gen():\n"
            "        nonlocal x\n"
            "        spoof = 'ocemi:barrier forget_vars(x)'\n"
            "        if x > 0:\n"
            "            yield spoof\n"
            "            return x\n"
            "    return gen\n"
        )
        findings_a = v63.audit_ocemi_v63_source(src_d3a, artifact_uri="d3a.py")
        self.assertEqual([f.rule_id for f in findings_a], ["PG-OCEMI-FS01"])
        self.assertEqual(findings_a[0].symbol, "gen")

        src_d3b = (
            "def outer():\n"
            "    x = 1\n"
            "    def reader():\n"
            "        return x\n"
            "    def inner_gen():\n"
            "        yield 42\n"
            "    if x > 0:\n"
            "        return reader(), inner_gen()\n"
        )
        self.assertEqual(v63.audit_ocemi_v63_source(src_d3b, artifact_uri="d3b.py"), [])

    def test_04_d4_nested_control_flow_cell_dse_detected(self) -> None:
        src_d4 = (
            "def outer(cond, bump):\n"
            "    state = 10\n"
            "    def reader():\n"
            "        return state\n"
            "    if cond:\n"
            "        state = 20\n"
            "        bump(reader)\n"
            "        state = 30\n"
            "    return reader()\n"
        )
        findings = v63.audit_ocemi_v63_source(src_d4, artifact_uri="d4_cell.py")
        self.assertEqual([f.rule_id for f in findings], ["PG-OCEMI-FS03"])
        self.assertEqual(findings[0].violation_code, "REJECT_OCEMI_FS03_CELL_DSE")

    def test_05_d5_kill_aware_tier31_ssa_differential_pbt(self) -> None:
        rep = v63.run_differential_tier31_pbt(trials=1200)
        self.assertTrue(rep["d5_kill_collision_closed"])
        self.assertTrue(rep["true_clone_equivalence_preserved"])
        self.assertEqual(rep["semantic_hash_collisions"], 0)
        self.assertEqual(rep["inline_semantics_preserved"], 1200)

    def test_06_golden_32_benchmark_perfect_f1(self) -> None:
        bench = v63.evaluate_golden_32_benchmark_v63()
        self.assertEqual(bench["tp"], 20)
        self.assertEqual(bench["fp"], 0)
        self.assertEqual(bench["fn"], 0)
        self.assertEqual(bench["tn"], 12)
        self.assertEqual(bench["f1"], 1.0)

    def test_07_creativedc_iai_8op_vendi_and_6ring_supermodular_gate(self) -> None:
        vendi = v63.run_creativedc_iai_8op_vendi_showcase()
        self.assertGreaterEqual(vendi["creativedc_iai_pool_n8"]["vs_1"], 6.0)
        self.assertGreaterEqual(vendi["creativedc_iai_pool_n8"]["vs_2"], 4.5)
        self.assertGreaterEqual(vendi["creativedc_iai_pool_n8"]["qvs_1"], 5.5)
        self.assertLess(vendi["naive_pool_n8"]["vs_1"], 2.0)
        self.assertTrue(all(v > 0.0 for v in vendi["creativedc_iai_pool_n8"]["vas_2"]))

        gate = v63.verify_pure_ast_6ring_gate_v63(pbt_trials=1500)
        self.assertEqual(gate["co_names_count"], 0)
        self.assertEqual(gate["is_op_count"], 606)
        self.assertEqual(gate["dunders_invoked"], 0)
        self.assertEqual(gate["submodular_pockets"], 0)
        self.assertEqual(gate["min_pass_bps"], 5600)
        self.assertEqual(gate["lock80_bps"], 31640)
        self.assertEqual(gate["max_pass_bps"], 67280)
        self.assertEqual(gate["live_witness_bps"], 66938)
        self.assertEqual(gate["separation_gap_bps"], 32000)

    def test_08_sarif_export_catalog_and_cli_integration(self) -> None:
        for vcode, expected_rid in (
            ("REJECT_OCEMI_FS01_YIELD_BARRIER", "PG-OCEMI-FS01"),
            ("REJECT_OCEMI_FS02_AWAIT_BARRIER", "PG-OCEMI-FS02"),
            ("REJECT_OCEMI_FS03_CELL_DSE", "PG-OCEMI-FS03"),
            ("REJECT_OCEMI_FS04_PEP654_TRYSTAR", "PG-OCEMI-FS04"),
            ("REJECT_OCEMI_FS04_CTXVAR_UNSCOPED", "PG-OCEMI-FS04"),
        ):
            self.assertEqual(se.rule_id_for_violation(vcode), expected_rid)
            f_v1 = se.findings_from_gate_result({"verdict": "REJECT", "violations": [vcode]}, artifact_uri="mod.py")
            self.assertEqual(f_v1[0].rule_id, expected_rid)

        buf_ok = io.StringIO()
        with redirect_stdout(buf_ok):
            rc_ok = cli.main(["check-ocemi-v63", "--self-test", "--pbt-trials", "300"])
        self.assertEqual(rc_ok, 0)
        parsed_ok = json.loads(buf_ok.getvalue())
        self.assertEqual(parsed_ok["verdict"], "ACCEPT")
        self.assertEqual(buf_ok.getvalue().encode("utf-8").count(36), 0)

        buf_adv = io.StringIO()
        with redirect_stdout(buf_adv):
            rc_adv = cli.main(["check-ocemi-v63", "--adversarial-d1-d6-demo", "--format", "sarif"])
        self.assertEqual(rc_adv, 1)
        sarif_adv = json.loads(buf_adv.getvalue())
        self.assertEqual(sarif_adv["version"], "2.1.0")
        emitted_rids = {r["ruleId"] for r in sarif_adv["runs"][0]["results"]}
        self.assertTrue({"PG-OCEMI-FS01", "PG-OCEMI-FS03", "PG-OCEMI-FS04"} <= emitted_rids)
        self.assertEqual(buf_adv.getvalue().encode("utf-8").count(36), 0)

    def test_09_zero_chr36_across_deliverables(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "proofgate/ocemi_v63_pep654_killssa_sarif_gate.py",
            "formal/ProofGateOcEmiPep654KillSsaV63Soundness.lean",
            "tests/test_ocemi_v63_pep654_killssa_sarif_gate.py",
        ):
            p = root / rel
            if p.exists():
                self.assertEqual(p.read_bytes().count(36), 0, f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
