#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, hard30 benchmark, CLI, Action Runner, and Triple-Gate wiring tests for Gate 2.6.16.

Work Item: IS-PG-G2616-GH-SYNC (building on IS-AKEREMP-A8F2DC)
Zero external dependencies (Python 3.10+ stdlib unittest; 1-to-1 pytest loader parity).
KURAL-3 compliant (0 chr(36), USD only).
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from proofgate import action_runner
from proofgate.cli import main as cli_main, run_cli_self_test
from proofgate.g26_v16_octagonal_scope_and_hasnz_guard import (
    G2616_VERSION,
    OctagonalScopeDBM,
    audit_lean_source_v16_hardened,
    g26_v16_5ring_gate_bps,
    has_nonzero_guard_v2111,
    run_self_test as run_g2616_self_test,
    zero_preserving_vendi_vs2,
)
from tools.proofgate_g26_v16_octagonal_scope_and_hasnz_guard import (
    audit_lean_source_v16_hardened as tools_audit_lean_v16,
    has_nonzero_guard_v2111 as tools_has_nz_v2111,
)
from tools.proofgate_triple_gate_engine import (
    apply_g26_v16_hook,
    verify_lean_hygiene,
    verify_spec_pregate,
)


class TestProofGateG26V16OctagonalScopeAndHasnzGuard(unittest.TestCase):
    """Dual-runner (unittest + pytest) verification suite for Gate 2.6.16 + CLI + Engine sync."""

    def test_closes_all_8_overwrite_bypasses(self) -> None:
        nl = chr(10)
        cases = [
            ("D1", "theorem t : False := sorryAx False false" + nl, "G2616_SORRY_OR_ADMIT"),
            ("D2", 'def x : String := s!"val={by sorry}"' + nl, "G2616_SORRY_OR_ADMIT"),
            ("D3", "def q : Char := '" + chr(34) + "'" + nl + "theorem bad : False := by sorry" + nl, "G2616_SORRY_OR_ADMIT"),
            ("D4", "private axiom sneaky : False" + nl, "G2616_CUSTOM_AXIOM_DECL"),
            ("D5", "theorem nd : 1 = 1 := by native_decide" + nl, "G2616_NATIVE_OR_COMPILER_TRUST"),
            (
                "D6",
                "theorem u01 (x y : Int) (hx : 0 <= x) (hy : 0 <= y) (hxy : x + y <= -1) : x = 0 := by omega" + nl,
                "G2616_OCTAGONAL_DBM_UNSAT:u01",
            ),
            ("D7", "theorem v (p : False) : 0 = 1 := p.elim" + nl, "G2616_VACUOUS_HYPOTHESIS:v"),
            (
                "D8",
                "set_option debug.skipKernelTC true" + nl + "@[implemented_by id] def f (x : Nat) : Nat := x" + nl,
                "G2616_SKIP_KERNEL_TC",
            ),
        ]
        for cid, src, expected in cases:
            res_pkg = audit_lean_source_v16_hardened(src)
            res_tools = tools_audit_lean_v16(src)
            self.assertEqual(res_pkg["verdict"], "REJECT", f"{cid}: {res_pkg}")
            self.assertIn(expected, res_pkg["reasons"], f"{cid}: {res_pkg}")
            self.assertEqual(res_pkg, res_tools, f"Package/tools drift on {cid}")

    def test_has_nonzero_guard_v2111_8_adversarial_cases_and_engine_wiring(self) -> None:
        matrix = [
            ("(0 : Real) != (0 : Real)", False),
            ("(0 : Real) != 0", False),
            ("0 < 1", False),
            ("1 > 0", False),
            ("0 > 0", False),
            ("not (v = 0)", True),
            ("Ne v 0", True),
            ("Nat.Pos v", True),
        ]
        nl_spec = "There exists a nonzero value v."
        for expr, exp in matrix:
            self.assertIs(has_nonzero_guard_v2111(expr), exp, expr)
            self.assertIs(tools_has_nz_v2111(expr), exp, expr)
            lean_src = f"theorem t (v : Real) (h : {expr}) : v = v := rfl" + chr(10)
            pre = verify_spec_pregate(lean_src, nl_spec)
            if exp:
                self.assertNotIn("SPEC_NONZERO_GUARD_DROPPED:t", pre["defects"], f"FP on {expr}: {pre}")
            else:
                self.assertIn("SPEC_NONZERO_GUARD_DROPPED:t", pre["defects"], f"FN on {expr}: {pre}")

    def test_g29_polarity_int_gap_and_refutation_zero_fp(self) -> None:
        dbm_gap = OctagonalScopeDBM({"x": "Int"})
        dbm_gap.add_conjunctive_clause("2 < x /\\ x < 3")
        self.assertTrue(dbm_gap.is_unsat())

        dbm_or = OctagonalScopeDBM({"x": "Int"})
        dbm_or.add_conjunctive_clause("x < 0 \\/ x > 0")
        self.assertFalse(dbm_or.is_unsat())

        lean_path = ROOT / "formal" / "ProofGateG26V16OctagonalScopeSoundness.lean"
        self.assertTrue(lean_path.is_file())
        res = audit_lean_source_v16_hardened(lean_path.read_text(encoding="utf-8"))
        self.assertEqual(
            res["reasons"],
            ["G2616_OCTAGONAL_SUM_ZERO_DENOM:octagonal_sum_eq_zero_entails_div_junk:x+y"],
        )

    def test_hard30_mathlib4_benchmark_zero_fp_zero_fn(self) -> None:
        bench_path = ROOT / "benchmarks" / "proofgate_g26_v16_mathlib4_hard30.jsonl"
        self.assertTrue(bench_path.is_file())
        rows = [json.loads(ln) for ln in bench_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(rows), 30)
        fp = []
        fn = []
        for row in rows:
            res = audit_lean_source_v16_hardened(row["lean"])
            if row["label"] == "UNFAITHFUL" and res["verdict"] != "REJECT":
                fn.append((row["id"], res))
            if row["label"] == "FAITHFUL" and res["verdict"] != "PASS":
                fp.append((row["id"], res))
        self.assertEqual(fp, [])
        self.assertEqual(fn, [])

    def test_zero_preserving_vendi_vs2_and_5ring_pure_ast_invariants(self) -> None:
        k_clone = [[1.0] * 4 for _ in range(4)]
        self.assertEqual(zero_preserving_vendi_vs2(k_clone, ridge=0.05), 1.0)
        k_orth = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        self.assertEqual(zero_preserving_vendi_vs2(k_orth, ridge=0.05), 4.0)
        self.assertEqual(g26_v16_5ring_gate_bps.__code__.co_names, ())
        self.assertEqual(g26_v16_5ring_gate_bps(0, 1, 1, 1, 40000), 0)
        self.assertEqual(g26_v16_5ring_gate_bps(1, 0, 1, 1, 40000), 1)
        self.assertEqual(g26_v16_5ring_gate_bps(1, 1, 0, 1, 40000), 2)
        self.assertEqual(g26_v16_5ring_gate_bps(1, 1, 1, 0, 40000), 3)
        self.assertEqual(g26_v16_5ring_gate_bps(1, 1, 1, 1, 40000), 50000)

        for rel in (
            "proofgate/g26_v16_octagonal_scope_and_hasnz_guard.py",
            "tools/proofgate_g26_v16_octagonal_scope_and_hasnz_guard.py",
            "tools/proofgate_triple_gate_engine.py",
            "tests/test_proofgate_g26_v16_octagonal_scope_and_hasnz_guard.py",
        ):
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"KURAL-3 violation in {rel}")

    def test_cli_check_g26_v16_selftest_adversarial_lean_jsonl_and_sarif(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            sarif_st = td_path / "st.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-g26-v16", "--self-test", "--sarif-out", str(sarif_st), "--format", "json"])
            self.assertEqual(rc, 0)
            st_obj = json.loads(buf.getvalue())
            self.assertEqual(st_obj["verdict"], "ACCEPT")
            self.assertEqual(st_obj["gate_5ring_bps"], 50000)
            self.assertEqual(sarif_st.read_bytes().count(36), 0)
            sarif_doc = json.loads(sarif_st.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertTrue(set(sarif_doc.keys()).issubset({"version", "runs", "properties"}))

            sarif_adv = td_path / "adv.sarif.json"
            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main(["g26-v16", "--adversarial-demo", "--sarif-out", str(sarif_adv), "--format", "json"])
            self.assertEqual(rc_adv, 1)
            adv_obj = json.loads(buf_adv.getvalue())
            self.assertEqual(adv_obj["verdict"], "REJECT")
            adv_sarif_doc = json.loads(sarif_adv.read_text(encoding="utf-8"))
            self.assertGreaterEqual(len(adv_sarif_doc["runs"][0]["results"]), 3)

            bench_path = ROOT / "benchmarks" / "proofgate_g26_v16_mathlib4_hard30.jsonl"
            buf_b = io.StringIO()
            with contextlib.redirect_stdout(buf_b):
                rc_b = cli_main(["check-g26-v16", str(bench_path), "--format", "json"])
            self.assertEqual(rc_b, 0)
            b_obj = json.loads(buf_b.getvalue())
            self.assertEqual(b_obj["rows_evaluated"], 30)
            self.assertEqual(b_obj["verdict"], "ACCEPT")

            spoof_file = td_path / "spoof.lean"
            spoof_file.write_text("theorem bad_nz (v : Real) (h : (0 : Real) != 0) : v = v := rfl" + chr(10), encoding="utf-8")
            buf_j = io.StringIO()
            with contextlib.redirect_stdout(buf_j):
                rc_j = cli_main(
                    [
                        "check-g26-v16",
                        str(spoof_file),
                        "--pregate-nl",
                        "For every nonzero real v, v = v.",
                        "--format",
                        "junit",
                    ]
                )
            self.assertEqual(rc_j, 1)
            self.assertIn("failure", buf_j.getvalue())

    def test_action_runner_and_triple_gate_g2616_hook(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_ar = Path(td) / "action_g2616.sarif.json"
            env = {
                "INPUT_MODE": "check-g26-v16",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(sarif_ar),
            }
            buf = io.StringIO()
            with mock.patch.dict(os.environ, env, clear=True), contextlib.redirect_stdout(buf):
                rc = action_runner.run_from_env()
            self.assertEqual(rc, 0)
            self.assertEqual(sarif_ar.read_bytes().count(36), 0)

        hook_bad = apply_g26_v16_hook(
            "theorem u01 (x y : Int) (hx : 0 <= x) (hy : 0 <= y) (hxy : x + y <= -1) : x = 0 := by omega" + chr(10)
        )
        self.assertFalse(hook_bad["passed"])
        self.assertEqual(hook_bad["version"], G2616_VERSION)
        self.assertIn("G2616_OCTAGONAL_DBM_UNSAT:u01", hook_bad["defects"])

        hyg_bad = verify_lean_hygiene(
            "theorem u01 (x y : Int) (hx : 0 <= x) (hy : 0 <= y) (hxy : x + y <= -1) : x = 0 := by omega" + chr(10) + "#print axioms u01" + chr(10),
            enable_g2616_hook=True,
        )
        self.assertFalse(hyg_bad["passed"])
        self.assertEqual(hyg_bad["g2616_hook"], G2616_VERSION)
        self.assertIn("G2616_HOOK:G2616_OCTAGONAL_DBM_UNSAT:u01", hyg_bad["defects"])

    def test_cli_global_self_test_includes_g26_v16_gate(self) -> None:
        st_mod = run_g2616_self_test()
        self.assertEqual(st_mod["status"], "PASS")
        st_cli = run_cli_self_test()
        self.assertTrue(st_cli["checks"]["g26_v16_octagonal_hasnz_gate"])
        self.assertTrue(st_cli["all_pass"], st_cli)


if __name__ == "__main__":
    unittest.main()
