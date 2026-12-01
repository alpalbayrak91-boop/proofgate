# SPDX-License-Identifier: MIT
"""Tests for ProofGate PG-REPOR-001..004 RepoReuse AST Gate, IaI Operator, CLI & SARIF Catalog (IS-AFSPORK-63C21B)."""
from __future__ import annotations

import ast
import contextlib
import io
import json
import os
import pathlib
import random
import tempfile
import unittest
from unittest import mock

from proofgate import (
    audit_reporeuse_pr,
    export_sarif,
    findings_from_gate_result,
    iai_refactor_clone_to_delegation,
    proofgate_reporeuse_v2_6ring_gate_bps,
    reporeuse_supermodular_gate_bps,
    verify_iai_differential_equivalence,
)
from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.leanchecker_bridge import replay_lean_kernel
from proofgate.reporeuse_iai_vendi_gate import (
    GATE_VERSION,
    RULE_CATALOG,
    export_reporeuse_sarif,
    run_reporeuse_benchmark,
)
from proofgate.sarif_export import rule_id_for_violation
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestRepoReuseCliSarifGate(unittest.TestCase):
    def test_sarif_export_catalog_routes_pg_repor_001_to_004_and_spans(self) -> None:
        expected_map = {
            "REJECT_REPOR_EXACT_ALPHA_REINVENTION": "PG-REPOR-001",
            "REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION": "PG-REPOR-002",
            "REJECT_REPOR_INTRA_PR_DUPLICATION": "PG-REPOR-003",
            "REJECT_REPOR_LOW_QUALITY_GATED_VENDI": "PG-REPOR-004",
        }
        for vcode, rid in expected_map.items():
            self.assertEqual(rule_id_for_violation(vcode), rid)
        self.assertEqual(rule_id_for_violation("REJECT_REPOR_FUTURE_CUSTOM"), "PG-REPOR-999")

        inc_src = (
            "def clamp_int(x, lo, hi):\n"
            "    if x < lo:\n"
            "        return lo\n"
            "    if x > hi:\n"
            "        return hi\n"
            "    return x\n"
        )
        cand_src = (
            "# header\n"
            "\n"
            "def bound_val(a, low, high):\n"
            "    if a < low:\n"
            "        return low\n"
            "    if a > high:\n"
            "        return high\n"
            "    return a\n"
        )
        rep = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"pr/patch_a.py": cand_src},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep.verdict, "REJECT")
        for payload in (rep, rep.to_dict()):
            s_findings = findings_from_gate_result(payload, artifact_uri="fallback.py", source=cand_src)
            self.assertEqual(len(s_findings), 1)
            sf = s_findings[0]
            self.assertEqual(sf.rule_id, "PG-REPOR-001")
            self.assertEqual(sf.artifact_uri, "pr/patch_a.py")
            self.assertEqual(sf.start_line, 3)
            self.assertEqual(sf.end_line, 8)
            sarif_doc = export_sarif(s_findings)
            rule_ids = {r["id"] for r in sarif_doc["runs"][0]["tool"]["driver"]["rules"]}
            for rid in expected_map.values():
                self.assertIn(rid, rule_ids)
            loc = sarif_doc["runs"][0]["results"][0]["locations"][0]["physicalLocation"]
            self.assertEqual(loc["artifactLocation"]["uri"], "pr/patch_a.py")
            self.assertEqual(loc["region"]["startLine"], 3)
            self.assertEqual(loc["region"]["endLine"], 8)

    def test_d1_to_d6_counterexamples_closed(self) -> None:
        inc_src = (
            "def clamp_int(x, lo, hi):\n"
            "    if x < lo:\n"
            "        return lo\n"
            "    if x > hi:\n"
            "        return hi\n"
            "    return x\n\n"
            "def running_mean(values):\n"
            "    total = 0.0\n"
            "    out = []\n"
            "    for idx, v in enumerate(values, 1):\n"
            "        total += v\n"
            "        out.append(total / idx)\n"
            "    return out\n\n"
            "def gcd_euclid(a, b):\n"
            "    if b == 0:\n"
            "        return a\n"
            "    return gcd_euclid(b, a % b)\n"
        )

        cand_same_name = (
            "def clamp_int(a, low, high):\n"
            "    if a < low:\n"
            "        return low\n"
            "    if a > high:\n"
            "        return high\n"
            "    return a\n"
        )
        rep_d1a = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"pr/copied_utils.py": cand_same_name},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_d1a.verdict, "REJECT")
        self.assertIn("REJECT_REPOR_EXACT_ALPHA_REINVENTION", rep_d1a.violations)

        rep_inplace = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"repo/utils.py": cand_same_name},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_inplace.verdict, "ACCEPT")

        cand_cls = (
            "class HelperBox:\n"
            "    @staticmethod\n"
            "    def bound_val(a, low, high):\n"
            "        if a < low:\n"
            "            return low\n"
            "        if a > high:\n"
            "            return high\n"
            "        return a\n"
        )
        rep_d1b = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"pr/box.py": cand_cls},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_d1b.verdict, "REJECT")
        self.assertIn("REJECT_REPOR_EXACT_ALPHA_REINVENTION", rep_d1b.violations)

        cand_d2a = (
            "def my_running_mean(seq):\n"
            "    _ = clamp_int(0, 0, 1)\n"
            "    acc = 0.0\n"
            "    res = []\n"
            "    for step, item in enumerate(seq, 1):\n"
            "        acc = acc + item\n"
            "        res.append(acc / step)\n"
            "    return res\n"
        )
        rep_d2a = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"pr/spoof.py": cand_d2a},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_d2a.verdict, "REJECT")
        self.assertIn("REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION", rep_d2a.violations)

        cand_d2b = (
            "def dead_spoof(a, low, high):\n"
            "    if False:\n"
            "        clamp_int(0, 0, 0)\n"
            "    if a < low:\n"
            "        return low\n"
            "    if a > high:\n"
            "        return high\n"
            "    return a\n"
        )
        rep_d2b = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"pr/dead.py": cand_d2b},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_d2b.verdict, "REJECT")
        self.assertEqual(rep_d2b.exact_clone_count, 1)

        cand_rec = (
            "def hcf_calc(x, y):\n"
            "    if y == 0:\n"
            "        return x\n"
            "    return hcf_calc(y, x % y)\n"
        )
        rep_d3a = audit_reporeuse_pr(
            {"repo/utils.py": inc_src},
            {"pr/rec.py": cand_rec},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_d3a.exact_clone_count, 1)

        inc_match = (
            "def head_or_zero(seq):\n"
            "    match seq:\n"
            "        case [hd, *rest]:\n"
            "            return hd + len(rest)\n"
            "        case _:\n"
            "            return 0\n"
        )
        cand_match = (
            "def first_plus_tail(items):\n"
            "    match items:\n"
            "        case [first, *others]:\n"
            "            return first + len(others)\n"
            "        case _:\n"
            "            return 0\n"
        )
        rep_d3b = audit_reporeuse_pr(
            {"repo/m.py": inc_match},
            {"pr/m2.py": cand_match},
            min_vendi_vs1=1.0,
            min_vendi_vs2=1.0,
        )
        self.assertEqual(rep_d3b.exact_clone_count, 1)

        inc_kw = "def clamp_kw(x, *, lo=0, hi=10):\n    return lo if x < lo else (hi if x > hi else x)\n"
        cand_kw = "def bound_kw(v, *, low=0, high=10):\n    return low if v < low else (high if v > high else v)\n"
        ref_kw = iai_refactor_clone_to_delegation(cand_kw, "bound_kw", "clamp_kw", incumbent_source=inc_kw)
        ns_o: dict = {}
        ns_r: dict = {}
        exec(inc_kw + "\n" + cand_kw, ns_o)
        exec(inc_kw + "\n" + ref_kw, ns_r)
        ok_kw, p_kw, t_kw = verify_iai_differential_equivalence(
            ns_o["bound_kw"],
            ns_r["bound_kw"],
            [(-5,), (3,), (15,)],
            kw_vectors=[{"low": 0, "high": 8}, {"low": 1, "high": 5}, {"low": 2, "high": 9}],
        )
        self.assertTrue(ok_kw)
        self.assertEqual((p_kw, t_kw), (3, 3))

        inc_async = "async def calc_async(x, *, factor=3):\n    return x * factor + 1\n"
        cand_async = "async def op_async(v, *, scale=3):\n    return v * scale + 1\n"
        ref_async = iai_refactor_clone_to_delegation(cand_async, "op_async", "calc_async", incumbent_source=inc_async)
        self.assertIn("await calc_async(v, factor=scale)", ref_async)
        ns_ao: dict = {}
        ns_ar: dict = {}
        exec(inc_async + "\n" + cand_async, ns_ao)
        exec(inc_async + "\n" + ref_async, ns_ar)
        ok_as, _, _ = verify_iai_differential_equivalence(
            ns_ao["op_async"],
            ns_ar["op_async"],
            [(4,), (9,)],
            kw_vectors=[{"scale": 2}, {"scale": 7}],
        )
        self.assertTrue(ok_as)

        sarif_txt = json.dumps(export_reporeuse_sarif(rep_d1a))
        self.assertNotIn(chr(36), sarif_txt)
        self.assertEqual(len(RULE_CATALOG), 4)
        self.assertEqual(GATE_VERSION, "2.3.0")

    def test_pure_ast_6ring_gate_hygiene_and_1500_pbt(self) -> None:
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps.__code__.co_names, ())
        mod_src = (REPO_ROOT / "proofgate" / "reporeuse_iai_vendi_gate.py").read_text(encoding="utf-8")
        mod_ast = ast.parse(mod_src)
        fn_nodes = [
            n for n in mod_ast.body
            if isinstance(n, ast.FunctionDef) and n.name == "proofgate_reporeuse_v2_6ring_gate_bps"
        ]
        self.assertEqual(len(fn_nodes), 1)
        for sub in ast.walk(fn_nodes[0]):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.ListComp))

        for bad in (True, False, 80.0, 80.5, float("nan"), float("inf"), "80", None, [80], {80: 1}):
            self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(bad, 80, 80, 80, 80, 80), -32000)
            self.assertEqual(reporeuse_supermodular_gate_bps(bad, 80, 80, 80), -30000)  # type: ignore[arg-type]

        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(-500, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(59, 100, 100, 100, 100, 100), -27000)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(60, 60, 60, 60, 60, 60), 5800)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(80, 80, 80, 80, 80, 80), 31240)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100), 66280)

        rng = random.Random(202611290420)
        for _ in range(1500):
            v = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_reporeuse_v2_6ring_gate_bps(*v)
            self.assertGreaterEqual(base - (-27000), 32800)
            k = rng.randrange(6)
            m = (k + 1) % 6
            vk = list(v)
            vk[k] += 1
            vm = list(v)
            vm[m] += 1
            vkm = list(v)
            vkm[k] += 1
            vkm[m] += 1
            self.assertGreaterEqual(proofgate_reporeuse_v2_6ring_gate_bps(*vk) - base, 172)
            hess = (
                proofgate_reporeuse_v2_6ring_gate_bps(*vkm)
                - proofgate_reporeuse_v2_6ring_gate_bps(*vk)
                - proofgate_reporeuse_v2_6ring_gate_bps(*vm)
                + base
            )
            self.assertEqual(hess, 2)

    def test_cli_check_reporeuse_modes_and_action_runner(self) -> None:
        bench = run_reporeuse_benchmark()
        self.assertEqual(bench["verdict"], "ACCEPT")
        self.assertGreaterEqual(bench["clean_dedup_vs2"], 3.0)

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["check-reporeuse", "--self-test", "--format", "json"])
        self.assertEqual(rc, 0)
        self.assertNotIn(chr(36), buf.getvalue())
        self.assertEqual(json.loads(buf.getvalue())["primary_code"], "REPOREUSE_V23_SELFTEST_PASS")

        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            sarif_file = td_path / "repor.sarif.json"
            adv_buf = io.StringIO()
            with contextlib.redirect_stdout(adv_buf):
                rc_adv = cli_main([
                    "check-reporeuse",
                    "--adversarial-demo",
                    "--format",
                    "sarif",
                    "--sarif-out",
                    str(sarif_file),
                ])
            self.assertEqual(rc_adv, 1)
            sarif_disk = sarif_file.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_disk)
            sarif_obj = json.loads(sarif_disk)
            emitted_rids = {r["ruleId"] for r in sarif_obj["runs"][0]["results"]}
            self.assertEqual(emitted_rids, {"PG-REPOR-001", "PG-REPOR-002", "PG-REPOR-003", "PG-REPOR-004"})

            inc_f = td_path / "inc.py"
            cand_f = td_path / "cand.py"
            inc_f.write_text(
                "def clamp_int(x, *, lo=0, hi=10):\n    return lo if x < lo else (hi if x > hi else x)\n",
                encoding="utf-8",
            )
            cand_f.write_text(
                "def bound_int(v, *, low=0, high=10):\n    return low if v < low else (high if v > high else v)\n",
                encoding="utf-8",
            )
            f_buf = io.StringIO()
            with contextlib.redirect_stdout(f_buf):
                rc_f = cli_main([
                    "check-reporeuse",
                    "--incumbent",
                    str(inc_f),
                    str(cand_f),
                    "--min-vs1",
                    "1.0",
                    "--min-vs2",
                    "1.0",
                ])
            self.assertEqual(rc_f, 1)
            self.assertIn("REJECT_REPOR_EXACT_ALPHA_REINVENTION", json.loads(f_buf.getvalue())["violations"])

            r_buf = io.StringIO()
            with contextlib.redirect_stdout(r_buf):
                rc_r = cli_main([
                    "check-reporeuse",
                    "--incumbent",
                    str(inc_f),
                    str(cand_f),
                    "--refactor-clone",
                    "bound_int:clamp_int",
                ])
            self.assertEqual(rc_r, 0)
            r_obj = json.loads(r_buf.getvalue())
            self.assertIn("clamp_int(v, lo=low, hi=high)", r_obj["refactored_source"])

            act_buf = io.StringIO()
            with mock.patch.dict(
                os.environ,
                {"INPUT_MODE": "check-reporeuse", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json"},
                clear=True,
            ):
                with contextlib.redirect_stdout(act_buf):
                    rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertEqual(json.loads(act_buf.getvalue())["verdict"], "ACCEPT")

    def test_lean_soundness_kernel_replay_and_substance(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateRepoReuseCliSarifV2Soundness.lean"
        sub_res = audit_lean_substance(lean_path.read_text(encoding="utf-8"), min_substance_bps=7500, strict=True)
        self.assertEqual(sub_res["verdict"], "ACCEPT", sub_res)
        self.assertGreaterEqual(sub_res["substance_bps"], 8500)
        kern_res = replay_lean_kernel(lean_path, require_toolchain=False)
        self.assertIn(kern_res.verdict, ("ACCEPT", "SKIPPED_NO_TOOLCHAIN"), kern_res.to_dict())


if __name__ == "__main__":
    unittest.main()
