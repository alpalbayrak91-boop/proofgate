# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, adversarial, CLI, SARIF v2.1.0, Action, PBT, and Lean 4 hygiene tests for ProofGate RepoReuse v2.3.0 (PG-REPOR-001..004)."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import random
import re
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

from proofgate import (
    REPOREUSE_RULE_CATALOG,
    audit_lean_substance,
    audit_reporeuse_pr,
    build_reporeuse_adversarial_demo_bundle,
    discover_lean_toolchain,
    export_sarif,
    findings_from_gate_result,
    iai_refactor_clone_to_delegation,
    proofgate_reporeuse_v2_6ring_gate_bps,
    replay_lean_kernel,
    reporeuse_supermodular_gate_bps,
    run_reporeuse_benchmark,
    verify_iai_differential_equivalence,
)
from proofgate.action_runner import run_from_env
from proofgate.cli import build_cli_parser, main as cli_main, run_cli_self_test
from proofgate.sarif_export import rule_id_for_violation

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class SpoofInt(int):
    """Hostile int subclass testing PyLong_CheckExact `(+r) is r` rejection."""


class EvilAddInt(int):
    """Hostile int subclass overriding __add__/__or__ to return self."""

    def __add__(self, other: object) -> "EvilAddInt":
        return self

    def __or__(self, other: object) -> "EvilAddInt":
        return self


class TestRepoReuseCliSarifGateV23(unittest.TestCase):
    def test_sarif_export_catalog_maps_pg_repor_001_to_004_injectively(self) -> None:
        expected = {
            "REJECT_REPOR_EXACT_ALPHA_REINVENTION": "PG-REPOR-001",
            "REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION": "PG-REPOR-002",
            "REJECT_REPOR_INTRA_PR_DUPLICATION": "PG-REPOR-003",
            "REJECT_REPOR_LOW_QUALITY_GATED_VENDI": "PG-REPOR-004",
        }
        for vcode, rid in expected.items():
            self.assertEqual(rule_id_for_violation(vcode), rid)
            self.assertEqual(REPOREUSE_RULE_CATALOG[vcode][0], rid)
        self.assertEqual(rule_id_for_violation("REJECT_REPOR_UNKNOWN_FUTURE"), "PG-REPOR-999")

    def test_v23_d1_closes_post_return_ifexp_and_shortcircuit_dead_call_spoofing(self) -> None:
        inc = {
            "repo/utils.py": (
                "def clamp_int(x, lo, hi):\n"
                "    if x < lo:\n"
                "        return lo\n"
                "    if x > hi:\n"
                "        return hi\n"
                "    return x\n"
            )
        }
        for tag, snippet in (
            (
                "post_return",
                "def bound_a(a, b, c):\n    if a < b:\n        return b\n    if a > c:\n        return c\n    return a\n    clamp_int(0, 0, 0)\n",
            ),
            (
                "ifexp_false",
                "def bound_b(a, b, c):\n    _ = clamp_int(0, 0, 0) if False else 0\n    if a < b:\n        return b\n    if a > c:\n        return c\n    return a\n",
            ),
            (
                "shortcircuit_and",
                "def bound_c(a, b, c):\n    _ = False and clamp_int(0, 0, 0)\n    if a < b:\n        return b\n    if a > c:\n        return c\n    return a\n",
            ),
            (
                "shortcircuit_or",
                "def bound_d(a, b, c):\n    _ = True or clamp_int(0, 0, 0)\n    if a < b:\n        return b\n    if a > c:\n        return c\n    return a\n",
            ),
        ):
            rep = audit_reporeuse_pr(inc, {f"pr/{tag}.py": snippet}, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
            self.assertEqual(rep.verdict, "REJECT", tag)
            self.assertEqual(rep.reused_incumbent_callers, 0, tag)
            self.assertEqual(rep.v2_6ring_gate_bps, -27_000, tag)

    def test_v23_d2_closes_local_receiver_method_and_shadow_lambda_spoofing(self) -> None:
        inc = {
            "repo/utils.py": (
                "def get(items, idx, meta):\n"
                "    fallback = meta.get('default')\n"
                "    if 0 <= idx < len(items):\n"
                "        return items[idx]\n"
                "    return fallback\n\n"
                "def clamp_int(x, lo, hi):\n"
                "    if x < lo:\n"
                "        return lo\n"
                "    if x > hi:\n"
                "        return hi\n"
                "    return x\n"
            )
        }
        cand_dict_get = (
            "def fetch_item(seq, pos, d):\n"
            "    fb = d.get('default')\n"
            "    if 0 <= pos < len(seq):\n"
            "        return seq[pos]\n"
            "    return fb\n"
        )
        rep_get = audit_reporeuse_pr(inc, {"pr/get_spoof.py": cand_dict_get}, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
        self.assertEqual(rep_get.verdict, "REJECT")
        self.assertEqual(rep_get.reused_incumbent_callers, 0)

        cand_shadow = (
            "def bound_shadow(a, b, c):\n"
            "    clamp_int = lambda: 0\n"
            "    clamp_int()\n"
            "    if a < b:\n"
            "        return b\n"
            "    if a > c:\n"
            "        return c\n"
            "    return a\n"
        )
        rep_sh = audit_reporeuse_pr(inc, {"pr/shadow.py": cand_shadow}, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
        self.assertEqual(rep_sh.verdict, "REJECT")
        self.assertEqual(rep_sh.reused_incumbent_callers, 0)

    def test_v23_d3_resolves_import_aliases_and_module_qualified_delegation(self) -> None:
        inc = {
            "repo/utils.py": (
                "def clamp_int(x, lo, hi):\n"
                "    if x < lo:\n"
                "        return lo\n"
                "    if x > hi:\n"
                "        return hi\n"
                "    return x\n"
            )
        }
        cand = (
            "from repo.utils import clamp_int as ci\n"
            "def clamp_wrapper(v, low, high):\n"
            "    return ci(v, low, high)\n"
        )
        rep = audit_reporeuse_pr(inc, {"pr/clean_alias.py": cand}, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
        self.assertEqual(rep.verdict, "ACCEPT")
        self.assertEqual(rep.reused_incumbent_callers, 1)
        self.assertEqual(rep.v2_6ring_gate_bps, 59_640)

    def test_v23_d4_lambda_parameter_alpha_canonicalization_catches_exact_clone(self) -> None:
        inc = {"repo/sort_utils.py": "def sort_abs(xs):\n    return sorted(xs, key=lambda v: (abs(v), -v))\n"}
        cand = {"pr/clone_sort.py": "def order_mag(arr):\n    return sorted(arr, key=lambda item: (abs(item), -item))\n"}
        rep = audit_reporeuse_pr(inc, cand, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
        self.assertEqual(rep.verdict, "REJECT")
        self.assertEqual(rep.exact_clone_count, 1)
        self.assertIn("REJECT_REPOR_EXACT_ALPHA_REINVENTION", rep.violations)

    def test_v23_d5_eliminates_single_clone_split_brain_and_spoofint_escape(self) -> None:
        inc = {
            "repo/utils.py": (
                "def clamp_int(x, lo, hi):\n"
                "    if x < lo:\n"
                "        return lo\n"
                "    if x > hi:\n"
                "        return hi\n"
                "    return x\n"
            )
        }
        cand = (
            "def bound_clone(a, b, c):\n"
            "    if a < b:\n"
            "        return b\n"
            "    if a > c:\n"
            "        return c\n"
            "    return a\n\n"
            "def f1(xs):\n    return [x * x + 1 for x in xs if x > 0]\n\n"
            "def f2(d, k):\n    return {a: b // max(1, k) for a, b in d.items()}\n\n"
            "def f3(n):\n    acc = 1\n    while n > 1:\n        acc *= n\n        n -= 1\n    return acc\n\n"
            "def f4(s):\n    return {ch: idx for idx, ch in enumerate(s)}\n"
        )
        rep = audit_reporeuse_pr(inc, {"pr/mixed.py": cand})
        self.assertEqual(rep.verdict, "REJECT")
        self.assertEqual(rep.exact_clone_count, 1)
        self.assertEqual(rep.supermodular_score_bps, -26_000)
        self.assertEqual(rep.v2_6ring_gate_bps, -27_000)
        self.assertLess(rep.qvs_2, rep.dedup_vendi.vs_2)

        # Pure-AST bytecode hygiene & SpoofInt/EvilAddInt/bool/float/OOD checks
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps.__code__.co_names, ())
        for bad in (True, False, 80.0, float("nan"), float("inf"), "80", None, SpoofInt(80), SpoofInt(500), EvilAddInt(80)):
            self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(bad, 80, 80, 80, 80, 80), -32_000)
            self.assertEqual(reporeuse_supermodular_gate_bps(bad, 80, 80, 80), -30_000)  # type: ignore[arg-type]
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(500, 80, 80, 80, 80, 80), -30_000)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(-1, 80, 80, 80, 80, 80), -30_000)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(59, 100, 100, 100, 100, 100), -27_000)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(60, 60, 60, 60, 60, 60), 5_800)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(80, 80, 80, 80, 80, 80), 31_240)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100), 66_280)
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps(100, 100, 100, 100, 96, 100), 64_952)

    def test_6ring_supermodular_pbt_1000_trials(self) -> None:
        rng = random.Random(20261129)
        for _ in range(1000):
            rs = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_reporeuse_v2_6ring_gate_bps(*rs)
            self.assertGreaterEqual(base, 5_800)
            self.assertLessEqual(base, 66_280)
            step_r1 = proofgate_reporeuse_v2_6ring_gate_bps(rs[0] + 1, rs[1], rs[2], rs[3], rs[4], rs[5])
            self.assertGreaterEqual(step_r1 - base, 172)
            step_r2 = proofgate_reporeuse_v2_6ring_gate_bps(rs[0], rs[1] + 1, rs[2], rs[3], rs[4], rs[5])
            step_12 = proofgate_reporeuse_v2_6ring_gate_bps(rs[0] + 1, rs[1] + 1, rs[2], rs[3], rs[4], rs[5])
            self.assertEqual(step_12 - step_r1 - step_r2 + base, 2)

    def test_multifile_sarif_export_preserves_per_file_uri_and_smp_utf16_offsets(self) -> None:
        inc = {
            "repo/math_ops.py": (
                "def clamp_int(x, lo, hi):\n"
                "    if x < lo:\n"
                "        return lo\n"
                "    if x > hi:\n"
                "        return hi\n"
                "    return x\n"
            )
        }
        cand_a = "# 🚀 SMP header\n  def bound_a(v, lo, hi):\n    if v < lo:\n        return lo\n    if v > hi:\n        return hi\n    return v\n".replace("  def", "def")
        cand_b = "def sib_one(z):\n    return [k * k + 1 for k in range(z)]\n\ndef sib_two(w):\n    return [m * m + 1 for m in range(w)]\n"
        cand_map = {"pr/mod_a.py": cand_a, "pr/mod_b.py": cand_b}
        rep = audit_reporeuse_pr(inc, cand_map, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
        s_findings = findings_from_gate_result(rep.to_dict(), artifact_uri="fallback.py", source_map=cand_map)
        sarif = export_sarif(s_findings)
        uris = {r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] for r in sarif["runs"][0]["results"]}
        self.assertEqual(uris, {"pr/mod_a.py", "pr/mod_b.py"})
        r_a = [r for r in sarif["runs"][0]["results"] if r["ruleId"] == "PG-REPOR-001"][0]
        # Line 1 "# 🚀 SMP header\n" has 15 codepoints, 🚀 is 2 UTF-16 units => 16 UTF-16 units
        self.assertEqual(r_a["locations"][0]["physicalLocation"]["region"]["startLine"], 2)
        self.assertEqual(r_a["locations"][0]["physicalLocation"]["region"]["charOffset"], 16)

    def test_cli_check_reporeuse_self_test_adversarial_bundle_refactor_and_action(self) -> None:
        parser = build_cli_parser()
        self.assertIsNotNone(parser)
        top_st = run_cli_self_test()
        self.assertTrue(top_st["all_pass"])
        self.assertTrue(top_st["checks"]["reporeuse_gate"])

        buf_ok = io.StringIO()
        with contextlib.redirect_stdout(buf_ok):
            rc_ok = cli_main(["check-reporeuse", "--self-test", "--format", "json"])
        self.assertEqual(rc_ok, 0)
        self.assertNotIn(chr(36), buf_ok.getvalue())
        self.assertEqual(json.loads(buf_ok.getvalue())["v2_6ring_gate_bps"], 64_952)

        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            sarif_out = tdir / "adv.sarif.json"
            buf_adv = io.StringIO()
            with contextlib.redirect_stdout(buf_adv):
                rc_adv = cli_main([
                    "check-reporeuse",
                    "--adversarial-demo",
                    "--format",
                    "sarif",
                    "--sarif-out",
                    str(sarif_out),
                ])
            self.assertEqual(rc_adv, 1)
            sarif_txt = sarif_out.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_txt)
            sarif_obj = json.loads(sarif_txt)
            rule_ids = {r["ruleId"] for r in sarif_obj["runs"][0]["results"]}
            self.assertEqual(rule_ids, {"PG-REPOR-001", "PG-REPOR-002", "PG-REPOR-003", "PG-REPOR-004"})

            # File/dir CLI invocation + --refactor-clone + JUnit + Action runner
            inc_f = tdir / "inc.py"
            cand_f = tdir / "cand.py"
            inc_f.write_text("def clamp_kw(x, *, lo=0, hi=10):\n    return lo if x < lo else (hi if x > hi else x)\n", encoding="utf-8")
            cand_f.write_text("def bound_kw(v, *, low=0, high=10):\n    return low if v < low else (high if v > high else v)\n", encoding="utf-8")

            buf_ref = io.StringIO()
            with contextlib.redirect_stdout(buf_ref):
                rc_ref = cli_main([
                    "check-reporeuse",
                    "--incumbent",
                    str(inc_f),
                    "--candidate",
                    str(cand_f),
                    "--refactor-clone",
                    "bound_kw:clamp_kw",
                ])
            self.assertEqual(rc_ref, 0)
            ref_payload = json.loads(buf_ref.getvalue())
            self.assertIn("clamp_kw(v, lo=low, hi=high)", ref_payload["refactored_source"])

            # JSON bundle rejection on duplicate keys and invalid threshold
            bad_bundle = tdir / "dup.json"
            bad_bundle.write_text('{"incumbent_sources": {}, "incumbent_sources": {}}', encoding="utf-8")
            buf_dup = io.StringIO()
            with contextlib.redirect_stdout(buf_dup):
                self.assertEqual(cli_main(["check-reporeuse", str(bad_bundle)]), 1)

            buf_junit = io.StringIO()
            with contextlib.redirect_stdout(buf_junit):
                rc_j = cli_main([
                    "check-reporeuse",
                    "--incumbent",
                    str(inc_f),
                    "--candidate",
                    str(cand_f),
                    "--format",
                    "junit",
                ])
            self.assertEqual(rc_j, 1)
            ET.fromstring(buf_junit.getvalue())

            with mock.patch.dict(os.environ, {"INPUT_MODE": "check-reporeuse", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json"}, clear=False):
                buf_act = io.StringIO()
                with contextlib.redirect_stdout(buf_act):
                    self.assertEqual(run_from_env(), 0)

    def test_formal_lean_v23_substance_and_kernel_replay(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateRepoReuseCliSarifV23Soundness.lean"
        lean_src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)
        self.assertNotIn("sorry", lean_src.lower())
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_src)
        self.assertEqual(len(theorems), 24)
        for thm in theorems:
            self.assertIn(f"#print axioms ProofGateRepoReuseCliSarifV23.{thm}", lean_src)

        sub = audit_lean_substance(lean_src, min_substance_bps=9000, strict=True)
        self.assertEqual(sub["verdict"], "ACCEPT")
        self.assertEqual(sub["substance_bps"], 10_000)

        if discover_lean_toolchain() is not None:
            kres = replay_lean_kernel(lean_path, fresh=False, require_toolchain=True)
            self.assertEqual(kres.verdict, "ACCEPT", kres.stderr_excerpt)
            self.assertEqual(kres.lean_rc, 0)
            self.assertEqual(kres.leanchecker_rc, 0)


if __name__ == "__main__":
    unittest.main()
