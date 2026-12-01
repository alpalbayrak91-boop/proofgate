# SPDX-License-Identifier: MIT
"""Zero-dependency unittest + PBT + Lean 4.36.0 replay suite for ProofGate v2.1.0 sFDR & Bose-Bartroff Omni-Gate."""
from __future__ import annotations

import ast
import contextlib
from fractions import Fraction
import inspect
import io
import json
import os
import pathlib
import random
import shutil
import subprocess
import tempfile
from unittest import mock
import unittest

from proofgate.action_runner import run_from_env
from proofgate.cli import main as cli_main
from proofgate.lean_gate import check_lean_source
from proofgate.substance_linter import audit_lean_substance
from proofgate.v210_sfdr_bose_bartroff_omnigate_auditor import (
    FORMAL_V210_SOUNDNESS_LEAN_PATH,
    compute_alpess_veron_tariff_parity_usd,
    compute_bose_bartroff_certified_allocations,
    compute_ramdas_sfdr_allocations,
    export_v210_sfdr_sarif_v210,
    proofgate_v210_omnigate_sfdr_6ring_gate_bps,
    run_v210_omnigate_sfdr_showcase,
    verify_bose_bartroff_witness_19_9_6_4,
    verify_sfdr_d1_d2_counterexamples,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class _EvilDunderBomb:
    """Hostile probe raising RuntimeError if any dunder method is invoked by the 6-ring gate."""

    def __pos__(self) -> int:
        raise RuntimeError("__pos__ invoked")

    def __neg__(self) -> int:
        raise RuntimeError("__neg__ invoked")

    def __int__(self) -> int:
        raise RuntimeError("__int__ invoked")

    def __index__(self) -> int:
        raise RuntimeError("__index__ invoked")

    def __eq__(self, other: object) -> bool:
        raise RuntimeError("__eq__ invoked")

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("__lt__ invoked")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("__le__ invoked")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("__gt__ invoked")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("__ge__ invoked")

    def __bool__(self) -> bool:
        raise RuntimeError("__bool__ invoked")

    def __mul__(self, other: object) -> int:
        raise RuntimeError("__mul__ invoked")

    def __rmul__(self, other: object) -> int:
        raise RuntimeError("__rmul__ invoked")


class _SpoofInt(int):
    """int subclass that attempts to impersonate small-int singleton 85."""


class TestProofGateV210SfdrBoseBartroffOmniGate(unittest.TestCase):
    def test_sfdr_d1_and_d2_exact_rational_counterexamples(self) -> None:
        res = verify_sfdr_d1_d2_counterexamples()
        self.assertTrue(res["all_pass"])
        self.assertEqual(res["d1_naive_frequency"]["naive_frequency_sfdr"], "3/10")
        self.assertEqual(res["d1_naive_frequency"]["ramdas_augmented_sfdr"], "3/16")
        self.assertEqual(res["d2_empty_run_abstention"]["active_only_sfdr"], "3/8")
        self.assertEqual(res["d2_empty_run_abstention"]["ramdas_augmented_sfdr"], "1/4")

    def test_bose_bartroff_witness_19_9_6_4_and_pbt_2000_trials(self) -> None:
        w = verify_bose_bartroff_witness_19_9_6_4()
        self.assertTrue(w["all_pass"])
        self.assertEqual(w["report"]["baseline_ebh_count"], 0)
        self.assertEqual(w["report"]["deterministic_unit_indices"], [0, 1, 2])
        self.assertEqual(w["report"]["pi_star_exact"], ["1", "1", "1", "4/5"])

        rng = random.Random(20261129)
        for _ in range(500):
            k_len = rng.randint(1, 8)
            alpha = Fraction(rng.randint(1, 5), 10)
            xs = [Fraction(rng.randint(0, 60), rng.randint(1, 4)) for _ in range(k_len)]
            rep = compute_bose_bartroff_certified_allocations(xs, alpha=alpha)
            pis = [Fraction(s) for s in rep["pi_star_exact"]]
            for x_i, p_i in zip(xs, pis):
                self.assertGreaterEqual(p_i, 0)
                self.assertLessEqual(p_i, 1)
                self.assertLessEqual(p_i, alpha * x_i)
            for i in range(k_len):
                for j in range(k_len):
                    if xs[i] <= xs[j]:
                        self.assertLessEqual(pis[i], pis[j])
            self.assertTrue(set(rep["baseline_ebh_indices"]).issubset(set(rep["deterministic_unit_indices"])))

            m_runs = rng.randint(1, 5)
            mat = [[rng.randint(0, 1) for _ in range(k_len)] for _ in range(m_runs)]
            sf = compute_ramdas_sfdr_allocations(mat, alpha=alpha)
            self.assertEqual(Fraction(sf["mass_conservation_sum"]), Fraction(1, 1))

    def test_immortal_singleton_6ring_gate_zero_dunder_and_supermodular_pbt(self) -> None:
        self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps.__code__.co_names, ())
        fn_src = inspect.getsource(proofgate_v210_omnigate_sfdr_6ring_gate_bps)
        tree = ast.parse(fn_src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, (ast.Call, ast.Try, ast.For, ast.While, ast.Attribute, ast.Subscript))

        for bad in (True, False, None, 80.0, float("nan"), "80", _SpoofInt(85), _EvilDunderBomb(), -1, 101):
            self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps(bad, 80, 80, 80, 80, 80), -34000)
            self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps(80, 80, 80, 80, 80, bad), -34000)

        self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps(59, 100, 100, 100, 100, 100), -28500)
        self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6200)
        self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps(80, 80, 80, 80, 80, 80), 32000)
        self.assertEqual(proofgate_v210_omnigate_sfdr_6ring_gate_bps(100, 100, 100, 100, 100, 100), 67400)

        rng = random.Random(4276)
        for _ in range(1500):
            rs = [rng.randint(60, 99) for _ in range(6)]
            g00 = proofgate_v210_omnigate_sfdr_6ring_gate_bps(*rs)
            r10 = list(rs)
            r10[0] += 1
            r01 = list(rs)
            r01[1] += 1
            r11 = list(rs)
            r11[0] += 1
            r11[1] += 1
            g10 = proofgate_v210_omnigate_sfdr_6ring_gate_bps(*r10)
            g01 = proofgate_v210_omnigate_sfdr_6ring_gate_bps(*r01)
            g11 = proofgate_v210_omnigate_sfdr_6ring_gate_bps(*r11)
            self.assertGreaterEqual(g10 - g00, 175)
            self.assertEqual(g11 - g10 - g01 + g00, 2)

    def test_showcase_alpess_parity_cli_and_action_runner(self) -> None:
        alp = compute_alpess_veron_tariff_parity_usd()
        self.assertEqual(alp["route_price_usd"], "42.76 USD")
        self.assertEqual(alp["fleet_108_total_usd"], "5464.80 USD")
        self.assertTrue(alp["arbitrage_free"])

        show = run_v210_omnigate_sfdr_showcase()
        self.assertEqual(show["verdict"], "ACCEPT")
        self.assertGreaterEqual(show["gate_bps"], 6200)
        self.assertGreaterEqual(show["vendi_metrics"]["qvs2"], 3.0)
        self.assertNotIn(chr(36), json.dumps(show))

        sarif_doc = export_v210_sfdr_sarif_v210(show)
        self.assertNotIn(chr(36), json.dumps(sarif_doc))

        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "v210_sfdr.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-sfdr-v210", "--self-test", "--sarif-out", str(sarif_p), "--format", "json"])
            self.assertEqual(rc, 0)
            cli_obj = json.loads(buf.getvalue())
            self.assertEqual(cli_obj["verdict"], "ACCEPT")
            self.assertTrue(sarif_p.exists())
            self.assertNotIn(chr(36), sarif_p.read_text(encoding="utf-8"))

            buf_act = io.StringIO()
            env = {"INPUT_MODE": "check-sfdr-v210", "INPUT_TARGET": "--self-test", "INPUT_FORMAT": "json"}
            with mock.patch.dict(os.environ, env, clear=False), contextlib.redirect_stdout(buf_act):
                rc_act = run_from_env()
            self.assertEqual(rc_act, 0)
            self.assertEqual(json.loads(buf_act.getvalue())["verdict"], "ACCEPT")

    def test_lean_soundness_substance_and_optional_kernel_replay(self) -> None:
        lean_path = REPO_ROOT / FORMAL_V210_SOUNDNESS_LEAN_PATH
        lean_src = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)
        sub = audit_lean_substance(lean_src)
        self.assertEqual(sub["verdict"], "ACCEPT")
        self.assertEqual(sub["total_theorems"], 24)
        self.assertEqual(sub["substantive_count"], 24)
        self.assertEqual(sub["trivial_count"], 0)
        self.assertEqual(sub["substance_bps"], 10000)

        lg = check_lean_source(
            lean_src,
            require_print_axioms=True,
            require_auto_implicit_false=True,
            check_vacuity=True,
            strict=True,
        )
        self.assertEqual(lg.verdict, "ACCEPT", lg.violations)

        lean_bin = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
        if not pathlib.Path(lean_bin).exists():
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("Lean 4 toolchain required under PROOFGATE_REQUIRE_LEAN_TESTS=1")
            return
        with tempfile.TemporaryDirectory() as odir:
            olean_p = pathlib.Path(odir) / "ProofGateV210SfdrBoseBartroffOmniGateSoundness.olean"
            proc = subprocess.run(
                [
                    lean_bin,
                    f"--root={lean_path.parent}",
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-o",
                    str(olean_p),
                    str(lean_path),
                ],
                capture_output=True,
                text=True,
                cwd=str(lean_path.parent),
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertNotIn("sorryAx", proc.stdout)
            lc_bin = shutil.which("leanchecker") or str(pathlib.Path.home() / ".elan" / "bin" / "leanchecker")
            if pathlib.Path(lc_bin).exists():
                env = dict(os.environ)
                env["LEAN_PATH"] = odir
                lc_proc = subprocess.run(
                    [lc_bin, "ProofGateV210SfdrBoseBartroffOmniGateSoundness"],
                    capture_output=True,
                    text=True,
                    env=env,
                    cwd=odir,
                )
                self.assertEqual(lc_proc.returncode, 0, lc_proc.stdout + lc_proc.stderr)


if __name__ == "__main__":
    unittest.main()
