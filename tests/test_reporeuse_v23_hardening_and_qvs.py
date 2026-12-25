# SPDX-License-Identifier: MIT
"""Tests for ProofGate RepoReuse AST v2.3.0 D8..D13 closures, qVS_alpha & Lean 4.36.0 10000 bps proofs."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import random
import tempfile
import unittest

from proofgate import (
    audit_reporeuse_pr,
    export_sarif,
    findings_from_gate_result,
    proofgate_reporeuse_v2_6ring_gate_bps,
    verify_v23_hardening_closures,
)
from proofgate.cli import main as cli_main, validate_unique_feat_branch_slug
from proofgate.leanchecker_bridge import discover_lean_toolchain, replay_lean_kernel
from proofgate.reporeuse_iai_vendi_gate import GATE_VERSION, run_reporeuse_benchmark
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class _SpoofInt(int):
    """Adversarial int subclass testing (+v) is v pure-AST exact-int guard."""


class TestRepoReuseV23HardeningAndQVS(unittest.TestCase):
    def test_v23_version_and_d8_to_d12_closures(self) -> None:
        self.assertEqual(GATE_VERSION, "2.3.0")
        closures = verify_v23_hardening_closures()
        for key, passed in closures.items():
            self.assertTrue(passed, f"v2.3.0 closure failed: {key}")
        bench = run_reporeuse_benchmark()
        self.assertEqual(bench["verdict"], "ACCEPT")
        self.assertEqual(bench["v2_6ring_gate_bps"], 64952)
        self.assertTrue(bench["pure_ast_co_names_empty"])

    def test_d13_multifile_utf16_sarif_spans_and_zero_chr36(self) -> None:
        inc_src = (
            "def clamp_int(x, lo, hi):\n"
            "    if x < lo:\n"
            "        return lo\n"
            "    if x > hi:\n"
            "        return hi\n"
            "    return x\n"
        )
        cand_a = (
            "# ğüşiöç 🧪 dosya A\n"
            "def clip_a(a, low, high):\n"
            "    if a < low:\n"
            "        return low\n"
            "    if a > high:\n"
            "        return high\n"
            "    return a\n"
        )
        cand_b = (
            "# İkinci dosya 🧪🧪 uzun başlık\n"
            "# ek yorum satırı\n"
            "def clip_b(b, mn, mx):\n"
            "    if b < mn:\n"
            "        return mn\n"
            "    if b > mx:\n"
            "        return mx\n"
            "    return b\n"
        )
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            inc_f = td_p / "utils.py"
            ca_f = td_p / "patch_a.py"
            cb_f = td_p / "patch_b.py"
            sarif_f = td_p / "multi.sarif.json"
            inc_f.write_text(inc_src, encoding="utf-8")
            ca_f.write_text(cand_a, encoding="utf-8")
            cb_f.write_text(cand_b, encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(
                    [
                        "check-reporeuse",
                        "--incumbent",
                        str(inc_f),
                        "--candidate",
                        str(ca_f),
                        "--candidate",
                        str(cb_f),
                        "--min-vs1",
                        "0.0",
                        "--min-vs2",
                        "0.0",
                        "--format",
                        "sarif",
                        "--sarif-out",
                        str(sarif_f),
                    ]
                )
            self.assertEqual(rc, 1)
            sarif_raw = sarif_f.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_raw)
            self.assertNotIn(chr(36), buf.getvalue())
            sarif_doc = json.loads(sarif_raw)
            results = sarif_doc["runs"][0]["results"]
            self.assertGreaterEqual(len(results), 2)
            by_uri = {}
            for r in results:
                loc = r["locations"][0]["physicalLocation"]
                by_uri.setdefault(loc["artifactLocation"]["uri"], []).append(loc["region"])
            reg_a = by_uri[str(ca_f).replace("\\", "/")][0]
            reg_b = by_uri[str(cb_f).replace("\\", "/")][0]
            self.assertEqual(reg_a["startLine"], 2)
            self.assertGreater(reg_a["charOffset"], 0)
            self.assertGreater(reg_a["charLength"], 0)
            self.assertIn("def clip_a", reg_a["snippet"]["text"])
            self.assertEqual(reg_b["startLine"], 3)
            self.assertGreater(reg_b["charOffset"], reg_a["charOffset"])
            self.assertGreater(reg_b["charLength"], 0)
            self.assertIn("def clip_b", reg_b["snippet"]["text"])

        k3_doc = export_sarif(
            findings_from_gate_result(
                audit_reporeuse_pr({"u.py": inc_src}, {"a.py": cand_a, "b.py": cand_b}, min_vendi_vs1=0.0, min_vendi_vs2=0.0),
                source_by_uri={"a.py": cand_a, "b.py": cand_b},
            ),
            kural3_zero_chr36=True,
        )
        self.assertNotIn("sarif_schema_uri", k3_doc)
        self.assertNotIn(chr(36) + "schema", k3_doc)
        self.assertEqual(k3_doc.get("version"), "2.1.0")
        self.assertNotIn(chr(36), json.dumps(k3_doc))

    def test_qvs_alpha_quality_weighted_vendi_cli_and_api(self) -> None:
        inc_src = (
            "def clamp_int(x, lo, hi):\n"
            "    if x < lo:\n"
            "        return lo\n"
            "    if x > hi:\n"
            "        return hi\n"
            "    return x\n"
        )
        cand_src = (
            "def my_clamp(v, a, b):\n"
            "    if v < a:\n"
            "        return a\n"
            "    if v > b:\n"
            "        return b\n"
            "    return v\n"
            "def hist_counts(xs):\n"
            "    out = {}\n"
            "    for x in xs:\n"
            "        out[x] = out.get(x, 0) + 1\n"
            "    return out\n"
            "def rolling_diff(xs):\n"
            "    return [xs[i + 1] - xs[i] for i in range(len(xs) - 1)]\n"
        )
        rep = audit_reporeuse_pr(
            {"repo/u.py": inc_src},
            {"pr/c.py": cand_src},
            min_vendi_vs1=1.5,
            min_vendi_vs2=1.5,
            min_qvs1=2.5,
        )
        self.assertEqual(rep.verdict, "REJECT")
        self.assertLess(rep.qvs_1, rep.dedup_vendi.vs_1)
        self.assertIn("REJECT_REPOR_LOW_QUALITY_GATED_VENDI", rep.violations)

    def test_pure_ast_6ring_gate_2000_pbt_and_spoofint_rejection(self) -> None:
        self.assertEqual(proofgate_reporeuse_v2_6ring_gate_bps.__code__.co_names, ())
        for bad in (True, False, _SpoofInt(0), _SpoofInt(80), _SpoofInt(-5), _SpoofInt(10**40), 80.0, "80", None):
            self.assertEqual(
                proofgate_reporeuse_v2_6ring_gate_bps(bad, 80, 80, 80, 80, 80),  # type: ignore[arg-type]
                -32000,
            )
        rng = random.Random(202611290450)
        for _ in range(2000):
            vec = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_reporeuse_v2_6ring_gate_bps(*vec)
            self.assertGreaterEqual(base, 5800)
            self.assertLessEqual(base, 66280)
            idx = rng.randrange(6)
            nxt = (idx + 1) % 6
            v_i = list(vec)
            v_i[idx] += 1
            v_j = list(vec)
            v_j[nxt] += 1
            v_ij = list(vec)
            v_ij[idx] += 1
            v_ij[nxt] += 1
            f_i = proofgate_reporeuse_v2_6ring_gate_bps(*v_i)
            f_j = proofgate_reporeuse_v2_6ring_gate_bps(*v_j)
            f_ij = proofgate_reporeuse_v2_6ring_gate_bps(*v_ij)
            self.assertGreaterEqual(f_i - base, 172)
            self.assertEqual(f_ij - f_i - f_j + base, 2)

    def test_feat_branch_slug_and_lean436_v23_10000bps_kernel_replay(self) -> None:
        slug_res = validate_unique_feat_branch_slug(
            "feat/SAAT-workerh-202611290450-reporeuse-v23-hardened-qvs"
        )
        self.assertEqual(slug_res["verdict"], "ACCEPT")
        lean_file = REPO_ROOT / "formal" / "ProofGateRepoReuseCliSarifV23Soundness.lean"
        lean_src = lean_file.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)
        sub = audit_lean_substance(lean_src)
        self.assertEqual(sub["verdict"], "ACCEPT")
        self.assertEqual(sub["substance_bps"], 10000)
        self.assertEqual(sub["trivial_count"], 0)
        self.assertEqual(sub["total_theorems"], 24)
        tc = discover_lean_toolchain()
        if tc is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("Lean toolchain required but not found")
            self.skipTest("Lean toolchain not installed")
        kr = replay_lean_kernel(lean_file)
        self.assertEqual(kr.verdict, "ACCEPT", kr.violations)
        self.assertEqual(kr.lean_rc, 0)
        self.assertEqual(kr.leanchecker_rc, 0)

    def test_d14a_d14d_residual_closures(self) -> None:
        inc = {
            "repo/utils.py": (
                "def clamp_int(a, lo, hi):\n"
                "    if a < lo:\n"
                "        return lo\n"
                "    if a > hi:\n"
                "        return hi\n"
                "    return a\n"
            )
        }
        cand_d14a = {
            "pr/d14a.py": (
                "import math as _m\n"
                "def stealth_clone(x, low, high):\n"
                "    _ = _m.clamp_int(0, 0, 0)\n"
                "    if x < low:\n"
                "        return low\n"
                "    if x > high:\n"
                "        return high\n"
                "    return x\n"
            )
        }
        rep_14a = audit_reporeuse_pr(inc, cand_d14a, clone_similarity_threshold=0.70)
        self.assertEqual(rep_14a.verdict, "REJECT")
        self.assertEqual(rep_14a.structural_clone_count, 1)

        cand_d14b = {
            "pr/d14b.py": (
                "def arith_spoof(x, low, high):\n"
                "    if -1 == 1:\n"
                "        clamp_int(0, 0, 0)\n"
                "    if 1 - 1:\n"
                "        clamp_int(0, 0, 0)\n"
                "    if x < low:\n"
                "        return low\n"
                "    if x > high:\n"
                "        return high\n"
                "    return x\n"
            )
        }
        rep_14b = audit_reporeuse_pr(inc, cand_d14b)
        self.assertEqual(rep_14b.verdict, "REJECT")
        self.assertEqual(rep_14b.exact_clone_count, 1)

        rep_14c = audit_reporeuse_pr(inc, {"pr/empty.py": "# comments only\n"})
        self.assertEqual(rep_14c.verdict, "ACCEPT")
        self.assertEqual(rep_14c.reuse_rate_bps, 10000)
        self.assertEqual(rep_14c.v2_6ring_gate_bps, 59640)

        cand_d14d = {
            "pr/d14d.py": (
                "def lazy_delegate(x, low, high):\n"
                "    from repo.utils import clamp_int as local_ci\n"
                "    return local_ci(x, low, high)\n"
            )
        }
        rep_14d = audit_reporeuse_pr(inc, cand_d14d, min_vendi_vs1=1.0, min_vendi_vs2=1.0)
        self.assertEqual(rep_14d.verdict, "ACCEPT")
        self.assertEqual(rep_14d.reused_incumbent_callers, 1)


if __name__ == "__main__":
    unittest.main()
