"""Regression & Lean 4.36.0 Soundness Suite for ProofGate RepoReuse AST v2.4.0 (D14a..D14d + D15a..D15d)."""
from __future__ import annotations

import ast
import io
import json
import os
import pathlib
import shutil
import subprocess
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main as cli_main
from proofgate.reporeuse_iai_vendi_gate import (
    GATE_VERSION,
    audit_reporeuse_pr,
    export_reporeuse_sarif,
    fingerprint_function,
    verify_v24_hardening_closures,
)
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_V24_FILE = REPO_ROOT / "formal" / "ProofGateRepoReuseV24Soundness.lean"


def _find_lean_bin() -> str | None:
    env_bin = os.environ.get("PROOFGATE_LEAN_BIN")
    if env_bin and pathlib.Path(env_bin).is_file():
        return env_bin
    which_bin = shutil.which("lean")
    if which_bin:
        return which_bin
    elan_default = pathlib.Path.home() / ".elan" / "bin" / "lean"
    if elan_default.is_file():
        return str(elan_default)
    return None


class TestRepoReuseV24Hardening(unittest.TestCase):
    def setUp(self) -> None:
        self.inc_files = {
            "repo/utils.py": (
                "def clamp_int(val: int, lo: int, hi: int) -> int:\n"
                "    if lo > hi:\n"
                "        lo, hi = hi, lo\n"
                "    if val < lo:\n"
                "        return lo\n"
                "    if val > hi:\n"
                "        return hi\n"
                "    return val\n"
            )
        }
        self.reinv_body = (
            "    if low > high:\n"
            "        low, high = high, low\n"
            "    if x < low:\n"
            "        return low\n"
            "    if x > high:\n"
            "        return high\n"
            "    return x\n"
        )

    def test_gate_version_and_builtin_v24_verifier(self) -> None:
        self.assertEqual(GATE_VERSION, "2.4.0")
        rep = verify_v24_hardening_closures()
        self.assertEqual(len(rep), 8)
        for key, passed in rep.items():
            self.assertTrue(passed, f"{key} failed: {rep}")

    def test_d14a_external_module_attribute_spoofing_blocked_but_repo_module_allowed(self) -> None:
        spoof_src = (
            "import math as _m\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    _m.clamp_int()\n"
            + self.reinv_body
        )
        r_spoof = audit_reporeuse_pr(self.inc_files, {"pr/mod_spoof.py": spoof_src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        self.assertEqual(r_spoof.verdict, "REJECT")
        self.assertEqual(r_spoof.reused_incumbent_callers, 0)
        self.assertEqual(r_spoof.exact_clone_count + r_spoof.structural_clone_count, 1)

        legit_mod_src = (
            "import repo.utils as ru\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    return ru.clamp_int(x, low, high)\n"
        )
        r_legit = audit_reporeuse_pr(self.inc_files, {"pr/mod_legit.py": legit_mod_src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        self.assertEqual(r_legit.verdict, "ACCEPT")
        self.assertEqual(r_legit.reused_incumbent_callers, 1)

    def test_d14b_const_arith_dead_branch_blocked(self) -> None:
        for cond in ("-1 == 1", "1 - 1", "(2 * 3) == 7", "not (1 + 1 == 2)"):
            src = (
                "from repo.utils import clamp_int\n"
                f"def bound_score(x: int, low: int, high: int) -> int:\n"
                f"    if {cond}:\n"
                "        return clamp_int(x, low, high)\n"
                + self.reinv_body
            )
            res = audit_reporeuse_pr(self.inc_files, {"pr/arith_dead.py": src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
            self.assertEqual(res.verdict, "REJECT", cond)
            self.assertEqual(res.reused_incumbent_callers, 0, cond)

    def test_d14c_empty_pr_exact_int_reuse_rate_bps(self) -> None:
        res = audit_reporeuse_pr(self.inc_files, {}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertIs(type(res.reuse_rate_bps), int)
        self.assertEqual(res.reuse_rate_bps, 10000)
        self.assertEqual(res.v2_6ring_gate_bps, 59640)

    def test_d14d_function_local_lazy_import_accepted(self) -> None:
        src = (
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    from repo.utils import clamp_int as ci\n"
            "    return ci(x, low, high)\n"
        )
        res = audit_reporeuse_pr(self.inc_files, {"pr/lazy_ok.py": src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.reused_incumbent_callers, 1)

    def test_d15a_external_from_import_alias_and_rebinding_blocked(self) -> None:
        ext_alias = (
            "from math import fabs as clamp_int\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    clamp_int(-1.0)\n"
            + self.reinv_body
        )
        ext_same_leaf = (
            "from external_pkg.helpers import clamp_int as _u\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    _u()\n"
            + self.reinv_body
        )
        rebind_src = (
            "from repo.utils import clamp_int as ci\n"
            "ci = lambda *args: 0\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    ci()\n"
            + self.reinv_body
        )
        for label, src in (
            ("ext_alias", ext_alias),
            ("ext_same_leaf", ext_same_leaf),
            ("rebind_src", rebind_src),
        ):
            res = audit_reporeuse_pr(self.inc_files, {"pr/d15a.py": src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
            self.assertEqual(res.verdict, "REJECT", label)
            self.assertEqual(res.reused_incumbent_callers, 0, label)

    def test_d15b_pep634_match_dead_cases_and_post_return_blocked(self) -> None:
        dead_literal_case = (
            "from repo.utils import clamp_int\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    match 0:\n"
            "        case 1:\n"
            "            return clamp_int(x, low, high)\n"
            + self.reinv_body
        )
        dead_post_wildcard = (
            "from repo.utils import clamp_int\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    match x:\n"
            "        case _:\n"
            "            pass\n"
            "        case 99:\n"
            "            return clamp_int(x, low, high)\n"
            + self.reinv_body
        )
        dead_post_return_in_case = (
            "from repo.utils import clamp_int\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    match x:\n"
            "        case _:\n"
            + "\n".join("        " + ln for ln in self.reinv_body.splitlines())
            + "\n            return clamp_int(x, low, high)\n"
        )
        for label, src in (
            ("dead_literal_case", dead_literal_case),
            ("dead_post_wildcard", dead_post_wildcard),
            ("dead_post_return_in_case", dead_post_return_in_case),
        ):
            res = audit_reporeuse_pr(self.inc_files, {"pr/d15b.py": src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
            self.assertEqual(res.verdict, "REJECT", label)
            self.assertEqual(res.reused_incumbent_callers, 0, label)

    def test_d15c_comprehension_target_isolation_and_alpha_normalization(self) -> None:
        comp_isolated = (
            "from repo.utils import clamp_int\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    _ = [clamp_int + 1 for clamp_int in (1, 2)]\n"
            "    return clamp_int(x, low, high)\n"
        )
        res_ok = audit_reporeuse_pr(self.inc_files, {"pr/d15c_ok.py": comp_isolated}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        self.assertEqual(res_ok.verdict, "ACCEPT")
        self.assertEqual(res_ok.reused_incumbent_callers, 1)

        fn1 = ast.parse("def f(x, xs):\n    return [x * x + 1 for x in xs]\n").body[0]
        fn2 = ast.parse("def g(a, seq):\n    return [item * item + 1 for item in seq]\n").body[0]
        fp1 = fingerprint_function(fn1, source_file="a.py")
        fp2 = fingerprint_function(fn2, source_file="b.py")
        self.assertEqual(fp1.exact_alpha_hash, fp2.exact_alpha_hash)

    def test_d15d_try_unconditional_raise_makes_else_unreachable(self) -> None:
        src = (
            "from repo.utils import clamp_int\n"
            "def bound_score(x: int, low: int, high: int) -> int:\n"
            "    try:\n"
            "        raise RuntimeError('boom')\n"
            "    except RuntimeError:\n"
            "        pass\n"
            "    else:\n"
            "        return clamp_int(x, low, high)\n"
            + self.reinv_body
        )
        res = audit_reporeuse_pr(self.inc_files, {"pr/d15d.py": src}, min_vendi_vs1=0.0, min_vendi_vs2=0.0)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.reused_incumbent_callers, 0)
        sarif_str = json.dumps(export_reporeuse_sarif(res))
        self.assertNotIn(chr(36), sarif_str)
        self.assertIn("2.4.0", sarif_str)

    def test_cli_check_reporeuse_selftest_v24(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["check-reporeuse", "--self-test"])
        self.assertEqual(rc, 0)
        out = json.loads(buf.getvalue())
        self.assertEqual(out["gate_version"], "2.4.0")
        self.assertEqual(out["verdict"], "ACCEPT")
        self.assertTrue(all(out["v24_closures"].values()), out["v24_closures"])

    def test_lean_v24_substance_and_kernel_verification(self) -> None:
        self.assertTrue(LEAN_V24_FILE.is_file())
        lean_src = LEAN_V24_FILE.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)
        sub = audit_lean_substance(lean_src)
        self.assertEqual(sub["verdict"], "ACCEPT", sub["findings"])
        self.assertEqual(sub["substance_bps"], 10000, sub["findings"])
        self.assertEqual(sub["total_theorems"], 16)
        self.assertEqual(sub["trivial_count"], 0)

        lean_bin = _find_lean_bin()
        if lean_bin is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("Lean binary required by PROOFGATE_REQUIRE_LEAN_TESTS=1 but not found")
            self.skipTest("Lean 4 binary not installed in current test environment")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(LEAN_V24_FILE)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        self.assertEqual(proc.stdout.count("depends on axioms:") + proc.stdout.count("does not depend on any axioms"), 16)
        self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
