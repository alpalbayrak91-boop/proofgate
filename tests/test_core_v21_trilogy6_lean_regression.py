# SPDX-License-Identifier: MIT
"""Mandatory 18+8 theorem Lean 4.36.0 --trust=0 + lean-action CI regression suite for ProofGateCoreV21Trilogy6Soundness.lean (EYLEM-1779-12021550)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from proofgate.lean_gate import strip_lean_comments_and_strings
from proofgate.pg34_v3_hardened_cache_replay_pin import audit_workflow_yaml_cli_and_olean_cache_v3

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "formal" / "ProofGateCoreV21Trilogy6Soundness.lean"
TOOLCHAIN_FILE = REPO_ROOT / "formal" / "lean-toolchain"
LAKEFILE_TOML = REPO_ROOT / "formal" / "lakefile.toml"
LAKE_MANIFEST = REPO_ROOT / "formal" / "lake-manifest.json"

PART1_CANONICAL_18_THEOREMS: tuple[str, ...] = (
    "d1_nat_lt_one_ne_zero_false",
    "d1_int_singleton_interval_ne_false",
    "d1_nat_strict_upper_singleton_false",
    "d1_multiline_attr_closed_visible",
    "d2_pow_none_mod_exceeding_cap_rejected",
    "d2_mem_alloc_exceeding_cap_rejected",
    "d2_alias_to_restricted_rejected",
    "d3_uppercase_hex_rejected",
    "d3_inverted_timestamp_rejected",
    "d4_len_prefix_pair_injective",
    "d5_jcs_10e21_outside_safe_int",
    "d5_rfc6962_fixed32_concat_injective",
    "gate_v21_pass_lower_bound",
    "gate_v21_separation_gap",
    "gate_v21_strict_monotone_x1",
    "gate_v21_hessian_12",
    "gate_v21_min_witness",
    "gate_v21_max_witness",
)

PART2_CLOSURE_8_THEOREMS: tuple[str, ...] = (
    "r1_discrete_two_point_exhaustion_false",
    "r2_unary_neg_range_exceeding_cap_rejected",
    "r2_lshift30_alloc_exceeds_100k_rejected",
    "r4_traversal_escape_tagged_distinct_from_inrepo",
    "r5_utf16_surrogate_lead_inverts_codepoint_order",
    "r5_rfc6962_three_vs_four_leaf_no_duplicate_collision",
    "gate_v21_6ring_pass_lower_bound_and_cliff",
    "gate_v21_6ring_cyclic_hessian_eq_two",
)

ALL_26_THEOREMS: tuple[str, ...] = PART1_CANONICAL_18_THEOREMS + PART2_CLOSURE_8_THEOREMS
ALLOWED_STD_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_AXIOMS: frozenset[str] = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})

_PRINT_AXIOMS_DEPENDS_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
_PRINT_AXIOMS_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")
_THEOREM_DECL_RE = re.compile(r"(?m)^\s*theorem\s+([A-Za-z0-9_']+)\b")


def _discover_lean_toolchain() -> tuple[str | None, str | None, str | None]:
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin",
        Path.home() / ".elan" / "bin",
    ]
    for base in candidates:
        lb = base / "lean"
        lc = base / "leanchecker"
        lk = base / "lake"
        if lb.is_file():
            return (
                str(lb),
                str(lc) if lc.is_file() else shutil.which("leanchecker"),
                str(lk) if lk.is_file() else shutil.which("lake"),
            )
    return shutil.which("lean"), shutil.which("leanchecker"), shutil.which("lake")


class TestCoreV21Trilogy6LeanRegression(unittest.TestCase):
    def test_01_lean_file_and_lake_package_hygiene(self) -> None:
        for p in (LEAN_FILE, TOOLCHAIN_FILE, LAKEFILE_TOML, LAKE_MANIFEST):
            self.assertTrue(p.is_file(), f"Missing required file: {p}")
            self.assertEqual(p.read_bytes().count(36), 0, f"Found chr(36) in {p}")

        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", "\n".join(lean_src.splitlines()[:5]))
        self.assertIn("set_option autoImplicit false", lean_src)
        self.assertIn("set_option relaxedAutoImplicit false", lean_src)
        self.assertIn("set_option warningAsError true", lean_src)

        _, stripped = strip_lean_comments_and_strings(lean_src)
        for bad_tok in ("sorry", "admit", "native_decide", "sorryAx", "axiom "):
            self.assertNotIn(bad_tok, stripped)

        self.assertEqual(TOOLCHAIN_FILE.read_text(encoding="utf-8").strip(), "leanprover/lean4:v4.36.0")
        lake_txt = LAKEFILE_TOML.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", lake_txt)
        self.assertIn('"--trust=0"', lake_txt)
        self.assertIn('"-DwarningAsError=true"', lake_txt)
        self.assertIn('"ProofGateCoreV21Trilogy6Soundness"', lake_txt)

        manifest_doc = json.loads(LAKE_MANIFEST.read_text(encoding="utf-8"))
        self.assertEqual(manifest_doc.get("name"), "ProofGateFormal")

    def test_02_mandatory_18_part1_canonical_and_8_part2_theorems_pinned(self) -> None:
        self.assertEqual(len(PART1_CANONICAL_18_THEOREMS), 18)
        self.assertEqual(len(PART2_CLOSURE_8_THEOREMS), 8)
        self.assertEqual(len(ALL_26_THEOREMS), 26)

        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        _, stripped = strip_lean_comments_and_strings(lean_src)
        found_theorems = tuple(_THEOREM_DECL_RE.findall(stripped))
        self.assertEqual(found_theorems[:18], PART1_CANONICAL_18_THEOREMS)
        self.assertEqual(found_theorems, ALL_26_THEOREMS)

        for thm in ALL_26_THEOREMS:
            self.assertIn(f"#print axioms ProofGateCoreV21.{thm}", lean_src)

    def test_03_ci_workflows_wire_lean_action_and_trust0_gate(self) -> None:
        ci_path = REPO_ROOT / ".github" / "workflows" / "ci.yml"
        pg_path = REPO_ROOT / ".github" / "workflows" / "proofgate.yml"
        ci_txt = ci_path.read_text(encoding="utf-8")
        pg_txt = pg_path.read_text(encoding="utf-8")

        self.assertEqual(ci_txt.encode("utf-8").count(36), 0)
        self.assertEqual(pg_txt.encode("utf-8").count(36), 0)

        self.assertIn("trilogy6-lean-action-trust0:", ci_txt)
        self.assertIn("matrix:", ci_txt)
        self.assertIn("leanprover/lean-action@fe408643ea7367d8c0404a8be3975bb145f5fb64", ci_txt)
        self.assertIn("lake-package-directory: formal", ci_txt)
        self.assertIn("build-args: ProofGateCoreV21Trilogy6Soundness", ci_txt)
        self.assertIn("formal/ProofGateCoreV21Trilogy6Soundness.lean", ci_txt)
        self.assertIn("leanchecker ProofGateCoreV21Trilogy6Soundness", ci_txt)

        self.assertIn("formal/ProofGateCoreV21Trilogy6Soundness.lean", pg_txt)
        self.assertIn("leanchecker ProofGateCoreV21Trilogy6Soundness", pg_txt)

        wf_audit = audit_workflow_yaml_cli_and_olean_cache_v3(
            {
                ".github/workflows/ci.yml": ci_txt,
                ".github/workflows/proofgate.yml": pg_txt,
            }
        )
        self.assertEqual(wf_audit["verdict"], "ACCEPT", wf_audit)

    def test_04_live_lean436_trust0_axiom_audit_and_leanchecker_replay(self) -> None:
        lean_bin, leanchecker_bin, lake_bin = _discover_lean_toolchain()
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1"
        if lean_bin is None:
            if require_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary not found")
            self.skipTest("lean binary not installed in this environment")

        with tempfile.TemporaryDirectory(prefix="pg_trilogy6_reg_") as tmpd:
            tdir = Path(tmpd)
            olean_out = tdir / "ProofGateCoreV21Trilogy6Soundness.olean"
            proc = subprocess.run(
                [
                    lean_bin,
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-o",
                    str(olean_out),
                    str(LEAN_FILE),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=180,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"lean --trust=0 failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            self.assertEqual(proc.stderr.strip(), "")
            self.assertTrue(olean_out.is_file())

            axioms_by_decl: dict[str, set[str]] = {}
            for decl, raw_ax in _PRINT_AXIOMS_DEPENDS_RE.findall(proc.stdout):
                toks = {x.strip() for x in raw_ax.split(",") if x.strip()}
                axioms_by_decl[decl] = toks
            for decl in _PRINT_AXIOMS_NONE_RE.findall(proc.stdout):
                axioms_by_decl[decl] = set()

            for thm in PART1_CANONICAL_18_THEOREMS:
                fq = f"ProofGateCoreV21.{thm}"
                self.assertIn(fq, axioms_by_decl, f"Missing #print axioms output for Part-I theorem {fq}")
                self.assertEqual(axioms_by_decl[fq] & FORBIDDEN_AXIOMS, set())
                self.assertTrue(
                    axioms_by_decl[fq].issubset(ALLOWED_STD_AXIOMS),
                    f"Unexpected custom axioms on {fq}: {axioms_by_decl[fq]}",
                )

            for thm in PART2_CLOSURE_8_THEOREMS:
                fq = f"ProofGateCoreV21.{thm}"
                self.assertIn(fq, axioms_by_decl, f"Missing #print axioms output for Part-II theorem {fq}")
                self.assertEqual(axioms_by_decl[fq] & FORBIDDEN_AXIOMS, set())
                self.assertTrue(
                    axioms_by_decl[fq].issubset(ALLOWED_STD_AXIOMS),
                    f"Unexpected custom axioms on {fq}: {axioms_by_decl[fq]}",
                )

            self.assertEqual(len(axioms_by_decl), 26)

            if leanchecker_bin:
                env = dict(os.environ, LEAN_PATH=str(tdir))
                env["PATH"] = str(Path(lean_bin).parent) + os.pathsep + env.get("PATH", "")
                lc_proc = subprocess.run(
                    [leanchecker_bin, "ProofGateCoreV21Trilogy6Soundness"],
                    cwd=str(tdir),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=180,
                )
                self.assertEqual(
                    lc_proc.returncode,
                    0,
                    f"leanchecker failed:\n{lc_proc.stdout}\n{lc_proc.stderr}",
                )
            elif require_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but leanchecker binary not found")

            if lake_bin and require_lean:
                lake_dir = tdir / "formal_pkg"
                lake_dir.mkdir(parents=True, exist_ok=True)
                for f in (LEAN_FILE, TOOLCHAIN_FILE, LAKEFILE_TOML, LAKE_MANIFEST):
                    shutil.copy2(f, lake_dir / f.name)
                env_lk = dict(os.environ)
                env_lk["PATH"] = str(Path(lake_bin).parent) + os.pathsep + env_lk.get("PATH", "")
                lk_proc = subprocess.run(
                    [lake_bin, "build", "ProofGateCoreV21Trilogy6Soundness"],
                    cwd=str(lake_dir),
                    env=env_lk,
                    capture_output=True,
                    text=True,
                    timeout=180,
                )
                self.assertEqual(
                    lk_proc.returncode,
                    0,
                    f"lake build ProofGateCoreV21Trilogy6Soundness failed:\n{lk_proc.stdout}\n{lk_proc.stderr}",
                )


if __name__ == "__main__":
    unittest.main()
