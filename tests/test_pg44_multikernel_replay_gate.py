# SPDX-License-Identifier: MIT
"""Verifier-First unit & adversarial tests for ProofGate PG-44 4-kernel 3-runtime NDJSON replay gate."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

_SELF = Path(__file__).resolve()
REPO_ROOT = _SELF.parents[1] if (_SELF.parents[1] / "tools").is_dir() else _SELF.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import konu12_pg44_multikernel_replay_gate as gate


def _write_ndjson(path: Path, lines: list[dict]) -> Path:
    payload = "\n".join(json.dumps(item) for item in lines) + ("\n" if lines else "")
    path.write_text(payload, encoding="utf-8")
    return path


def _clean_ndjson_lines(thm_name: str = "pg44_clean", include_std_axioms: bool = True) -> list[dict]:
    lines: list[dict] = []
    next_id = 1
    all_ids: list[int] = []
    if include_std_axioms:
        for ax in ("propext", "Quot.sound", "Classical.choice"):
            parts = ax.split(".")
            pre = 0
            for part in parts:
                lines.append({"in": next_id, "str": {"pre": pre, "str": part}})
                pre = next_id
                next_id += 1
            lines.append({"axiom": {"isUnsafe": False, "levelParams": [], "name": pre, "type": 0}})
            all_ids.append(pre)
    thm_id = next_id
    lines.append({"in": thm_id, "str": {"pre": 0, "str": thm_name}})
    all_ids.append(thm_id)
    lines.append({"thm": {"all": all_ids, "levelParams": [], "name": thm_id, "type": 0, "value": 0}})
    return lines


class TestPG44MultiKernelReplayGate(unittest.TestCase):
    def test_01_constants_enforce_4_kernels_and_3_distinct_runtimes(self) -> None:
        self.assertEqual(
            set(gate.KERNEL_RUNTIMES.keys()),
            {"leanchecker_paranoid", "nanoda_bin", "con_leche", "con_ron"},
        )
        runtime_families = {v.split("_")[0] for v in gate.KERNEL_RUNTIMES.values()}
        self.assertEqual(runtime_families, {"cpp", "rust", "lean"})
        self.assertEqual(gate.STANDARD_AXIOMS, frozenset({"propext", "Quot.sound", "Classical.choice"}))

    def test_02_trap1_sorryax_and_custom_axiom_rejected_before_kernels(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sorry_nd = _write_ndjson(
                root / "PoisonSorry.ndjson",
                [
                    {"in": 1, "str": {"pre": 0, "str": "sorryAx"}},
                    {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
                    {"in": 2, "str": {"pre": 0, "str": "pg44_bad"}},
                    {"thm": {"all": [1, 2], "levelParams": [], "name": 2, "type": 0, "value": 0}},
                ],
            )
            with mock.patch.object(subprocess, "run") as mocked_run:
                res = gate.verify_ndjson_multikernel(sorry_nd, ["pg44_bad"])
                mocked_run.assert_not_called()
            self.assertEqual(res["verdict"], "REJECT")
            self.assertEqual(res["stage"], "PREFLIGHT")
            self.assertIn("sorryAx", res["preflight"]["reason"])

            custom_nd = _write_ndjson(
                root / "PoisonCustomAxiom.ndjson",
                [
                    {"in": 1, "str": {"pre": 0, "str": "pg44_fake"}},
                    {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
                    {"in": 2, "str": {"pre": 0, "str": "pg44_bad2"}},
                    {"thm": {"all": [1, 2], "levelParams": [], "name": 2, "type": 0, "value": 0}},
                ],
            )
            with mock.patch.object(subprocess, "run") as mocked_run:
                res_ax = gate.verify_ndjson_multikernel(custom_nd, ["pg44_bad2"])
                mocked_run.assert_not_called()
            self.assertEqual(res_ax["verdict"], "REJECT")
            self.assertEqual(res_ax["stage"], "PREFLIGHT")
            self.assertIn("pg44_fake", res_ax["preflight"]["reason"])

    def test_03_trap2_empty_missing_invalid_json_and_missing_decl_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            missing_nd = root / "DoesNotExist.ndjson"
            with mock.patch.object(subprocess, "run") as mocked_run:
                res_missing = gate.verify_ndjson_multikernel(missing_nd, ["pg44_clean"])
                mocked_run.assert_not_called()
            self.assertEqual(res_missing["verdict"], "REJECT")
            self.assertEqual(res_missing["preflight"]["reason"], "NDJSON_MISSING")

            empty_nd = root / "Empty0B.ndjson"
            empty_nd.write_text("", encoding="utf-8")
            with mock.patch.object(subprocess, "run") as mocked_run:
                res_empty = gate.verify_ndjson_multikernel(empty_nd, ["pg44_clean"])
                mocked_run.assert_not_called()
            self.assertEqual(res_empty["verdict"], "REJECT")
            self.assertEqual(res_empty["preflight"]["reason"], "EMPTY_NDJSON_TRAP2")

            bad_json = root / "BadJson.ndjson"
            bad_json.write_text("{not-json}\n", encoding="utf-8")
            pre_bad = gate.inspect_ndjson_stream(bad_json, ["pg44_clean"])
            self.assertFalse(pre_bad["ok"])
            self.assertTrue(str(pre_bad["reason"]).startswith("INVALID_JSON_LINE_0:"))

            other_nd = _write_ndjson(root / "OtherDecl.ndjson", _clean_ndjson_lines("other_thm", include_std_axioms=False))
            pre_missing_decl = gate.inspect_ndjson_stream(other_nd, ["pg44_clean"])
            self.assertFalse(pre_missing_decl["ok"])
            self.assertIn("MISSING_TARGET_DECLS:pg44_clean", str(pre_missing_decl["reason"]))

    def test_04_trap3_lean4lean_never_invoked_and_4kernel_3runtime_quorum_accepts_clean(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            clean_nd = _write_ndjson(root / "Clean.ndjson", _clean_ndjson_lines("pg44_clean"))
            invoked_cmds: list[list[str]] = []
            nanoda_cfg_snapshots: list[dict] = []
            nanoda_cfg_paths: list[Path] = []

            def _fake_run(cmd, capture_output=True, text=True, env=None, timeout=15):
                invoked_cmds.append(list(cmd))
                bin_name = Path(cmd[0]).name
                if bin_name == "nanoda_bin":
                    cfg_path = Path(cmd[1])
                    nanoda_cfg_paths.append(cfg_path)
                    nanoda_cfg_snapshots.append(json.loads(cfg_path.read_text(encoding="utf-8")))
                return subprocess.CompletedProcess(
                    args=cmd,
                    returncode=0,
                    stdout=f"{bin_name}: accepted 4 declarations",
                    stderr="",
                )

            with mock.patch.object(subprocess, "run", side_effect=_fake_run):
                res = gate.verify_ndjson_multikernel(clean_nd, ["pg44_clean"], toolchain="/opt/lean-4.36.0")

            self.assertEqual(res["verdict"], "ACCEPT")
            self.assertEqual(res["stage"], "QUORUM")
            self.assertEqual(res["distinct_runtimes_passed"], 4)
            self.assertEqual(len(invoked_cmds), 4)
            invoked_bins = [Path(c[0]).name for c in invoked_cmds]
            self.assertEqual(invoked_bins, ["leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"])
            self.assertNotIn("lean4lean", invoked_bins)
            self.assertEqual(len(nanoda_cfg_snapshots), 1)
            self.assertEqual(
                nanoda_cfg_snapshots[0]["permitted_axioms"],
                ["Classical.choice", "Quot.sound", "propext"],
            )
            self.assertFalse(nanoda_cfg_paths[0].exists())

    def test_05_quorum_rejects_on_nonzero_rc_or_zero_accepted_declarations(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            clean_nd = _write_ndjson(root / "Clean.ndjson", _clean_ndjson_lines("pg44_clean", include_std_axioms=False))

            def _fail_con_ron(cmd, capture_output=True, text=True, env=None, timeout=15):
                bin_name = Path(cmd[0]).name
                if bin_name == "con-ron":
                    return subprocess.CompletedProcess(args=cmd, returncode=1, stdout="", stderr="kernel reject")
                return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="accepted 1 declarations", stderr="")

            with mock.patch.object(subprocess, "run", side_effect=_fail_con_ron):
                res_rc = gate.verify_ndjson_multikernel(clean_nd, ["pg44_clean"])
            self.assertEqual(res_rc["verdict"], "REJECT")
            self.assertEqual(res_rc["distinct_runtimes_passed"], 3)
            self.assertFalse(res_rc["kernels"]["con_ron"]["ok"])

            def _zero_decls(cmd, capture_output=True, text=True, env=None, timeout=15):
                bin_name = Path(cmd[0]).name
                if bin_name == "con-leche":
                    return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="accepted 0 declarations", stderr="")
                return subprocess.CompletedProcess(args=cmd, returncode=0, stdout="accepted 1 declarations", stderr="")

            with mock.patch.object(subprocess, "run", side_effect=_zero_decls):
                res_zero = gate.verify_ndjson_multikernel(clean_nd, ["pg44_clean"])
            self.assertEqual(res_zero["verdict"], "REJECT")
            self.assertFalse(res_zero["kernels"]["con_leche"]["ok"])

    def test_06_ci_gate_parity_and_kural3_zero_chr36_hygiene(self) -> None:
        ci_gate_path = REPO_ROOT / "tools" / "proofgate_pg44_ci_multikernel_replay_gate.py"
        if ci_gate_path.is_file():
            from tools import proofgate_pg44_ci_multikernel_replay_gate as ci_gate
            with tempfile.TemporaryDirectory() as td:
                clean_nd = _write_ndjson(Path(td) / "Clean.ndjson", _clean_ndjson_lines("pg44_clean"))
                res_t3 = ci_gate.verify_ndjson_multikernel(
                    clean_nd,
                    ["pg44_clean"],
                    kernels_requested=("leanchecker_paranoid", "nanoda_bin", "con_leche", "lean4lean"),
                )
                self.assertEqual(res_t3["verdict"], "REJECT")
                self.assertEqual(res_t3["rule_id"], "PG44-TRAP3-LEAN4LEAN")

        targets = [
            REPO_ROOT / "tools" / "konu12_pg44_multikernel_replay_gate.py",
            Path(__file__).resolve(),
            REPO_ROOT / ".github" / "workflows" / "proofgate_pg44_multikernel_replay_ci.yml",
        ]
        for p in targets:
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) found in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
