# SPDX-License-Identifier: MIT
#!/usr/bin/env python3
"""Verifier-First test suite for ProofGate PG-44 4-Kernel 3-Runtime NDJSON Replay CI Gate.

Covers:
  - DR-KONU-PG-44 Traps 1, 2, 3 (sorryAx/custom axiom, empty/whitespace NDJSON, lean4lean ban)
  - Hardening vectors H1..H10 (duplicate JSON keys, non-dict lines, name-table shadowing,
    isUnsafe declarations, empty required_decls bypass, exact 3-runtime quorum counting,
    missing binary/timeout fail-closed, H8 single-segment dot/control smuggling,
    H9 non-bool isUnsafe type confusion, H10 silent/undercount kernel stub + OASIS SARIF v2.1.0)
  - Live Lean 4.36.0 4-kernel VM replay test when /tmp/pg44_bench and toolchain exist
"""

import ast
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import proofgate_pg44_ci_multikernel_replay_gate as gate
from proofgate import pg44_multikernel_replay_gate as pkg_gate


def _make_valid_ndjson(thm_name: str = "pg44_clean", extra_lines=None) -> str:
    lines = [
        json.dumps(
            {
                "meta": {
                    "exporter": {"name": "lean4export", "version": "3.1.0"},
                    "format": {"version": "3.1.0"},
                    "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "version": "4.36.0"},
                }
            }
        ),
        json.dumps({"in": 1, "str": {"pre": 0, "str": "Prop"}}),
        json.dumps({"in": 2, "str": {"pre": 0, "str": thm_name}}),
        json.dumps({"ie": 0, "sort": 0}),
        json.dumps({"thm": {"all": [2], "levelParams": [], "name": 2, "type": 0, "value": 0}}),
    ]
    if extra_lines:
        lines.extend(extra_lines)
    return "\n".join(lines) + "\n"


class TestPG44VerifierFirstPreflight(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_trap2_empty_and_whitespace_ndjson_rejected(self) -> None:
        empty_file = self.tmp / "empty.ndjson"
        empty_file.write_text("", encoding="utf-8")
        res = gate.inspect_ndjson_stream(empty_file, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-TRAP2-EMPTY")

        ws_file = self.tmp / "ws.ndjson"
        ws_file.write_text("   \n\t\n  ", encoding="utf-8")
        res_ws = gate.inspect_ndjson_stream(ws_file, ["pg44_clean"])
        self.assertFalse(res_ws["ok"])
        self.assertEqual(res_ws["rule_id"], "PG44-TRAP2-EMPTY")

    def test_trap1_sorryax_and_custom_axiom_rejected(self) -> None:
        sorry_file = self.tmp / "sorry.ndjson"
        sorry_file.write_text(
            _make_valid_ndjson(
                "pg44_bad",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "sorryAx"}}),
                    json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": 3, "type": 0}}),
                ],
            ),
            encoding="utf-8",
        )
        res = gate.inspect_ndjson_stream(sorry_file, ["pg44_bad"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-TRAP1-AXIOM")
        self.assertIn("sorryAx", res["reason"])

        custom_file = self.tmp / "custom.ndjson"
        custom_file.write_text(
            _make_valid_ndjson(
                "pg44_bad2",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "pg44_fake"}}),
                    json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": 3, "type": 0}}),
                ],
            ),
            encoding="utf-8",
        )
        res2 = gate.inspect_ndjson_stream(custom_file, ["pg44_bad2"])
        self.assertFalse(res2["ok"])
        self.assertEqual(res2["rule_id"], "PG44-TRAP1-AXIOM")
        self.assertIn("pg44_fake", res2["reason"])

    def test_h1_duplicate_json_keys_rejected(self) -> None:
        dup_file = self.tmp / "dup.ndjson"
        dup_line = '{"in": 3, "str": {"pre": 0, "str": "sorryAx"}}\n{"in": 4, "str": {"pre": 0, "str": "propext"}}\n{"axiom": {"name": 3}, "axiom": {"name": 4}}'
        dup_file.write_text(_make_valid_ndjson("pg44_clean", [dup_line]), encoding="utf-8")
        res = gate.inspect_ndjson_stream(dup_file, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H1-DUPKEY")

    def test_h2_non_dict_json_line_rejected(self) -> None:
        arr_file = self.tmp / "arr.ndjson"
        arr_file.write_text(_make_valid_ndjson("pg44_clean", ["[1, 2, 3]"]), encoding="utf-8")
        res = gate.inspect_ndjson_stream(arr_file, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H2-NONDICT")

    def test_h3_name_table_shadowing_and_undefined_prefix_rejected(self) -> None:
        shadow_file = self.tmp / "shadow.ndjson"
        shadow_file.write_text(
            _make_valid_ndjson("pg44_clean", [json.dumps({"in": 2, "str": {"pre": 0, "str": "evil"}})]),
            encoding="utf-8",
        )
        res = gate.inspect_ndjson_stream(shadow_file, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H3-NAMETABLE")

        undef_pre = self.tmp / "undef_pre.ndjson"
        undef_pre.write_text(
            _make_valid_ndjson("pg44_clean", [json.dumps({"in": 9, "str": {"pre": 999, "str": "x"}})]),
            encoding="utf-8",
        )
        res2 = gate.inspect_ndjson_stream(undef_pre, ["pg44_clean"])
        self.assertFalse(res2["ok"])
        self.assertEqual(res2["rule_id"], "PG44-H3-NAMETABLE")

    def test_h4_unsafe_declaration_rejected(self) -> None:
        unsafe_def = self.tmp / "unsafe_def.ndjson"
        unsafe_def.write_text(
            _make_valid_ndjson(
                "pg44_clean",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "sneaky"}}),
                    json.dumps({"def": {"name": 3, "isUnsafe": True}}),
                ],
            ),
            encoding="utf-8",
        )
        res = gate.inspect_ndjson_stream(unsafe_def, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H4-UNSAFE")

    def test_h5_empty_required_decls_rejected(self) -> None:
        clean = self.tmp / "clean.ndjson"
        clean.write_text(_make_valid_ndjson("pg44_clean"), encoding="utf-8")
        res = gate.inspect_ndjson_stream(clean, [])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H5-EMPTY-REQ")

    def test_h8_dot_and_control_smuggling_rejected(self) -> None:
        smuggle_file = self.tmp / "smuggle_quot_sound.ndjson"
        smuggle_file.write_text(
            _make_valid_ndjson(
                "pg44_clean",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "Quot.sound"}}),
                    json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": 3, "type": 0}}),
                ],
            ),
            encoding="utf-8",
        )
        res = gate.inspect_ndjson_stream(smuggle_file, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H8-DOT-SMUGGLE")

        ctrl_file = self.tmp / "smuggle_ctrl.ndjson"
        ctrl_file.write_text(
            _make_valid_ndjson(
                "pg44_clean",
                [json.dumps({"in": 3, "str": {"pre": 0, "str": "propext\n"}})],
            ),
            encoding="utf-8",
        )
        res_ctrl = gate.inspect_ndjson_stream(ctrl_file, ["pg44_clean"])
        self.assertFalse(res_ctrl["ok"])
        self.assertEqual(res_ctrl["rule_id"], "PG44-H8-DOT-SMUGGLE")

    def test_h9_non_boolean_isunsafe_rejected(self) -> None:
        nonbool_file = self.tmp / "nonbool_unsafe.ndjson"
        nonbool_file.write_text(
            _make_valid_ndjson(
                "pg44_clean",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "sneaky_int"}}),
                    json.dumps({"def": {"name": 3, "isUnsafe": 1}}),
                ],
            ),
            encoding="utf-8",
        )
        res = gate.inspect_ndjson_stream(nonbool_file, ["pg44_clean"])
        self.assertFalse(res["ok"])
        self.assertEqual(res["rule_id"], "PG44-H9-UNSAFE-TYPE")

    def test_trap3_lean4lean_kernel_banned(self) -> None:
        clean = self.tmp / "clean.ndjson"
        clean.write_text(_make_valid_ndjson("pg44_clean"), encoding="utf-8")
        res = gate.verify_ndjson_multikernel(
            clean,
            ["pg44_clean"],
            kernels_requested=("leanchecker_paranoid", "nanoda_bin", "con_leche", "lean4lean"),
        )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["rule_id"], "PG44-TRAP3-LEAN4LEAN")

    def test_h6_exact_three_distinct_runtimes_and_quorum_rejection(self) -> None:
        self.assertEqual(set(gate.KERNEL_RUNTIMES.values()), {"cpp", "rust", "lean"})
        self.assertEqual(len(set(gate.KERNEL_RUNTIMES.values())), 3)

        clean = self.tmp / "clean.ndjson"
        clean.write_text(_make_valid_ndjson("pg44_clean"), encoding="utf-8")

        def _fake_run_all_ok(cmd, **kwargs):
            return subprocess.CompletedProcess(cmd, 0, stdout="accepted 12 declarations", stderr="")

        with mock.patch.object(subprocess, "run", side_effect=_fake_run_all_ok):
            res_ok = gate.verify_ndjson_multikernel(clean, ["pg44_clean"])
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertEqual(res_ok["kernels_passed"], 4)
        self.assertEqual(res_ok["distinct_runtimes_passed"], 3)

        def _fake_run_con_leche_fail(cmd, **kwargs):
            if "con-leche" in str(cmd[0]):
                return subprocess.CompletedProcess(cmd, 2, stdout="", stderr="kernel mismatch")
            return subprocess.CompletedProcess(cmd, 0, stdout="accepted 12 declarations", stderr="")

        with mock.patch.object(subprocess, "run", side_effect=_fake_run_con_leche_fail):
            res_fail = gate.verify_ndjson_multikernel(clean, ["pg44_clean"])
        self.assertEqual(res_fail["verdict"], "REJECT")
        self.assertEqual(res_fail["kernels_passed"], 3)
        self.assertEqual(res_fail["distinct_runtimes_passed"], 2)
        self.assertEqual(res_fail["rule_id"], "PG44-H6-QUORUM")

    def test_h10_silent_stub_and_undercount_rejected(self) -> None:
        clean = self.tmp / "clean.ndjson"
        clean.write_text(_make_valid_ndjson("pg44_clean"), encoding="utf-8")

        def _fake_silent_con_leche(cmd, **kwargs):
            if "con-leche" in str(cmd[0]):
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="accepted 12 declarations", stderr="")

        with mock.patch.object(subprocess, "run", side_effect=_fake_silent_con_leche):
            res_silent = gate.verify_ndjson_multikernel(clean, ["pg44_clean"])
        self.assertEqual(res_silent["verdict"], "REJECT")
        self.assertEqual(res_silent["rule_id"], "PG44-H10-SILENT-STUB")
        self.assertEqual(res_silent["distinct_runtimes_passed"], 2)

        two_decl = self.tmp / "two_decl.ndjson"
        two_decl.write_text(
            _make_valid_ndjson(
                "pg44_clean",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "pg44_clean_2"}}),
                    json.dumps({"thm": {"all": [3], "levelParams": [], "name": 3, "type": 0, "value": 0}}),
                ],
            ),
            encoding="utf-8",
        )

        def _fake_undercount_con_ron(cmd, **kwargs):
            if "con-ron" in str(cmd[0]):
                return subprocess.CompletedProcess(cmd, 0, stdout="accepted 1 declarations", stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="accepted 12 declarations", stderr="")

        with mock.patch.object(subprocess, "run", side_effect=_fake_undercount_con_ron):
            res_under = gate.verify_ndjson_multikernel(two_decl, ["pg44_clean", "pg44_clean_2"])
        self.assertEqual(res_under["verdict"], "REJECT")
        self.assertEqual(res_under["rule_id"], "PG44-H10-SILENT-STUB")
        self.assertEqual(res_under["kernels_passed"], 3)

    def test_h7_missing_binary_and_sarif_v210_hygiene(self) -> None:
        clean = self.tmp / "clean.ndjson"
        clean.write_text(_make_valid_ndjson("pg44_clean"), encoding="utf-8")
        with mock.patch.object(subprocess, "run", side_effect=FileNotFoundError("binary missing")):
            res = gate.verify_ndjson_multikernel(clean, ["pg44_clean"])
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["kernels_passed"], 0)

        sarif = gate.build_sarif_v210([res])
        raw = json.dumps(sarif)
        self.assertEqual(raw.count(chr(36)), 0)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["tool"]["driver"]["rules"]), 13)
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 1)

    def test_kural3_zero_chr36_and_zero_ast_assert_in_gate_modules(self) -> None:
        self.assertIs(gate.verify_ndjson_multikernel, pkg_gate.verify_ndjson_multikernel)
        for mod in (gate, pkg_gate):
            src_path = Path(mod.__file__)
            raw_bytes = src_path.read_bytes()
            self.assertEqual(raw_bytes.count(36), 0, f"chr(36) found in {src_path}")
            tree = ast.parse(raw_bytes.decode("utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert found in {src_path}")


    def test_d0_d4_d5_unicode_ident_dedup_required_and_sarif_relative_uri(self) -> None:
        unicode_nd = self.tmp / "unicode_ident.ndjson"
        unicode_nd.write_text(
            _make_valid_ndjson(
                "pg44_clean",
                [
                    json.dumps({"in": 3, "str": {"pre": 0, "str": "α"}}),
                    json.dumps({"in": 4, "str": {"pre": 0, "str": "h₁"}}),
                ],
            ),
            encoding="utf-8",
        )

        def _fake_all_pass_one_decl(cmd, **kwargs):
            name = Path(cmd[0]).name
            if name in ("con-leche", "con-ron"):
                return subprocess.CompletedProcess(cmd, 0, stdout="accepted 1 declarations\n", stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="ok\n", stderr="")

        with mock.patch.object(subprocess, "run", side_effect=_fake_all_pass_one_decl):
            res_uni = gate.verify_ndjson_multikernel(unicode_nd, ["pg44_clean", "pg44_clean"])
        self.assertEqual(res_uni["verdict"], "ACCEPT")
        self.assertEqual(res_uni["preflight"]["found_decls"], ["pg44_clean"])

        for bad_seg in ("α" + chr(0x200B), "pg44" + chr(0x7F), "pg44" + chr(0x85), "Quot.sound"):
            bad_nd = self.tmp / "bad_ctrl.ndjson"
            bad_nd.write_text(
                "\n".join(
                    [
                        json.dumps({"in": 1, "str": {"pre": 0, "str": bad_seg}}),
                        json.dumps({"thm": {"all": [1], "levelParams": [], "name": 1, "type": 0, "value": 0}}),
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            res_bad = gate.verify_ndjson_multikernel(bad_nd, [bad_seg])
            self.assertEqual(res_bad["verdict"], "REJECT")
            self.assertEqual(res_bad["rule_id"], "PG44-H8-DOT-SMUGGLE")
            sarif = gate.build_sarif_v210([res_bad])
            uri = sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            self.assertFalse(uri.startswith("/"), f"Leading slash in SARIF URI: {uri}")


def _four_kernels_and_exporter_present() -> bool:
    b = Path(gate.DEFAULT_TOOLCHAIN) / "bin"
    return all((b / k).is_file() for k in ("lean", "leanexport", "leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"))


class TestPG44LiveVM4KernelReplay(unittest.TestCase):
    @unittest.skipUnless(
        _four_kernels_and_exporter_present(),
        "Live Lean 4.36.0 4-kernel binaries and leanexport not present on runner",
    )
    def test_live_vm_four_kernels_three_runtimes(self) -> None:
        tc_root = Path(gate.DEFAULT_TOOLCHAIN)
        tc_bin = tc_root / "bin"
        lean_lib = tc_root / "lib" / "lean"
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            specs = [
                ("Clean", "theorem pg44_clean (n : Nat) : n + 0 = n := Nat.add_zero n\n", "pg44_clean"),
                ("PoisonSorry", "theorem pg44_bad : False := sorry\n", "pg44_bad"),
                ("PoisonAxiom", "axiom pg44_fake : False\ntheorem pg44_bad2 : False := pg44_fake\n", "pg44_bad2"),
            ]
            env = dict(os.environ, LEAN_PATH=f"{work}:{lean_lib}", PATH=f"{tc_bin}:{os.environ.get('PATH', '')}")
            for mod, src_code, decl in specs:
                (work / f"{mod}.lean").write_text(src_code, encoding="utf-8")
                subprocess.run([str(tc_bin / "lean"), "-o", f"{mod}.olean", f"{mod}.lean"], cwd=str(work), capture_output=True, check=True)
                exp = subprocess.run([str(tc_bin / "leanexport"), mod, "--", decl], cwd=str(work), env=env, capture_output=True, text=True, check=True)
                (work / f"{mod}.ndjson").write_text(exp.stdout, encoding="utf-8")
            (work / "Empty0B.ndjson").write_text("", encoding="utf-8")

            res_clean = gate.verify_ndjson_multikernel(work / "Clean.ndjson", ["pg44_clean"])
            self.assertEqual(res_clean["verdict"], "ACCEPT")
            self.assertEqual(res_clean["kernels_passed"], 4)
            self.assertEqual(res_clean["distinct_runtimes_passed"], 3)
            self.assertEqual(len(res_clean["ndjson_sha256"]), 64)

            res_sorry = gate.verify_ndjson_multikernel(work / "PoisonSorry.ndjson", ["pg44_bad"])
            self.assertEqual(res_sorry["verdict"], "REJECT")
            self.assertEqual(res_sorry["rule_id"], "PG44-TRAP1-AXIOM")

            res_ax = gate.verify_ndjson_multikernel(work / "PoisonAxiom.ndjson", ["pg44_bad2"])
            self.assertEqual(res_ax["verdict"], "REJECT")
            self.assertEqual(res_ax["rule_id"], "PG44-TRAP1-AXIOM")

            res_empty = gate.verify_ndjson_multikernel(work / "Empty0B.ndjson", ["pg44_clean"])
            self.assertEqual(res_empty["verdict"], "REJECT")
            self.assertEqual(res_empty["rule_id"], "PG44-TRAP2-EMPTY")


if __name__ == "__main__":
    unittest.main(verbosity=2)
